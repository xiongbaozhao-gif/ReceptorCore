#!/usr/bin/env python3
"""Clean-room build and module-by-module Lean kernel replay. Python 3.9+."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from io import StringIO
import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

root = Path(__file__).resolve().parent
parser = argparse.ArgumentParser(description=__doc__)
modes = parser.add_mutually_exclusive_group(required=True)
modes.add_argument('--mathlib', type=Path, help='built mathlib4 v4.19.0 directory')
modes.add_argument('--core', action='store_true', help='Std-only subset of finite-state results')
parser.add_argument('--jobs', type=int, default=1, choices=[1,2,3,4], help='independent Lean processes')
args = parser.parse_args()
full = not args.core
if full:
    math = args.mathlib.resolve()
    if not (math/'.lake/build/lib/lean/Mathlib/Data/Complex/Exponential.olean').is_file():
        sys.exit('Missing mathlib v4.19.0 build. See README.md.')
out = root / 'transcripts' / ('full' if full else 'core')
out.mkdir(parents=True, exist_ok=True)
(out/'PASS.txt').unlink(missing_ok=True)
env = dict(os.environ, LEAN_ABORT_ON_PANIC='1', LEAN_NUM_THREADS='2')
env.pop('LEAN_PATH', None)
env.pop('LEAN_SRC_PATH', None)
modules = {'RC.' + p.stem: p.relative_to(root) for p in sorted((root/'RC').glob('*.lean'))}
modules['RC'] = Path('RC.lean')
extra = [Path(n) for n in ['Replay.lean','MainChecks.lean','lean-toolchain','lakefile.toml','verify.py']]
if full:
    modules.update({p.stem: p.relative_to(root) for p in sorted((root/'Real').glob('*.lean')) if p.stem != 'RealChecks'})
    extra.append(Path('Real/RealChecks.lean'))
paths = list(modules.values()) + extra
(out/'SHA256SUMS').write_text(''.join(
    f"{hashlib.sha256((root/f).read_bytes()).hexdigest()}  {f.as_posix()}\n" for f in sorted(paths)), encoding='utf8')
order = []
deps = {}
def visit(m):
    if m in order:
        return
    deps[m] = []
    for i in re.findall(r'^import (\S+)', (root/modules[m]).read_text(encoding='utf8'),re.M):
        if i in modules:
            deps[m].append(i)
            visit(i)
    order.append(m)
visit('RC')
if full:
    for name in modules: visit(name)
if set(order) != set(modules):
    sys.exit(f'Unreferenced proof files: {set(modules)-set(order)}')
index = {}
lines = 0
for m in order:
    path = modules[m]
    src = (root/path).read_text(encoding='utf8')
    code = re.sub(r'/\-.*?\-/|--[^\n]*', '', src, flags=re.S)
    if re.search(r'\b(sorry|admit|axiom|native_decide|unsafe|extern|implemented_by|partial)\b', code):
        sys.exit(f'Review required in {path}')
    ns = []
    index[m] = []
    for lno,line in enumerate(src.splitlines(), 1):
        lines += 1
        if line.startswith('namespace '):
            ns.append(line.split()[1])
        if line.startswith('end ') and ns and ns[-1] == line.split()[1]:
            ns.pop()
        decl = re.match(r'^(?:@\[simp\] )?(private )?(?:theorem|lemma) ([^ (:{\[]+)', line)
        if decl:
            index[m].append((lno, '.'.join(ns+[decl.group(2)]), bool(decl.group(1))))
print('Clean build from source only. Modules:', len(order), flush=True)
def run(cmd, stream, cwd):
    print('$ ' + ' '.join(cmd),file=stream,flush=True)
    p = subprocess.run(cmd,env=env,cwd=cwd,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,
                       text=True,encoding='utf8')
    result = p.stdout
    print(result,end='',file=stream,flush=True)
    if p.returncode or re.search('PANIC|uncaught exception|warning:|error:|sorryAx',result):
        print(result[-2000:],file=sys.stderr)
        sys.exit('Failed command: '+' '.join(cmd))
    return result
def grouped(items, commands, stream, cwd):
    def one(x):
        buf = StringIO()
        try:
            result=run(commands(x),buf,cwd)
        except SystemExit:
            return x,buf.getvalue(),None
        return x,buf.getvalue(),result
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        for x,trace,result in pool.map(one,items):
            print(trace,end='',file=stream,flush=True)
            if result is None:
                sys.exit(f'Failure in {x}, see {stream.name}')
            yield x,result
axioms=set()
declarations=theorems=excluded=0
rows=['source\tline\tdeclared_name\tkernel_name\tcheck\n']
with tempfile.TemporaryDirectory(prefix='rclean-') as t:
    work=Path(t)
    for f in paths:
        (work/f).parent.mkdir(parents=True,exist_ok=True)
        shutil.copyfile(root/f,work/f)
    lean=['lean','-DwarningAsError=true']
    with (out/'build.log').open('w',encoding='utf8') as build:
        version=run(['lean','--version'],build,work).strip()
        if 'version 4.19.0,' not in version:
            sys.exit('Use Lean 4.19.0')
        run(['lake','--version'],build,work)
        run(['lake','build'],build,work)
        env['LEAN_PATH']=str(work/'.lake/build/lib/lean')
        if full:
            libs = [work/'Real',Path(env['LEAN_PATH']),math/'.lake/build/lib/lean']
            libs.extend(p/'.lake/build/lib/lean' for p in sorted((math/'.lake/packages').iterdir()) if p.is_dir())
            env['LEAN_PATH']=os.pathsep.join(map(str,libs))
            pending=[m for m in order if modules[m].parent == Path('Real')]
            while pending:
                ready=[m for m in pending if set(deps[m]).isdisjoint(pending)]
                if not ready: sys.exit('Circular dependencies')
                for m,_ in grouped(ready,lambda x:lean+['-o',x+'.olean',x+'.lean'],build,work/'Real'):
                    pending.remove(m)
                    print('COMPILED '+m,flush=True)
    with (out/'statements.log').open('w',encoding='utf8') as checks:
        run(lean+['MainChecks.lean'],checks,work)
        if full:
            run(lean+['RealChecks.lean'],checks,work/'Real')
    print('Build and statement checks passed. Replaying modules in separate processes.',flush=True)
    with (out/'kernel.log').open('w',encoding='utf8') as log:
        for m,r in grouped(order,lambda x:lean+['--run','Replay.lean',x],log,work):
            if not r.endswith(f'DONE {m}\n'):
                sys.exit('Incomplete replay for '+m)
            match=re.search(r'^MODULE_OK '+re.escape(m)+r' trust=0 checked=(\d+) theorem_decls=(\d+) excluded_compiler_aux=(\d+)$',r,re.M)
            if not match:
                sys.exit('Missing counts in '+m)
            decl,nt,aux=map(int,match.groups())
            declarations+=decl
            theorems+=nt
            excluded+=aux
            checked=set(re.findall(r'^KERNEL_OK (.*)$',r,re.M))
            if len(checked)!=nt:
                sys.exit('Duplicate theorem record for '+m)
            for lineno,name,priv in index[m]:
                found=[k for k in checked if (k.startswith('_private.') and k.endswith('.'+name) if priv else k==name)]
                if len(found)!=1:
                    sys.exit(f'Unmatched source theorem {name} in {m} at line {lineno}: {found}')
                rows.append(f'{modules[m].as_posix()}\t{lineno}\t{name}\t{found[0]}\tKERNEL_OK\n')
            axioms.update(re.findall(r'^USES (.*)$',r,re.M))
            print(match.group(0),flush=True)
if not axioms <= {'propext','Quot.sound','Classical.choice'}:
    sys.exit(f'Unexpected axiom dependencies {axioms}')
(out/'theorems.tsv').write_text(''.join(rows),encoding='utf8')
summary=f"""PASS {'full' if full else 'core'}
{version}
Proof modules including aggregate import: {len(order)}
Proof source lines including comments, imports and whitespace: {lines}
Explicitly written theorem declarations matched to the kernel: {len(rows)-1}
Logical declarations checked in module replay: {declarations}
Theorem declarations including Lean-generated ones: {theorems}
Nonlogical compiler auxiliaries excluded by Lean.Replay: {excluded}
Kernel trust level: 0
Project logical axioms: 0
Forbidden dependencies: 0
Union of theorem axiom dependencies: {', '.join(sorted(axioms))}
"""
(out/'PASS.txt').write_text(summary,encoding='utf8')
print(summary)
