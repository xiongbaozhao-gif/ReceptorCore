#!/usr/bin/env python3
"""Rebuild the main project, then independently rebuild and replay §5 metrics."""
from pathlib import Path
import argparse, os, sys, subprocess, tempfile, hashlib, re, shutil, csv

root=Path(__file__).resolve().parent
ap=argparse.ArgumentParser(description=__doc__)
ap.add_argument('--mathlib',type=Path,required=True)
ap.add_argument('--jobs',type=int,default=1,choices=[1,2,3,4])
ap.add_argument('--metrics-only',action='store_true',help='only recheck the standalone metric definitions')
args=ap.parse_args()
math=args.mathlib.resolve()
if not args.metrics_only:
    subprocess.run([sys.executable,str(root/'verify.py'),'--mathlib',str(math),'--jobs',str(args.jobs)],cwd=root,check=True)
out=root/'transcripts'/'metrics'
out.mkdir(exist_ok=True,parents=True)
(out/'PASS.txt').unlink(missing_ok=True)
paths=['Metrics/Metrics.lean','Replay.lean','lean-toolchain','verify_all.py']
(out/'SHA256SUMS').write_text(''.join(hashlib.sha256((root/p).read_bytes()).hexdigest()+'  '+p+'\n' for p in paths))
src=(root/paths[0]).read_text()
code=re.sub(r'/\-.*?\-/|--[^\n]*','',src,flags=re.S)
assert not re.search(r'\b(sorry|admit|axiom|native_decide|unsafe|extern|implemented_by|partial)\b',code)
items=[(j,'RC.Metrics.'+s.split()[1]) for j,s in enumerate(src.splitlines(),1) if s.startswith(('theorem ','lemma '))]
assert items
with tempfile.TemporaryDirectory(prefix='rc-metrics-') as d:
    work=Path(d)
    for file in paths[:-1]:shutil.copyfile(root/file,work/Path(file).name)
    env=dict(os.environ,LEAN_ABORT_ON_PANIC='1',LEAN_NUM_THREADS='2')
    env.pop('LEAN_SRC_PATH',None)
    env['LEAN_PATH']=os.pathsep.join([str(work),str(math/'.lake/build/lib/lean')]+[str(p/'.lake/build/lib/lean') for p in sorted((math/'.lake/packages').iterdir()) if p.is_dir()])
    def call(log,*args):
        command=['lean','-DwarningAsError=true',*args]
        p=subprocess.run(command,cwd=work,env=env,capture_output=True,text=True)
        s=p.stdout+p.stderr
        (out/log).write_text('$ '+' '.join(command)+'\n'+s)
        if p.returncode or re.search('PANIC|uncaught exception|warning:|error:|sorryAx',s):raise RuntimeError(s)
        return s
    version=call('version.log','--version').strip()
    assert 'version 4.19.0,' in version
    call('build.log','-o','Metrics.olean','Metrics.lean')
    (work/'Checks.lean').write_text('import Metrics\n'+''.join('#check '+s+'\n#print axioms '+s+'\n' for _,s in items))
    call('statements.log','Checks.lean')
    log=call('kernel.log','--run','Replay.lean','Metrics')
    assert log.endswith('DONE Metrics\n')
    match=re.search(r'^MODULE_OK Metrics trust=0 checked=(\d+) theorem_decls=(\d+) excluded_compiler_aux=(\d+)$',log,re.M)
    assert match
    deps=set(re.findall(r'^USES (.*)$',log,re.M))
    assert deps <= {'propext','Quot.sound','Classical.choice'}
    ok=set(re.findall(r'^KERNEL_OK (.*)$',log,re.M))
    assert len(ok)==int(match.group(2))
    with (out/'theorems.tsv').open('w',newline='') as f:
        t=csv.writer(f,delimiter='\t',lineterminator='\n')
        t.writerow('source line declared_name kernel_name check'.split())
        for n,s in items:
            assert s in ok
            t.writerow([paths[0],n,s,s,'KERNEL_OK'])
summary=f"""PASS metrics
{version}
Independent module: 1
Proof source lines including comments, imports and whitespace: {len(src.splitlines())}
Explicitly written theorem declarations matched to the kernel: {len(items)}
Logical declarations checked in module replay: {match.group(1)}
Theorem declarations including Lean-generated ones: {match.group(2)}
Nonlogical compiler auxiliaries excluded by Lean.Replay: {match.group(3)}
Kernel trust level: 0
Project logical axioms: 0
Forbidden dependencies: 0
Union of theorem axiom dependencies: {', '.join(sorted(deps))}
"""
(out/'PASS.txt').write_text(summary)
print(summary)
