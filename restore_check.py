"""Restore a model in a fresh location from path coefficients, then check original and reordered endpoints."""
from pathlib import Path
import os,sys,shutil,tempfile
import numpy as np
from fit import fit,folder
from test_model import evaluate
def main(a,s):
    src=Path.cwd()
    od=folder(a,s)
    ref=np.load(od/'test.npz')
    with tempfile.TemporaryDirectory() as dest:
        try:
            os.chdir(dest)
            for nm in ['data','feeds','raw']:
                Path(nm).symlink_to(src/nm,target_is_directory=True)
            od.mkdir(parents=True)
            for f in ['fit.json','paths.npz']:shutil.copy(src/od/f,od/f)
            fit(a,s,restore_path=True)
            evaluate(a,s)
            new=np.load(od/'test.npz')
            for q in ['ordered','permuted','scores']:
                err=float(abs(ref[q]-new[q]).max())
                bad=int((ref[q].argmax(-1)!=new[q].argmax(-1)).sum())
                print(a,s,q,err,bad,flush=True)
                assert err<2.e-5 and bad==0
        finally:os.chdir(src)
if __name__=='__main__':main(sys.argv[1],int(sys.argv[2]))
