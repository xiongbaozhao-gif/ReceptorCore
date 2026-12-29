"""Offline scheduler. Does not provide unrevealed labels to the calibration code."""
import numpy as np
from pathlib import Path
import json
def ends(y):return np.flatnonzero((y>=0)&(y!=np.r_[y[1:],-1]))
def readx(day,part):
    with np.load(f'data/S1_D{day}_T{part}.npz') as f:return f['X']
def read_y(day,part):
    with np.load(f'data/S1_D{day}_T{part}.npz') as f:return f['y'].astype(int)
def seven(j):
    y=read_y(1,1);e=ends(y)
    assert 1<=j<=12
    return [(int(e[np.flatnonzero(y[e]==k)[j-1]]),k) for k in range(7)]
if __name__=='__main__':
    Path('feeds').mkdir(exist_ok=True)
    for j in range(1,13):Path(f'feeds/{j}.json').write_text(json.dumps(seven(j))+'\n')
def more(budget):
    assert budget in (28,84,168)
    arr=[]
    for s in range(2):
        y=read_y(1,s+1);e=ends(y)
        if budget==84 and s==1:continue
        for k in range(7):
            ids=e[y[e]==k];ids=ids[:2] if budget==28 else ids
            arr.extend([(s,int(t),int(k)) for t in ids])
    assert len(arr)==budget
    return sorted(arr)
if __name__=='__main__':
    for b in (28,84,168):Path(f'feeds/full{b}.json').write_text(json.dumps(more(b))+'\n')
