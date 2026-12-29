"""Post-hoc comparison only. No quantities from this module enter the model."""
from inputs import *
from schedule import read_y,ends
import csv,json
def tables(a):
    prior=calibration(a)
    X=[];Y=[]
    for i in range(10):
        u,prior=encode(source(i,a),a,prior)
        y=read_y(i//2+1,1+i%2)
        t=ends(y)
        X.append(u[t[:,None]+np.arange(-3,1)[None,:]])
        Y.extend(y[t])
    z=np.concatenate(X)
    yy=np.array(Y)
    for length in (1,4):
        v=z[:,-length:].reshape(len(yy),-1).astype('d')
        v/=np.maximum(np.linalg.norm(v,axis=1,keepdims=True),1.e-20)
        cos=v[168:]@v[:168].T
        same=yy[168:,None]==yy[None,:168]
        assert same.shape==(672,168) and np.all(same.sum(1)==24)
        a1=cos[same];a2=cos[~same]
        yield dict(arm=a,steps=length,same=a1.mean(),other=a2.mean(),gap=a1.mean()-a2.mean(),
                   same_sd=a1.std(),other_sd=a2.std(),pairs_same=len(a1),pairs_other=len(a2))
if __name__=='__main__':
    out=Path('metrics');out.mkdir(exist_ok=True)
    rows=[]
    for a in ARMS:
        rows.extend(tables(a))
        print(a,*[round(x['gap'],5) for x in rows[-2:]],flush=True)
    with (out/'similarity.csv').open('w',encoding='utf-8-sig',newline='') as f:
        a=csv.DictWriter(f,fieldnames=rows[0]);a.writeheader();a.writerows(rows)
