"""Evaluate fixed RECEPTORCORE outputs. Never call a training routine with test data."""
import numpy as np, time,sys
from fit import load_model,folder,source,encode,SEEDS
from rc import lib
from schedule import read_y,ends
def step(m,b,h):
    H=np.empty((len(b)+1,m.n),'f');H[0]=h
    lib.tick(b,m.src,m.W,H,len(b),m.n,m.fan)
    return m.scores(H),H[-1].copy(),float(np.mean(np.abs(H[1:])>=1.))
def permutation(i,j,n,e):
    # Same partitions as the preceding experiment, action plus preceding rest.
    parts=np.split(np.arange(n),e+1)
    order=np.random.default_rng(719000+100*i+j).permutation(len(e))
    idx=np.concatenate([parts[q] for q in order]+[parts[-1]])
    te=np.cumsum([len(parts[q]) for q in order])-1
    assert np.array_equal(idx[te],e[order]) and np.array_equal(np.sort(idx),np.arange(n))
    return idx,te,order
def evaluate(a,s,n=168,rep=1,perms=5):
    out=folder(a,s,n,rep);m,h,prior=load_model(out)
    start=time.monotonic()
    starts=[];orig=[];reord=[];permutes=[];sat=[];accuracy=[];rawt=[]
    for i in range(2,10):
        x=source(i,a)
        u,newprior=encode(x,a,prior)
        h0=h.copy();starts.append(h0)
        b=np.ascontiguousarray(u@m.EG)
        scores,h,rate=step(m,b,h0)
        orig.append(scores);sat.append(rate)
        # Only now consult marks for scoring and constructing diagnostic permutations.
        y=read_y(i//2+1,1+i%2);e=ends(y)
        assert len(y)==len(scores) and len(e)==84
        accuracy.append(int(np.sum(scores[e].argmax(1)==y[e])))
        rawt.append(scores[e])
        checks=[];orders=[]
        for j in range(1,perms+1):
            ix,te,order=permutation(i,j,len(x),e)
            if a in ['raw','thin','unit','energy']:
                # Per-frame input and trained E,G are independent of history. Reordering their products is exact.
                br=np.ascontiguousarray(b[ix])
            else:
                # Rebuild all cross-frame history, including normalization and six-block context.
                up,_=encode(x[ix],a,prior)
                br=np.ascontiguousarray(up@m.EG)
            r,_,_=step(m,br,h0)
            checks.append(r[te][np.argsort(order)])
            orders.append(order)
        reord.append(checks);permutes.append(orders)
        prior=newprior
        del b,u,x
    np.savez_compressed(out/'test.npz',scores=np.vstack(orig),starts=starts,ordered=np.array(rawt),permuted=np.array(reord),permutation=permutes,sat=sat)
    print('Test',a,s,n,sum(accuracy),accuracy,round(time.monotonic()-start,2),flush=True)
if __name__=='__main__':
    evaluate(sys.argv[1],int(sys.argv[2]),int(sys.argv[3]) if len(sys.argv)>3 else 168,int(sys.argv[4]) if len(sys.argv)>4 else 1,int(sys.argv[5]) if len(sys.argv)>5 else 5)
