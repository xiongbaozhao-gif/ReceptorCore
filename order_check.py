"""Independent original and shuffled replay for the first post-calibration session."""
import numpy as np,json
from scipy.sparse import csr_matrix
from inputs import raw
from schedule import read_y,ends
from pathlib import Path
from rc import lib
def build():
    d=Path('results/raw-168-3117-1')
    conf=json.loads((d/'fit.json').read_text())
    with np.load(d/'model.npz') as z:
        h=z['h'];src=z['src'];w=z['W'];eg=z['EG'];c=z['C']
    test=np.load(d/'test.npz')
    u=np.array(raw(2)).reshape(-1,5600)*np.float32(conf['gain'])
    e=ends(read_y(2,1))
    start=np.r_[0,e[:-1]+1]
    perm=np.random.default_rng(719000+200+1).permutation(len(e))
    part=[np.arange(start[q],e[q]+1) for q in perm]
    ix=np.concatenate(part+[np.arange(e[-1]+1,len(u))])
    te=np.cumsum([len(q) for q in part])-1
    assert np.array_equal(ix[te],e[perm])
    n=len(h);W=csr_matrix((w.astype(float).ravel(),src.ravel(),np.arange(n+1)*8),shape=(n,n))
    def run64(x):
        h0=h.astype(float)
        res=[]
        E=eg[:,:n].astype(float);G=eg[:,n:].astype(float);C=c.astype(float)
        for y in np.array_split(x,4):
            for a,g in zip(y.astype(float)@E,y.astype(float)@G):
                nxt=np.clip(W@h0+a+g*h0,-1,1)
                res.append((nxt+.18*h0)@C)
                h0=nxt
        return np.array(res)
    # Regenerate products after permuting actual voltage samples, not by indexing a cached matrix.
    new=run64(u[ix])[te][np.argsort(perm)]
    rec=test['permuted'][0,0]
    err=float(np.max(abs(new-rec)))
    assert err<1.e-5 and np.array_equal(new.argmax(1),rec.argmax(1))
    def activity(x):
        v=x@eg
        states=np.empty((len(x)+1,n),'f');states[0]=h
        lib.tick(v,src,w,states,len(x),n,8)
        return states
    H=activity(u);V=activity(u[ix]);trials=[]
    for t,q in enumerate(perm):
        a,b=start[q],e[q]+1
        a2=te[t]-b+a+1;b2=te[t]+1
        delta=np.max(abs(H[a:b+1]-V[a2:b2+1]),axis=1)
        same=np.flatnonzero(delta==0)
        assert len(same)>0 and np.all(delta[same[0]:]==0)
        trials.append([int(q+1),int(t+1),int(b-a),float(delta[0]),float(delta[-1]),int(same[0])])
    v=np.array(trials)
    summary=dict(seed=3117,day=2,part=1,perm=1,num=len(e),moved=int(sum(perm!=np.arange(len(perm)))),
        different_entry=int(sum(v[:,3]>0)),same_end=int(sum(v[:,4]==0)),median_steps=float(np.median(v[:,5])),
        max_steps=int(max(v[:,5])),min_block=int(min(v[:,2])),max_double_diff=err,flips_double=0)
    print(summary,flush=True)
    Path('metrics/order_check.json').write_text(json.dumps(summary,indent=2))
    np.savetxt('metrics/history_check.csv',v,delimiter=',',header='original_trial,permuted_trial,length,entry_absmax,end_absmax,steps_to_equal',comments='',fmt=['%d','%d','%d','%.10g','%.10g','%d'])
if __name__=='__main__':build()
