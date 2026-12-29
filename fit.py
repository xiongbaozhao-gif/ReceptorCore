"""Train on D1 only. A model can refit/reconstruct from the supplied local samples and dual coefficients."""
from target import *
from inputs import *
import gc
def folder(a,s,n=168,rep=1):
    return Path('results')/f'{a}-{n}-{s}-{rep}'
def setup(a,s):
    m=net_init(s,a)
    prior=calibration(a);h=np.zeros(m.n,'f');U=[];H=[]
    for i in range(2):
        u,prior=encode(source(i,a),a,prior)
        hseq=m.rollout(u,h)
        U.append(u);H.append(hseq);h=hseq[-1].copy()
    return m,U,H,h,prior
def examples(b,rep):
    if b==7:return [(0,t,y) for t,y in feed(rep)]
    return json.loads(Path('feeds/full%d.json'%b).read_text())
def replay_train(m,U,fb):
    preds=[];h=np.zeros(m.n,'f');starts=[];end=[]
    for s,u in enumerate(U):
        hseq=m.rollout(u,h);h=hseq[-1].copy()
        idx=np.array([t for i,t,c in fb if i==s],dtype=int)
        preds.extend(m.scores(hseq)[idx].argmax(1))
    return int(sum(np.array(preds)==np.array(fb)[:,2]))
def store_model(out,z,h,prior):
    p=[] if prior is None else prior
    np.savez(out/'model.npz',EG=z.EG,W=z.W,C=z.C,src=z.src,h=h,prior=np.array(p))
def load_model(out):
    cfg=json.loads((out/'fit.json').read_text())
    m=init(cfg['seed'])
    with np.load(out/'model.npz') as w:
        assert np.array_equal(m.C,w['C']) and np.array_equal(m.src,w['src'])
        m.EG=w['EG'];m.W=w['W'];m.d=m.EG.shape[0];m.reset_sparse()
        h=w['h'];prior=w['prior']
        if prior.size==0:prior=None
        elif prior.size==1:prior=prior.item()
        else:prior=tuple(prior)
    return m,h,prior
def fit(a,s,n=168,rep=1,restore_path=False):
    t=time.monotonic();out=folder(a,s,n,rep)
    out.mkdir(parents=True,exist_ok=True)
    m,U,H,h,prior=setup(a,s)
    fb=examples(n,rep);keys=np.array(fb)[:,:2];y=np.array(fb)[:,2]
    assert len(set(map(tuple,keys)))==n and np.all(keys[:,0]<2)
    l=loc(m,U,H,keys)
    if restore_path:
        cfg=json.loads((out/'fit.json').read_text())
        with np.load(out/'paths.npz') as r:
            dx,d=lift(l,r['dual']);T=np.clip(l.h+dx,-1,1)
            assert np.max(abs(T[:,r['ids']]-r['independent_target']))<2.e-5
            d,_=refit(l,T-l.h,d);z=edit(m,d,cfg['scale'])
            assert np.max(abs(newlocal(z,l).R-r['score_after']))<2.e-5
        store_model(out,z,h,prior)
        return
    print(a,s,n,'D1 initial pass',round(time.monotonic()-t,2),flush=True)
    R,F=response(l)
    q=.25*(np.eye(7)[y]-1/7)
    v=invscore(R,F,q-l.R)
    z,info=write_path(l,v,q,None,l.b,out)
    del R,F;gc.collect()
    info.update(arm=a,seed=s,dim=m.d,rep=rep,fb=n,feedback=fb,gain=prior if a in RAW else None,
              fit_replay=replay_train(z,U,fb),seconds=time.monotonic()-t)
    store_model(out,z,h,prior)
    dump(out/'fit.json',info)
    print('Fitted',out,info['train'],info['fit_replay'],round(info['seconds'],2),flush=True)
if __name__=='__main__':fit(sys.argv[1],int(sys.argv[2]),int(sys.argv[3]) if len(sys.argv)>3 else 168,int(sys.argv[4]) if len(sys.argv)>4 else 1,'restore' in sys.argv[5:])
