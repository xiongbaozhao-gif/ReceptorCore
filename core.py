import numpy as np,sys,os,csv,json,time,hashlib
from pathlib import Path
from rc import RC,Local
from frontend import features,activity
def js(v):
    if isinstance(v,np.ndarray):return v.tolist()
    if isinstance(v,Path):return str(v)
    return v.item()
def dump(f,v):Path(f).write_text(json.dumps(v,default=js,ensure_ascii=False,indent=2)+'\n')
def write(f,rows):
    with open(f,'w',newline='',encoding='utf-8-sig') as fp:
        w=csv.DictWriter(fp,fieldnames=rows[0]);w.writeheader();w.writerows(rows)
def read(f):
    with open(f,encoding='utf-8-sig') as fp:return list(csv.DictReader(fp))
def loadx(i):
    with np.load(f'data/S1_D{i//2+1}_T{i%2+1}.npz') as f:return f['X']
def feed(j):return json.loads(Path(f'feeds/{j}.json').read_text())
def init(seed,n=3000):return RC(336,n=n,seed=seed,amp=.30,rec=.2,dyn=.08,sc=(.60,2.,.10),lag=.18)
def restore(f):
    a=np.load(f);m=init(int(a['seed']),len(a['h']))
    for key in ('EG','W','C','src','sc'):setattr(m,key,a[key])
    m.lag=float(a['lag']);m.reset_sparse()
    return m,a['h'],(a['mu'],a['sd'])
def day1(m,xs):
    assert len(xs)==2
    h=np.zeros(m.n,'f');U=[];A=[];H=[];stats=None
    for x in xs:
        u,stats,a=features(x,stats)
        tr=m.rollout(u,h);h=tr[-1].copy()
        U.append(u);A.append(a);H.append(tr)
    return U,H,A,stats,h
def loc(m,U,H,keys,length=4):
    assert min(t for s,t in keys)>=length-1
    u=np.ascontiguousarray(np.stack([U[s][t-length+1:t+1] for s,t in keys],axis=1))
    h0=np.vstack([H[s][t-length+1] for s,t in keys])
    return Local(m,u,h0)
def edit(m,d,scale=1.):
    z=m.copy();z.EG+=scale*d[0];z.W+=scale*d[1];z.reset_sparse();return z
def newlocal(z,l):
    return Local(z,l.U.reshape(l.k,l.b,l.d),l.h[0])
def direct(m,U,H,pairs):
    assert len(pairs)==7
    l=loc(m,U,H,[(0,t) for t,y in pairs]);Y=np.array([y for t,y in pairs])
    d,info=l.step(Y,ridge=.50,steps=10,goal=.25,history=True)
    for scale in [1.,.5,.25,.125]:
        z=edit(m,d,scale);n=newlocal(z,l)
        if np.mean((n.R-.25*(np.eye(7)[Y]-1/7))**2)<info['before_loss']:break
    else:raise ValueError()
    info.update(correct=int(sum(n.R.argmax(1)==Y)),scale=scale)
    return z,info
def future(stats):
    items=[]
    for i in range(2,10):
        u,stats,a=features(loadx(i),stats);items.append(u)
    return items
def evalstream(m,h,items):
    final=[];starts=[]
    for u in items:
        starts.append(h.copy());r=[]
        for b in np.array_split(u,5):
            tr=m.rollout(b,h);h=tr[-1].copy();r.append(m.scores(tr))
        final.append(np.vstack(r))
    return np.vstack(final),np.vstack(starts)
def export(folder,m,h,stats,seed,items,info,save=True):
    folder=Path(folder);folder.mkdir(exist_ok=True,parents=True)
    if save:m.save(folder/'weights.npz',h,mu=stats[0],sd=stats[1],seed=seed)
    raw,starts=evalstream(m,h,items)
    info.update(frames=len(raw),seed=seed)
    np.savez_compressed(folder/'forward.npz',scores=raw,h0=starts)
    dump(folder/'train.json',info)
