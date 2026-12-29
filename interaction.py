"""Exact initial linear response of the two-tick RC scores to a shared write.
K is a signed 7x7 block operator. No input similarity graph, labels or neighbours.
Mirrored halves at initialization allow an exact factor of two."""
from core import *
ETA=.025
def detected(a):
    v=activity(a,hold=3);d=np.diff(np.r_[False,v,False].astype(int))
    start=np.flatnonzero(d==1);end=np.flatnonzero(d==-1)-1
    use=(end-start>=18)&(end-start<42)
    return end[use]-3
def unsupervised(A):
    return np.array([(i,int(k)) for i,a in enumerate(A) for k in detected(a)],dtype=int)
def giveback(l,dual):
    m=l.net;L=(dual-dual.mean(1,keepdims=True))@m.C.T
    Z=np.zeros_like(l.h[1:]);v=L
    for t in reversed(range(l.k)):
        z=v*l.slopes[t];Z[t]=z
        if t:v=z*l.g[t]+(m.At@z.T).T+(m.lag*L if t==l.k-1 else 0)
    return Z
def project(l,delta):
    a=(delta[-1]+l.net.lag*delta[-2])@l.net.C
    return a-a.mean(1,keepdims=True)
def derivative(l):
    m=l.net;n=m.n//2
    assert np.array_equal(m.src[n:],(m.src[:n]+n)%m.n)
    assert np.allclose(l.h[:,:,:n],l.h[:,:,n:])
    L=(m.C-m.C.mean(1,keepdims=True)).T
    v=np.broadcast_to(L,(l.b,7,m.n)).copy()
    Z=[]
    for t in reversed(range(l.k)):
        z=v*l.slopes[t,:,None,:]
        assert np.max(abs(z[:,:,:n]+z[:,:,n:]))<1.e-5
        Z.insert(0,np.ascontiguousarray(z[:,:,:n].reshape(-1,n)))
        if t:
            v=z*l.g[t,:,None,:]+(m.At@z.reshape(-1,m.n).T).T.reshape(z.shape)
            if t==l.k-1:v+=m.lag*L[None]
    return Z
def response(l):
    z=derivative(l);m=l.net;n=m.n//2;k,b=l.k,l.b
    u=l.U.reshape(k,b,-1);R=np.zeros((7*b,7*b),'f');F=np.zeros_like(R)
    zh=[(row.reshape(b,7,n)*l.h[t,:,None,:n]).reshape(b*7,n) for t,row in enumerate(z)]
    for s in range(k):
        for t in range(s+1):
            a=z[s]@z[t].T
            if s==t:F+=a
            d=m.sc[0]**2*a+m.sc[1]**2*(zh[s]@zh[t].T)
            d.reshape(b,7,b,7)[:]*=(u[s]@u[t].T)[:,None,:,None]
            R+=d
            if s!=t:R+=d.T
    for j in range(m.fan):
        v=np.zeros_like(z[0])
        for s in range(k):
            prev=l.h[s][:,m.src[:n,j]]
            v.reshape(b,7,n)[:]+=z[s].reshape(b,7,n)*prev[:,None,:]
        R+=m.sc[2]**2*(v@v.T)
    F.reshape(b,7,b,7)[:]*=np.eye(b,dtype="f")[:,None,:,None]  # independent trajectory slack per episode
    return 2*R,2*F
def check(l,R,F):
    rng=np.random.default_rng(801);err=[]
    for _ in range(2):
        v=rng.normal(size=l.R.shape).astype('f');d=l.precond(l.vjp(v))
        a=l.jvp(d);p=(R@v.ravel()).reshape(v.shape)
        z=giveback(l,v);path=np.zeros_like(l.h)
        for t in range(l.k):
            path[t+1]=l.slopes[t]*(z[t]+l.g[t]*path[t]+(l.net.A@path[t].T).T)
        q=project(l,path)
        e=[float(np.linalg.norm(p-a)/np.linalg.norm(a)),float(np.linalg.norm(F@v.ravel()-q.ravel())/np.linalg.norm(q))]
        err.append(e);assert max(e)<1.e-5,e
    return err
def cache(seed):
    start=time.perf_counter()
    m=init(seed);U,H,A,stats,h=day1(m,[loadx(0),loadx(1)])
    marks=unsupervised(A)
    # Each first-morning event that might be chosen is evaluated as a separate possible query.
    # The learner takes only the submatrix for the 7 actually chosen and X-only events.
    # No statistic or fitting uses the rows of other queries.
    possible=np.array(sorted(set((0,int(t)) for j in range(1,13) for t,_ in feed(j))))
    keys=np.unique(np.vstack([marks,possible]),axis=0)
    print(seed,len(marks),len(keys),time.perf_counter()-start,flush=True)
    l=loc(m,U,H,keys);R,F=response(l)
    err=check(l,R,F)
    Path('cache').mkdir(exist_ok=True)
    np.savez('cache/r%d.npz'%seed,keys=keys,R=R,F=F,err=err)
    print(seed,err,time.perf_counter()-start,flush=True)
if __name__=='__main__':cache(int(sys.argv[1]))
