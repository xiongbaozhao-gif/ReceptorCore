"""Search independent four-tick state paths via response elimination. After clipping, fit W,E,G to the searched paths."""
from interaction import *
from scipy.linalg import cho_factor,cho_solve
def sub(R,idx):
    a=(np.asarray(idx)[:,None]*7+np.arange(7)).ravel()
    return R[np.ix_(a,a)].copy()
def invscore(R,F,res,w=None,reg=.5):
    K=(R.astype(float)+ETA*F)
    k=K.shape[0]
    damp=reg if w is None else np.repeat(reg/np.asarray(w),7)
    K.flat[::k+1]+=damp
    return cho_solve(cho_factor(K,lower=True,check_finite=False),res.ravel(),check_finite=False).reshape(-1,7).astype('f')
def lift(l,v):
    d=l.precond(l.vjp(v))
    dx=l.jvp(d,True)
    Z=giveback(l,v)
    slack=np.zeros_like(l.h)
    for t in range(l.k):
        slack[t+1]=l.slopes[t]*(ETA*Z[t]+l.g[t]*slack[t]+(l.net.A@slack[t].T).T)
    return dx+slack,d
def mean2(x):return float(np.mean(x.astype('d')**2))
def refit(l,x,d,steps=3):
    """Solve (Y'Y + eta B^-1) d = Y' Lx starting at linearized elimination d.
       Each row only uses the chosen presynaptic state paths, dense input and its eight sources.
       PCG in whitened parameter coordinates. Fixed saturated rows omitted for that tick."""
    m=l.net;n=m.n
    k,b=l.k,l.b
    T=l.h+x
    y=np.empty_like(x[1:])
    for t in range(k):
        y[t]=l.slopes[t]*(x[t+1]-l.g[t]*x[t]-(m.A@x[t].T).T)
    h=T[:-1].reshape(k*b,n)
    mask=l.slopes.reshape(k*b,n);y=y.reshape(k*b,n)
    scale=np.repeat(m.sc[:2],n)[None,:]
    src=m.src
    # New features use the proposed H at each source.
    def fwd(par):
        eg,w=par
        a,g=np.hsplit(l.U@(eg*scale),2)
        v=a+g*h
        for j in range(8):
            v+=h[:,src[:,j]]*(m.sc[2]*w[:,j])
        return v*mask
    def rev(err):
        z=err*mask
        eg=(l.U.T@np.hstack([z,z*h]))*scale
        w=np.empty_like(m.W)
        for j in range(8):w[:,j]=np.einsum('ij,ij->j',z,h[:,src[:,j]])*m.sc[2]
        return [eg,w]
    def dot(a,b):return sum(float(np.dot(v.ravel(),w.ravel())) for v,w in zip(a,b))
    a=[d[0]/scale,d[1]/m.sc[2]];r=y-fwd(a)
    costs=[float((r*r).sum()+ETA*dot(a,a))]
    g=[v-ETA*b0 for v,b0 in zip(rev(r),a)];p=g;nu=dot(g,g)
    for j in range(steps):
        if nu<1.e-14:break
        Ap=fwd(p)
        alpha=nu/(float((Ap*Ap).sum())+ETA*dot(p,p))
        for ii in range(2):a[ii]+=alpha*p[ii]
        r-=alpha*Ap
        costs.append(float((r*r).sum()+ETA*dot(a,a)))
        q=[v-ETA*b0 for v,b0 in zip(rev(r),a)]
        nn=dot(q,q)
        p=[sq+(nn/nu)*sp for sq,sp in zip(q,p)]
        nu=nn
    return (a[0]*scale,a[1]*m.sc[2]),costs
def write_path(l,v,target,w,nanchors,trace=None):
    m=l.net
    dx,d=lift(l,v)
    T=np.clip(l.h+dx,-1,1)
    d,costs=refit(l,T-l.h,d)
    yy=target[:nanchors].argmax(1)
    info=dict(n=l.b,targets=nanchors,free_max=float(abs(l.h+dx).max()),clipped=int((abs(l.h+dx)>1).sum()),costs=costs,
              egnorm=[float(np.linalg.norm(q)) for q in (*np.hsplit(d[0],2),d[1])])
    def cost(x):return np.average(np.mean((x-target)**2,axis=1),weights=w)
    before=cost(l.R)
    for scale in [1.,.5,.25,.125]:
        net=edit(m,d,scale)
        p=newlocal(net,l)
        if cost(p.R)<before:break
    else:raise ValueError('write failed')
    info.update(scale=scale,mse0=before,mse=cost(p.R),h_rms=np.sqrt(mean2(p.h[1:]-T[1:])),train=int(sum(p.R[:nanchors].argmax(1)==yy)))
    if trace is not None:
        Path(trace).mkdir(exist_ok=True,parents=True)
        keep=np.unique([0,nanchors-1,l.b-1])
        np.savez_compressed(Path(trace)/'paths.npz',ids=keep,U=l.U.reshape(l.k,l.b,-1)[:,keep],H=l.h[:,keep],independent_target=T[:,keep],actual=p.h[:,keep],target=target,score_before=l.R,score_after=p.R,dual=v)
    return net,info
def supervised(m,U,H,keys,y,R,F,folder):
    l=loc(m,U,H,keys);q=.25*(np.eye(7)[y]-1/7)
    v=invscore(R,F,q-l.R)
    return write_path(l,v,q,None,l.b,folder)
