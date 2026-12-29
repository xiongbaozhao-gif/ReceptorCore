"""Sparse ReceptorCore, shared dynamic input, tied initial condition only.
Outputs are evaluated by 7 fixed joint Gaussian groups across two times.
"""
import ctypes
import numpy as np
from scipy.sparse import csr_matrix
from pathlib import Path
fn=Path(__file__).resolve().with_name('tick.so')
lib=ctypes.CDLL(str(fn))
fp=np.ctypeslib.ndpointer(dtype=np.float32,flags='C_CONTIGUOUS')
lib.tick.argtypes=[fp,np.ctypeslib.ndpointer(dtype=np.int32,flags='C_CONTIGUOUS'),fp,fp]+[ctypes.c_int]*3
lib.tick.restype=None

class RC:
    def __init__(self,d,n=750,seed=3117,fan=8,amp=.73,rec=.31,dyn=.11,sc=(.55,2.2,.15),lag=.25):
        rng=np.random.default_rng(seed)
        self.d=d;self.n=n;self.fan=fan
        half=n//2
        a=np.array([rng.choice(half,fan,replace=False) for _ in range(half)],np.int32)
        a+=half*rng.integers(2,size=a.shape,dtype=np.int32)
        self.src=np.vstack([a,(a+half)%n]).astype(np.int32)
        self.indptr=np.arange(n+1,dtype=np.int32)*fan
        # Equal initial values for paired rows give equal class distances before learning.
        # The two rows are independent parameters during every solve.
        def duplicate(B):return np.c_[B,B].astype('f')
        self.EG=np.hstack([duplicate(rng.normal(0,size=(d,half))*amp),duplicate(rng.normal(0,size=(d,half))*dyn)])
        self.W=duplicate(rng.normal(0,rec/np.sqrt(fan),(fan,half))).T.copy()
        q=np.linalg.qr(rng.normal(size=(half,7)))[0]
        self.C=np.vstack([q,-q]).astype('f')/np.float32(np.sqrt(2))
        self.lag=lag
        self.sc=np.array(sc,dtype='f')
        self.reset_sparse()
    def reset_sparse(self):
        self.A=csr_matrix((self.W.ravel(),self.src.ravel(),self.indptr),shape=(self.n,self.n))
        self.At=self.A.T.tocsr()
    def rollout(self,u,h0):
        B=np.ascontiguousarray(u@self.EG,dtype='f')
        h=np.empty((len(u)+1,self.n),'f'); h[0]=h0
        lib.tick(B,self.src,self.W,h,len(u),self.n,self.fan)
        return h
    def scores(self,h):
        return (h[1:]+self.lag*h[:-1])@self.C
    def dist(self,h):
        # squared 2-tick Gaussian distance. Lower is better.
        z=h.astype('d'); c=self.C.astype('d')
        return ((z[1:]**2).sum(1)+(z[:-1]**2).sum(1))[:,None]+(1+self.lag**2)*(c*c).sum(0)-2*(z[1:]+self.lag*z[:-1])@c
    def copy(self):
        import copy
        m=copy.copy(self);m.EG=self.EG.copy();m.W=self.W.copy();m.reset_sparse()
        return m
    def save(self,fn,h,**kw):
        np.savez_compressed(fn,EG=self.EG,W=self.W,src=self.src,C=self.C,lag=self.lag,sc=self.sc,h=h,**kw)

class Local:
    # Same weights at all steps and for all examples. Each example provides a true entry H.
    def __init__(self,net,U,h0):
        self.net=net;self.k,self.b,self.d=U.shape;self.n=net.n
        self.U=U.reshape(-1,self.d)
        self.h=np.empty((self.k+1,self.b,self.n),'f'); self.h[0]=h0
        bh=(self.U@net.EG).reshape(self.k,self.b,2,self.n)
        self.g=bh[:,:,1]
        for t in range(self.k):
            v=bh[t,:,0]+self.g[t]*self.h[t]+(net.A@self.h[t].T).T
            self.h[t+1]=np.clip(v,-1,1)
        self.slopes=(np.abs(self.h[1:])<1).astype('f')
        self.R=(self.h[-1]+net.lag*self.h[-2])@net.C
        self.R-=self.R.mean(1,keepdims=True)
        self.lidx=net.src.ravel()
    def jvp(self,par,trajectory=False):
        net=self.net
        dEG,dW=par
        B=(self.U@dEG).reshape(self.k,self.b,2,self.n)
        M=csr_matrix((dW.ravel(),self.lidx,net.indptr),shape=(self.n,self.n))
        D=np.zeros_like(self.h)
        for t in range(self.k):
            v=B[t,:,0]+B[t,:,1]*self.h[t]+self.g[t]*D[t]+(net.A@D[t].T).T+(M@self.h[t].T).T
            D[t+1]=self.slopes[t]*v
        if trajectory:return D
        Q=(D[-1]+net.lag*D[-2])@net.C
        return Q-Q.mean(1,keepdims=True)
    def vjp(self,r):
        m=self.net
        L=(r-r.mean(1,keepdims=True))@m.C.T
        B=np.empty((self.k,self.b,2,self.n),'f')
        v=L
        for t in reversed(range(self.k)):
            z=v*self.slopes[t]
            B[t,:,0]=z
            B[t,:,1]=z*self.h[t]
            if t:
                v=z*self.g[t]+(m.At@z.T).T
                if t==self.k-1:v+=m.lag*L
        dEG=self.U.T@B.reshape(len(self.U),2*self.n)
        adj=B[:,:,0].reshape(-1,self.n)
        H=self.h[:-1].reshape(-1,self.n)
        dW=np.empty_like(m.W)
        for j in range(m.fan):
            dW[:,j]=np.einsum('bt,bt->t',adj,H[:,m.src[:,j]],optimize=False)
        return dEG,dW
    def precond(self,par):
        a,b=par;sc=self.net.sc
        a[:,:self.n]*=sc[0]**2;a[:,self.n:]*=sc[1]**2
        b*=sc[2]**2
        return a,b
    def step(self,Y,ridge=.4,steps=10,goal=.8,weights=None,history=False):
        m=self.net; ind=np.arange(self.b)
        T=goal*(np.eye(7,dtype='f')[Y]-np.float32(1/7))
        residual=T-self.R
        damping=np.float32(ridge) if weights is None else np.float32(ridge)/np.asarray(weights,dtype='f')[:,None]
        a=np.zeros_like(residual);r=residual.copy();p=r.copy();rr=(r*r).sum()
        rr0=rr
        for i in range(steps):
            if rr<=max(1e-12,rr0*2e-7):break
            ap=self.jvp(self.precond(self.vjp(p)))+damping*p
            alpha=rr/(p*ap).sum()
            a+=alpha*p;r-=alpha*ap;rr1=(r*r).sum();p=r+(rr1/rr)*p;rr=rr1
        d=self.precond(self.vjp(a));q=self.jvp(d)
        info=dict(n=self.b,before=int((self.R.argmax(1)==Y).sum()),before_loss=float(np.mean(residual**2)),cg=i+1,cg_rel=float(np.sqrt(rr/max(1e-16,rr0))),saturation=float(1-self.slopes.mean()),linear_loss=float(np.mean((residual-q)**2)))
        if history:self.dh=self.jvp(d,True)
        return d,info
