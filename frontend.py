"""Causal features. This module has no access to y, trial times, IDs, or feedback."""
import numpy as np

def mean_last(x,n):
    ii=np.arange(len(x))+1
    acc=np.r_[np.zeros((1,x.shape[1])),np.cumsum(x,axis=0,dtype=np.float64)]
    return (acc[ii]-acc[np.maximum(0,ii-n)])/np.minimum(n,ii)[:,None]

def features(x,prior=None,w=5,l=6,delay=0,spatial=.68,weight=150,kind='segments'):
    x=np.asarray(x,float)
    if prior is None:
        mu=x[0]+.9
        sd=np.full(x.shape[1],.7)
        n=15
    else:
        mu,sd=prior
        n=weight
    # Accumulate only observed rows, including the current frame. Each column is a channel/band.
    count=n+np.arange(1,len(x)+1)[:,None]
    M=(np.cumsum(x,axis=0)+n*mu)/count
    S=np.sqrt(np.maximum((np.cumsum(x*x,axis=0)+n*(sd**2+mu**2))/count-M*M,.29**2))
    z=np.clip((x-M)/S,-3,3)
    # A sensor whose broadband amplitude has collapsed is downweighted at the input.
    # Same rule on every channel. No use of session or channel index.
    delta=mean_last(x[:,:14],12)-mu[:14]
    quality=np.clip((delta-np.median(delta,axis=1,keepdims=True)+2.5)/1.,0.,1.)
    z*=np.tile(quality,(1,4))
    strength=z[:,:14].mean(1)
    if kind=='raw': z=x
    if kind=='frame':l=w=1
    if kind=='avg':l=1; w=30
    if kind=='short':l=1; w=8
    a=mean_last(z,w)
    t=np.maximum(np.arange(len(z))[:,None]-delay-w*np.arange(l),0)
    a=a[t]
    a=a-spatial*a.mean(axis=2,keepdims=True)
    a=a.reshape(len(x),-1)
    a/=np.maximum(1.e-7,np.linalg.norm(a,axis=1,keepdims=True))
    return np.ascontiguousarray(a,dtype=np.float32),(M[-1],S[-1]),strength

def activity(e,on=-.42,off=-.80,hold=2):
    # Activity detection for unlabeled learning and separate diagnostics. No access to evaluation mask.
    active=False; lo=hi=0; ok=np.zeros(len(e),bool)
    for t,v in enumerate(e):
        if t>=85 and t%10==0:
            l,h=np.percentile(e[max(0,t-550):t],[10,80])
            on=l+.46*(h-l)
            off=l+.26*(h-l)
        if not active:
            hi=hi+1 if v>on else 0
            if hi>=2:active=True;lo=0
        if active:
            lo=lo+1 if v<off else 0
            if lo>=hold:active=False;hi=0
        ok[t]=active
    return ok
