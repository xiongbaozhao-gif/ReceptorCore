"""No labels, times, ordering information, or rest indicators enter the feature functions."""
import numpy as np
from pathlib import Path
from frontend import features
from core import init,loadx
SIDS=[f'S1_D{i//2+1}_T{i%2+1}' for i in range(10)]
ARMS=['four','raw','thin','span','rms','wide','unit','energy']
SEEDS=[3117,4291,5843]
RAW=['raw','unit','thin','span']
def dim(a):return 5600 if a in ['raw','unit'] else 336
def net_init(seed,a):
    m=init(seed)
    d=dim(a)
    if d!=m.d:
        # Retain all recurrent edges, readout centres and original 336 coordinate rows.
        # Additional raw sample coordinates require extra receiving coefficients.
        rng=np.random.default_rng(seed+740000)
        x=np.empty((d,2*m.n),np.float32);n=m.n//2
        x[:m.d]=m.EG
        for b,scale in [(0,.30),(m.n,.08)]:
            x[m.d:,b:b+n]=rng.normal(0,scale,(d-m.d,n))
            x[m.d:,b+n:b+2*n]=x[m.d:,b:b+n]
        m.EG=x;m.d=d
    return m
def raw(i):
    return np.load(Path('raw')/(SIDS[i]+'.npy'),mmap_mode='r')
def source(i,a):
    if a=='four':return loadx(i)
    if a=='wide':return np.tile(loadx(i)[:,:14],(1,4))
    x=raw(i)
    if a=='energy':
        # One instantaneous 200 ms RMS per channel. No frequency split, log, context, or adaptive statistics.
        return np.sqrt(np.mean(x*x,axis=1,dtype=np.float64)).astype('f')
    if a=='rms':
        z=(.5*np.log(np.maximum(np.mean(x*x,axis=1,dtype=np.float64),1.e-18))).astype('f')
        return np.tile(z,(1,4))  # same 336 coordinate network, no new information in repeated coordinates
    assert a in RAW
    return x
def encode(x,a,prior):
    if a in ['four','wide','rms']:
        u,p,_=features(x,prior)
        return u,p
    if a=='energy':u=np.tile(x,(1,24))
    elif a in ['raw','unit']:u=x.reshape(len(x),-1)
    elif a=='thin':
        idx=(np.arange(1,25)*400-1)//24
        u=x[:,idx,:].reshape(len(x),-1)
    elif a=='span':
        # Six successive one-second blocks, four uniformly spaced signed samples per channel in each.
        lag=(np.arange(6)[:,None]*2000+np.arange(3,-1,-1)[None,:]*500).ravel()
        idx=np.arange(399,len(x)*400,400)[:,None]-lag
        u=x.reshape(-1,14)[np.maximum(0,idx)]
        u[idx<0]=0
        u=u.reshape(len(x),-1)
    else:raise ValueError(a)
    if a in ['unit','energy']:
        u=u/np.maximum(1.e-12,np.linalg.norm(u,axis=1,keepdims=True))
    else:
        # One shared gain, never recomputed by frame, day, channel or label.
        u=u*np.float32(prior)
    return np.ascontiguousarray(u,dtype='f'),prior
def calibration(a):
    if a not in RAW or a=='unit':return None
    # Use a single global scalar, calculated once from day 1 unlabelled voltage only.
    sq=sum(np.square(raw(i)).sum(dtype=np.float64) for i in (0,1))
    total=sum(raw(i).size for i in (0,1))
    return float(1/np.sqrt(dim(a)*sq/total))
