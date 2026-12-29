"""Offline geometry of four-step RC responses at initialisation. No diagnostic is used for prediction."""
from inputs import *
from interaction import derivative,response,Local
from schedule import ends,read_y
import sys,json,time
def trace_gram(l):
    # Sum score-diagonal blocks; exploit mirror symmetry of the initial RC, not of trained weights.
    m=l.net; k,b,d = l.k,l.b,l.d; n=m.n//2
    z=[a.reshape(b,7,n) for a in derivative(l)]
    u=l.U.reshape(k,b,d)
    g=[(q*l.h[t,:,None,:n]).reshape(b,-1) for t,q in enumerate(z)]
    r=np.zeros((b,b),'f')
    for s in range(k):
        for t in range(s+1):
            a=(z[s].reshape(b,-1)@z[t].reshape(b,-1).T)*m.sc[0]**2
            a+=(g[s]@g[t].T)*m.sc[1]**2
            a*=u[s]@u[t].T
            r+=a
            if t!=s:r+=a.T
    for j in range(m.fan):
        v=np.zeros_like(z[0])
        for t in range(k):
            v+=z[t]*l.h[t][:,m.src[:n,j]][:,None,:]
        x=v.reshape(b,-1)
        r+=m.sc[2]**2*(x@x.T)
    return r*2
def run(a,s):
    m=net_init(s,a);h=np.zeros(m.n,'f');prior=calibration(a)
    L=[];starts=[];Y=[]
    for i in range(10):
        u,prior=encode(source(i,a),a,prior)
        H=m.rollout(u,h);h=H[-1].copy()
        y=read_y(i//2+1,1+i%2);e=ends(y)
        L.append(u[e[None,:]+np.arange(-3,1)[:,None]])
        starts.append(H[e-3]);Y.extend(y[e])
        del H,u
    U=np.concatenate(L,axis=1);entry=np.vstack(starts);Y=np.array(Y)
    local=Local(m,U,entry);M=trace_gram(local)
    idx=np.array([0,1,23,84,136,167,168,237,270,388,553,677,745,839])
    sub=Local(m,U[:,idx],entry[idx])
    direct=response(sub)[0].reshape(len(idx),7,len(idx),7).trace(axis1=1,axis2=3)
    rel=np.linalg.norm(M[np.ix_(idx,idx)]-direct)/np.linalg.norm(direct)
    assert rel<2e-5 and np.all(M.diagonal()>0)
    d=np.sqrt(M.diagonal().astype(float))
    r=M[168:,:168]/(d[168:,None]*d[None,:168])
    same=Y[168:,None]==Y[None,:168]
    out=Path('metrics');out.mkdir(exist_ok=True)
    np.savez_compressed(out/f'overlap_{a}_{s}.npz',values=r,labels=Y)
    rec=dict(arm=a,seed=s,operator_error=float(rel),same=float(r[same].mean()),other=float(r[~same].mean()),
         gap=float(r[same].mean()-r[~same].mean()),same_sd=float(r[same].std()),other_sd=float(r[~same].std()))
    (out/f'overlap_{a}_{s}.json').write_text(json.dumps(rec,indent=2))
    print(rec,flush=True)
if __name__=='__main__':run(sys.argv[1],int(sys.argv[2]))
