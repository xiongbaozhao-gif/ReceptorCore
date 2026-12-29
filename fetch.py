"""Re-acquire the same 10 source records, verify original array hashes and traces against previous run. Do not distribute downloaded raw data."""
import os,sys,time,hashlib,json
from concurrent.futures import ThreadPoolExecutor,as_completed
from pathlib import Path
import numpy as np
from scipy.io import loadmat
from scipy.signal import butter,sosfilt
from emg_data import fetch_session,map_labels,KEEP,BANDS
from io import BytesIO
info=json.loads(Path('data/data_audit.json').read_text())['sessions']
for name in ('raw','audit'):Path(name).mkdir(exist_ok=True)
def fetch(i):
    sid=info[i]['session_id']; path=Path('raw')/(sid+'.npy'); logfile=Path('audit')/(sid+'.json')
    if path.exists() and logfile.exists() and hashlib.sha256(path.read_bytes()).hexdigest()==json.loads(logfile.read_text())['npy']:return sid
    m=Path('raw')/(sid+'.mat')
    if m.exists():src=m
    else:src,_=fetch_session(1,i//2+1,i%2+1,Path('audit'))
    a=loadmat(src,variable_names=sorted(KEEP))
    if isinstance(src,BytesIO):src.close()
    sig=hashlib.sha256()
    for k in ['emg','stimulus','restimulus']:sig.update(a[k].tobytes(order='F'))
    assert sig.hexdigest()==info[i]['raw_array_sha256']
    raw=a['emg'];assert raw.shape[1] in (14,16)
    ids=np.r_[0:8,10:16] if raw.shape[1]==16 else np.arange(14)
    n=len(raw)//400
    x=np.ascontiguousarray(raw[:n*400,ids],dtype=np.float32)
    with np.load('data/'+sid+'.npz') as z:
        y=z['y'];X=z['X']
    assert np.array_equal(y,map_labels(a['restimulus'])[399:n*400:400])
    assert n==len(y)
    # The following is ONLY a separate provenance check. Never supply these quantities to raw-input RC.
    for j,b in enumerate(BANDS):
        tmp=sosfilt(butter(2,b,fs=2000,btype='bandpass',output='sos').astype('f'),x,axis=0)
        pr=np.square(tmp,out=tmp).reshape(n,400,14).mean(axis=1,dtype=np.float64)
        f=(.5*np.log(np.maximum(pr,1.e-18))).astype('f')
        assert np.array_equal(f,X[:,j*14:j*14+14]),(sid,np.max(abs(f-X[:,j*14:j*14+14])))
        del tmp
    np.save(path,x.reshape(n,400,14))
    h=hashlib.sha256(path.read_bytes()).hexdigest()
    audit=dict(sid=sid,source_sha256=sig.hexdigest(),shape=raw.shape,channels_zero_based=ids.tolist(),dtype=str(raw.dtype),retained_frames=n,ignored_tail=len(raw)-n*400,labels_equal=True,X_match=True,npy=h,range_uV=[float(x.min()*1.e6),float(x.max()*1.e6)],rms_uV=float(np.sqrt((x*x).mean())*1.e6))
    logfile.write_text(json.dumps(audit,indent=2))
    print('Verified',sid,n,raw.dtype,audit['rms_uV'],flush=True)
    return sid
if __name__=='__main__':
    what=list(map(int,sys.argv[1:])) or range(10)
    with ThreadPoolExecutor(max_workers=4) as pool:
        jobs={pool.submit(fetch,i):i for i in what}
        bad=[]
        for t in as_completed(jobs):
            try:print('OK',t.result(),flush=True)
            except Exception as e:
                bad.append(jobs[t]);print('ERROR',jobs[t],str(e)[:180],flush=True)
    if bad:raise SystemExit('not fetched '+str(bad))
