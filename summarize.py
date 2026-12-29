"""Audit and score saved decisions. Pure NumPy, no compiled RC and no download needed."""
from pathlib import Path
import numpy as np, json, csv,sys
from schedule import ends,read_y
D=Path('metrics');D.mkdir(exist_ok=True)
CODES=np.array([1,3,4,6,9,10,11])
arms=['raw','unit','thin','span','energy','rms','wide','four'];seeds=[3117,4291,5843]
def write(name,rows):
    with (D/name).open('w',encoding='utf-8-sig',newline='') as f:
        w=csv.DictWriter(f,fieldnames=list(rows[0]));w.writeheader();w.writerows(rows)
def audit():
    last=json.loads(Path('data/data_audit.json').read_text())['sessions']
    marks=[];truth=[];expected=[];pos=0;testid=[];trial=[];orders=[]
    for i in range(10):
        sid=last[i]['session_id']
        rec=json.loads(Path('audit/'+sid+'.json').read_text())
        y=read_y(i//2+1,1+i%2);e=ends(y)
        assert rec['source_sha256']==last[i]['raw_array_sha256'] and rec['X_match'] and rec['labels_equal']
        assert rec['retained_frames']==len(y) and len(e)==84
        assert (np.bincount(y[e])==12).all()
        if i<2:expected.extend([[i,int(t),int(y[t])] for t in e]);continue
        marks.extend(pos+e);truth.extend(y[e]);pos+=len(y)
        testid.extend([i]*84);trial.extend(e)
        orders.append([np.random.default_rng(719000+100*i+j).permutation(84) for j in range(1,6)])
    assert expected==json.loads(Path('feeds/full168.json').read_text())
    assert pos==28576 and len(truth)==672 and len(expected)==168
    return expected,np.array(marks),np.array(truth),np.array(orders),testid,trial
def tally(partial=False):
    expected,marks,y,orders,sids,where=audit()
    per=[];summ=[];trials=[];pair=[];cross=[];cases=[];allpred={}
    for a in arms:
        acc=[];shuffled=[];tr=[];teach=[];change=[];early=[]
        for seed in seeds:
            folder=Path(f'results/{a}-168-{seed}-1')
            if partial and not (folder/'test.npz').exists():continue
            log=json.loads((folder/'fit.json').read_text())
            assert log['feedback']==expected and log['seed']==seed and log['arm']==a
            z=np.load(folder/'test.npz')
            o=z['scores'];p=z['permuted'];orig=z['ordered']
            assert o.shape==(28576,7) and p.shape==(8,5,84,7) and np.array_equal(z['permutation'],orders)
            assert np.isfinite(o).all() and np.isfinite(p).all()
            assert np.array_equal(orig.reshape(-1,7),o[marks])
            yp=o[marks].argmax(1);sp=p.argmax(3)
            if a=='four':
                r=np.load(f'reference/{seed}.npz')
                assert np.array_equal(o.argmax(1),r['ordered'])
                assert np.array_equal(sp,r['perm'])
            pp=sp.transpose(1,0,2).reshape(5,672)
            good=yp==y;sgood=pp==y[None,:]
            early.append(o[marks-5].argmax(1)==y)
            acc.append(good);shuffled.append(sgood)
            tr.append(log['fit_replay']);teach.append(log['train']);change.append(pp!=yp[None,:])
            allpred[a,seed]=yp
            per.append(dict(arm=a,seed=seed,dim=log['dim'],train_local=teach[-1],train_replay=tr[-1],
                       original=int(good.sum()),acc=good.mean(),shuffle_correct=int(sgood.sum()),shuffle_acc=sgood.mean(),
                       **{f'order{j+1}':v for j,v in enumerate(sgood.sum(1))},
                       **{f'D{j+2}':v for j,v in enumerate(good.reshape(4,168).sum(1))},flip=np.mean(change[-1]),
                       avg_saturation=z['sat'].mean(),early=early[-1].mean()))
            for k in range(672):
                trials.append(dict(arm=a,seed=seed,day=sids[k]//2+1,take=1+sids[k]%2,trial=1+k%84,frame=where[k],
                                   truth=CODES[y[k]],pred=CODES[yp[k]],correct=int(good[k]),
                                   **{f'permuted_{j+1}':CODES[pp[j,k]] for j in range(5)}))
        if not len(acc):continue
        acc=np.array(acc);shuffled=np.array(shuffled)
        summ.append(dict(arm=a,seeds=len(acc),dim=log['dim'],parameters=6000*log['dim']+24000,train=sum(tr)/(168*len(tr)),
                      train_count=sum(tr),original=acc.mean(),correct=acc.sum(),n=acc.size,
                      permuted=shuffled.mean(),perm_correct=shuffled.sum(),perm_n=shuffled.size,
                      D2=acc[:,:168].mean(),D3=acc[:,168:336].mean(),D4=acc[:,336:504].mean(),D5=acc[:,504:].mean(),
                      early=np.mean(early),flip=np.mean(change)))
        print(a,[int(v) for v in acc.sum(1)],'train',tr,round(100*acc.mean(),3),round(100*shuffled.mean(),3),flush=True)
        if not partial:
            p=np.stack([allpred[a,s] for s in seeds])
            cm=np.bincount((y[None,:]*7+p).ravel(),minlength=49).reshape(7,7)
            assert np.all(cm.sum(1)==288) and cm.trace()==acc.sum()
            for code,row in zip(CODES,cm):cross.append(dict(arm=a,truth=code,**{f'pred_{c}':v for c,v in zip(CODES,row)}))
    if partial:return
    for a in arms[:-1]:
        A=np.stack([allpred[a,s]==y for s in seeds]);B=np.stack([allpred['four',s]==y for s in seeds])
        pair.append(dict(arm=a,both=(A&B).sum(),only_four=(~A&B).sum(),only_arm=(A&~B).sum(),neither=(~A&~B).sum(),
                         net_gain=(B.mean()-A.mean()),four_better_sessions=(B.reshape(3,8,84).sum((0,2))>A.reshape(3,8,84).sum((0,2))).sum()))
    assert summ[-1]['correct']==1858 and summ[-1]['perm_correct']==8602
    write('summary.csv',summ);write('models.csv',per);write('predictions.csv',trials)
    write('matched.csv',pair);write('confusion.csv',cross)
if __name__=='__main__':tally('--partial' in sys.argv)
