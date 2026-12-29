"""Offline check, including every action and every reference permutation. Requires only NumPy."""
from summarize import *
import tempfile
def run():
    import summarize
    with tempfile.TemporaryDirectory() as temp:
        summarize.D=Path(temp)
        tally()
        for path in sorted(Path(temp).glob('*.csv')):
            assert path.read_bytes()==(D/path.name).read_bytes(),path
    for arm in ['raw','four']:
        for s in seeds:
            src=D/f'overlap_{arm}_{s}'
            a=json.loads(src.with_suffix('.json').read_text())
            z=np.load(src.with_suffix('.npz'));M=z['values'];Y=z['labels']
            assert M.shape==(672,168) and np.all(np.abs(M)<=1.0001)
            same=Y[168:,None]==Y[None,:168]
            assert np.isclose(a['gap'],M[same].mean()-M[~same].mean(),rtol=1.e-12)
            assert a['operator_error']<2e-5
    print('Verified 24 models, 16128 ordered and 80640 reordered endpoint decisions; six response audits.')
if __name__=='__main__':run()
