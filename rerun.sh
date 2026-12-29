#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1
dest=${1:-../rc_emg_new}
mkdir "$dest"
cp *.py *.cpp *.sh requirements.txt "$dest/"
cp -R data feeds reference "$dest/"
if [ -d raw ]; then cp -R raw "$dest/"; cp -R audit "$dest/"; fi
cd "$dest"
bash build.sh
python3 fetch.py
for a in raw unit thin span energy rms wide four; do
 for seed in 3117 4291 5843; do
  python3 fit.py "$a" "$seed"
  python3 test_model.py "$a" "$seed"
 done
done
python3 summarize.py
python3 geometry.py
for a in raw four; do
 for seed in 3117 4291 5843; do
  python3 transfer_audit.py "$a" "$seed"
 done
done
python3 order_check.py
python3 verify.py
