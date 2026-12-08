#!/bin/bash
# chain.sh OUT : write the four files (make-examples-cut-and-add.py),
# compile them from nothing, in order, and write one row for each to
# OUT. The files of b6/witness32-strict are compiled already, in
# tmp/NL/work/witness32-strict.
T=TEAM-FOLDER
cd $T/tmp/NL/work/examples32 || exit 2
OUT=$1
: > "$OUT"
python3 make-examples-cut-and-add.py || exit 1
rm -rf *.vo *.vos *.vok *.glob *.log *.capped *.peak .*.aux .coq-native
for f in ExamplesCutAndAdd RangeExamplesCutAndAdd AuditExamplesCutAndAdd \
    AuditRangeExamplesCutAndAdd; do
  NL_TIMEOUT=900 timeout 1200 ./go.sh $f.v > /dev/null 2>&1
  st=$?
  echo "$f exit $st $(date -u +%H:%M:%S) log $(stat -c %s $f.log 2>/dev/null)" >> "$OUT"
  [ $st = 0 ] || break
done
echo DONE >> "$OUT"
