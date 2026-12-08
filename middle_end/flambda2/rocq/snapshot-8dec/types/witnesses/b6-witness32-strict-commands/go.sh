#!/bin/bash
# go.sh FILE.v [LINES] : compile one file of this folder through
# compile.sh with the flags of FLAGS.txt, and print the first LINES lines
# of what it says (default 1). The log is FILE.log.
T=TEAM-FOLDER
cd $T
export NL_FLAGS=$T/tmp/NL/work/witness32-strict/FLAGS.txt
export NL_LIMIT=${NL_LIMIT:-7}
for i in $(seq 1 60); do
  bash tmp/NL/work/witness32-strict/compile.sh B6 witness32-strict "$1" > tmp/NL/work/witness32-strict/.run.out 2>&1
  st=$?
  [ $st = 3 ] || break
  sleep 20
done
head -${2:-1} tmp/NL/work/witness32-strict/.run.out
exit $st
