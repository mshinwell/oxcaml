#!/bin/bash
# usage: bash c.sh FILE.v ...   (in order)
# Compiles in tmp/NL/work/b2s-range-wide-c, through the planner's
# compile.sh, on B6's tree (tmp/B6/e1/tree; the flags are B6's, copied
# here as FLAGS-e1-tree.txt). Nothing is copied beside: the files given
# rest on the tree only, and on each other.
# The log of each file is copied here as FILE.log.
T=TEAM-FOLDER
HERE=$T/overnight-8dec/stream-b/b2/range-wide-c
C=b2s-range-wide-c; W=$T/tmp/NL/work/$C; mkdir -p $W/.coq-native
cp $T/tmp/NL/work/b2s-nway-first-class/compile.sh $W/
cd $T; export NL_FLAGS=$HERE/FLAGS-e1-tree.txt
for f in "$@"; do
  cp $HERE/$f $W/ || exit 2
  for i in $(seq 1 40); do
    out=$(bash $W/compile.sh B2S $C $f 2>&1); st=$?
    [ $st = 3 ] || break
    sleep 60
  done
  cp $W/${f%.v}.log $HERE/${f%.v}.log
  echo "== $f: exit $st after $i tries"
  [ $st = 0 ] || echo "$out" | tail -14 | cut -c1-240
done
