#!/bin/bash
# usage: bash c.sh FILE.v ...   (in order)
# Compiles in tmp/NL/work/b2s-aliases-nway, through the planner's
# compile.sh, on B6's tree (tmp/B6/e1/tree), beside the compiled files
# of B6's seals 74 and 75: the witness of draft 30
# (tmp/NL/work/witness30-strict) and the n-way files
# (tmp/NL/work/nway30-fast), only if every source (.v) of
# b6/witness30-strict and b6/nway30-fast that has a compiled file
# there is, byte for byte, the sealed one. The flags are B6's of
# nway30-fast with that folder as one path more. The log of each file
# is copied here. It stops at the first file that does not compile.
T=TEAM-FOLDER
HERE=$(cd $(dirname $0) && pwd)
B6=$T/overnight-8dec/stream-b/b6
C=b2s-aliases-nway; W=$T/tmp/NL/work/$C; mkdir -p $W
cp $T/tmp/NL/work/b2s-nway-first-class/compile.sh $W/
for d in witness30-strict nway30-fast; do
  for vo in $T/tmp/NL/work/$d/*.vo; do
    b=$(basename $vo .vo)
    cmp -s $B6/$d/$b.v $T/tmp/NL/work/$d/$b.v \
      || { echo "$d/$b.v is not the sealed one"; exit 2; }
  done
done
cd $T; export NL_FLAGS=$HERE/FLAGS-e1-tree-witness30-nway30-fast.txt
for f in "$@"; do
  cp $HERE/$f $W/ || exit 2
  for i in $(seq 1 40); do
    out=$(bash $W/compile.sh B2S $C $f 2>&1); st=$?
    [ $st = 3 ] || break
    sleep 60
  done
  cp $W/${f%.v}.log $HERE/${f%.v}.log
  echo "== $f: exit $st after $i tries"
  [ $st = 0 ] || { echo "$out" | tail -16 | cut -c1-240; exit 1; }
done
