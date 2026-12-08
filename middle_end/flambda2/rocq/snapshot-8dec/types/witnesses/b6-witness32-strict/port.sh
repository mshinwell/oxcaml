#!/bin/bash
# port.sh : write the files of this folder, the witness of draft 32 on
# the strict tree, from B1's sealed folder of draft 32, B2S's sealed
# folder b2/range-wide-c (the wide range witness, on this tree) and my
# sealed folders b6/witness28-strict and b6/witness31-strict. It
# checks each NAME.diff against B1's file of draft 32 and stops if one
# does not hold.
T=TEAM-FOLDER
D32=$T/tmp/PLAN/rearr/types-contract/draft32
W28=$T/overnight-8dec/stream-b/b6/witness28-strict
cd $T/tmp/NL/work/witness32-strict || exit 2
# B1's files, the same bytes.
for f in TypesContractDraft32Spec ChecksPassOneUse MeetSteadyInterface1 \
    MeetStepSteady ChecksPassAccounted MeetStepOnce RangeNotEveryType \
    TypesContractDraft32Examples RangeExamples RangeExamplesWitness \
    AuditTypesContractDraft32 AuditTypesContractDraft32Examples \
    AuditRangeExamples; do
  cat $D32/$f.v > $f.v
done
# The seven side files changed for the strict tree: B1's files of
# draft 32 have the bytes of draft 28, so mine are those of
# b6/witness28-strict.
tmp=$(mktemp)
for f in MeetEnvSteady HoldsAliased PassedOver HoldsAliasedMeet \
    HoldsAliasedJoin PassedOverMeet PassedOverJoin; do
  cat $W28/$f.v > $f.v; cat $W28/$f.diff > $f.diff
  cat $D32/$f.v > $tmp
  patch -s $tmp $f.diff && cmp -s $tmp $f.v \
    || { echo "$f.diff does not hold against draft 32"; exit 1; }
done
rm -f $tmp $tmp.orig $tmp.rej
# The two files of the range: B2S's, for this tree.
python3 make-range-wide.py || exit 1
diff $D32/NumbersInRange.v NumbersInRange.v > NumbersInRange.diff
diff $D32/RangeJoinOneUse.v RangeJoinOneUse.v > RangeJoinOneUse.diff
python3 make-model32.py || exit 1
diff $D32/TypesContractDraft32Model.v TypesContractDraft32Model.v \
  > TypesContractDraft32Model.diff
# The same bytes as in b6/witness28-strict.
for f in SecondRoute ThirdRoute OneCase CutAndAdd CutAndAddLaw \
    CutAndAddLawStrict MeetStepJoined MeetCutAndAdd MeetCutAndAddKept; do
  cat $W28/$f.v > $f.v
done
cat $W28/MeetStepJoined.diff > MeetStepJoined.diff
python3 make-strict32.py || exit 1
echo ported
