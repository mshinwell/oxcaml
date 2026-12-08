#!/bin/bash
# chain.sh OUT [FILE...] : compile the files of this folder from
# nothing, in order (or the FILEs given, with nothing removed), and
# write one row for each to OUT. It stops at the first that fails.
cd TEAM-FOLDER/tmp/NL/work/witness32-strict
OUT=$1; shift
if [ $# = 0 ]; then
  rm -f *.vo *.vos *.vok *.glob *.log *.capped *.peak .*.aux
  set -- TypesContractDraft32Spec ChecksPassOneUse MeetSteadyInterface1 \
    MeetEnvSteady MeetStepSteady ChecksPassAccounted HoldsAliased \
    HoldsAliasedMeet HoldsAliasedJoin PassedOver MeetStepOnce \
    PassedOverMeet PassedOverJoin NumbersInRange RangeJoinOneUse \
    RangeNotEveryType TypesContractDraft32Model \
    TypesContractDraft32Strict SecondRoute ThirdRoute OneCase CutAndAdd \
    CutAndAddLaw CutAndAddLawStrict MeetStepJoined MeetCutAndAdd \
    MeetCutAndAddKept TypesContractDraft32CutAndAdd \
    TypesContractDraft32Examples RangeExamples RangeExamplesWitness \
    AuditTypesContractDraft32 AuditTypesContractDraft32Examples \
    AuditRangeExamples AuditTypesContractDraft32Strict AuditWitness32Strict
fi
: > "$OUT"
for f in "$@"; do
  [ -f $f.v ] || { echo "$f absent" >> "$OUT"; continue; }
  NL_TIMEOUT=600 timeout 900 ./go.sh $f.v > /dev/null 2>&1
  st=$?
  echo "$f exit $st $(date -u +%H:%M:%S) log $(stat -c %s $f.log 2>/dev/null)" >> "$OUT"
  [ $st = 0 ] || break
done
echo DONE >> "$OUT"
