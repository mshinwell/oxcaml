#!/bin/bash
# all.sh : the whole build of draft 32, in the clean order. One rocq
# process at a time. It stops at the first file whose status is not 0.
# Each file of the draft is made from a file of sealed draft 31 (the
# files *.orig.v and the folder orig-parts), or has its bytes.
cd TEAM-FOLDER/tmp/NL/work/types-contract-draft-32
rm -f *.vo *.glob *.log *.peak *.capped .*.aux
python3 edit_spec.py && python3 edit_model.py && python3 edit_examples.py \
  && python3 edit_range.py || exit 1
./build.sh
# One file. Where the machine says WAIT, wait and ask again (at most
# 60 times, half a minute apart).
run_one () {
  local st i
  for i in $(seq 1 60); do
    st=$(./run.sh $1)
    case "$st" in *"said WAIT"*) sleep 30;; *) break;; esac
  done
  echo "$st"
}
for f in ChecksPassOneUse MeetSteadyInterface1 MeetEnvSteady MeetStepSteady \
  ChecksPassAccounted HoldsAliased HoldsAliasedMeet HoldsAliasedJoin PassedOver \
  MeetStepOnce PassedOverMeet PassedOverJoin NumbersInRange \
  RangeJoinOneUse RangeNotEveryType TypesContractDraft32Spec; do
  st=$(run_one $f.v); echo "$f: $st"
  case "$st" in "status 0"*) ;; *) exit 1;; esac
done
python3 make_audits.py || exit 1
for f in TypesContractDraft32Model TypesContractDraft32Examples \
  RangeExamples RangeExamplesWitness \
  AuditTypesContractDraft32 AuditTypesContractDraft32Examples \
  AuditRangeExamples; do
  st=$(run_one $f.v); echo "$f: $st"
  case "$st" in "status 0"*) ;; *) exit 1;; esac
done
date -u
