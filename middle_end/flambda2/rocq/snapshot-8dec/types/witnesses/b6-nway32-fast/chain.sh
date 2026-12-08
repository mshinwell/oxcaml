#!/bin/bash
# chain.sh OUT [FILE...] : compile the files of this folder from
# nothing, in order (or the FILEs given, with nothing removed), and
# write one row for each to OUT. It stops at the first that fails.
cd TEAM-FOLDER/tmp/NL/work/nway32-fast
OUT=$1; shift
if [ $# = 0 ]; then
  rm -f *.vo *.vos *.vok *.glob *.log *.capped *.peak .*.aux
  set -- Domain DomainSim DomainWalk DomainDisjunction DomainHeads \
    DomainJoin DomainTheorem PassedCarried MeetStepCarried JoinImportsKept \
    PassedCarriedNWay NwayFirstClass BinderMeet BinderMeetLaw \
    UntypedEquation UntypedEquationLaw NwayFirstClassNoPremise \
    NwaySecondClass DomainNames NwayRangeLaws JoinOneUseStatement \
    JoinOneUseLooks JoinOneUseShapeLooks JoinOneUse JoinOneUseProved \
    AuditPassedCarriedNWay AuditNwayFirstClass32 AuditNwaySecondClass32 \
    AuditJoinOneUse AuditJoinOneUseProved AliasesCarried \
    AliasesCarriedNWay NwayGuardedSecondClass AuditAliasesNway \
    AuditNwayGuardedSecondClass
fi
: > "$OUT"
for f in "$@"; do
  [ -f $f.v ] || { echo "$f absent" >> "$OUT"; continue; }
  NL_TIMEOUT=2400 timeout 2700 ./go.sh $f.v > /dev/null 2>&1
  st=$?
  echo "$f exit $st $(date -u +%H:%M:%S) log $(stat -c %s $f.log 2>/dev/null)" >> "$OUT"
  [ $st = 0 ] || break
done
echo DONE >> "$OUT"
