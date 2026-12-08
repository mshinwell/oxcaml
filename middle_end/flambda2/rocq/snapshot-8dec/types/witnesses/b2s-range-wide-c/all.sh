#!/bin/bash
# From clean: the work folder is removed; NumbersInRange.v,
# RangeJoinOneUse.v and the audit are compiled through c.sh; the lines
# "Closed under the global context" of the audit are counted.
# Output: all.out.
T=TEAM-FOLDER
HERE=$T/overnight-8dec/stream-b/b2/range-wide-c
rm -rf $T/tmp/NL/work/b2s-range-wide-c
rm -f $HERE/*.log
cd $T
bash $HERE/c.sh NumbersInRange.v RangeJoinOneUse.v AuditRangeWideC.v \
  > $HERE/all.out 2>&1
echo "closed: $(grep -c 'Closed under the global context' \
  $HERE/AuditRangeWideC.log) of $(grep -c '^Print Assumptions' \
  $HERE/AuditRangeWideC.v); logs with Axioms: $(grep -l Axioms \
  $HERE/*.log | wc -l)" >> $HERE/all.out
cat $HERE/all.out
