#!/bin/bash
# The three files of this folder are removed from the work folder and
# compiled through c.sh, in order; the lines "Closed under the global
# context" of the audit are counted. Output: all.out.
T=TEAM-FOLDER
HERE=$T/overnight-8dec/stream-b/b2/aliases-nway
W=$T/tmp/NL/work/b2s-aliases-nway
: > $HERE/all.out
for f in AliasesCarried AliasesCarriedNWay AuditAliasesNway; do
  rm -f $W/$f.* $W/.$f.aux $W/.coq-native/NOxCamlFlambda2Types_$f.* \
    $HERE/$f.log
done
cd $T
bash $HERE/c.sh AliasesCarried.v AliasesCarriedNWay.v \
  AuditAliasesNway.v >> $HERE/all.out 2>&1
echo "closed: $(grep -c 'Closed under the global context' \
  $HERE/AuditAliasesNway.log) of $(grep -c '^Print Assumptions' \
  $HERE/AuditAliasesNway.v); Axioms: $(grep -c '^Axioms' \
  $HERE/AuditAliasesNway.log)" >> $HERE/all.out
cat $HERE/all.out
