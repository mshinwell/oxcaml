#!/bin/bash
# read.sh : prints the lines that THE-CHOICE-ONLY-GET-TAG-1.md cites, each
# with its number. The compiler's files are read by `git show` in the
# work tree compiler-fixes/z1-tree, and nothing is written there.
T=TEAM-FOLDER
Z=$T/compiler-fixes/z1-tree
H=cd4ff0e6dd
P=middle_end/flambda2/types
E=$T/tmp/B6/e1/tree/middle_end/flambda2/rocq/types
lines () { awk -v a=$2 -v b=$3 'NR>=a && NR<=b {print NR": "$0}' "$1"; }
G=$(mktemp); J=$(mktemp); M=$(mktemp)
git -C $Z show $H:$P/meet_and_n_way_join.ml > $G
git -C $Z show $H:$P/env/join_env.ml > $J
git -C $Z show $H:$P/meet.ml > $M
echo "== the head of z1-tree: $(git -C $Z rev-parse HEAD)"
echo "== the blob of G at four heads"
for r in $H 2747dc31d2 7809934fbc d61b54f41d; do
  echo "$r $(git -C $Z rev-parse $r:$P/meet_and_n_way_join.ml)"
done
echo "== git diff --stat d61b54f41d $H, G"
git -C $Z diff --stat d61b54f41d $H -- $P/meet_and_n_way_join.ml
git -C $Z diff d61b54f41d $H -- $P/meet_and_n_way_join.ml | tail -n +5
echo "== G names Flambda_features at"
grep -n 'Flambda_features' $G
echo "== G 255-270"; lines $G 255 270
echo "== G 455-478"; lines $G 455 478
echo "== G 608-619"; lines $G 608 619
echo "== G 1571-1585"; lines $G 1571 1585
echo "== env/join_env.ml 2273-2286"; lines $J 2273 2286
echo "== types/meet.ml 17-21"; lines $M 17 21
echo "== REARRANGEMENT.md 566-573: the core's flags name the n-way join"
lines $T/REARRANGEMENT.md 566 573
echo "== FlambdaMeet.v 795-806 (the strict tree, tmp/B6/e1)"
lines $E/meet/FlambdaMeet.v 795 806
echo "== FlambdaMeetChoicesSpec.v 83-86"
lines $E/meet/FlambdaMeetChoicesSpec.v 83 86
echo "== CutAndAdd.v 53-61 (b6/witness32-strict)"
lines $T/overnight-8dec/stream-b/b6/witness32-strict/CutAndAdd.v 53 61
echo "== lines of b6/nway32-fast that name only_get_tag_of_blocks"
cd $T/overnight-8dec/stream-b/b6/nway32-fast
grep -c 'only_get_tag_of_blocks' $(ls *.v | grep -v '^Audit') | grep -v ':0$'
grep -h 'only_get_tag_of_blocks' $(ls *.v | grep -v '^Audit') | wc -l
echo "== the statements for any choices"
grep -n -A3 -e '^Theorem n_way_meet_aliases_carried' \
  -e '^Theorem n_way_alias_made' -e '^Theorem n_way_call_keeps_equal' \
  AliasesCarriedNWay.v
grep -n -A4 '^Theorem meet_expanded_head_simulated' DomainNames.v
grep -n -A5 '^Theorem join_of_one_plain_use' JoinOneUse.v
grep -n -A4 '^Theorem n_way_call_keeps_passed_over' PassedCarriedNWay.v
echo "== the premises of the witness with cut_and_add"
lines ../witness32-strict/TypesContractDraft32CutAndAdd.v 103 109
rm -f $G $J $M
