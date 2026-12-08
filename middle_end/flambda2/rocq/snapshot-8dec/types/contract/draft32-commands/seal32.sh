#!/bin/bash
# seal32.sh : copies the files of draft 32 to the sealed folder, writes
# the sums, and makes every file read-only. It stops if the folder is
# there, if the build is not whole, or if a file is missing.
set -e
T=TEAM-FOLDER
W=$T/tmp/NL/work/types-contract-draft-32
O=$T/tmp/PLAN/rearr/types-contract/draft32
[ -e $O ] && { echo "$O is there"; exit 1; }
cd $W
[ "$(tail -1 all.out)" = "exit 0" ] || { echo "the build is not whole"; exit 1; }
[ $(grep -c ': status 0;' all.out) = 23 ] || { echo "count of files"; exit 1; }
cp all.out BUILD-draft32.txt
files=$(ls $T/tmp/PLAN/rearr/types-contract/draft31 | grep -v SUMS \
  | sed 's/Draft31/Draft32/g; s/draft31/draft32/g; s/check31/check32/;
         s/WITNESS-MODEL-28/WITNESS-MODEL-29/')
for f in $files; do [ -f $f ] || { echo "no file $f"; exit 1; }; done
for f in $files; do
  case $f in *.v) [ $f -ot all.out ] || { echo "$f is newer than the build"; exit 1; };; esac
done
[ check32.out -nt all.out ] || { echo "check32.out is older than the build"; exit 1; }
[ WITNESS-MODEL-29.md -nt check32.out ] || { echo "the page is older than the check"; exit 1; }
SCRATCH-FOLDER/english/bin/english check WITNESS-MODEL-29.md
[ $(wc -l < WITNESS-MODEL-29.md) -le 120 ] || { echo "the page is long"; exit 1; }
mkdir $O
for f in $files; do cp -p $f $O/; done
cd $O
sha256sum $(ls | sort) > SUMS-draft32.txt
chmod 444 *
echo "not OK: $(sha256sum -c SUMS-draft32.txt | grep -vc ': OK$')"
echo "files: $(ls | wc -l)"
sha256sum SUMS-draft32.txt TypesContractDraft32Spec.v TypesContractDraft32Model.v WITNESS-MODEL-29.md
date -u
