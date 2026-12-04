#!/bin/bash
#******************************************************************************
#*                                  OxCaml                                    *
#* -------------------------------------------------------------------------- *
#*                               MIT License                                  *
#*                                                                            *
#* Copyright (c) 2026 Jane Street Group LLC                                   *
#* opensource-contacts@janestreet.com                                         *
#*                                                                            *
#* Permission is hereby granted, free of charge, to any person obtaining a    *
#* copy of this software and associated documentation files (the "Software"), *
#* to deal in the Software without restriction, including without limitation  *
#* the rights to use, copy, modify, merge, publish, distribute, sublicense,   *
#* and/or sell copies of the Software, and to permit persons to whom the      *
#* Software is furnished to do so, subject to the following conditions:       *
#*                                                                            *
#* The above copyright notice and this permission notice shall be included    *
#* in all copies or substantial portions of the Software.                     *
#*                                                                            *
#* THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR *
#* IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,   *
#* FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL    *
#* THE AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER *
#* LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING    *
#* FROM, OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER        *
#* DEALINGS IN THE SOFTWARE.                                                  *
#******************************************************************************

# run.sh BUILD_ROOT : writes again the ported files that tools/portgen writes
# (run from simplify/), and holds the matched tuples of Simplify against
# their list. Its scaffold is that of tools/declgen/run.sh. It follows no
# file of the compiler.
#
# BUILD_ROOT is the _build/default of a build of the compiler from the
# sources of this tree (tools/typedtrees.sh makes the part of it that is
# read: the typed trees). Nothing is written there.
#
# 1. THE FILES. For each line of tools/portgen/FILES (DIR/Foo.v and its
#    options), portgen reads the typed tree of
#    middle_end/flambda2/simplify/DIR/foo.ml and writes DIR/Foo.v, and
#    abbrev/foo/Port_abbreviations.v if the compiler's file makes
#    abbreviations of modules; a file of abbreviations that the tool no longer
#    writes is removed. A file is written only if its bytes change, so that
#    make compiles again only what changed. PORTGEN_OUT=DIR in the
#    environment: the files are written under DIR, which is made, and not in
#    the folder (to compare them with the folder's: `make portgen`,
#    tools/gate.sh). PORTGEN_BUILD=DIR: the tool is compiled in DIR
#    (build.sh), and what it says of each definition is kept there
#    (kept/DIR/foo.tsv).
# 2. THE MATCHED TUPLES. order (order.ml) lists, from the typed trees of all
#    the files of Simplify, the places where a `match` takes apart a tuple
#    that is written in place and two parts or more of the tuple are not at
#    rest (order.ml says what that is: a part that may run a call, a read of
#    a field that can be assigned, or an application that answers a
#    function, which may run something before it answers). The list must be
#    tools/portgen/MATCHED-TUPLES.tsv, which says why.
#
# The exit status is 0 if every file of the list was written and the matched
# tuples are those of the list; 1 if not (it says what); 2 if it was not
# given a build root with typed trees. One process at a time.
set -eu
if [ $# != 1 ] || [ ! -d "$1" ]; then
  echo "usage: tools/portgen/run.sh BUILD_ROOT (the _build/default of a build of the compiler)" >&2
  exit 2
fi
B=$(cd "$1" && pwd)
H=$(cd $(dirname $0) && pwd)
O=$B/middle_end/flambda2/simplify/.flambda2_simplify.objs/byte
ROOT=$(cd $H/../../../../../.. && pwd)
OUT=${PORTGEN_OUT:-.}
D=${PORTGEN_BUILD:-$H/../../_build/portgen}
if [ ! -d "$O" ]; then
  echo "portgen: no typed trees of Simplify under $B" >&2
  exit 2
fi
$H/build.sh
mkdir -p "$OUT"
bad=0
# put FROM TO : TO gets the bytes of FROM, if it does not have them already
put() {
  if [ ! -e "$2" ] || ! cmp -s "$1" "$2"; then
    mkdir -p "$(dirname "$2")"
    cp "$1" "$2"
  fi
}
rm -rf "$D/kept" "$D/made"
mkdir -p "$D/kept" "$D/made"
# (grep exits 1 for a list that names no file: only a status above 1 is a
# failure of grep)
status=0
grep -v -E '^(#|[[:space:]]*$)' "$H/FILES" > "$D/files.list" || status=$?
if [ $status -gt 1 ]; then
  echo "portgen: grep exits $status on tools/portgen/FILES" >&2
  exit 2
fi
while read -r file options; do
  dir=$(dirname "$file")
  unit=$(basename "$file" .v)
  base=$(tr A-Z a-z <<< "${unit:0:1}")${unit:1}
  if [ "$dir" = . ]; then rel=""; else rel="$dir/"; fi
  cmt=$O/flambda2_simplify__$unit.cmt
  mkdir -p "$D/kept/$rel" "$D/made/$rel"
  rm -f "$D/made/$rel$unit.v" "$D/made/$rel$unit.abbreviations.v"
  status=0
  # (the options are words without white space: -not-bare C)
  "$D/portgen" "$cmt" "$B" "$ROOT" decl "$D/made/$rel$unit.v" \
    "$D/made/$rel$unit.abbreviations.v" "$D/kept/$rel$base.tsv" $options \
    2> "$D/kept/$rel$base.log" || status=$?
  if [ $status != 0 ]; then
    echo "portgen: $file: the tool exits $status: $(head -1 "$D/kept/$rel$base.log")"
    bad=$((bad + 1))
    continue
  fi
  put "$D/made/$rel$unit.v" "$OUT/$rel$unit.v"
  if [ -e "$D/made/$rel$unit.abbreviations.v" ]; then
    put "$D/made/$rel$unit.abbreviations.v" "$OUT/abbrev/$base/Port_abbreviations.v"
  elif [ -e "$OUT/abbrev/$base/Port_abbreviations.v" ]; then
    rm -f "$OUT/abbrev/$base/Port_abbreviations.v"
    rmdir "$OUT/abbrev/$base"
  fi
done < "$D/files.list"
echo "portgen: $(wc -l < "$D/files.list") files of tools/portgen/FILES; $bad that the tool did not write"

cmts=$(ls $O/flambda2_simplify__*.cmt)
cmts=$(LC_ALL=C sort <<< "$cmts")
"$D/order" "$B" "$ROOT" "$D/ORDER.tsv" $cmts
# (a row of order is a matched tuple with two parts or more that are not at
# rest: the file, the line, the column, the letters, the definition)
awk -F'\t' '{ print $1 "\t" $5 "\t" $4 }' "$D/ORDER.tsv" > "$D/tuples.found"
LC_ALL=C sort "$D/tuples.found" > "$D/tuples.made"
grep -v -E '^(#|[[:space:]]*$)' "$H/MATCHED-TUPLES.tsv" > "$D/tuples.rows"
LC_ALL=C sort "$D/tuples.rows" > "$D/tuples.list"
LC_ALL=C comm -23 "$D/tuples.made" "$D/tuples.list" > "$D/tuples.new"
LC_ALL=C comm -13 "$D/tuples.made" "$D/tuples.list" > "$D/tuples.gone"
if [ -s "$D/tuples.new" ]; then
  echo "portgen: A MATCHED TUPLE OF WHICH TWO PARTS ARE NOT AT REST, and that tools/portgen/MATCHED-TUPLES.tsv does not have (the compilers evaluate its parts in the order of the text: bind them with let in the compiler's file, or read the head of that list):"
  cat "$D/tuples.new"
  bad=$((bad + 1))
fi
if [ -s "$D/tuples.gone" ]; then
  echo "portgen: a row of tools/portgen/MATCHED-TUPLES.tsv that the files of Simplify no longer have (take it off the list):"
  cat "$D/tuples.gone"
  bad=$((bad + 1))
fi
echo "portgen: $(wc -l < "$D/tuples.made") matched tuples of which two parts or more are not at rest; $(wc -l < "$D/tuples.new") not in the list, $(wc -l < "$D/tuples.gone") of the list not found"
if [ $bad != 0 ]; then exit 1; fi
