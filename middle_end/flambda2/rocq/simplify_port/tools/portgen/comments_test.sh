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

# comments_test.sh BUILD_ROOT : DOES A COMMENT OF THE COMPILER'S FILE CHANGE
# WHAT THE TOOL WRITES? Run from simplify_port/, after tools/portgen/build.sh
# (or run.sh). It follows no file of the compiler.
#
# A comment is no part of what a file means, so it must decide nothing of the
# translation. For each file of Simplify that the tool writes (no option but
# those of tools/portgen/FILES), twice: the file is copied with the words of
# every comment made x, and with every comment taken out (comments_test.ml:
# the comments are those of the compiler's lexer; the copy keeps its length
# and its lines; the notice at the head is left, since a ported file carries
# it); the copy is compiled again with the words of the command that made the
# typed tree of the build (the typed tree has them); the tool writes a text
# from the new typed tree and the copy; and that text is held against the
# text that the tool writes from the build's typed tree and the true file.
# THE TWO MUST BE THE SAME BYTES (cmp), and so must the file of
# abbreviations, if there is one, and what the tool says of each definition
# (the third file that it writes). One thing is put back before the
# comparison: the first comment names the text that is followed as Git names
# it, and the copy has another name than the true file; the name of the copy
# is made the name of the true file (git hash-object gives both). No text
# of Rocq is read.
#
# Nothing is written under BUILD_ROOT or in the folder: the copies, the new
# typed trees and the texts are under _build/portgen/comments-test (or under
# PORTGEN_BUILD). The exit status is 0 if no text differs; 1 if one does, or
# a copy does not compile, or the tool refuses a copy; 2 without a build
# root. One process; about a minute.
set -eu
if [ $# != 1 ] || [ ! -d "$1" ]; then
  echo "usage: tools/portgen/comments_test.sh BUILD_ROOT (the _build/default of a build of the compiler)" >&2
  exit 2
fi
B=$(cd "$1" && pwd)
H=$(cd $(dirname $0) && pwd)
ROOT=$(cd $H/../../../../../.. && pwd)
D=${PORTGEN_BUILD:-$H/../../_build/portgen}
S=middle_end/flambda2/simplify
O=$B/$S/.flambda2_simplify.objs/byte
if [ ! -d "$O" ] || [ ! -x "$D/portgen" ]; then
  echo "comments_test: no typed trees of Simplify under $B, or no tool in $D (tools/portgen/build.sh)" >&2
  exit 2
fi
T=$D/comments-test
rm -rf "$T"
mkdir -p "$T"
cp $H/comments_test.ml "$T/"
(cd "$T" && ocamlfind ocamlopt -package compiler-libs.common -linkpkg \
  comments_test.ml -o comments_test)
bad=0
for mode in words out; do
  out=$T/$mode
  mkdir -p $out/sources $out/objs $out/base $out/new
  # a build root for the copies: that of the build, by links, but for the
  # folder of Simplify's sources, which has the copies and the interfaces
  BR=$out/build
  mkdir -p $BR/$S
  for e in $B/* $B/.[A-Za-z]*; do
    if [ -e "$e" ] && [ "$(basename $e)" != middle_end ]; then ln -s $e $BR/; fi
  done
  for e in $B/middle_end/* $B/middle_end/.[A-Za-z]*; do
    if [ -e "$e" ] && [ "$(basename $e)" != flambda2 ]; then ln -s $e $BR/middle_end/; fi
  done
  for e in $B/middle_end/flambda2/* $B/middle_end/flambda2/.[A-Za-z]*; do
    if [ -e "$e" ] && [ "$(basename $e)" != simplify ]; then ln -s $e $BR/middle_end/flambda2/; fi
  done
  (cd $B/$S && find . -type d ! -path './.*' ! -name '.*') > $out/dirs
  while read -r d; do mkdir -p $BR/$S/$d; done < $out/dirs
  (cd $B/$S && find . -name '*.mli' ! -path './.*') > $out/interfaces
  while read -r f; do ln -s $B/$S/$f $BR/$S/$f; done < $out/interfaces
  ln -s $B/$S/.flambda2_simplify.objs $BR/$S/.flambda2_simplify.objs
  (cd $ROOT/$S && find . -name '*.ml' | sed 's#^\./##; s#\.ml$##' | LC_ALL=C sort) > $out/files
  n=0; same=0; differ=0; failed=0
  while read -r f; do
    dir=$(dirname $f)
    base=$(basename $f)
    U=$(tr a-z A-Z <<< "${base:0:1}")${base:1}
    if [ "$dir" = . ]; then rel=""; else rel="$dir/"; fi
    options=$(awk -v f="$rel$U.v" '$1 == f { $1 = ""; print }' $H/FILES)
    cmt=$O/flambda2_simplify__$U.cmt
    if [ ! -e "$cmt" ]; then continue; fi
    mkdir -p $out/base/$rel $out/new/$rel
    # the text from the build's typed tree and the true file; a file that
    # the tool refuses is none of the files of this test
    status=0
    "$D/portgen" "$cmt" "$B" "$ROOT" decl $out/base/$rel$U.v \
      $out/base/$rel$U.abbreviations.v $out/base/$rel$base.tsv $options \
      2> $out/base/$rel$base.log || status=$?
    if [ $status != 0 ]; then continue; fi
    n=$((n + 1))
    "$T/comments_test" args "$cmt" > $out/objs/$base.args
    src=$(sed -n 1p $out/objs/$base.args)
    mkdir -p $out/sources/$(dirname $src)
    "$T/comments_test" $mode $ROOT/$src $out/sources/$src > $out/objs/$base.changed
    cp $out/sources/$src $BR/$src
    # the compiled interface stands beside the typed tree, where the tool
    # reads it: a file with an interface of its own was compiled against it
    # (-cmi-file) and the compiler does not write it; without one, it does
    if grep -qx -- "-cmi-file" $out/objs/$base.args; then
      ln -s $O/flambda2_simplify__$U.cmi $out/objs/
    fi
    mapfile -t words < <(sed 1d $out/objs/$base.args)
    for i in "${!words[@]}"; do
      if [ "${words[$i]}" = "-o" ]; then
        words[$((i + 1))]=$out/objs/flambda2_simplify__$U.cmo
      fi
    done
    status=0
    (cd $BR && "${words[@]}" > $out/objs/$base.compile.log 2>&1) || status=$?
    if [ $status != 0 ]; then
      echo "comments_test ($mode): $f: the copy does not compile: $(head -2 $out/objs/$base.compile.log | tr '\n' ' ')"
      failed=$((failed + 1))
      continue
    fi
    status=0
    "$D/portgen" $out/objs/flambda2_simplify__$U.cmt "$BR" $out/sources decl \
      $out/new/$rel$U.v $out/new/$rel$U.abbreviations.v \
      $out/new/$rel$base.tsv $options 2> $out/new/$rel$base.log || status=$?
    if [ $status != 0 ]; then
      echo "comments_test ($mode): $f: the tool exits $status on the copy: $(head -1 $out/new/$rel$base.log)"
      failed=$((failed + 1))
      continue
    fi
    # the same bytes, the name that Git gives the copy apart
    mine=$(git hash-object $ROOT/$src)
    copy=$(git hash-object $out/sources/$src)
    said="the same bytes"
    for e in $U.v $U.abbreviations.v $base.tsv; do
      if [ -e $out/base/$rel$e ] || [ -e $out/new/$rel$e ]; then
        if [ ! -e $out/base/$rel$e ] || [ ! -e $out/new/$rel$e ] ||
          ! sed "s/$copy/$mine/g" $out/new/$rel$e | cmp -s - $out/base/$rel$e; then
          said="DIFFERS: $rel$e"
        fi
      fi
    done
    echo "$f: $(cat $out/objs/$base.changed); $said" >> $out/said
    if [ "$said" = "the same bytes" ]; then
      same=$((same + 1))
    else
      echo "comments_test ($mode): $f: $said"
      differ=$((differ + 1))
    fi
  done < $out/files
  echo "comments_test ($mode): $n texts; $same the same bytes; $differ DIFFER; $failed not made"
  bad=$((bad + differ + failed))
done
if [ $bad != 0 ]; then exit 1; fi
