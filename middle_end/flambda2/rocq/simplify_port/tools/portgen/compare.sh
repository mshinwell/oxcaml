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

# compare.sh DIR : are the ported files that tools/portgen writes, as
# tools/portgen/run.sh made them again under DIR (PORTGEN_OUT=DIR), the files
# of the folder (run from simplify_port/; what `make portgen` runs after
# run.sh)? For each line of tools/portgen/FILES: DIR/Foo.v against Foo.v by
# bytes; and the file of abbreviations, abbrev/foo/Port_abbreviations.v, the
# same if either side has one (a file that only one side has is a
# difference). It names each file that differs. The exit status is 0 if none
# does; 1 if one does. It follows no file of the
# compiler.
set -eu
if [ $# != 1 ] || [ ! -d "$1" ]; then
  echo "usage: tools/portgen/compare.sh DIR (what tools/portgen/run.sh made with PORTGEN_OUT=DIR)" >&2
  exit 2
fi
made=$1
H=$(cd $(dirname $0) && pwd)
# (grep exits 1 for a list that names no file: only a status above 1 is a
# failure of grep)
status=0
lines=$(grep -v -E '^(#|[[:space:]]*$)' "$H/FILES") || status=$?
if [ $status -gt 1 ]; then
  echo "portgen: grep exits $status on tools/portgen/FILES" >&2
  exit 2
fi
n=0
differ=0
while read -r file options; do
  if [ -z "$file" ]; then continue; fi
  n=$((n + 1))
  unit=$(basename "$file" .v)
  base=$(tr A-Z a-z <<< "${unit:0:1}")${unit:1}
  if ! cmp -s "$made/$file" "$file"; then
    echo "portgen: $file is not what the tool writes (tools/portgen/run.sh BUILD_ROOT writes it again; or take it off tools/portgen/FILES)"
    differ=$((differ + 1))
  fi
  a=abbrev/$base/Port_abbreviations.v
  if [ -e "$made/$a" ] || [ -e "$a" ]; then
    if ! cmp -s "$made/$a" "$a"; then
      echo "portgen: $a (of $file) is not what the tool writes"
      differ=$((differ + 1))
    fi
  fi
done <<< "$lines"
echo "portgen: $n files of tools/portgen/FILES against what the tool writes; $differ differ"
if [ $differ != 0 ]; then exit 1; fi
