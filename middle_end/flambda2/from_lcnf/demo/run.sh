#!/bin/sh

# OxCaml
# Jane Street
#
# MIT License
#
# Copyright (c) 2026 Jane Street Group LLC
# opensource-contacts@janestreet.com
#
# Permission is hereby granted, free of charge, to any person obtaining a
# copy of this software and associated documentation files (the "Software"),
# to deal in the Software without restriction, including without limitation
# the rights to use, copy, modify, merge, publish, distribute, sublicense,
# and/or sell copies of the Software, and to permit persons to whom the
# Software is furnished to do so, subject to the following conditions:
#
# The above copyright notice and this permission notice shall be included
# in all copies or substantial portions of the Software.
#
# THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
# IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
# FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL
# THE AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
# LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING
# FROM, OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER
# DEALINGS IN THE SOFTWARE.

# Exports Demo.lean as LCNF, compiles it with the boot ocamlopt, links it with
# an OxCaml client and runs the result.
#
# Usage: run.sh LEAN_BIN_DIR OXCAML_ROOT [WORK_DIR]
# (after "make boot-compiler" in OXCAML_ROOT)
#
# The exporter also writes the module's OxCaml interface, demo.mli.

set -eu

lean_bin=$1
root=$2
work=${3:-$(mktemp -d)}
here=$(cd "$(dirname "$0")" && pwd)
export_dir=$(cd "$here/../export" && pwd)

ocamlopt="$root/_build/_bootinstall/bin/ocamlopt -nostdlib \
  -I $root/_build/default/stdlib/build -I $root/_build/default/runtime"

cp "$here/Demo.lean" "$here/main.ml" "$work"
cd "$work"
# The Unix library and the runtime, in their own directory.
sh "$here/../tests/build_runtime.sh" "$root" runtime
ocamlopt="$ocamlopt -I $(pwd)/runtime"

PATH="$lean_bin:$PATH" lean -o Demo.olean Demo.lean
# The exporter is run as a script; what it imports has to be compiled.
PATH="$lean_bin:$PATH" lean --root="$export_dir" -o LcnfInterface.olean \
  "$export_dir/LcnfInterface.lean"
# Demo and every module of Lean's libraries that it refers to: each is a unit.
PATH="$lean_bin:$PATH" LEAN_PATH=. \
  lean --run "$export_dir/LcnfExport.lean" --closure . Demo

for unit in $(cat ORDER); do
  $ocamlopt -c "$unit.mli"
  $ocamlopt -c -O3 "$unit.lcnf"
done
$ocamlopt -c -O3 main.ml
$ocamlopt -o demo.exe stdlib.cmxa unix.cmxa lean_runtime.cmxa \
  $(sed 's/$/.cmx/' ORDER) main.cmx
./demo.exe
