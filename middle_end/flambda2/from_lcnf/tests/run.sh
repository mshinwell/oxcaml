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

# Compiles each Lean test module with OxCaml and compares what it computes
# with what Lean itself computes.
#
# Each test is a Lean module defining [results : List String].
#
# Usage: run.sh LEAN_BIN_DIR OXCAML_ROOT WORK_DIR [TEST...]
# (after "make boot-compiler" in OXCAML_ROOT; WORK_DIR should be empty or
# absent; TEST is a module name such as Data, defaulting to all of them)
#
# Set LCNF_EXPORT to use a different exporter script, and LEAN_RUNTIME_DIR to
# use a different copy of the runtime sources.
#
# The exporter also writes the module's OxCaml interface.

set -u

lean_bin=$1
root=$2
work=$3
shift 3
here=$(cd "$(dirname "$0")" && pwd)
export_script=${LCNF_EXPORT:-$here/../export/LcnfExport.lean}

ocamlopt="$root/_build/_bootinstall/bin/ocamlopt -nostdlib \
  -I $root/_build/default/stdlib/build -I $root/_build/default/runtime"

PATH="$lean_bin:$PATH"
LEAN_PATH=.
export PATH LEAN_PATH

if [ $# -eq 0 ]; then
  set -- $(cd "$here" && ls *.lean | sed 's/\.lean$//')
fi

mkdir -p "$work"
cd "$work" || exit 2

runtime=${LEAN_RUNTIME_DIR:-$root/otherlibs/lean_runtime}
cp "$runtime"/*.ml "$runtime"/*.mli .
for f in lean_nat.ml lean_io.ml lean_runtime.ml lean.mli lean.ml; do
  $ocamlopt -c -O3 "$f" || exit 2
done

failed=0
for test in "$@"; do
  unit=$(echo "$test" | tr '[:upper:]' '[:lower:]')
  if (
    set -e
    cp "$here/$test.lean" .
    lean -o "$test.olean" "$test.lean" > "$test.lean.log" 2>&1
    cat > "Run$test.lean" <<END
import $test
def main : IO Unit := do
  for s in results do IO.println s
END
    lean --run "Run$test.lean" > "$test.expected"
    lean --run "$export_script" "$test" "$unit.lcnf"
    echo "let () = List.iter print_endline $test.results" \
      > "${unit}_main.ml"
    $ocamlopt -c "$unit.mli"
    $ocamlopt -c -O3 -dflambda-invariants -flambda2-kind-checks "$unit.lcnf" \
      2> "$unit.lcnf.log"
    $ocamlopt -c "${unit}_main.ml"
    $ocamlopt -o "$unit.exe" stdlib.cmxa lean_nat.cmx lean_io.cmx lean_runtime.cmx lean.cmx \
      "$unit.cmx" \
      "${unit}_main.cmx" 2> "$unit.link.log"
    "./$unit.exe" > "$test.actual" 2> "$test.stderr"
    diff "$test.expected" "$test.actual" > "$test.diff"
  ); then
    echo "PASS $test"
  else
    echo "FAIL $test (see $work/$test.* and $work/$unit.*)"
    failed=1
  fi
done
exit $failed
