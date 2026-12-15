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
# Each test is a Lean module defining either [results : List String], whose
# elements are printed, or [main : IO Unit], whose standard output is
# compared. A main-style test reads its standard input from NAME.stdin in
# this directory if there is one (and from /dev/null otherwise), and runs in
# WORK_DIR, so it may use relative paths there.
#
# Usage: run.sh LEAN_BIN_DIR OXCAML_ROOT WORK_DIR [TEST...]
# (after "make boot-compiler" in OXCAML_ROOT; WORK_DIR should be empty or
# absent; TEST is a module name such as Data, defaulting to all of them)
#
# Set LCNF_EXPORT to use a different exporter script (LcnfInterface.lean,
# which it imports, is then taken from the same directory), and
# LEAN_RUNTIME_DIR to use a different copy of the runtime sources.
#
# The exporter also writes the module's OxCaml interface.

set -u

lean_bin=$1
root=$2
work=$3
shift 3
here=$(cd "$(dirname "$0")" && pwd)
export_script=${LCNF_EXPORT:-$here/../export/LcnfExport.lean}
export_dir=$(cd "$(dirname "$export_script")" && pwd)

ocamlopt="$root/_build/_bootinstall/bin/ocamlopt -nostdlib \
  -I $root/_build/default/stdlib/build -I $root/_build/default/runtime"

PATH="$lean_bin:$PATH"
LEAN_PATH=.
export PATH LEAN_PATH

if [ $# -eq 0 ]; then
  # Every module that defines [results] or [main] is a test.
  set -- $(cd "$here" && grep -l -e '^def results ' -e '^def main ' *.lean \
    | sed 's/\.lean$//')
fi

mkdir -p "$work"
cd "$work" || exit 2

# The exporter is run as a script; what it imports has to be compiled.
lean --root="$export_dir" -o LcnfInterface.olean \
  "$export_dir/LcnfInterface.lean" || exit 2

# The Unix library and the runtime, in their own directory.
runtime=${LEAN_RUNTIME_DIR:-$root/lean_runtime}
sh "$here/build_runtime.sh" "$root" runtime "$runtime" || exit 2
ocamlopt="$ocamlopt -I $(pwd)/runtime"

failed=0
lower() {
  echo "$1" | tr '[:upper:]' '[:lower:]'
}

# Compiles a Lean module, and the modules of this directory that it imports,
# with Lean.
elaborate() {
  if [ -f "$1.olean" ]; then return; fi
  for module in $(sed -n 's/^import \([A-Za-z]*\)$/\1/p' "$here/$1.lean"); do
    if [ -f "$here/$module.lean" ]; then elaborate "$module"; fi
  done
  cp "$here/$1.lean" .
  lean -o "$1.olean" "$1.lean" > "$1.lean.log" 2>&1
}

# Compiles a Lean module with OxCaml, together with every module that it
# refers to, those of Lean's libraries included: each is a unit. The units
# stay in the work directory for the tests that follow. Leaves the units to
# link, in order, in [$1.order].
build() {
  elaborate "$1"
  lean --run "$export_script" --closure . "$1" || return 1
  mv ORDER "$1.order"
  for u in $(cat "$1.order"); do
    if [ ! -f "$u.cmx" ] || [ ! -f "$u.built" ]; then
      $ocamlopt -c "$u.mli" || return 1
      $ocamlopt -c -O3 -dflambda-invariants -flambda2-kind-checks \
        "$u.lcnf" 2> "$u.lcnf.log" || return 1
      : > "$u.built"
    fi
  done
}

for test in "$@"; do
  unit=$(lower "$test")
  if (
    set -e
    build "$test" || exit 1
    units=$(sed 's/$/.cmx/' "$test.order")
    input=/dev/null
    if [ -f "$here/$test.stdin" ]; then input=$here/$test.stdin; fi
    if grep -q '^def results ' "$here/$test.lean"; then
      cat > "Run$test.lean" <<END
import $test
def main : IO Unit := do
  for s in results do IO.println s
END
      lean --run "Run$test.lean" > "$test.expected"
      cat > "${unit}_main.ml" <<END
let () = Lean_runtime.lean_init_task_manager ()
let () = List.iter print_endline $test.results
END
    else
      lean --run "$test.lean" < "$input" > "$test.expected" \
        2> "$test.lean.stderr" || exit 1
      cat > "${unit}_main.ml" <<END
let () = Lean_runtime.lean_init_task_manager ()
let () =
  Lean_runtime.lean_io_mark_end_initialization ();
  match $test.main () with
  | Ok () -> ()
  | Error _ -> prerr_endline "main failed"; exit 1
END
    fi
    $ocamlopt -c "${unit}_main.ml"
    $ocamlopt -o "$unit.exe" stdlib.cmxa unix.cmxa lean_runtime.cmxa \
      $units "${unit}_main.cmx" 2> "$unit.link.log"
    "./$unit.exe" < "$input" > "$test.actual" 2> "$test.stderr" \
      || exit 1
    diff "$test.expected" "$test.actual" > "$test.diff"
  ); then
    echo "PASS $test"
  else
    echo "FAIL $test (see $work/$test.* and $work/$unit.*)"
    failed=1
  fi
done
exit $failed
