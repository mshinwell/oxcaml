#!/bin/sh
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

ocamlopt="$root/_build/_bootinstall/bin/ocamlopt -nostdlib \
  -I $root/_build/default/stdlib/build -I $root/_build/default/runtime"

cp "$here/Demo.lean" "$here/main.ml" "$work"
cp "$root"/otherlibs/lean_runtime/*.ml "$root"/otherlibs/lean_runtime/*.mli "$work"
cd "$work"

PATH="$lean_bin:$PATH" lean -o Demo.olean Demo.lean
PATH="$lean_bin:$PATH" LEAN_PATH=. \
  lean --run "$here/../export/LcnfExport.lean" Demo demo.lcnf

for f in lean_nat.ml lean_runtime.ml lean.mli lean.ml; do
  $ocamlopt -c -O3 "$f"
done
$ocamlopt -c demo.mli
$ocamlopt -c -O3 demo.lcnf
$ocamlopt -c -O3 main.ml
$ocamlopt -o demo.exe stdlib.cmxa lean_nat.cmx lean_runtime.cmx lean.cmx \
  demo.cmx main.cmx
./demo.exe
