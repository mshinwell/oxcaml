#!/bin/sh
# Exports Demo.lean as LCNF, compiles it with the boot ocamlopt, links it with
# an OxCaml client and runs the result.
#
# Usage: run.sh LEAN_BIN_DIR OXCAML_ROOT [WORK_DIR]
# (after "make boot-compiler" in OXCAML_ROOT)
#
# There is no .cmi generation yet, so the interface is written here by hand:
# the module block has one field per declaration of the Lean module, in the
# order they appear in the .lcnf file.

set -eu

lean_bin=$1
root=$2
work=${3:-$(mktemp -d)}
here=$(cd "$(dirname "$0")" && pwd)

ocamlopt="$root/_build/_bootinstall/bin/ocamlopt -nostdlib \
  -I $root/_build/default/stdlib/build -I $root/_build/default/runtime"

cp "$here/Demo.lean" "$here/main.ml" "$here/lean_shim.c" "$work"
cd "$work"

PATH="$lean_bin:$PATH" lean -o Demo.olean Demo.lean
PATH="$lean_bin:$PATH" LEAN_PATH=. \
  lean --run "$here/../export/LcnfExport.lean" Demo demo.lcnf

perl -ne 'if (/^\(decl "([^"]+)" root \((.*)\) "[^"]+"$/) {
    my ($n, $ps) = ($1, $2);
    my $arity = () = $ps =~ /\(\d+ /g;
    # Declarations with unboxed or void parameters are not callable from
    # OxCaml source yet.
    $arity = 0 if $ps =~ /"(lcVoid|UInt\d+|USize|Float(32)?)"/;
    $n =~ s/([a-z0-9])([A-Z])/$1_$2/g;
    $n =~ s/[^A-Za-z0-9_]/_/g;
    print "val ", lc $n, " : ", "Obj.t -> " x $arity, "Obj.t\n" }' \
  demo.lcnf > demo.mli

$ocamlopt -c demo.mli
$ocamlopt -c -O3 demo.lcnf
$ocamlopt -c -O3 main.ml
cc -O2 -I "$root/_build/default/runtime" -c lean_shim.c
$ocamlopt -o demo.exe stdlib.cmxa demo.cmx main.cmx lean_shim.o
./demo.exe
