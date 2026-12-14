#!/bin/sh
# Compiles each Lean test module with OxCaml and compares what it computes
# with what Lean itself computes.
#
# Each test is a Lean module defining [results : List String].
#
# Usage: run.sh LEAN_BIN_DIR OXCAML_ROOT WORK_DIR [TEST...]
# (after "make boot-compiler" in OXCAML_ROOT; WORK_DIR should be empty or
# absent; TEST is a module name such as Data, defaulting to all of them)
#
# Set LCNF_EXPORT to use a different exporter script.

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

cp "$root"/otherlibs/lean_runtime/*.ml .
for f in lean_nat.ml lean_runtime.ml; do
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
    if [ ! -f "$unit.mli" ]; then
      # An exporter that does not write interfaces: every root is a field.
      perl -ne 'if (/^\(decl "([^"]+)" root /) {
          my $n = $1;
          $n =~ s/([a-z0-9])([A-Z])/$1_$2/g;
          $n =~ s/[^A-Za-z0-9_]/_/g;
          print "val ", lc $n, " : Obj.t\n" }' "$unit.lcnf" > "$unit.mli"
    fi
    echo "let () = List.iter print_endline (Obj.magic $test.results)" \
      > "${unit}_main.ml"
    $ocamlopt -c "$unit.mli"
    $ocamlopt -c -O3 -dflambda-invariants -flambda2-kind-checks "$unit.lcnf" \
      2> "$unit.lcnf.log"
    $ocamlopt -c "${unit}_main.ml"
    $ocamlopt -o "$unit.exe" stdlib.cmxa lean_nat.cmx lean_runtime.cmx "$unit.cmx" \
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
