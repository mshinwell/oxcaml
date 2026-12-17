#!/bin/bash
# Times each of Lean's benchmark programs built by OxCaml and by Lean natively.
set -eu -o pipefail
W=${WORKTREE:?}
T=${LEAN_TOOLCHAIN:?}
sources=${LEAN_SOURCES:?}/tests/compile_bench
work=$1
runs=${RUNS:-3}
mkdir -p "$work"
cd "$work"
ulimit -s "$(ulimit -H -s)" 2> /dev/null || true
export OCAMLRUNPARAM=Xmain_stack_size=2000000000
export LEAN_STACK_SIZE_KB=4194304
skipped=" identifier_completion ilean_roundtrip incr_header_load \
incr_header_save parser server_startup watchdogRss \
workspaceSymbolsNewRanges "
arguments() {
  if [ -f "$sources/$1.lean.init.sh" ]; then
    sed -n 's/^ *TEST_ARGS=( *\(.*[^ ]\) *)$/\1/p' "$sources/$1.lean.init.sh" \
      | tail -n 1
  fi
}
best() {
  # best wall time in ms of $runs runs of "$@"; output of the last in $out
  perl -MTime::HiRes=time -e '
    my ($runs, $out, @cmd) = @ARGV; my $best = -1;
    for (1..$runs) {
      my $s = time;
      my $pid = fork;
      if (!$pid) { open STDIN, "<", "/dev/null"; open STDOUT, ">", $out;
                   open STDERR, ">", "$out.err"; alarm 600; exec @cmd or exit 127 }
      waitpid $pid, 0; my $st = $?;
      my $t = (time - $s) * 1000;
      if ($st != 0) { print "FAIL($st)"; exit 0 }
      $best = $t if $best < 0 || $t < $best;
    }
    printf "%.0f", $best' "$runs" "$@"
}
printf "%-28s %10s %10s %7s %s\n" benchmark oxcaml native ratio output
for file in "$sources"/*.lean; do
  name=$(basename "$file" .lean)
  case $skipped in *" $name "*) continue ;; esac
  module=Bench_$(echo "$name" | tr '.-' '__')
  cp "$sources/$name.lean" "$module.lean"
  for f in "$sources/$name"[!.]* "$sources/$name.lean".*; do
    case $f in
      *.init.sh | *.out.expected | *.lean) ;;
      *) if [ -f "$f" ]; then cp "$f" .; fi ;;
    esac
  done
  args=$(arguments "$name")
  ox=-; nat=-
  if "$W/_install/bin/ocamlopt" -I +unix -I +lean_runtime -O3 -I _lean \
       -lean "$T/bin/lean" "$module.lean" -o "$module.exe" \
       > "$module.ox.log" 2>&1; then
    ox=$(best "$module.ox.out" "./$module.exe" $args)
  else ox=NOBUILD; fi
  if "$T/bin/lean" -o "$module.olean" -c "$module.c" "$module.lean" \
       > "$module.nat.log" 2>&1 \
     && /usr/bin/cc -O3 -DNDEBUG -I "$T/include" "$module.c" -L "$T/lib/lean" \
       -lInit_shared -lleanshared_3 -lleanshared_2 -lleanshared_1 -lleanshared \
       -Wl,-rpath,"$T/lib/lean" -Wl,-rpath,"$T/lib" -o "$module.native" \
       >> "$module.nat.log" 2>&1; then
    nat=$(best "$module.nat.out" "./$module.native" $args)
  else nat=NOBUILD; fi
  same=differs
  if sed 's/^\(measurement: [^ ]*\) .*/\1 .../' "$module.ox.out" 2>/dev/null \
       | cmp -s - <(sed 's/^\(measurement: [^ ]*\) .*/\1 .../' "$module.nat.out" 2>/dev/null); then same=same; fi
  ratio=$(perl -e 'my ($a,$b)=@ARGV; print(($a=~/^\d+$/ && $b=~/^\d+$/ && $b>0) ? sprintf("%.2f",$a/$b) : "-")' "$ox" "$nat")
  printf "%-28s %10s %10s %7s %s\n" "$name" "$ox" "$nat" "$ratio" "$same"
done
