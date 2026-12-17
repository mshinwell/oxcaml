#!/usr/bin/env python3
"""Mutation testing of lean_array.ml / lean_sarray.ml against a checks program.

usage: mutants.py CHECKS.ml OUTDIR [SEEDS] [NAME...]
Each mutant is built in OUTDIR/<name> from a scratch copy of the runtime; the
worktree is never touched.
"""
import os, shutil, subprocess, sys

W = os.environ["WORKTREE"]
S = os.environ["SCRATCH"]
RT = W + "/lean/runtime"
BUILD = W + "/middle_end/flambda2/tests/lcnf/build_runtime.sh"

A, B = "lean_array.ml", "lean_sarray.ml"
MUTANTS = [
  ("set-logs-new-value", A,
   "set_immediate entries ((2 * position) + 1) old;",
   "set_immediate entries ((2 * position) + 1) value;"),
  ("replay-off-by-one", A,
   "    for n = log.length - 1 downto t.position do\n      let index : int = Obj.obj (field entries (2 * n)) in\n      if index < size then set_field",
   "    for n = log.length - 1 downto t.position + 1 do\n      let index : int = Obj.obj (field entries (2 * n)) in\n      if index < size then set_field"),
  ("limit-17", A, "let[@inline] limit ~size = size + 16",
   "let[@inline] limit ~size = size + 17"),
  ("no-write-barrier", A,
   "  if Obj.is_int old && Obj.is_int value\n  then set_immediate block index value\n  else set_field block index value",
   "  if Obj.is_int old || Obj.is_int value || true\n  then set_immediate block index value\n  else set_field block index value"),
  ("pop-leaves-element", A,
   "    record log position last old;\n    store buffer last ~old (unused ());\n",
   "    record log position last old;\n"),
  ("share-does-not-freeze", A,
   "      log.size <- -1;\n      if Obj.size log.entries > 0",
   "      if Obj.size log.entries > 0"),
  ("push-does-not-admit", A,
   "  then (\n    admit log value;\n    initialise log.buffer size value;",
   "  then (\n    initialise log.buffer size value;"),
  ("push-by-any-current", A,
   "  if may_update t && size < Obj.size log.buffer",
   "  if is_current t && size < Obj.size log.buffer"),
  ("swap-logs-wrong-element", A,
   "set_immediate entries ((2 * position) + 3) y;",
   "set_immediate entries ((2 * position) + 3) x;"),
  ("generalise-loses-last", A,
   "    copy_immediates ~source:buffer ~target:copy ~words:size;\n    log.buffer <- copy);",
   "    copy_immediates ~source:buffer ~target:copy\n      ~words:(Int.max 0 (size - 1));\n    log.buffer <- copy);"),
  ("renew-keeps-foreign-spare", A,
   "      if capacity = Obj.size buffer && may_update t",
   "      if capacity = Obj.size buffer"),
  ("detach-keeps-position", A,
   "  t.log <- log;\n  t.position <- 0\n\n(** The buffer of [t], which holds its elements. *)",
   "  t.log <- log\n\n(** The buffer of [t], which holds its elements. *)"),
  ("pop-does-not-restrict", A,
   "    log.length <- position + 1;\n    restrict log ~size:last;",
   "    log.length <- position + 1;"),
  ("slow-set-does-not-admit", A,
   "    let log = renew t ~capacity:t.size in\n    admit log value;\n    let buffer = log.buffer in",
   "    let log = renew t ~capacity:t.size in\n    let buffer = log.buffer in"),
  ("exchange-logs-one", A,
   "  record log position i x;\n  record log (position + 1) j y;",
   "  record log position i x;\n  record log (position + 1) j x;"),
  ("scalar-replay-unguarded", A,
   "      if index < size\n      then set_immediate copy index (field entries ((2 * n) + 1))",
   "      if index < size && n > t.position\n      then set_immediate copy index (field entries ((2 * n) + 1))"),
  ("sarray-overwrite-wrong-index", B,
   "          Array.unsafe_set log.indices (position + n) (pos + n)",
   "          Array.unsafe_set log.indices (position + n) (pos + n + 1)"),
  ("sarray-extend-loses-saved", B,
   "    B.blit log.saved 0 saved 0 length;\n", ""),
  ("sarray-push-by-any-current", B,
   "    if may_update t && size < B.length log.buffer",
   "    if is_current t && size < B.length log.buffer"),
  ("sarray-share-does-not-freeze", B,
   "        log.size <- -1;\n        if Array.length log.indices > 0",
   "        if Array.length log.indices > 0"),
  ("sarray-set-logs-new-value", B,
   "      Array.unsafe_set indices position index;\n      B.unsafe_set log.saved position (B.unsafe_get buffer index);\n      B.unsafe_set buffer index value;",
   "      Array.unsafe_set indices position index;\n      B.unsafe_set buffer index value;\n      B.unsafe_set log.saved position (B.unsafe_get buffer index);"),
  ("sarray-overwrite-grows-unlogged", B,
   "      let count = Int.max 0 (Int.min (pos + len) t.size - pos) in",
   "      let count = Int.max 0 (Int.min (pos + len) t.size - pos - 1) in"),
]


def run(cmd, **kw):
    return subprocess.run(cmd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                          text=True, **kw)


def main():
    checks, out = map(os.path.abspath, sys.argv[1:3])
    seeds = int(sys.argv[3]) if len(sys.argv) > 3 else 12
    names = sys.argv[4:]
    os.makedirs(out, exist_ok=True)
    survivors = []
    for name, file, old, new in MUTANTS:
        if names and name not in names:
            continue
        d = os.path.join(out, name)
        if os.path.exists(d):
            print("%-32s SKIP (directory exists)" % name, flush=True)
            continue
        src = os.path.join(d, "src")
        shutil.copytree(RT, src)
        path = os.path.join(src, file)
        text = open(path).read()
        if text.count(old) != 1:
            print("%-32s BAD PATTERN (%d matches)" % (name, text.count(old)),
                  flush=True)
            continue
        open(path, "w").write(text.replace(old, new))
        r = run(["bash", BUILD, W, os.path.join(d, "rt"), src])
        if r.returncode != 0:
            print("%-32s DOES NOT BUILD\n%s" % (name, r.stdout[-600:]),
                  flush=True)
            continue
        shutil.copy(checks, os.path.join(d, "checks.ml"))
        r = run([S + "/opt.sh", "-I", os.path.join(d, "rt"), "-O3", "-g",
                 "stdlib.cmxa", "unix.cmxa", "lean_runtime.cmxa", "checks.ml",
                 "-o", "checks.exe"], cwd=d)
        if r.returncode != 0:
            print("%-32s CHECKS DO NOT BUILD\n%s" % (name, r.stdout[-600:]),
                  flush=True)
            continue
        killed = None
        for seed in range(seeds):
            try:
                r = run(["./checks.exe", str(seed)], cwd=d, timeout=120)
            except subprocess.TimeoutExpired:
                killed = (seed, "timeout")
                break
            if r.returncode != 0:
                lines = r.stdout.strip().splitlines()
                killed = (seed, "exit %d: %s" % (r.returncode,
                                                 lines[-1] if lines else ""))
                break
        if killed:
            print("%-32s KILLED at seed %d (%s)" % (name, *killed), flush=True)
        else:
            print("%-32s SURVIVED %d seeds" % (name, seeds), flush=True)
            survivors.append(name)
    print("survivors:", survivors or "none")


main()
