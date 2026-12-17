# Handover: OxCaml backend for Lean

State on 2026-12-17. Read `LEAN-LCNF-PLAN.md` (this branch) for the design,
measurements, open findings (section 4.8), decisions (4.9) and suggested
order (6). This file only says where things are.

## Branches

| Branch | What |
|---|---|
| `oxcaml/mshinwell/from-lcnf` | PR oxcaml/oxcaml#8765, all verified work |
| `origin/from-lcnf-plan` (fork) | plan, notes and this file; never merged |
| `origin/from-lcnf-wip` (fork) | one commit of interrupted, unverified work on top of the PR head of the time: array rollover capacity cap and `ByteArray.shrink` (findings F2, F3 of the array review), and elan pinned to a release in CI. Finish, test and cherry-pick, or drop |

Base of the PR for review purposes: 541d77df16c (the last merge of
`main`).

## Verifying

- `make -s install`, then
  `make runtest-lean LEAN=<lean> LEAN_SOURCES=<lean4 checkout> LEAN_TESTS_DIR=<dir>`.
  The Lean toolchain is pinned in `lean/tools/lean-toolchain`
  (nightly-2026-12-14); `LEAN_SOURCES` is a checkout of Lean at that
  nightly, for its compile and benchmark suites.
- CI job `multidomain lean (x86_64-linux)` runs the same.
- Expected today: all differential tests, stress runs and driver checks
  pass; Lean's compile suite 101 passed / 24 skipped / 0 failed; 675 of 675
  extern signatures.

## Reviews done on 2026-12-17

Four reviews (arrays; rest of the runtime; exporter, reader and
translator; driver, build, tests, docs and the block-layout change). Their
findings are summarised in plan section 4.8 with priorities; the confirmed
semantic differences are in `LEAN-SEMANTIC-DIFFERENCES.md`. Fixed so far:
the test scripts' false-pass hazards, hygienic closed terms and boxed
constants in the exporter, platform detection, string comparisons and two
small runtime races. Everything else in 4.8 is open.

The array reviewer's unmerged work is in `handover/array-review/`:
`array_checks.ml` (a model-based checker of every kept version after every
step, with white-box invariants; to be merged into
`middle_end/flambda2/tests/lcnf/runtime_checks.ml`; it passed on two seeds
only), `mutants.py` (22 mutants of `lean_array.ml`/`lean_sarray.ml`; set
`WORKTREE` and `SCRATCH`), and reproductions of the rollover-capacity cost
(`rollover_capacity_repro.ml`) and of arrays copied through shared
references (`shared_ref_repro.ml`). The differential Lean tests it planned
are listed in plan 4.8 item 6.

## Not posted, for the owner

- Draft GitHub issues for missed optimisations found on the way, one file
  each in `handover/issue-drafts/` with `INDEX.md` (title on the first
  line; searches and related issues below the marker line). Not posted:
  the owner edits them first.
- Benchmark comparison against Lean native: `handover/benchmarks/` (the
  script needs `WORKTREE`, `LEAN_TOOLCHAIN`, `LEAN_SOURCES`; results of
  2026-12-17 beside it).
- Do not reply to the comment on the PR about leanprover/lean4#13383: the
  owner will. Its effect is measured in plan section 3.

## Conventions the owner asked for

New commits on the PR, pushed normally (never force-push it); one logical
change per commit; `make -s fmt`; lines of at most 80 columns; MIT headers
naming Jane Street on new files of our own, Apache 2.0 on files derived
from Lean; "OxCaml", not "OCaml"; shell scripts `set -eu -o pipefail`; no
local paths or machine details in commits, PR text or committed files;
nothing reported upstream to Lean.
