# Lean to OxCaml via Flambda 2: notes

Background notes kept for later. See `LEAN-LCNF-PLAN.md` for the plan itself.

## In-place updates

### How Lean does it

Lean never knows statically that a value is unique. Uniqueness is decided at
run time: `lean_is_exclusive` is "reference count equals 1". The compiler only
knows where a value is dead and which arguments a function consumes.

- **Arrays and similar library types.** The check is inside the runtime
  functions. `lean_array_fset`, `lean_array_push`, `lean_array_pop`, etc. start
  with `lean_ensure_exclusive_array`: mutate in place if the count is 1, copy
  otherwise. Compiled code does nothing special for these calls.
- **Constructor cells.** `insertResetReuse` ("Counting Immutable Beans") pairs
  a point where a matched-on value is dead with a later allocation of the same
  size, as `reset x` / `reuse`. `expandResetReuse` turns that into a branch on
  `isShared x`.

What Lean can tell us statically:

- last uses of every variable (the reference-counting pass);
- owned versus borrowed parameters (`inferBorrow`; stored in signatures, and
  already read by the exporter);
- reuse candidates (the `reset`/`reuse` pairs).

What it cannot tell us: that no other reference to a value exists. It never
computes that, because the count makes it unnecessary.

Recent Lean has a debugging "linear mark" on arrays (`lean_array_mark_linear`)
which panics if a marked array is copied. That is a run-time assertion, but it
is a ready-made oracle for testing whatever scheme is chosen here.

### Consequences for OxCaml

- Constructor reuse is not worth reproducing: it is an allocator optimisation,
  and a generational collector handles the garbage cheaply.
- Arrays are the problem: without a count, `Array.set` and `push` copy every
  time, and linear loops become quadratic.

Options for arrays:

1. A static uniqueness analysis (see below).
2. Persistent arrays with rerooting: linear use is O(1) with no analysis, at
   the cost of an indirection on every access.
3. A real reference count on arrays only, maintained using Lean's `inc`/`dec`
   placement (code taken after `explicitRC` for array-typed values). Exactly
   Lean's behaviour, but unsound if OxCaml code copies such a pointer.

### Whole-program analysis (LTO)

An in-place update of `a` is safe when no other live reference to the object
exists. That is three questions:

1. Is this the last use of `a`? Local and flow-sensitive; Lean computes it and
   it is easy to recompute on Flambda.
2. Is the object reachable from the heap (stored in a block, closure or
   global)? A points-to question, which the reaper answers.
3. Does a caller further up the stack still hold it? Answered by the
   owned/borrowed discipline, provided every caller is checked.

A per-unit analysis fails on 2 and 3 for anything exported. The closed-world
LTO solve (oxcaml#7156, #7144, #7268) removes that, including for OxCaml
clients holding Lean arrays. Calling-convention changes at solve time (#7142)
suggest compiling "may update in place" and "must copy" variants and choosing
per call site. The reaper escape analysis (#8307) is the closest existing
query over the same points-to tables.

Limits:

- Points-to is flow-insensitive and merges all objects of an allocation site.
  The usable rule is conservative: objects of this site are never stored
  anywhere, and every use is a borrow or a last-use hand-over.
- Arrays held inside other data (a structure field, hash map buckets, a state
  record in a monad) count as reachable from the heap. Simplify removes some
  containers by unboxing; the rest need field-sensitive uniqueness of the
  container too.
- A fallback (copying or persistent arrays) is always needed, and builds
  without LTO must be correct, so copying is the baseline.
- When the proof fails a linear loop silently becomes quadratic.

Suggested shape: translate array updates as copying calls; add a reaper
uniqueness query; rewrite proven calls to in-place variants. Lean's ownership
flags are then only a hint.

Open question, measurable before building anything: what fraction of array
updates in realistic Lean code the conservative rule would prove. Instrument
Lean's runtime to log, per update, whether it was in place and whether the
array had ever been stored in an object.

## What was implemented for arrays (2026-12-15)

Measured first: with copying on every update, a sieve up to 80,000 took 35s
and 40,000 pushes took 2.2s, both clearly quadratic.

`lean_runtime/lean_array.ml` now does neither reference counting
nor static analysis:

- An array is a record with a buffer. An update writes into the buffer and
  returns a new record owning it; the old record becomes "the new one, except
  for this element" (or "one shorter", "one longer").
- Using an old record again gives it a buffer of its own, by copying the
  newest one and undoing the differences. This is where Lean would have
  copied at the update, because the array was shared.
- Every `size + 16` in-place updates the buffer is copied anyway, so an old
  array that stays alive but is never used holds on to a bounded chain.

Linear use is never copied; non-linear use is copied about as often as in
Lean, at a different moment. The costs are an indirection and a tag check per
access, two small allocations per update, and, for use from several domains, a
visit at task creation that marks each reachable array as shared (an update
of a shared array copies).

After: sieve up to 10^7 in 1.5s, 10^7 pushes in 0.7s. The `Sharedarrays` test
reads every version of arrays updated non-linearly and agrees with Lean.

This removes the asymptotic problem without any analysis, so the LTO
uniqueness query above is now an optimisation (drop the record and the
allocations for arrays proved unique) and not a requirement.

## Simplifying the exporter: export earlier, lower in OxCaml (for later)

The exporter takes code at the end of Lean's mono phase and then runs Lean's
own `toImpure` and `explicitBoxing` passes on it, outside their normal
pipeline. That is the fragile part: the three exporter bugs so far were
variable identifiers clashing with those made by the passes, borrow flags
disagreeing with stored signatures (so different `_boxed` versions were
expected), and the cache of auxiliary declarations being shared across
modules.

Lean does not save the lowered code of imported modules (only signatures), so
reading Lean's final IR instead is not possible.

The alternative is to export the typed mono code as it is stored, and do the
lowering in the translator: types to kinds, constructor layouts, projections,
boxing and unboxing at mismatches. The exporter becomes a plain serialiser,
and representation choices all live in OxCaml. The cost is reimplementing
what `ToImpure.lean`, `ToImpureType.lean` and `ExplicitBoxing.lean` do (about
1,100 lines of Lean) and keeping it in step with Lean.

Deferred until it is known how often the pass workarounds break across Lean
versions. Longer term an official, stable dump of the compiler's IR from Lean
itself would be better than either.

## Functional arrays: survey (2026-12-16)

A literature survey, to inform the array decision. Citations marked (?) were
not checked.

- **What we have** is Baker's shallow binding ("Shallow binding makes
  functional arrays fast", 1991), as in Conchon and Filliâtre's persistent
  arrays (ML Workshop 2007); copying an old version instead of rerooting is
  their semi-persistence (ESOP 2008). Haskell's `DiffArray` was the same
  idea with a lock per operation, and was abandoned as too slow: the
  per-operation indirection and synchronisation cost more than the
  asymptotics saved.
- **Fully persistent arrays with better bounds** (Dietz 1989; Chuang 1992;
  O'Neill and Burton 1997; fat nodes, Driscoll et al. 1989) improve access
  to old versions, which Lean code rarely does, and keep the indirection.
  Kumar, Blelloch and Harper, "Parallel functional arrays" (POPL 2017), is
  the one to borrow from for sharing between domains: version stamps
  instead of diff chains, wait-free reads of the newest version.
- **Tree vectors** (Clojure and Scala tries, RRB vectors, random-access
  lists, finger trees) pay several dependent loads per read and a path copy
  per update. Far from flat arrays for linear code.
- **Static approaches**: uniqueness and linear types (Clean, Linear
  Haskell, Futhark) need the programmer's cooperation; update analyses
  (Hudak and Bloss 1985; Sastry, Clinger and Ariola 1993; Wand and Clinger
  1998/2001; Shankar 2001, for a collected runtime; Dimoulas and Wand 2009)
  report proofs and small benchmarks, not coverage of large programs.
  Futhark's authors found uniqueness fragile with higher-order code.
- **One-bit reference counts** (Wise and Friedman 1977): a sticky
  "possibly shared" bit, set where Lean's reference-counting pass would
  emit `inc` and never cleared.

Assessment:

1. *A flat array with a compiler-maintained sticky shared bit* is the best
   fit. Reads are flat; a linear update is a flag test and a store; a
   shared array is copied once per sharing episode (Lean's count can drop
   back to one, the bit cannot). The mark points come from Lean's borrow
   inference and `inc` placement. The bit only goes from clear to set, so
   no atomic operation is needed, and marking at task creation stays as
   now. The pitfall: a field moved out of a unique, dying parent must not
   be marked, or `{ s with arr := s.arr.push x }` goes quadratic; so
   parents holding arrays need the bit too. A cheap pre-check: count, in
   Lean's own runtime, the updates in place on objects whose count was
   once above one; that is what the bit would lose.
2. *Static uniqueness analysis* as an accelerator on top (removing marks
   and tests in hot loops), not as the foundation. OxCaml's `unique` mode
   could check what the analysis claims.
3. *If the versioned scheme stays*: an update that the compiler knows
   kills the old handle can mutate it in place (no allocation); the old
   handle can become the diff node (one allocation, not two); the buffer
   load can be hoisted out of loops; unboxed element layouts avoid the
   write barrier.

## Candidate programs (2026-12-16)

Existing Lean programs to try, from a search of GitHub; none has been run.
Best first. All need the Lean version brought up to date unless noted.

| Program | What | Timing | Notes |
|---|---|---|---|
| digama0/mm-lean4 | Metamath verifier, 4 files | `set.mm`, about 10s under Lean | no licence file |
| pandaman64/lean-regex | verified regex engine | `regex/scripts/Bench.lean` on committed texts | current Lean; Apache 2.0 |
| bergmannjg/regex | PCRE-style regex engine | `Benchmark.lean` | needs Batteries and four small libraries; MIT |
| Lean's `Std` LRAT checker | proof checker for SAT | SAT-competition proofs | needs a 50-line driver |
| lean4 `tests/bench` beyond `compile_bench` | `rbmap*`, `states35`, `mergeSort`, `qsort` | inputs generated | twins in other languages there |
| gdncc/Cryptography | SHA-3 in Lean | its `perftest` | MIT |
| cedar-policy/cedar-spec (`cedar-lean`) | Cedar policy evaluator and validator | unit tests on committed data | large, mostly proofs; Batteries |
| zxygentoo/mal-lean4 | Lisp interpreter | mal's `perf*.mal` | MPL 2.0 |
| ngrislain/lean-adventofcode-2025 | Advent of Code | inputs committed | small |
| kim-em/lean-zip | verified DEFLATE | lean-zip-benchmark, Canterbury corpus | C externs with Lean bodies to strip; three IO primitives to supply |

Unsuitable: digama0/lean4lean (loads `.olean` files); anything needing
Mathlib (talos, c0deine, Saturn); programs with C bindings (LeanBoy,
Blake3.lean). No Lean versions of the Benchmarks Game programs were found.

