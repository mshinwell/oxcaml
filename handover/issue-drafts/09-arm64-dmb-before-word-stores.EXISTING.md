Finding 9: arm64 emits `dmb ishld` before every non-initialising word store, including stores of immediates (`Word_int`); an `int array` store loop is much slower than a `floatarray` one.

Already covered. No new draft.

Still reproduces (main as of 541d77df16c, `-O3`, arm64):

```ocaml
let si (a : int array) i = Array.unsafe_set a i 0
let sf (a : floatarray) i = Float.Array.unsafe_set a i 0.
let sr (r : int ref) = r := 0
```

```
_camlRepro__si_0_3_code:              _camlRepro__sf_1_4_code:
	add	x0, x0, x1, lsl #2            	add	x0, x0, x1, lsl #2
	orr	x1, xzr, #1                   	fmov	d0, xzr
	dmb	ishld                         	str	d0, [x0, #-4]
	str	x1, [x0, #-4]
```

(`sr` likewise has `dmb ishld` before its `str`.) Source: backend/arm64/emit.ml, `Lop (Store (size, addr, assignment))`, `if assignment then A.ins0 (DMB ISHLD)` for `Word_int | Word_static_block | Word_code_pointer | Word_out_of_heap_data_pointer | Word_val`; `Double` and narrower stores get no barrier (the comment there says they do not follow the memory model).

Existing items (oxcaml/oxcaml):
- PR #6443 "[arm64] generate \"store-release\" instead of \"memory barrier + store\"" (closed, superseded by #6538).
- PR #6538 "[arm64] generate `stlr` instead of `dmb ishld; str`" (closed 2026-11-19, superseded by #7790). Replaces `dmb ishld; str` by `stlr` for aligned word stores, and a plain `str` for raw 64-bit data (`Sixtyfour` chunk); reports fannkuchredux 80.8 s -> 20.5 s on NVIDIA Vera.
- PR #7790 "Draft PR for #6538 ([arm64] generate `stlr` instead of `dmb ishld; str`)" (open, draft, rebased on main, last activity 2026-12-16). Its latest comment (2026-12-16) gives an `int array` store loop on Apple silicon showing `dmb ishld` before the store and notes that upstream 5.4.1 emits `stlr` there.
- PR #8187 "testsuite: check arm64 non-value 64-bit stores emit no barrier" (open): test on top of #7790.
- PR #8205 "arm64: address store-release review nits" (open): review follow-ups for #7790.
- PR #8033 "Refactor ARM64 architecture extensions" and PR #8035 "Detect ARM64 architecture extensions in the runtime" (open): prerequisites split out of #7790 (for `-flrcpc2`/`stlur`).
- PR #6539 "[arm64] runtime: skip the atomic-RMW fences when the RMW runs as an LSE atomic" (closed): runtime-side companion, not about stores.
- PR #7048 "Add acquire/release atomic load and store primitives" (open): related memory-model work, not this barrier.
No issue (as opposed to PR) tracks the barrier.

What this finding adds, if anything (could go as a comment on #7790 if wanted):
- The barrier is also emitted for stores whose value is statically an immediate (`Word_int`, e.g. `int array`, `int ref`). This is not an argument to drop the barrier for them: the multicore memory model needs load-to-store ordering for every non-atomic mutable store, whatever is stored, so the right fix for immediates is the same `stlr` as in #7790, not a special case.
- The measured cost (from the original profiling; not re-measured here, to keep the machine quiet): about 0.5 ns per store, and an `int array` store loop about 15 times slower than the same loop on a `floatarray` (which gets no barrier because `Double` stores are outside the model). The #7790 comment shows the instruction sequence but no figure for Apple silicon; #6538 has figures for Vera only.

Searches: `gh search prs/issues --repo oxcaml/oxcaml` and `gh issue list`/`gh pr list --search "... in:title,body" --state all` for "dmb", "dmb ishld", "ishld", "barrier arm64 store", "memory barrier assignment", "stlr", "store-release", "load buffering", "memory model barrier", "fence store arm64".
