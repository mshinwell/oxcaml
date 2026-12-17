Title: Tracking: enabling the CFG passes that are off by default

Several CFG passes are implemented but off by default (`driver/oxcaml_flags.ml`): `-cfg-block-layout`, `-cfg-merge-blocks`, `-cfg-value-propagation-float`, `-cfg-value-propagation-flow`, `-cfg-copy-propagation` and `-align-loops` (amd64 only). `-test-optimizations` turns some of them on for CI (`-cfg-merge-blocks`, `-cfg-value-propagation-flow`, `-align-loops`, plus SSA and register-allocation settings) but not `-cfg-block-layout`, `-cfg-copy-propagation` or `-cfg-value-propagation-float`, and is documented as not an optimisation level. There seems to be no issue that records, for each pass, whether it is meant to become the default, at which optimisation level, and what blocks it (known bugs, compile-time cost, code size, debug-info quality such as the backtrace changes from `-cfg-merge-blocks` noted in #8243). Would such a tracking issue be useful? The example below shows the kind of code that a layout pass should improve.

Reproduction, `repro.ml`:

```ocaml
let rec newton (f : float -> float) x n =
  if n = 0 then x
  else
    let y = f x in
    if Float.abs y < 1e-12 then x
    else if Float.is_nan y then raise Exit
    else newton f (x -. y *. 0.5) (n - 1)
```

`ocamlopt -O3 -S -c repro.ml`, arm64, loop body (identical with and without `-cfg-block-layout`):

```
L111:
	...
	blr	x2                ; f x
	...
	fcmp	d3, d2
	b.cs	L119              ; taken: not converged
	ldr	lr, [sp, #40]
	add	sp, sp, #48
	ret
L119:
	fcmp	d1, d1
	b.eq	L123              ; taken: not NaN
	(raise Exit)
L123:
	fmov	d2, #0.5000000
	fmsub	d0, d1, d2, d0
	...
	sub	x2, x2, #2
	subs	xzr, x2, #1
	b.ne	L111              ; taken: back edge
	b	L109
```

Expected: the two exits (`ret` and the raise) placed out of line, so that an iteration takes only the back edge (one taken branch instead of three). `-cfg-block-layout` does not change this function: ties between the two successors of a test are broken by the original order, which puts the loop exit first. Preferring the successor that stays in the loop would give the expected layout.

Impact: extra taken branches in every iteration of loops whose exits are tested in the body, which is the usual shape of loopified recursive functions; more generally, whatever the off-by-default passes would gain is not available without knowing about the flags.

---- not part of the issue ----

The original finding said "with block layout off, a simple float loop had five taken branches per iteration instead of one". Not reproduced in that form. Five small float loops were tried (for loop over a floatarray with a branch, dot product with bounds checks, tail-recursive loop with two branches, counting loop with two float tests, the Newton loop above) with the from-lcnf build: `-cfg-block-layout` changed the loop body only for the tail-recursive loop (moving the exit block) and the Newton loop. The Newton loop was then compiled with a build whose `backend/cfg/cfg_block_layout.ml` equals main as of 541d77df16c (worktree of PR 7885): there `-cfg-block-layout` changes nothing. The improvement (3 taken branches -> 1 on the Newton loop) appears only with the local, unpushed commits 622b93d3f8b "CFG block layout: prefer the successor that stays in the loop" and 4022d98d7c1 (format) on branch from-lcnf. So the five-to-one observation was very likely made with that modified pass. If that commit is to be proposed as a PR, the draft above should be rewritten around it (or the Newton example used as its test) rather than filed as is.
Also seen in these loops, already reported: float accumulators reboxed at every iteration (#8181), loop-invariant loads of unboxed floats in the body (#8175), the polling back edge's extra unconditional branch (#8177).

Searches (open and closed issues and PRs, oxcaml/oxcaml): "cfg-block-layout", "block layout default", "cfg-merge-blocks", "cfg-value-propagation", "cfg-copy-propagation", "align-loops", "enable by default cfg", "\"off by default\" cfg", "enable block layout", "test-optimizations", "turn on by default", "taken branches loop layout". No tracking issue found; the matches are issues that mention trying the flags (#8171-#8178, #8024) and the PRs that added or fixed them.

Related:
- PR #6918 "Add a static CFG block-layout pass (`-cfg-block-layout`)" (merged): introduced the pass (15% fewer intra-function unconditional jumps in ocamlopt.opt, +0.3% text); does not discuss enabling it.
- PR #8243 "Fix the experimental-optimizations CI leg and stop hiding unknown OCAMLPARAM keys" (merged): the CI leg had never enabled the bundle until then; notes the backtrace effects of `-cfg-merge-blocks`.
- PR #6682 "amd64: add -align-loops to 16-byte-align loop headers" (merged).
- PR #4879 "Extend CFG value propagation to float values" (merged); PR #5914 "Copy propagation for linscan and greedy allocators" (merged).
- Issue #8024 "`-use-ssa -cfg-block-layout`: SSA validator aborts with \"CFG comparison MISMATCH\" ..." (open): a known bug with the flag.
- Issue #8177 "A polling loop back edge runs an extra unconditional branch per iteration" (open): says `-cfg-block-layout` does not fix the poll layout either.
- PR #8736 "Make `Cfg_merge_blocks` independent of label numbering" (open).
