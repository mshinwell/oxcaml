Title: `if b <> 0 then a / b` keeps the zero test and raise of the division

When an integer division is guarded by an explicit `b <> 0` (or `b = 0`) test, Flambda 2 still keeps the division's own `Division_by_zero` check: `b` is tested against zero twice and the raise stays in the code. The guard is a `Phys_equal Neq b 0` whose result is switched on, while the check inserted for the division is a separate `Tagged_immediate<> b 0`; the outcome of the first is not used to decide the second. Writing the guard as `match b with 0 -> ... | _ -> a / b` (a switch on `b` itself) does remove the check.

Reproduction, `repro.ml`:

```ocaml
let div (a : int) (b : int) = if b <> 0 then a / b else 0
```

`ocamlopt -O3 -S -c repro.ml`, arm64:

```
_camlRepro__div_0_1_code:
	subs	xzr, x1, #1
	b.eq	L114              ; b = 0 -> return 0
	subs	xzr, x1, #1       ; b tested again
	b.eq	L111              ; -> raise Division_by_zero
	sbfm	x1, x1, #1, #63
	sbfm	x0, x0, #1, #63
	sdiv	x0, x0, x1
	orr	x1, xzr, #1
	add	x0, x1, x0, lsl #1
	ret
L111:
	adrp	x0, _caml_exn_Division_by_zero@GOTPAGE
	ldr	x0, [x0, _caml_exn_Division_by_zero@GOTPAGEOFF]
	...
	br	x16
L114:
	orr	x0, xzr, #1
	ret
```

`-dflambda` shows the two tests:

```
prim/25N = ((Phys_equal Neq) b/20UV 0)
(switch prim/25N | 0 ↦ return k15 0 | 1 ↦ goto k20)
k20:
  prim/28N = ((Tagged_immediate<> b/20UV 0))
  (switch prim/28N | 0 likelihood(cold) ↦ goto k22 | 1 ↦ goto k23)
```

Expected: the second test and the raise block are removed, as they are for `match b with 0 -> 0 | _ -> a / b`, since in the `then` branch `b <> 0` is already known.

Impact: one compare-and-branch per guarded division and a dead raise block. The pattern is the usual way of writing a total division and is common in generated code.

---- not part of the issue ----

Reproduced with a compiler built from main as of 541d77df16c (2026-12-16) plus local changes that do not touch Flambda 2 or the backend selection.
Variants checked: `if b = 0 then 0 else a / b` also keeps the check; `match b with 0 -> 0 | _ -> a / b` does not; `if b > 0 then a / b` keeps it (would need range information, not claimed).

Searches (open and closed issues and PRs, oxcaml/oxcaml):
- `gh search issues/prs --repo oxcaml/oxcaml` for "division by zero", "Division_by_zero", "divide by zero check", "zero test division", "redundant division check".
- `gh issue list / gh pr list --search "... in:title,body" --state all` for "disequality", "zero check division flambda", "integer division check", "Div zero check", "negative information flambda2", "comparison result propagate".
- Scanned the titles of the 150 most recent issues.
- `git grep Division_by_zero` in testsuite/tests/codegen, testsuite/tests/flambda2, oxcaml/tests: only expected-assembly tests of plain divisions.

Related, but different:
- PR #7669 "Stop generating redundant Craise for division by zero" (merged): about Cmm seeing a division by the constant 0 in classic mode, not about a guarded division.
- Issue #8182 "Condition re-tested after the join of an inlined check" (open): also a test whose outcome is already known, but there the knowledge is lost at a join of an inlined function; here there is no join, the two tests are different primitives on the same variable.
