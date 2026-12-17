Title: Question: should `Obj.repr` of an immediate constant stay opaque across modules?

`Obj.repr`, `Obj.obj` and `Obj.magic` are `%obj_magic`, which Flambda 2 translates to an `Opaque_identity` (middle-end only), so that type confusion through `Obj.magic` cannot turn into `Invalid` code (#862, #3044). A consequence is that a toplevel constant built with `Obj.repr` is unknown to Flambda 2: `let zero = Obj.repr 0` is exported without a type, and every use in another module loads it from the module block. The same constant defined with an `external ... = "%identity"` cast is propagated as `0`. Is this intended, and if so is `%identity` the recommended way to build such constants?

Reproduction, `a.ml`:

```ocaml
let zero = Obj.repr 0
let zero_int = 0
```

`b.ml`:

```ocaml
let f () = A.zero
let g () = A.zero_int
```

`ocamlopt -O3 -S -c a.ml b.ml`, arm64, `b.s`:

```
_camlB__f_0_2_code:
	adrp	x0, _camlA@GOTPAGE
	ldr	x0, [x0, _camlA@GOTPAGEOFF]
	ldr	x0, [x0, #0]
	ret
_camlB__g_1_3_code:
	orr	x0, xzr, #1
	ret
```

With `external of_small : int -> Obj.t = "%identity"` and `let zero = of_small 0` in `a.ml`, `f` also compiles to `orr x0, xzr, #1; ret`.

In `a.s` the field is filled at module initialisation with `caml_initialize`, as for any value not known statically.

If the opacity is wanted in general, a possible refinement: when the argument of `%obj_magic` is a constant immediate, the result could be that constant at least when the result type is `Obj.t` (as for `Obj.repr`), which is less likely to lead to the type confusions the opacity guards against. That would cover the common "sentinel" pattern (`let none = Obj.repr 0`).

Impact: a load (two with the GOT) instead of an immediate at each use, and lost folding of tests against the constant, e.g. `if x == A.zero`. Found while compiling code generated from Lean, whose runtime represents scalars as `Obj.t`.

---- not part of the issue ----

Reproduced with a compiler built from main as of 541d77df16c (2026-12-16) plus local changes outside Flambda 2. The original two-file example used `%identity` (not `%obj_magic`); with `%identity` the constant is propagated, so the finding only holds for `Obj.repr`/`Obj.magic`. Phrased as a question because the opacity is deliberate (PR #862 description: "This doesn't seem like it should de-optimize, since the argument is likely to be unknown").
The static data of the module block holds `.8byte 1` for the field before initialisation; that looks like the usual placeholder for a field filled at run time, not a redundant store, so it is not reported.
Same cause as draft 04 (`max 0 (Obj.obj x : int)`); they could be merged.

Searches (open and closed issues and PRs, oxcaml/oxcaml): "obj_magic", "Obj.repr", "Obj.magic flambda" (`gh issue list`/`gh pr list --search "... in:title,body" --state all`). `git grep "Obj.repr 0"` in testsuite/tests/flambda* and oxcaml/tests: nothing.

Related:
- PR #862 "Add opaqueness to Obj.magic under Flambda 2" (merged): introduced the opacity.
- PR #3044 "%identity-related changes" (merged): `Obj.repr`/`Obj.obj` switched from `%identity` to `%obj_magic`.
- Issue #1805 "%obj_magic primitive and other minor changes to Obj for flambda2" (open, empty body).
- PR #3619 "Recognize %identity and %obj_magic as nonexpansive" (merged): typing only.
