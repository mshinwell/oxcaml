Title: `max 0 (Obj.obj x : int)` calls `caml_greaterequal`

`Stdlib.max` applied at type `int` is specialised to an integer comparison once inlined, but not when its argument comes from `Obj.obj` (or `Obj.magic`), even when the result is annotated as `int` and `x` has been tested with `Obj.is_int`. The comparison stays polymorphic and becomes a call to `caml_greaterequal` through `caml_c_call`. `%obj_magic` is translated to an `Opaque_identity` on purpose (#862, #3044), and the subkind derived from the result type (`int`, i.e. a tagged immediate) is dropped there (`Lambda_to_flambda_primitives.opaque` keeps only `K.With_subkind.kind`), so after inlining `max` Flambda 2 does not know the argument is an immediate.

Reproduction, `repro.ml`:

```ocaml
let f (x : Obj.t) = if Obj.is_int x then max 0 (Obj.obj x : int) else 0
let g (x : int) = max 0 x
```

`ocamlopt -O3 -S -c repro.ml`, arm64:

```
_camlRepro__f_0_2_code:
	orr	x1, xzr, x0
	tbz	x1, #0, L111
	sub	sp, sp, #16
	str	lr, [sp, #8]
	orr	x0, xzr, #1
	str	x1, [sp, #0]
	adrp	x8, _caml_greaterequal@GOTPAGE
	ldr	x8, [x8, _caml_greaterequal@GOTPAGEOFF]
	bl	_caml_c_call
	...
_camlRepro__g_1_3_code:
	subs	xzr, x0, #1
	b.gt	L121
	orr	x0, xzr, #1
	ret
L121:
	ret
```

Expected: `f` compiles like `g`. Two possible routes: keep the subkind given by the type at which `%obj_magic` is used on the result of the `Opaque_identity`, or let the `Obj.is_int x` test (on the argument of the opaque identity) mark the result as an immediate. Is either acceptable, given the reasons for which `%obj_magic` was made opaque?

Impact: a C call (with its stack switch) instead of a compare and branch. It affects code that keeps values as `Obj.t` and casts them back, as runtime-like libraries and generated code do. Workaround: use an `external ... = "%identity"` cast instead of `Obj.obj`.

---- not part of the issue ----

Reproduced with a compiler built from main as of 541d77df16c (2026-12-16) plus local changes outside these files. Variants checked (all at -O3): without the `Obj.is_int` test, same call; `let y : int = Obj.obj x in max 0 y`, same call; `let y : int = Obj.obj x in if 0 >= y then 0 else y` is specialised (the comparison is typed at `int` directly); `match (l : int list) with y :: _ -> max 0 y` is specialised.
Code: middle_end/flambda2/from_lambda/lambda_to_flambda_primitives.ml, `opaque` (`let kind = K.With_subkind.kind kind`) and the `Pobj_magic` case.
This finding has the same cause as draft 08 (`Obj.repr 0` across modules); they could be filed together.

Searches (open and closed issues and PRs, oxcaml/oxcaml): "caml_greaterequal", "polymorphic comparison specialise", "Obj.obj comparison", "obj_magic", "Obj.repr", "Obj.magic flambda", "is_int refine".

Related:
- PR #862 "Add opaqueness to Obj.magic under Flambda 2" (merged): the reason for the opacity (avoid `Invalid` from type confusion); says it "doesn't seem like it should de-optimize, since the argument is likely to be unknown". Here the argument is unknown but the result type is known.
- PR #3044 "%identity-related changes" (merged): made `Obj.repr`/`Obj.obj` use `%obj_magic`.
- Issue #1805 "%obj_magic primitive and other minor changes to Obj for flambda2" (open, no body).
- PR #7798 "Int compare externals" (open): about `Int_replace_polymorphic_compare` aliases in the compiler sources, not this.
