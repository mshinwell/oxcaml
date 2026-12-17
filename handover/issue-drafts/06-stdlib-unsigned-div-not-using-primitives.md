Title: `Int64.unsigned_div`/`unsigned_rem`/`unsigned_compare` do not use the unsigned primitives

`Int64.unsigned_div`, `unsigned_rem` and `unsigned_compare` (and the same functions in `Int32`, `Nativeint` and `Stdlib_stable.Int`) are still implemented in the stdlib with signed operations: a signed division of `n lsr 1` with a correction step, and comparisons after subtracting `min_int`. The compiler has had `%int64_unsigned_div`, `%int64_unsigned_mod`, `%int64_unsigned_compare`, `%int64_unsigned_lessthan`, ... since #4936, which compile to `udiv`, `udiv`+`msub` and unsigned condition codes. #4936 deliberately left these modules alone until the primitives were shown to match the existing functions; `testsuite/tests/basic/division_by_constant.ml` carries a `CR-someday` to the same effect.

Reproduction, `repro.ml`:

```ocaml
external udiv : int64 -> int64 -> int64 = "%int64_unsigned_div"
let stdlib_div a b = Int64.unsigned_div a b
let prim_div a b = udiv a b
```

`ocamlopt -O3 -S -c repro.ml`, arm64. `stdlib_div` (box allocation elided):

```
	ldr	x1, [x1, #8]
	subs	xzr, x1, #0
	b.ge	L114
	orr	x2, xzr, #-9223372036854775808
	sub	x1, x1, x2
	orr	x2, xzr, #-9223372036854775808
	ldr	x0, [x0, #8]
	sub	x0, x0, x2
	subs	xzr, x0, x1
	b.ge	L111
	(return 0L)
L111:
	(return 1L)
L114:
	ldr	x0, [x0, #8]
	subs	xzr, x1, #0
	b.eq	L133             ; Division_by_zero
	ubfm	x2, x0, #1, #63
	sdiv	x2, x2, x1
	ubfm	x2, x2, #63, #62
	orr	x3, xzr, #-9223372036854775808
	sub	x3, x1, x3
	orr	x4, xzr, #-9223372036854775808
	msub	x0, x2, x1, x0
	sub	x0, x0, x4
	subs	xzr, x0, x3
	b.ge	L128
	(box x2)
L128:
	(box x2 + 1)
```

`prim_div`:

```
	ldr	x1, [x1, #8]
	subs	xzr, x1, #0
	b.eq	L110             ; Division_by_zero
	ldr	x2, [x2, #8]
	udiv	x1, x2, x1
	(box x1)
```

`Int64.unsigned_compare a b` is two subtractions of `min_int` (with the constant materialised twice) before a signed compare, where `%int64_unsigned_compare` gives the same `cmp`/`csinc`/`csel` sequence on the operands directly.

Expected: the stdlib functions are defined with the primitives, as was done for `Int8`/`Int16` in #4936.

Impact: an unsigned division costs about 15 instructions and two extra data-dependent branches instead of one `udiv`; `unsigned_rem` calls the same sequence and then multiplies back. Unsigned arithmetic is common in hashing, parsing and code generated from languages with unsigned integer types.

---- not part of the issue ----

Reproduced with a compiler built from main as of 541d77df16c (2026-12-16) plus local changes outside these files. stdlib/int64.ml lines 87-108; otherlibs/stdlib_stable/int.ml lines 72-85 (uses `%int_unsigned_compare` / `%int_unsigned_lessthan` already, but `unsigned_div` is still the hand-written version); otherlibs/stdlib_upstream_compatible/int64_u.ml forwards to `Int64.unsigned_div`, so it inherits the slow version.
Checked `%int64_unsigned_div`, `%int64_unsigned_mod`, `%int64_unsigned_compare`, `%int64_unsigned_lessthan` all exist and compile as shown (udiv; udiv+msub; cmp/csinc/csel; cmp/csinc).

Searches (open and closed issues and PRs, oxcaml/oxcaml): "unsigned_div", "unsigned_compare", "unsigned division", "udiv", "unsigned_rem".

Related:
- PR #4936 "Unsigned divmod" (merged 2026-07-17): added the primitives; explicitly deferred switching `Int32`/`Int64`/`Nativeint`/`Int`. This issue asks for that follow-up; no issue tracks it.
- PR #2812 "Unsigned comparisons" (closed, draft): earlier attempt at unsigned comparison builtins.
- PR #4484 "Move small integer types from beta to stable extensions" (merged): mentions unsigned_compare only for the small integer modules.
- PR #8153 "oxfuzzer: generate unsigned division and remainder" (merged): fuzzing the primitives, which may supply the evidence #4936 asked for.
