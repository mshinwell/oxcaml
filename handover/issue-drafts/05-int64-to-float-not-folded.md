Title: `Int64.to_float` of a constant is not folded; `Int32`/`Nativeint` float conversions are C calls

`Int64.to_float` and `Int64.of_float` are `[@@builtin]` externals (`caml_int64_to_float_unboxed`, ...), which Flambda 2 sees as opaque C calls; they become an instruction only in `Cmm_builtins`. As a result `Int64.to_float 4096L` is not folded to `4096.`, and nothing that depends on it is folded either. `float_of_int` (`%floatofint`, a `Static_cast`) does not have the problem. `Int32.to_float`/`of_float` and `Nativeint.to_float`/`of_float` are plain (non-builtin) externals and compile to actual calls to the C stubs on arm64.

Reproduction, `repro.ml`:

```ocaml
let f () = Int64.to_float 4096L -. 0.001
let g () = float_of_int 4096 -. 0.001
let h (x : int32) = Int32.to_float x
```

`ocamlopt -O3 -S -c repro.ml`, arm64:

```
_camlRepro__f_0_3_code:
	...
	orr	x0, xzr, #4096
	scvtf	d0, x0
	(allocation of the result box)
	adrp	x16, L113@PAGE
	ldr	d1, [x16, L113@PAGEOFF]
	fsub	d0, d0, d1
	str	d0, [x0, #0]
	...
_camlRepro__g_1_4_code:
	adrp	x0, _camlRepro__float_sub68_6@GOTPAGE
	ldr	x0, [x0, _camlRepro__float_sub68_6@GOTPAGEOFF]
	ret
_camlRepro__h_2_5_code:
	...
	bl	_caml_int32_to_float_unboxed
	(allocation of the result box)
```

Expected: `f` compiles like `g` (a preallocated constant), and `h` to a load and an `scvtf` (from a 32-bit register). Flambda 2 already has `Num_conv` between naked integers and naked floats, with constant folding, and the Lambda `Static_cast` primitive covers the int-to-int conversions (`%int64_of_int32`, ...). Exposing `%int64_to_float`, `%int64_of_float`, `%int32_to_float`, ... as `Static_cast`s and using them in the stdlib would give folding, CSE and inline code for all three modules.

Impact: lost constant folding for `Int64` conversions (and for the arithmetic that follows), and a C call per conversion for `Int32` and `Nativeint`.

---- not part of the issue ----

Reproduced with a compiler built from main as of 541d77df16c (2026-12-16) plus local changes outside these files. Checked: `Int64.of_float 4096.5` is not folded either (`fcvtzs` on a loaded constant); `Int32.of_float`, `Nativeint.to_float`, `Nativeint.of_float` are all `bl _caml_..._unboxed`.
Code: stdlib/int64.ml lines 36-41 (`[@@unboxed] [@@noalloc] [@@builtin]`), stdlib/int32.ml and stdlib/nativeint.ml (same without `[@@builtin]`); backend/cmm_builtins.ml only matches the int64 names; middle_end/flambda2/simplify/simplify_extcall.ml folds only the polymorphic comparisons and `caml_array_make`.
The original finding was only the `Int64` folding; the `Int32`/`Nativeint` C calls were found while checking it and share the fix. Split if preferred.

Searches (open and closed issues and PRs, oxcaml/oxcaml): "Int64.to_float", "int64_to_float constant", "constant folding builtin", "constant fold float conversion", "caml_int64_to_float", "builtin flambda primitive", "Int32.to_float", "caml_int32_to_float", "int32 float conversion".

Related:
- PR #6726 "Simplifier: extend constant-folding to bit-counting, mulhi and int32-shift builtins" (open, since 2026-08-06): adds folding of some builtins in `simplify_extcall`; does not cover the float conversions, and takes the per-builtin-name route rather than a primitive.
- PR #2223 "Delete int64->float CR" (merged): notes that selection overriding C stubs is "a bit hacky" and that a proper Cmm/scalar cast would be better.
- PR #6091 "More codegen tests: builtin constant folding, ..." (merged): tests only.
