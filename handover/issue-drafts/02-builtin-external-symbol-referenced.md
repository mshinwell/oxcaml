Title: Object files reference the C stub of a `[@@builtin]` external that was compiled to an instruction

A `[@@builtin]` external that instruction selection turns into an instruction still makes the object file reference the external's native C symbol, so the stub has to exist at link time even though native code never calls it. The reference comes from the explicit list of external symbols that `Asmgen` appends to every unit (`Cmm_helpers.reference_symbols` over `Translmod.primitive_declarations`), which exists so that a C library defining those symbols is not dropped by the linker before a later dynlink. Builtins are not excluded from that list. Since selection fails with "builtin not recognized" when a `[@@builtin]` call is not turned into an instruction (unless `-disable-builtin-check` is given), the stub of a recognised builtin cannot be needed by the unit itself.

Reproduction, `repro.ml`:

```ocaml
external clz : int -> (int[@untagged])
  = "caml_int_clz" "caml_int_clz_tagged_to_untagged"
[@@noalloc] [@@builtin]
let f x = clz x
```

`ocamlopt -O3 -S -c repro.ml`, arm64:

```
_camlRepro__f_0_1_code:
	clz	x0, x0
	orr	x1, xzr, #1
	add	x0, x1, x0, lsl #1
	ret
...
	.data
	.align	3
	.8byte	_caml_int_clz_tagged_to_untagged
```

and `nm repro.o` lists `U _caml_int_clz_tagged_to_untagged`.

Expected: no reference to `caml_int_clz_tagged_to_untagged` when every use of `clz` became an instruction (or, more simply, when the external is `[@@builtin]` and `-disable-builtin-check` is not given).

Impact: small. It matters to code that declares builtins without shipping C stubs for native code (for instance generated code, or a library whose stubs are only needed by bytecode), which must currently provide dummy definitions to link. The same holds for the `.cmx` list of external symbols built by `Compilenv.record_external_symbols`.

---- not part of the issue ----

Reproduced with a compiler built from main as of 541d77df16c (2026-12-16) plus local changes outside these files. The reference is emitted at asmcomp/asmgen.ml (comment "We add explicit references to external primitive symbols ..."), filter `Primitive.native_name_is_external`; middle_end/compilenv.ml `record_external_symbols` uses the same filter. The reference is made for every declared external, used or not; that is upstream behaviour, so the request is only to skip builtins.

Searches (open and closed issues and PRs, oxcaml/oxcaml): "builtin external symbol link", "builtin undefined symbol", "reference_symbols", "primitive_declarations", "\"@@builtin\" stub", "external symbols referenced" (both `gh issue list` and `gh pr list --search "... in:title,body" --state all`). No match about this.

Related:
- PR #4257 "Add -disable-builtin-check flag" (merged): introduced the error for unrecognised builtins and the fall-back flag; does not touch the symbol references.
- PR #11 "Add \"builtin\" attribute" (merged): original feature.
