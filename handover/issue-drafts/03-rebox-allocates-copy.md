Title: `box (unbox y)` allocates a copy of `y` instead of returning `y`

Boxing a number that was just unboxed from a known heap-allocated box allocates a new box with the same contents, where the original box could be returned. Flambda 2 keeps `Box_int64 (Unbox_int64 y)` as it is, even when `y` is a parameter in `Heap` mode or the result of a call. The same holds for floats and the other boxed integers. This shows up after inlining whenever a value is unboxed for a computation that turns out to be the identity, or is passed through a function that unboxes and reboxes its argument.

Reproduction, `repro.ml`:

```ocaml
external box_int64 : int64_u -> int64 = "%box_int64"
external unbox_int64 : int64 -> int64_u = "%unbox_int64"
let g (y : int64) = box_int64 (unbox_int64 y)
let[@inline never] f (x : int64) = Int64.add x 1L
let h x = box_int64 (unbox_int64 (f x))
```

`ocamlopt -O3 -S -c repro.ml`, arm64, `g` (`h` is the same after its `bl`):

```
_camlRepro__g_0_4_code:
	sub	sp, sp, #16
	str	lr, [sp, #8]
	orr	x1, xzr, x0
	ldr	x16, [x28, #0]
	sub	x27, x27, #24
	subs	xzr, x27, x16
	b.cc	L110
L109:
	add	x0, x27, #8
	movz	x2, #2303, lsl #0
	str	x2, [x0, #-8]
	adrp	x2, _caml_int64_ops@GOTPAGE
	ldr	x2, [x2, _caml_int64_ops@GOTPAGEOFF]
	str	x2, [x0, #0]
	ldr	x1, [x1, #8]
	str	x1, [x0, #8]
	ldr	lr, [sp, #8]
	add	sp, sp, #16
	ret
```

`-dflambda` for `g` (`param_modes (Heap)`):

```
int64#_of_int64/48N = (Unbox_int64 y/43UV)
int64_of_int64#/49N = (Box_int64[(Heap (alloc_region my_alloc_region/45N))] int64#_of_int64/48N)
return k18 int64_of_int64#/49N
```

Expected: `g` compiles to `ret` (and `h` to the call followed by `ret`), since `y` is an immutable box of the same kind, allocated on the heap, holding the same number. Physical identity of boxed numbers is not specified, so returning `y` is allowed. The rewrite needs to know that `y` is in a mode at least as long-lived as the new box (here it is: the parameter is `Heap` and the box is `Heap`).

Impact: one allocation of three words per occurrence, plus the minor-GC pressure that comes with it. Found while compiling code generated from Lean, where values cross function boundaries boxed and are unboxed and reboxed around each operation.

---- not part of the issue ----

Reproduced with a compiler built from main as of 541d77df16c (2026-12-16) plus local changes outside Flambda 2 simplification. Variants checked: `float` (`%box_float`/`%unbox_float`) behaves the same; `Int64.add (f x) 0L` folds the addition but still copies the box.

Searches (open and closed issues and PRs, oxcaml/oxcaml): "rebox", "reboxing", "box unbox", "unbox box int64 allocation", "reuse box", "Box_number Unbox_number" (`gh issue list` and `gh pr list --search "... in:title,body" --state all`). `git grep` for `box_int64 (unbox_int64` / `box_float (unbox_float` in testsuite, oxcaml/tests and middle_end/flambda2/tests: nothing.

Related, but different:
- PR #2703 "Add repro case for flambda2 boxing a float when there are multiple branches that need it, despite explicit calls to box and unbox" (open): the opposite concern (a box created early, on paths that do not need it).
- Issue #8181 "int64 ref boxed at every update in a loop with two exits" (open): a box rebuilt at every loop iteration; different mechanism (unboxing of a loop variable), not `box (unbox y)` of a known box.
