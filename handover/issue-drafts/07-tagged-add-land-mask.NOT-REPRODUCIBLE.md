Finding 7: tagged `(a + b) land mask` "takes about 5 instructions where 2 would do".

Not reproduced; no draft written.

`ocamlopt -O3 -S` (arm64) on

```ocaml
let f a b = (a + b) land 0xffff
let g a b mask = (a + b) land mask
```

gives three instructions each:

```
	add	x0, x0, x1
	sub	x0, x0, #1
	and	x0, x0, #131071      ; (g: and x0, x0, x2)
	ret
```

With tagged operands `2a+1` and `2b+1` the result `2((a+b) land m)+1` is `(A + B - 1) land M`, so add, subtract and and is the minimum for two variable operands (the `- 1` can only disappear when one operand is a constant). Other shapes tried, all at the expected count: `land (n - 1)` (4: the mask's own `- 1` is one more), `land 0xffffffff`, in an `Array.unsafe_get` / `Bytes.unsafe_get` index, followed by `lsl 3` or `+ 7`. `(a + b) mod 65536` is 10 instructions, but that is the signed `mod`, not a mask.

Possibly the original measurement was of a larger expression (e.g. one whose result is then untagged and retagged, or `mod` by a power of two), which this check could not identify.

Side observation (not drafted, minor): `(x + y) land 0x3fff_ffff_ffff_ffff` materialises the tagged mask `0x7fff_ffff_ffff_ffff` into a register (`orr x2, xzr, #0x7fff...; and x0, x0, x2`) although it is a valid arm64 logical immediate. The tagged constant does not fit in an `int`, so it reaches selection as a `Cconst_natint`, and `backend/arm64/cfg_selection.ml` `is_immediate` only sees `Cconst_int`.

Searches: not needed for a non-reproducible finding; related open issues seen while scanning recent titles: #8547 "`(x land m) land lnot m` is never folded to 0", #8174 "arm64: `(x lsr k) land (2^n - 1)` is not selected as `ubfx`", #8546 "Loop-carried int accumulator stays tagged: 6 cycles per step instead of 4".
