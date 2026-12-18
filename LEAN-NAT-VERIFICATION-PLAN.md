# Verifying the runtime's arithmetic: plan

Status: proposal, 2026-12-18. Nothing is implemented.

The aim: transcribe `lean/runtime/lean_nat.ml` into Lean, specify the whole
file, prove the transcription meets the specification, and possibly run the
verified Lean code in place of the OxCaml.

## 1. What the file contains

962 lines, about 130 functions, in two layers.

1. **Limb arithmetic** (the `mag_*` functions, about 35, roughly half the
   file) on `int array`s of 31-bit limbs, least significant first, the last
   limb non-zero: compare, add, subtract, schoolbook and Karatsuba
   multiplication, shifts, division by one limb and Knuth's algorithm D,
   bitwise operations, decimal conversion both ways, bit length, trailing
   zeros. Ordinary first-order code: it transcribes almost line for line
   into Lean over `Array` and a fixed-width limb type, about 600 lines.
   Loops become `for` loops in `Id.run do`; recursions such as `adjust` in
   the Knuth division and gcd need a measure or a proof of termination.
2. **The boundary layer** (the `lean_nat_*`, `lean_int_*` and conversion
   entry points) chooses between an immediate and a `big` block
   (`Obj.is_int`, `%identity` externals, `Obj.repr`/`Obj.obj`), does
   overflow-checked small arithmetic with untagged and unboxed primitives,
   and handles `int64`, `nativeint` and string slices. Lean has no type for
   "an immediate or a block", so this layer cannot be compiled from Lean.
   It can be modelled, as an inductive `small (i : Int63) | big (neg : Bool)
   (mag : Array Limb)` with `Int63` a bounded integer or `BitVec 63`, and
   its dispatch logic transcribed over that model. It is where the subtle
   bugs live (overflow tests, the small range of `Nat` ending at 2^62 while
   that of `Int` runs from -2^62 to 2^62 - 1, `min_int`, the sign of a
   remainder), so it should be modelled and proved even though the OxCaml
   stays.

## 2. The specification

Most of it exists already in Lean, since each entry point must implement a
Lean definition:

| Entry points | Specification |
|---|---|
| `lean_nat_add`, `sub`, `mul`, `div`, `mod`, `pow`, `gcd`, `log2`, `shiftl`, `shiftr`, `land`, `lor`, `lxor` | `Nat.add` ... `Nat.xor`, with Lean's conventions (`n / 0 = 0`, truncated subtraction) |
| `lean_int_div`/`mod`, `lean_int_ediv`/`emod` | `Int.tdiv`/`tmod`, `Int.ediv`/`emod` |
| `lean_uint64_of_nat`, `lean_int8_of_int`, ... | `UInt64.ofNat`, `Int8.ofInt`, ...: reduction modulo 2^N, two's complement |
| decimal output and parsing | `Nat.repr`/`Int.repr`, `String.toNat?`/`toInt?` (with the underscores the parser skips) |
| `dec_eq`, `dec_lt`, `dec_le` | `decide (a = b)` etc. |

To write (roughly 300 to 500 lines):

- `val` (the number a limb array stands for) and `WF` (limbs below 2^31,
  top limb non-zero);
- the representation relation: small exactly when the value is in range,
  otherwise a well-formed `big` with the sign convention;
- one theorem per entry point: arguments related to `n` and `m` give a
  result related to `f n m`;
- for the `mag_*` layer, internal contracts. For example:

```lean
theorem magDivmodKnuth_spec (a b : Array Limb)
    (ha : WF a) (hb : WF b) (h2 : 2 ≤ b.size) (hab : b.size ≤ a.size) :
    let (q, r) := magDivmodKnuth a b
    WF q ∧ WF r ∧ val q = val a / val b ∧ val r = val a % val b
```

- `lean_nat_hash` specified as what it computes: it already differs from
  Lean's (see `LEAN-SEMANTIC-DIFFERENCES.md`).

## 3. The proofs

Rough sizes, with core Lean's `omega`, `grind`, `bv_decide` and its `Nat`
and `Int` library, without Mathlib:

| Part | Difficulty |
|---|---|
| Fixed-width conversions, comparisons, overflow checks of the small paths | Routine; mostly `omega`/`bv_decide` |
| `mag_add`, `mag_sub`, `mag_compare`, shifts, bitwise, `trim` | Easy to moderate: loop invariants with carries |
| `mag_divmod_limb`, schoolbook multiplication, `mag_mul_add_limb` | Moderate |
| Decimal output (chunks of 10^9, zero padding) and parsing | Moderate; string lemmas are tedious |
| `gcd` (termination on magnitudes), `pow`, `powmod`, `log2`, trailing zeros | Moderate |
| Karatsuba | Moderate to hard: the algebra is easy, the array splitting and the non-negativity of the middle term are not |
| Knuth division | The hardest single part: the bounds on the estimate, at most one add-back, the 63-bit overflow bound on the estimate |
| The `Int` layer: sign and magnitude cases, truncating and Euclidean division | Routine but long |

In total perhaps 8,000 to 15,000 lines of Lean, several weeks of agent
time, about half of it Knuth division and Karatsuba. The verification of
GMP's division in Why3 by Rieu-Helft, Marché and Melquiond ("How to Get an
Efficient yet Verified Arbitrary-Precision Integer Library") shows the
Knuth part is doable and gives a lemma structure to follow.

For Knuth's algorithm D the proof needs:

1. Normalisation: with `s = 31 - bit_length (top limb of b)`,
   `val v = val b * 2^s` and `val u = val a * 2^s`; the top limb of `v` is
   at least 2^30; the quotient is unchanged and the remainder is
   `val (u[0..n)) / 2^s` exactly (the final `mag_shift_right`).
2. The estimate: after `adjust`, `q̂ - 2 ≤ q_j ≤ q̂`; the add-back runs at
   most once per step.
3. The loop invariant for step `j`: with `q_hi` the quotient limbs from
   `j + 1` up, `val a * 2^s = val q_hi * val v * B^(j+1) + val (u[0..j+n])`
   and the window `u[j..j+n]` below `val v * B`; plus invariants of the
   multiply-subtract and add-back loops (borrow and carry bounds, value of
   the partially updated window).
4. No overflow in 63 bits: `num < 2^62`; `qhat * v2` is only evaluated when
   `qhat < B`; `qhat * v.(i) + carry` needs the bound on `q̂` after
   `adjust`.
5. `trim` preserves `val` and establishes `WF`; with the invariant,
   `val r < val b`.

Two decisions affect the cost:

- **The integer model.** Unbounded `Nat` limbs and intermediates make the
  proofs much easier but leave overflow out. A 63-bit model makes the
  no-overflow obligations part of the proof, which is where the OxCaml
  could be wrong. Recommended: the 63-bit model.
- **Mathlib.** It would help with digits and some algebra, but pinning it to
  our nightly toolchain is a recurring cost. Start without it.

## 4. Running the Lean version in place of the OxCaml

1. **Circularity.** The arithmetic must not use `Nat`, or it calls itself:
   indices are `USize`, limbs `UInt32`/`UInt64`. `Array` indexing takes a
   `Nat`, but small indices take the OxCaml small path: a cost, not a cycle.
2. **Array performance, the real blocker.** Bignum inner loops update limb
   arrays millions of times, and our versioned arrays still cost a new
   handle and a log entry per update, even in place. A Lean-compiled
   `mag_mul` or Knuth division would probably be several times slower than
   today's OxCaml. This needs the decision on uniqueness for arrays
   (`LEAN-LCNF-PLAN.md`, 4.9 item 1), or a runtime-provided unversioned limb
   array for verified code only.
3. **The boundary layer stays OxCaml** in any case: executable Lean would
   only replace the `mag_*` half, and the proofs about the boundary layer
   rest on careful transcription plus testing.

## 5. Suggested route

1. On a new branch from `from-lcnf` (say `lean-nat-verified`), a Lean
   package (say `lean/verified/`), not compiled into the runtime: the
   `mag_*` transcription, the model of the boundary layer, the
   specification. About one agent-day.
2. A differential test running the transcription, compiled by this backend,
   against the OxCaml runtime on random and edge-case inputs, so that
   transcription errors are caught early and the two stay in step when
   `lean_nat.ml` changes.
3. Proofs in order of value per effort: the boundary layer and small paths;
   add, sub, compare, shifts and conversions; division by one limb and
   decimal; Knuth; Karatsuba.
4. Whether to execute the Lean code: once array uniqueness is settled.

## 6. Connecting the proofs to the OxCaml that runs

Until the Lean code is what runs, one of:

- compile the proved Lean with this backend and run that (section 4);
- prove a refinement between the OxCaml functions and the Lean model, which
  needs a semantics for that subset of OxCaml;
- test the two against each other (section 5, step 2), as evidence, not
  proof.
