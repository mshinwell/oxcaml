# Linking Lean code into OxCaml via Flambda 2: plan

Status as of 2026-12-14.

The aim is to compile Lean code to ordinary OxCaml compilation units (`.cmx`,
`.o`, eventually `.cmi`) by translating Lean's LCNF intermediate language
straight into Flambda 2, so that Lean code can be linked into, called from and
inlined into OxCaml programs.

## 1. How it works today

```
Demo.lean --lean--> Demo.olean --LcnfExport.lean--> demo.lcnf --ocamlopt -c--> demo.cmx, demo.o
```

1. **Export (Lean side).** `middle_end/flambda2/from_lcnf/export/LcnfExport.lean`
   is a Lean script (`lean --run`). For every declaration of the given module,
   and everything they depend on in Lean's libraries, it takes the code saved
   at the end of the mono phase (after lambda lifting) and runs Lean's own
   `toImpure` and `explicitBoxing` passes on it. Constructor layouts and
   box/unbox operations are therefore decided by Lean; no reference counting
   has been inserted. The result is written as s-expressions.
2. **Translation (OxCaml side).** `from_lcnf/lcnf.ml` reads the file;
   `from_lcnf/lcnf_to_flambda.ml` builds a `Flambda_unit.t` directly.
3. **Driver.** `ocamlopt -c foo.lcnf` runs the translation, then Simplify,
   To_cmm and the backend as usual, and writes the `.cmx`.
   (`Flambda2.lcnf_to_cmm`, `Backend.compile_lcnf`,
   `Optcompile.lcnf_implementation`, and a suffix check in `compenv.ml`.)

`from_lcnf/demo/run.sh LEAN_BIN_DIR OXCAML_ROOT` runs the whole pipeline on a
small example and executes the result.

### Representation choices made so far

| Lean | Flambda 2 / OxCaml |
|---|---|
| constructor without fields | tagged immediate holding the constructor index |
| constructor with fields | immutable block, tag = constructor index |
| scalar fields of a constructor | boxed, stored after the pointer fields |
| `UInt8`, `UInt16`, `UInt32` (unboxed) | `Naked_immediate`; boxed form is a tagged immediate |
| `UInt64` / `USize` / `Float` / `Float32` | `Naked_int64` / `Naked_nativeint` / `Naked_float` / `Naked_float32`; boxed forms are the OxCaml boxed numbers |
| `Nat` | tagged immediate only (no bignums yet) |
| string literal | OxCaml immutable string |
| `lcVoid` parameter (e.g. the `IO` world) | nullary unboxed product in the arity; no variable, no argument |
| `lcErased` | value (immediate 0) |
| top-level function | closed code + its own static set of closures |
| full application | direct call |
| partial application, closure application | call of unknown arity (all values) |
| join point / jump | non-recursive continuation / `Apply_cont` |
| `cases` | `Is_int`, `Get_tag` / `Untag_immediate`, `Switch` |
| module-level constant | computed at module initialisation, stored in a one-field static block |
| `@[extern "c_name"]` | C call to `c_name` |
| `unreach` | `Invalid` |

Other points worth knowing:

- Declarations are sorted into strongly connected components and defined in
  dependency order, so Simplify sees callees before callers.
- Recursive references go through the `my_depth` / `next_depth` coercion, as
  closure conversion does; without it Simplify treats the code as
  non-recursive and unrolls it.
- A call bound to a variable that is immediately returned becomes a tail call.
- The exporter copies `borrow` flags from Lean's stored signatures before
  running `explicitBoxing`, so that the `_boxed` wrappers it generates are the
  ones callers refer to.
- Anything unsupported is reported on stderr and compiled to `Invalid`.

## 2. What has been shown to work

- The demo: a user inductive type, structural and tail recursion, `List`
  library code pulled in from Lean's `Init`, closures passed in both directions
  across the language boundary, partial application, a module-level constant,
  a string, and `BaseIO` functions (compile only).
- `-dflambda-invariants -flambda2-kind-checks` pass on the demo.
- Cross-module inlining: Lean functions are inlined into the OxCaml client
  through the `.cmx`.
- `make -s fmt` is clean.

Not done: `make -s ci`; any test in the testsuite; any build other than the
arm64 boot compiler.

## 3. What remains

### 3.1 Interface generation (`.cmi`) — the agreed next topic

Today the demo writes a `.mli` by hand with every value typed `Obj.t`, in the
order of the `.lcnf` file.

Decisions needed:

1. **How Lean types appear in OxCaml.** Options, roughly in increasing
   ambition:
   - everything abstract (`type tree`), with only functions exposed;
   - inductive types as OxCaml variants and structures as records, so that
     OxCaml code can construct and match on Lean data directly.
   The second needs the block layouts to agree (next point).
2. **Constructor numbering.** Lean numbers all constructors of a type in one
   sequence; OxCaml numbers constant and non-constant constructors separately.
   `List.cons` is tag 1 in Lean and tag 0 in OxCaml. For types exposed as
   variants the translator would renumber (it has the full constructor list at
   each `cases`; it would need it at each allocation too). Erased fields and
   "trivial structure" unboxing must also be reflected in the OxCaml type.
3. **Functions with unboxed or void parameters.** Either export the `_boxed`
   version, or give the value an OxCaml type with unboxed layouts (`float#`,
   etc.). Void parameters need a decision of their own.
4. **Where the interface comes from.** The exporter has the Lean environment
   and so the unerased types; it could emit `.mli` text alongside the `.lcnf`
   (simple, readable, reuses the type-checker), or the compiler could build a
   signature directly.
5. **Naming and order.** A stable mapping from Lean names (`Tree.insert`,
   `List.mapTR.loop._at_...`) to OxCaml value names, and a deterministic
   module-block order (currently the exporter's sort order). Probably also a
   way to choose which declarations are exported at all.
6. **Consistency.** The `.cmx` should record the CRC of the unit's own `.cmi`
   as a normal implementation does.

### 3.2 Runtime

The demo links against a six-function C shim. Real programs need:

- **Externs.** `lean.h` exports 235 functions and `Init`/`Std` have many more
  `@[extern]` declarations. Each needs one of: a Flambda primitive (worth it
  for hot paths such as small-`Nat` arithmetic and comparisons), or a C
  implementation working on OxCaml values. Also to settle: which can be
  `noalloc`, effect/coeffect annotations (everything is currently "arbitrary
  effects"), and narrow integer returns (a `uint8_t` result is read as a full
  word, which is only safe if the callee extends it).
- **Inline-pattern externs** (`@[extern c inline "..."]`) are not supported.
- **Partial application of an extern** needs a generated wrapper.
- **Data types with runtime support:** `Nat`/`Int` bignums (the same shape as
  Zarith's representation), strings (Lean caches the code-point length),
  `Array` (and the flat-float-array question), `ByteArray`, `FloatArray`,
  `Thunk`, `Task`, `ST.Ref`, `IO` errors, panics.
- **Module initialisation:** `initialize` / `builtin_initialize` actions, and
  an `IO` `main`.

### 3.3 Memory management

See `LEAN-LCNF-NOTES.md` for the detailed discussion.

Lean updates arrays and reuses constructor cells in place when a reference
count is 1. There are no reference counts on the OxCaml heap, so every update
copies: correct, but `Array`-heavy code can become quadratic. Options are
persistent arrays with rerooting, a static uniqueness analysis, or accepting
the cost for the intended use. This needs measuring on realistic code before
choosing.

### 3.4 Gaps in the translation

- Scalar constructor fields should use mixed blocks rather than boxing.
- Natural-number literals that need a bignum; byte-array literals.
- `cases` with a default arm where the exporter could not recover the type.
- Scalar projection from a value whose constructor is not statically known.
- Constructors with more fields than fit in one Lean object ("spill" objects).
- Extern constants (zero-parameter externs).
- Join points are assumed non-recursive; this has not been checked against
  Lean's invariants.
- `lcErased` could probably become void as well; it needs a check that erased
  values never reach object-typed positions at run time.
- No debug information: all `Debuginfo.none`. Whether mono-phase declarations
  keep source positions has not been checked.
- Lean's `@[inline]` / `@[noinline]` / `@[specialize]` attributes are not
  carried across.
- Not exercised by any test yet: scalar literals, `usize` fields, default
  arms, construction of structures with scalar fields.

### 3.5 Separate compilation

Each `.lcnf` currently contains the transitive closure of everything it uses
from Lean's libraries, so two Lean-derived units linked together each carry
their own copy of, say, `List.reverse`, and library constants are initialised
once per unit. The likely fix is one OxCaml unit per Lean module (library
modules included), with cross-unit references resolved through `.cmx` files as
for OxCaml code. Specialisations and `_boxed` wrappers generated on demand need
an owner under that scheme.

### 3.6 Driver, build and testing

- **How `ocamlopt` gets the LCNF.** A file works. Alternatives: read from a
  pipe, or have `ocamlopt` run `lean` itself given a `.lean`/`.olean`.
- **Lean version coupling.** The exporter uses Lean compiler internals
  (`getMonoDecl?`, `toImpure`, `explicitBoxing`, `getCtorLayout`); these are
  not a stable API. It is known to work with nightly 2026-12-14. The file
  format has a version number but nothing checks the Lean version.
- **Flambda modes.** Only normal mode works; `flambda_to_flambda` rejects
  classic mode.
- **Other backends.** Native only; JS/Wasm report an error.
- **Tests.** None in the testsuite. Testing needs Lean available wherever the
  tests run, or checked-in `.lcnf` files. Differential testing against Lean's
  own native backend would be the strongest check.
- **Merlin.** No new compiler flags so far, so no Merlin update has been
  needed; this changes if flags are added.

## 4. Suggested order

1. **Checked-in tests.** A few `.lcnf` files with expected Flambda output and
   run-time results, so later steps have a safety net. Cover the unexercised
   paths in 3.4 at the same time.
2. **Interface generation (3.1),** starting with decisions 1–3: they determine
   the block layouts, which 3.2 depends on.
3. **Mixed blocks for scalar fields,** once the layout question is settled.
4. **A real runtime core (3.2):** `Nat`/`Int`, strings, arrays, and the
   primitives for small-`Nat` arithmetic. This is the bulk of the work.
5. **Separate compilation (3.5).**
6. **Measure in-place update cost (3.3)** on code of the kind actually wanted,
   then decide.
7. Driver integration, debug information and attributes as needed.
