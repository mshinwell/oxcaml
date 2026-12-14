# Linking Lean code into OxCaml via Flambda 2: plan

Status as of 2026-12-15.

The aim is to compile Lean code to ordinary OxCaml compilation units (`.cmx`,
`.o`, `.cmi`) by translating Lean's LCNF intermediate language straight into
Flambda 2, so that Lean code can be linked into, called from and inlined into
OxCaml programs.

See `LEAN-LCNF-NOTES.md` for background notes (in-place updates).

## 1. How it works

```
Foo.lean --lean--> Foo.olean --LcnfExport.lean--> foo.lcnf + foo.mli
foo.mli --ocamlopt -c--> foo.cmi
foo.lcnf --ocamlopt -c--> foo.cmx, foo.o      (uses lean_runtime.cmi/.cmx)
```

1. **Export (Lean side).** `middle_end/flambda2/from_lcnf/export/LcnfExport.lean`
   is a Lean script (`lean --run`). For the exported declarations of a module,
   and everything they depend on in Lean's libraries, it takes the code saved
   at the end of the mono phase (after lambda lifting) and runs Lean's own
   `toImpure` and `explicitBoxing` passes on it. Constructor layouts and
   box/unbox operations are therefore decided by Lean; no reference counting
   has been inserted. The code is written as s-expressions (`.lcnf`), and an
   OxCaml interface for the module is written next to it (`.mli`).
2. **Translation (OxCaml side).** `from_lcnf/lcnf.ml` reads the file;
   `from_lcnf/lcnf_to_flambda.ml` builds a `Flambda_unit.t` directly.
3. **Driver.** `ocamlopt -c foo.lcnf` runs the translation, then Simplify,
   To_cmm and the backend as usual, and writes the `.cmx`.
4. **Runtime.** Lean's runtime functions are written in OxCaml, in
   `otherlibs/lean_runtime/`. The translator looks each `@[extern "c_name"]`
   up by name in the `Lean_runtime` module (through its `.cmi`) and calls it
   as an ordinary OxCaml function, so Simplify can inline it through the
   `.cmx`. Unboxed scalars are passed unboxed. An extern that is not found
   there is called as a C function of that name.

Scripts: `from_lcnf/demo/run.sh` (a small OxCaml client of a Lean module) and
`from_lcnf/tests/run.sh` (differential tests: each Lean test module defines
`results : List String`; the output of the OxCaml-compiled code is compared
with what Lean itself prints).

### Representation

| Lean | Flambda 2 / OxCaml |
|---|---|
| constructor without runtime fields | tagged immediate |
| constructor with fields | immutable block |
| constructor numbering | as OxCaml: constant and non-constant constructors numbered separately, in declaration order. So `List` is `list`, `Option` is `option`, `Bool` is `bool`, pairs are tuples, single-constructor structures are records |
| unboxed scalar fields of a constructor | stored unboxed after the pointer fields (mixed block): word-sized ones first, then the rest by Lean byte offset |
| `UInt8`, `UInt16`, `UInt32`, `Bool`, `Char` (unboxed) | `Naked_immediate` (`int#`); boxed form is a tagged immediate |
| `UInt64` / `USize` / `Float` / `Float32` | `int64_u` / `nativeint_u` / `float#` / `float32_u`; boxed forms are the OxCaml boxed numbers |
| `Nat`, `Int` | immediate when it fits an OxCaml `int`, otherwise a boxed bignum |
| `String` | OxCaml `string` |
| `Array α` | a versioned array (`otherlibs/lean_runtime/lean_array.ml`): updates happen in place, and an array that has been updated is copied if it is used again |
| `ByteArray` / `FloatArray` | `bytes` / `floatarray`; updates copy |
| `lcVoid` parameter (the `IO` world) | nullary unboxed product: no variable, no argument |
| `lcErased` | value (immediate 0) |
| `BaseIO α` | `unit -> 'a` as seen from OxCaml |
| `IO α`, `EIO ε α` | `unit -> ('a, 'e) result` as seen from OxCaml |
| top-level function | closed code + its own static set of closures |
| full application | direct call |
| partial application, closure application | call of unknown arity |
| join point / jump | non-recursive continuation / `Apply_cont` |
| `cases` | `Is_int`, `Get_tag` / `Untag_immediate`, `Switch` |
| module-level constant | computed at module initialisation, stored in a one-field static block |
| `initialize` declaration | its `IO` action is run at module initialisation, in source order; a failure raises an OxCaml exception |
| declaration of another (non-library) Lean module | symbol of that module's OxCaml unit; calls are resolved by Simplify through its `.cmx` |
| `unreach` | `Invalid` |

Other points:

- Declarations are sorted into strongly connected components and defined in
  dependency order. Recursive references use the `my_depth` / `next_depth`
  coercion, as closure conversion does.
- A call bound to a variable that is immediately returned is a tail call.
- The module block starts with one field per exported declaration, in the
  order of the `.lcnf` file, which is also the order of the `val`s in the
  `.mli`. After those come all other functions and constants of the unit, so
  that units compiled from other Lean modules can refer to them.
- One OxCaml unit per Lean module outside Lean's own libraries (`Init`, `Std`,
  `Lean`, `Lake`). `Geo.Shapes` becomes the unit `Geo_Shapes`. Every
  declaration of such a module is compiled, exported or not. What a module
  uses from Lean's libraries is still compiled into it.
- A declaration with unboxed or void parameters, or an unboxed result, is
  exported in its `_boxed` version (Lean generates these).
- `T.ctorIdx` functions are regenerated by the exporter as a match, because
  the runtime tag is no longer Lean's constructor index.
- Anything unsupported is reported on stderr and compiled to `Invalid`.

### Interface generation

The exporter translates the kernel type of each exported declaration,
mirroring Lean's own type erasure:

- inductive types of the module become variants, structures become records,
  with type parameters; trivial structures (one relevant field) become
  aliases;
- a table maps Lean's library types (`Nat` to `Lean.Nat.t`, `List` to `list`,
  and so on); `otherlibs/lean_runtime/lean.mli` provides the `Lean` module;
- types of other Lean-derived units are referred to by path
  (`Shapes.geo_shape`); for this, every inductive type of a module with a
  simple layout is declared in its interface, named in a fixed order;
- anything it cannot map faithfully is `Obj.t`: library inductives outside the
  table, indexed families, higher-kinded parameters, dependent types;
- erased parameters that survive in the code (types, proofs) are `unit`;
- names are converted to snake case (`Tree.insert` is `tree_insert`), with
  deterministic handling of keywords and collisions.

Exported: non-internal, non-private definitions of the module that have code
and a non-erased type; instances only when their type maps without `Obj.t`.

## 2. Decisions taken that need review

These were made to keep going; each is easy to revisit.

1. **Runtime in OxCaml, found by name.** `Lean_runtime` must define a value
   named exactly as the C function. Its type is trusted to match the Lean
   declaration; a mismatch is only caught by Simplify when the `.cmx` is
   available. (A script checked the types of 496 of them against the Lean
   declarations once; nothing keeps that true.)
2. **OxCaml constructor numbering** for all Lean inductives (not only exported
   ones). Lean's own runtime numbering is gone, so nothing can be shared with
   code compiled by Lean's C backend.
3. **Small fixed-width integers are `int#`** (untagged immediates), not the
   new `uint8_u` etc. types. Signed ones travel as their unsigned bit
   patterns, as in Lean.
4. **`Nat` and `Int`** are immediates when they fit an OxCaml `int` (63 bits,
   where Lean has 63 for `Nat` but 32 for `Int`), otherwise an immutable
   record of 31-bit limbs. The arithmetic is written in OxCaml (Karatsuba,
   Knuth division); there is no GMP.
5. **Arrays are versioned** instead of reference counted (see the notes).
   Not safe across domains. `ByteArray` and `FloatArray` still copy on every
   update.
6. **Unchecked accesses tolerate being out of bounds.** Lean hoists closed
   terms out of the conditionals guarding them, so `a[i]` with an
   out-of-range `i` can run at module initialisation; in C this reads
   garbage harmlessly. Here it reads `box(0)`.
7. **IO on the OxCaml standard library only** (no `Unix`): no processes, no
   `stat` times, locks always succeed, clocks are processor time, error
   classification parses `Sys_error` text. Tasks run synchronously when
   created.
8. **Panics** print to stderr and return the default, as in Lean; "exponent
   too big" and "invalid numeral" raise `Failure` instead of aborting.
9. **A failing `initialize` action raises `Failure`** from the OxCaml module
   initialiser.
10. **The runtime lives in `otherlibs/lean_runtime/`** and is compiled by the
    test scripts; it is not yet built or installed by the build system. Most
    of it is outside the reach of `ocamlformat`, which does not parse `int#`.
11. **Library code is duplicated per unit.** Only user modules are separate
    units (see 4.4).
12. **`.mli` as text from the exporter**, compiled by `ocamlopt` as usual,
    rather than a signature built inside the compiler.

## 3. What has been shown to work

- `tests/run.sh`: 22 differential tests against Lean itself, all passing
  (section 5), with `-dflambda-invariants -flambda2-kind-checks` on every
  compilation and no "unsupported" reports.
- The bignum code was also tested against Lean on about 1.27 million random
  and boundary cases outside the checked-in tests.
- Cross-unit inlining: Lean functions into an OxCaml client, runtime
  functions into Lean code, and Lean functions of one module into another.
- Array loops are linear: a sieve up to 10^7 takes 1.5s and 10^7 pushes take
  0.7s (the copying version took 35s for a sieve up to 80,000).
- `make -s fmt` is clean.

Not done: `make -s ci`; any test in the testsuite; any build other than the
arm64 boot compiler; anything on Linux (the IO error mapping has a Linux
table that has never run).

## 4. What remains

### 4.1 Runtime

- **Build system:** build `lean_runtime` as a library (`.cmxa`), install it,
  and decide how `ocamlopt` finds it. The scripts compile five files by hand.
- **`main`:** there is no generated entry point; an OxCaml client calls
  `Foo.main ()` and inspects the `result`. Command-line arguments and the
  exit code are not wired up.
- **`builtin_initialize`** and initialisers of Lean's library modules are not
  run: only the `initialize` declarations of user modules are.
- **Not implemented:** processes, `chmod`, hard links, PIDs, real file
  metadata, file locks, a wall clock (all need `Unix` or C stubs);
  `lean_ptr_addr`, `lean_is_exclusive_obj`, `ShareCommon`, version queries;
  concurrent tasks.
- **`ByteArray` / `FloatArray`** updates copy; the array scheme would apply.
- **Inline-pattern externs** (`@[extern c inline "..."]`) are not supported.
- **Partial application of an extern with unboxed parameters** needs a
  wrapper.
- **User `@[extern]` functions** are called as C functions with OxCaml
  values, through `caml_c_call`, with "arbitrary effects".
- **Performance** of the runtime has not been looked at beyond the array
  loops: e.g. each array update allocates two small records, and strings are
  re-scanned for UTF-8 positions as in Lean.

### 4.2 Interface

- Library inductives outside the table (`Except`, `Sum`, `Ordering`, ...)
  could be generated with the same machinery, in a shared module.
- `main` is typed `unit -> (unit, Obj.t) result`: `IO.Error` is not mapped to
  the runtime's `io_error` type.
- Declarations with more than 16 parameters: Lean's `_boxed` version takes an
  array; not handled.
- `Int8`..`Int64` appear as the unsigned types holding the bit pattern.
- Type parameters are unconstrained; `: value` annotations may be wanted.
- The `.cmx` does not check that the `.mli` it was compiled against came from
  the same export.
- Unboxed types in signatures (`float#` parameters and results) instead of
  `_boxed` versions.
- `Lean.Array` only offers `length`, `get`, `of_list`, `to_list`.

### 4.3 Translation

- Constructors with more fields than fit in one Lean object.
- Extern constants (zero-parameter externs).
- Byte-array literals.
- Big `Nat` literals are parsed from a string each time they are evaluated.
- Debug information: everything is `Debuginfo.none`.
- Lean's `@[inline]` / `@[noinline]` / `@[specialize]` attributes are not
  carried across.
- `lcErased` could probably become void too.
- Effects of runtime calls are whatever Simplify infers from the `.cmx`;
  without it they are unknown calls.

### 4.4 Separate compilation

Done for user modules. Remaining:

- **Lean's libraries are not units.** Each `.lcnf` carries its own copy of
  what it uses from `Init`/`Std`, so `List.reverse` is duplicated per unit
  and library constants are initialised once per unit. Making library
  modules units too needs an owner for specialisations and `_boxed` wrappers
  generated on demand, and a way to build ~1000 units.
- **Specialisations** of a user module's functions made while compiling
  another module live in the user of the specialisation; this follows Lean.
- A unit's `.cmx` is required when compiling its users only for inlining;
  without it, calls are unknown calls of known arity. The link order has to
  follow the import order, as for OxCaml code.

### 4.5 Memory management

Arrays: done as described in the notes, pending review of the approach. A
static uniqueness analysis (notes) would remove the remaining per-update
allocation.

### 4.6 Driver, build and testing

- **How `ocamlopt` gets the LCNF.** A file works. Alternatives: a pipe, or
  `ocamlopt` running `lean` itself.
- **Lean version coupling.** The exporter uses Lean compiler internals; known
  to work with nightly 2026-12-14. The file format has a version number but
  nothing checks the Lean version.
- **Flambda modes.** Only normal mode works.
- **Other backends.** Native only.
- **Tests** are run by a script and need a Lean toolchain; nothing is in the
  testsuite. Checked-in `.lcnf` files would allow tests without Lean, at the
  cost of regenerating them when the exporter changes. The script does not
  stop at the first failing build step of a test; the final comparison
  catches it.
- **Merlin.** No new compiler flags so far.

## 5. Test status

All pass (`from_lcnf/tests/run.sh`, arm64 macOS):

| Area | Tests |
|---|---|
| Data and control | `Data`, `Closures`, `Programs`, `Jsons` (Lean's JSON library) |
| Numbers | `Nats`, `Bignats`, `Ints`, `Scalars`, `Fixedwidth`, `Floats` |
| Strings and arrays | `Strings`, `Stringops`, `Arrays`, `Sharedarrays`, `Bytearrays` |
| Runtime odds and ends | `Runtime`, `Misc` |
| Initialisation and modules | `Inits`, `Usesshapes` (imports `Shapes`) |
| IO (`main` programs) | `Hello`, `Console`, `Files` |

## 6. Suggested order from here

1. Review the decisions in section 2, the array scheme first.
2. Build the runtime as a library; a generated `main`.
3. Decide whether Lean's libraries become units (4.4); this determines code
   size and build structure for anything real.
4. Try a substantial existing Lean program, to find what is missing.
5. Tests in the testsuite; Linux.
6. Debug information, attributes, driver integration.
