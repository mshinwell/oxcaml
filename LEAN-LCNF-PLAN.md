# Linking Lean code into OxCaml via Flambda 2: plan

Status as of 2026-12-17. `LEAN-USER-GUIDE.md` says how to use it;
`LEAN-SEMANTIC-DIFFERENCES.md` lists where compiled Lean code behaves
differently from Lean's own build.

The aim is to compile Lean code to ordinary OxCaml compilation units (`.cmx`,
`.o`, `.cmi`) by translating Lean's LCNF intermediate language straight into
Flambda 2, so that Lean code can be linked into, called from and inlined into
OxCaml programs.

See `LEAN-LCNF-NOTES.md` for background notes (in-place updates).

## 1. How it works

```
ocamlopt Foo.lean -o foo
    lean                      Foo.lean --> _lean/Foo.olean
    lean --run LcnfExport     --> _lean/Foo.lcnf, _lean/Foo.mli, and the same
                              for every module of Lean's libraries that Foo
                              needs (Init__Prelude.lcnf, ...)
    each new library unit U:  U.mli --> _lean/U.cmi;  U.lcnf --> _lean/U.cmx
                              and the archive _lean/lean_lib.cmxa is remade
    Foo.mli --> Foo.cmi;  Foo.lcnf --> Foo.cmx, Foo.o
    link: unix, lean_runtime, _lean/lean_lib.cmxa, Foo.cmx, and a generated
          entry point when Foo defines main
```

1. **Export (Lean side).** `lean/tools/LcnfExport.lean` is run with
   `lean --run`. For each module it takes the code saved at the end of the
   mono phase (after lambda lifting) and runs Lean's own `toImpure` and
   `explicitBoxing` passes on it. Constructor layouts and box/unbox
   operations are therefore decided by Lean; no reference counting has been
   inserted. The code is written as s-expressions (`.lcnf`), and an OxCaml
   interface for the module is written next to it (`.mli`, by
   `LcnfInterface.lean`).
2. **Units.** Every Lean module is one OxCaml unit, modules of Lean's
   libraries included, named as Dune names the modules of a library:
   `Init.Data.List.Basic` is `Init__Data__List__Basic`. `--closure` exports
   the given modules and every module they refer to, transitively, skipping
   those already exported to the directory, and writes the link order. A
   module is always compiled whole. Nothing depends on Dune.
3. **Translation (OxCaml side).** The library `Lcnf` (`lean/lcnf/`) reads
   the file;
   `from_lcnf/lcnf_to_flambda.ml` translates code and declarations, building
   a `Flambda_unit.t` directly, with the `lcnf_*` modules beside it (names,
   kinds, constructor layout, runtime lookup, globals, environment, term
   building, calls, matching, dependency order, the unit). LCNF that breaks
   what the translation relies on is rejected as malformed.
4. **Driver.** `ocamlopt` accepts `.lean` files (`driver/lean_frontend.ml`):
   it runs Lean and the exporter, which is installed with the compiler,
   compiles what they produce, and at link time adds the libraries Lean code
   needs and, when the last unit comes from a Lean module that defines
   `main`, a generated entry point. Options: `-lean`, `-leanopt`,
   `-lean-dir`, `-lean-root`, `-[no-]lean-stub-missing-externs`,
   `-[no-]lean-task-fibers`. `.lcnf` files can also be compiled directly,
   several in one command. A unit's implementation reads its own `.cmi`, so
   a client compiled against a stale interface is refused at link time.
   Lean units are compiled without floating-point fusion, so that results
   match Lean's bit for bit.
5. **Runtime.** Lean's runtime functions are written in OxCaml, in
   `lean/runtime/` (the installed library `lean_runtime`, which needs
   `unix`); every module has an `.mli`, and `Lean_runtime`'s is the
   compiler's view: the functions Lean code can name. The translator looks
   each `@[extern "c_name"]` up by name in `Lean_runtime` (through its
   `.cmi`) and calls it as an ordinary OxCaml function, so Simplify can
   inline it through the `.cmx`. Unboxed scalars are passed unboxed. An
   extern that is not found there is called as a C function of that name.
   `Lean_types` has the types OxCaml code needs (`Lean_types.Nat.t`,
   arrays, byte and float arrays, `Program.start`).

Tests, all run by `make runtest-lean` against the installed compiler and
in CI by the job "multidomain lean (x86_64-linux)" (section 5): `run.sh`,
differential tests against Lean, compiled with `-dflambda-invariants
-flambda2-kind-checks`, comparing output and exit status; `run_stress.sh`,
the collector- and scheduling-sensitive ones again with a tiny minor heap
and with compaction after every major collection; `run_driver_checks.sh`;
`runtime_checks.ml`, checks of the runtime in OxCaml; `run_benchmarks.sh`
and `run_compile_tests.sh`, Lean's `tests/compile_bench` and
`tests/compile`; `check_extern_signatures.sh`, every runtime entry point
against each Lean declaration naming it. `lcnf_coverage.sh` and
`extern_coverage.sh` report which LCNF constructs, translation cases and
runtime functions the tests reach.

The tests and demos are in `middle_end/flambda2/tests/lcnf/`;
`build_runtime.sh` builds `unix` and the runtime for the boot
compiler, which has neither. `demo/` (OxCaml calling Lean) and
`mandelbrot/` (parallel tasks in Lean, PNG written by OxCaml) are demos.

Licences: files that follow Lean's code are under the Apache License 2.0, as
Lean is: the exporter, and in the runtime the externs, IO, `Expr` functions,
hashing, tasks, references and thunks. The rest is MIT, including the
runtime's arrays, bignums, sharing walk and identity tables.

### Representation

| Lean | Flambda 2 / OxCaml |
|---|---|
| constructor without runtime fields | tagged immediate |
| constructor with fields | immutable block |
| constructor numbering | as OxCaml (see below) |
| unboxed scalar fields | after the pointer fields (mixed block) |
| `UInt8`, `UInt16`, `UInt32`, `Bool`, `Char` | `Naked_immediate` (`int#`) |
| `UInt64` / `USize` | `int64_u` / `nativeint_u` |
| `Float` / `Float32` | `float#` / `float32_u` |
| `Nat`, `Int` | immediate if it fits an `int`, else a bignum |
| `String` | OxCaml `string` |
| `Array α` | versioned array (`lean_array.ml`) |
| `ByteArray` / `FloatArray` | versioned buffers (`lean_sarray.ml`) |
| `Task`, `IO.Promise`, `IO.Ref`, `Thunk` | cells of the runtime |
| `lcVoid` parameter (the `IO` world) | nullary unboxed product |
| `lcErased` | a static closure that returns itself |
| `BaseIO α` | `unit -> 'a` as seen from OxCaml |
| `IO α`, `EIO ε α` | `unit -> ('a, 'e) result` as seen from OxCaml |
| top-level function | closed code + its own static set of closures |
| full application | direct call |
| partial or closure application | call of unknown arity |
| join point / jump | non-recursive continuation / `Apply_cont` |
| `cases` | `Is_int`, `Get_tag` / `Untag_immediate`, `Switch` |
| module-level constant | computed at initialisation, one-field block |
| `initialize` declaration | run at initialisation, in source order |
| declaration of another module | symbol of its unit, resolved via `.cmx` |
| source locations | the Lean declaration's, on all its code |
| `@[noinline]`, `@[inline]` | `Never_inline`; `Always_inline` if not rec. |
| `unreach` | `Invalid` |

Other points:

- Constant and non-constant constructors are numbered separately, in
  declaration order, as OxCaml does. So `List` is `list`, `Option` is
  `option`, `Bool` is `bool`, pairs are tuples, single-constructor
  structures are records. Scalar fields: word-sized ones first, then the
  rest by Lean byte offset. Boxed small scalars are tagged immediates;
  boxed `UInt64`, `Float` etc. are OxCaml boxed numbers.
- Declarations are sorted into strongly connected components and defined in
  dependency order. Recursive references use the `my_depth` / `next_depth`
  coercion, as closure conversion does.
- A call bound to a variable that is immediately returned is a tail call.
- The module block starts with one field per exported declaration, in the
  order of the `.lcnf` file, which is also the order of the `val`s in the
  `.mli`. After those come all other functions and constants of the unit, so
  that units compiled from other Lean modules can refer to them.
- Functions of the runtime (externs), and the `_boxed` wrappers of externs,
  are the only things defined in more than one unit.
- A declaration with unboxed or void parameters, or an unboxed result, is
  exported in its `_boxed` version (Lean generates these).
- The exporter reports Lean's facts only: constructors are named in the code,
  and each unit carries a table of the inductive types it mentions, with
  Lean's layouts. The translator numbers the constructors. Lean's
  `T.ctorIdx` reads the object tag, which is not the constructor index here,
  so that operation is exported as "constructor index of x at type T" and
  expanded by the translator.
- Names are written component by component, so names that print alike
  (`A.«b.c»` and `«A.b».c`) stay distinct.
- Anything unsupported, including a declaration without code, is a
  compilation error that lists every such construct of the unit; with
  `-lean-stub-missing-externs` it is compiled to a call that fails when run.
  `Invalid` is used for Lean's `unreach` only.

### Interface generation

The exporter translates the kernel type of each exported declaration,
mirroring Lean's own type erasure:

- inductive types of the module become variants, structures become records,
  with type parameters; trivial structures (one relevant field) become
  aliases;
- a table maps Lean's library types (`Nat` to `Lean_types.Nat.t`, `List` to
  `list`, and so on); `lean/runtime/lean_types.mli` provides them;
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

## 2. Decisions

Settled:

- **OxCaml constructor numbering** for all Lean inductives. Nothing can be
  shared with code compiled by Lean's C backend or with C written against
  `lean.h`; that was already so, because objects have no Lean header or
  reference count. Lean packages with C shims need the shims rewritten.
- **Runtime in OxCaml, found by name.** `Lean_runtime` must define a value
  named exactly as the C function. Its type is checked against every Lean
  declaration that names it by `check_extern_signatures.sh`.
- **Unchecked accesses out of bounds stop the program**, since Lean only
  uses them with a proof that the index is in range. (They used to read
  `box(0)`, because Lean hoists closed terms out of the conditionals
  guarding them; closed terms are no longer hoisted. See 4.3.)
- **Every Lean module is a unit** (section 1), compiled whole.
- **IO uses `Unix`**, with a few C stubs in `lean_spawn.c` (process
  creation, since `Unix.fork` is refused once a second domain exists;
  `flock`; atomic rename; the monotonic clock).
- **No floating-point fusion in Lean units**, as in Lean's own compiler.
- **Tasks run on domains**, using the standard library only (`Domain`,
  `Mutex`, `Condition`, `Atomic`), and by default each in a fiber: a wait
  performs an effect, so a waiting task gives its domain to another and any
  worker resumes it. The driver sets the fiber stack size
  (`Xfiber_stack_size`, one million words) at link time unless
  `-no-lean-task-fibers` is given or it is set already; with a main stack
  larger than that, tasks do not run in fibers. Redirected standard streams
  belong to the task. The runtime's task, reference and thunk modules are
  checked as `portable`. Lean code is not checked, so, as Lean's runtime
  does (`lean_mark_mt`), a value is visited before another domain can reach
  it (a task's closure and result, a promise's value, what is written to a
  shared reference, each module constant at initialisation), and the
  arrays, references, thunks and tasks found are marked as shared
  (`lean_mark.ml`). A shared array is never updated in place; a shared
  reference is accessed atomically. The visit (`lean_share.ml`) is the one
  place where an unchecked Lean value is declared fit to share. Immutable
  data carries no mark, so it is visited again at each hand-over; the visit
  goes if arrays stop being updated in place.
- **Parallelism needs a tree configured with** `--enable-multidomain
  --enable-poll-insertion`. Otherwise, or with `LEAN_NUM_THREADS=0`, tasks
  run where they are created.
- **Unported externs are a compiler flag.** With
  `-lean-stub-missing-externs`, a call to an extern that `Lean_runtime` lacks
  fails when run, naming the function, instead of leaving an undefined
  symbol. Without it such an extern is a C function, as a user's own would
  be.
- **Object identity** (`ptrAddrUnsafe`) is a number given to an object when
  first asked, kept across minor collections and compaction.

Still to review:

1. **Arrays are versioned** instead of reference counted (see the notes);
   postponed, since they work. `ByteArray` and `FloatArray` use the same
   scheme. Array-heavy code is 2 to 5 times slower than Lean's (section 3).
2. **Small fixed-width integers are `int#`** (untagged immediates), not the
   new `uint8_u` etc. types. Signed ones travel as their unsigned bit
   patterns, as in Lean.
3. **`Nat` and `Int`** are immediates when they fit an OxCaml `int`,
   otherwise an immutable record of 31-bit limbs. The arithmetic is written
   in OxCaml (Karatsuba, Knuth division); there is no GMP.
4. **Panics** print and return the default, as in Lean, or abort with
   `LEAN_ABORT_ON_PANIC`; "exponent too big" and "invalid numeral" raise
   `Failure` instead of aborting. A failing `initialize` action raises
   `Failure` from the module initialiser (being changed, see 4.1).
5. **`.mli` as text from the exporter**, compiled by `ocamlopt` as usual,
   rather than a signature built inside the compiler.
6. **Lean version constants** (version numbers, git hash) are written into
   the runtime by hand for the toolchain in use; the platform target is
   generated when the runtime is built.

## 3. What has been shown to work

- **Tests:** the suites of section 1, run by `make runtest-lean` and in
  CI, with no "unsupported" reports.
- **Lean's own benchmark programs** (`tests/compile_bench`): all but eight
  (which need the elaborator, the kernel, the language server or the whole
  Lean library initialised). They include the hash map, tree map and
  persistent hash map benchmarks, a linear arithmetic solver, Lean's new
  formatter, and a round trip through Lean's language-server data
  structures.
- **A third-party program:** a ray tracer (`kmill/lean4-raytracer`, two
  modules, floating point, tasks, a shared random generator, file output).
  Run serially its image is byte for byte that of Lean's single-threaded
  build.
- **Cross-unit inlining:** Lean functions into an OxCaml client, runtime
  functions into Lean code, Lean functions of one module into another.
- **Tasks in fibers:** a task that waits for one suspended beneath it no
  longer deadlocks at the domain limit.
- **A Mandelbrot demo:** parallel tasks and unboxed floats in Lean, an
  OxCaml client writing the PNG.
- `-g` backtraces name Lean source lines.

Measurements against Lean's native build of the same sources (2026-12-17,
installed compiler, `-O3`, arm64 macOS, best of three; the full table and
scripts are in the session notes):

- **Lean's benchmark suite at its benchmark sizes**, wall time ratio
  OxCaml/Lean, all outputs identical:
  - faster: `sigmaIterator` 0.49, `rbmap_library` 0.55, `binarytrees.st`
    0.56, `rbmap` 0.63, `rbmap_fbip` 0.66, `binarytrees` 0.78, `unionfind`
    0.88, `rbmap_checkpoint2` 0.97;
  - within 2x: `treemap` 1.10, `liasolver` 1.17, `fmtSExprFull` 1.28,
    `nat_lit` 1.34, `phashmap` 1.54, `qsort` 1.86, `deriv` 1.88,
    `hashmap` 2.00;
  - slower: `rbmap_checkpoint` 2.5 and `io_compute` 3.3 (not
    investigated), `const_fold` 2.7 and the formatter benchmarks 6.7 to 40
    (deep recursion: stack scanning, 4.1), `nat_repr` 3.8,
    `nat_string_conversion` 226, and `nat_parse_big`/`nat_repr_big` time
    out (quadratic bignum text conversion: the first performance item).
- **Mandelbrot demo**, samples plus pixels: one thread 549 against 556 ms
  (1200x800, 2,000 iterations) and 4,311 against 4,352 ms (4800x3200, 300
  iterations); all cores 71 against 64 ms and 420 against 373 ms. The
  remaining parallel gap is the versioned arrays (a handle and a log entry
  per update) in the histogram phase.
- **Ray tracer** (`kmill/lean4-raytracer`, its 10 tasks): 46 s against
  733 s at 500x333; with one task at 60x40, 0.14 to 0.38 s against 2.4 s,
  same image. Lean's time here is inflated by a known Lean regression
  (leanprover/lean4#13383): Lean's reset/reuse makes `Hittable.hit`
  allocate at each call. With the borrow annotation suggested there
  (`(obj : @& Hittable)`), Lean takes 2.5 s instead of 10.6 s at 60x40
  and 15.7 s instead of 66.9 s at 150x100 on all cores; OxCaml is
  unaffected (0.9 and 4.4 s). With one task at 60x40 the annotation makes
  no clear difference to Lean (2.2 to 2.6 s). Benchmark figures quoted for
  Lean should use the annotated source.

## 4. What remains

### 4.1 Runtime

- **Bignum conversion to and from text is quadratic** (`lean_nat.ml`):
  the worst benchmark results (226x, and two time-outs). Divide and
  conquer conversion is the fix; it is entirely ours.
- **Stack scanning under deep recursion.** Every minor collection visits
  every frame of the stack and looks up its frame descriptor, so a program
  100,000 frames deep pays for all of them at each collection. A larger
  minor heap by default is done: `Lean_types.Program.start` sets 8M words
  unless `OCAMLRUNPARAM` sets a size. The real remedy is generational stack
  scanning in the OxCaml runtime: only the frames that have run since the
  previous minor collection. Upstream ocaml/ocaml#13594 does it for arm64,
  POWER, RISC-V and s390x only (a mark bit in the saved return address);
  x86-64 has no accepted design. Under discussion; nothing to do yet.
- **Default stack size** of the main stack for Lean programs.
- **Arrays** and **bignum conversion to and from text**, as in section 3.
  String append, push and set are quadratic too (a growable representation
  is needed).
- **Whole-library initialisation.** Lean's `main` initialises every module of
  the Lean library; here only imported modules are linked. Programs that
  rely on registrations made elsewhere do not work: Lean's parser (the
  `parser` benchmark, 243 units) compiles and initialises but parses
  nothing.
- **Tasks:** without fibers, a waiting task keeps its domain and the pool
  grows up to 96 workers; a dropped promise resolves only when the
  collector finds it unreachable; a dropped task is not cancelled.
- **Not implemented:** Lean's kernel, elaborator, interpreter and module
  loader (which `-lean-stub-missing-externs` turns into failures when
  called); the libuv-based asynchronous IO of `Std.Internal`.
- **Inline-pattern externs** (`@[extern c inline "..."]`) are not supported.
- **User `@[extern]` functions** are called as C functions with OxCaml
  values, through `caml_c_call`, with "arbitrary effects".
- **Smaller:** error codes of file operations come from the text of
  `Sys_error` (`Unix.openfile` would give them exactly); handles opened for
  reading and writing seek, so they fail on files that cannot; at exit the
  pool can look idle just before a woken worker resumes; running out of
  file descriptors is handled by collecting and retrying once, untested;
  `lean_spawn.c` still has an unused bytecode entry point.

### 4.2 Interface

- Alias modules, so that OxCaml code can write `Init.Data.List.Basic.foo`
  instead of `Init__Data__List__Basic.foo` (plain generated OxCaml source).
- `main` is typed `unit -> (unit, Obj.t) result`: `IO.Error` is not mapped to
  the runtime's `io_error` type.
- Declarations with more than 16 parameters: Lean's `_boxed` version takes an
  array; not handled.
- `Int8`..`Int64` appear as the unsigned types holding the bit pattern.
- Type parameters are unconstrained; `: value` annotations may be wanted.
- Nothing checks that a unit's `.mli` and `.lcnf` came from the same
  export (stale clients are now refused at link time).
- Unboxed types in signatures (`float#` parameters and results) instead of
  `_boxed` versions.
- `Lean_types.Array` only offers `length`, `get`, `of_list`, `to_list`;
  `Byte_array` and `Float_array` add `to_bytes`/`of_bytes` and
  `to_floatarray`/`of_floatarray`.

### 4.3 Translation

- **In progress: closed terms and float literals computed once** instead
  of at each use. To check with it: unchecked accesses now stop the program
  when out of bounds (section 2), so a closed term must not be evaluated
  where Lean's guard would have kept it from running.
- **Large constructors as single blocks** (requested). A constructor with
  more object fields than fit in one Lean object (more than 256,
  `maxCtorNumObjs`) is lowered by Lean's `toImpure` into a chain: the
  object keeps the first `spillLinkIdx` fields and its last field points to
  a "spill" object with the next ones, and so on. That chain is what gets
  compiled today; such a type has no OxCaml declaration, and the case is
  untested. The aim is one OxCaml block with all the fields, after which
  the interface generator can declare such types. Two routes:
  - *Recognise Lean's pattern in the translator* (preferred). Construction
    is easy: the spill objects are `ctor`s of `C.spill`, bound just before
    the `ctor` of `C` that takes the last as its final argument, so they
    can be flattened into one allocation. Projection is hard: nothing marks
    `oproj spillLinkIdx x` as a link rather than a field. Handles, none
    tried: Lean binds every link to a variable named `_spill`
    (`lowerSpillObjs`) right before the projection or at the head of a
    `cases` arm, so a `_spill` bound to `oproj spillLinkIdx x` and used
    only as the base of further `oproj`s can be removed, `oproj i spill` at
    depth `d` becoming field `d * spillLinkIdx + i` of `x` (the translator
    should refuse a `_spill` used otherwise); inside a `cases` arm the
    constructor is known, without the name; or the exporter could mark
    link projections, with a hook in or a patch to a Lean pass. Also to
    check: updates of fields beyond the first object, and that the mixed
    layout and the offsets in the inductive table use the flat field list.
  - *A lowering pass of our own*, replacing `toImpure` for these
    constructors (or altogether; see "export before lowering" in the
    notes). Robust, but larger, and it has to follow Lean's pass.
- Extern constants (zero-parameter externs).
- Big `Nat` literals are parsed from a string each time they are evaluated.
- Large literals: a 20,000-element array literal takes a minute to compile
  and 100,000 does not finish, in the backend after code generation.
- Signed narrow arguments to C functions are not sign-extended.
- Debug information is per declaration (LCNF has no finer positions);
  columns are approximate.
- `@[specialize]` and `@[macro_inline]` are not carried across (Lean has
  already acted on them).
- **Erased and void without `()`** (low priority). Void parameters are
  already nullary unboxed products. Parameters typed `lcErased` are still
  passed and could be dropped at direct calls (Lean's `_boxed` versions
  cover closure calls); a runtime function left with no parameters takes
  `unit` and should take `unit#`, and the `.mli` could then describe the
  function itself rather than its `_boxed` version. Unchecked: how a
  function whose only parameter is `unit#` behaves as a first-class value.

### 4.4 Units and building

- **Code size and start-up.** Whole modules are linked: the JSON test is
  10 MB against 2.6 MB when only what it used was compiled, and every linked
  unit's constants are initialised at start-up.
- **Build tool.** The driver compiles library units one at a time, in one
  process, and keeps them in `_lean`; units missing from the archive are
  rebuilt. A real build wants per-unit dependencies (the `.deps` files) and
  parallel compilation (see 4.6, `import Lean`). Stale exports: 4.7.
- **Link order.** Library units are archived, and so initialised, in an
  order that depends only on which units there are and their dependencies.
  Units given on the command line are initialised in that order, so
  imported modules have to be listed in Lean's import order.
- **Linking every imported module.** Lean links and initialises every
  module in the import closure of the program's root, used or not. Here a
  library module is linked only if something refers to it or it has
  `initialize` declarations, so the top-level constants of an unused module
  are never evaluated. That shows only when evaluating one has an effect (a
  panic, `dbgTrace`) or a cost. The driver could require the whole closure
  from the `.deps` files (not `ui_force_link`, which takes the whole
  archive); that means compiling all of `Init` (and `Std` or `Lean`) for
  every program, so it waits on a prebuilt library.
- **Going through `LEAN-SEMANTIC-DIFFERENCES.md`** for differences that
  are cheap to remove (low priority); five are in progress (4.1).

### 4.5 Memory management

Arrays: versioned, as described in the notes. Since 2026-12-17 arrays that
have only held immediates use unscanned buffers and logs and copy with
memmove, and the in-place path is a few comparisons. What remains costs a
new handle and a log entry per update; only uniqueness information
(interprocedural, or carried over from Lean's ownership analysis) removes
it: a decision (section 4.9). Arrays of boxed elements are about 4x slower
than Lean on updates, because the log of an array over about 120 elements
is in the major heap and each replaced young element is promoted; chunked
logs that die young are estimated at 2-3x.

### 4.6 Driver, exporter and testing

- **Where the compiled Lean library comes from.** The modules of `Init`,
  `Std` and `Lean` that a program uses have to be compiled to OxCaml units
  too. Today the driver exports and compiles them on demand into a
  directory that is reused, with an archive of them to link against. A
  prebuilt library (about 1,200 modules for `Init` and `Std`, compiled once
  into an installed `.cmxa`) is the next step. Possibilities, not yet
  weighed: building `Init` and `Std` with the compiler (simplest to use; the
  build then needs a Lean toolchain and takes some twenty minutes longer);
  a separate package per Lean toolchain; a cache shared between projects,
  keyed by the Lean and OxCaml versions; or rules of the build system that
  export and compile each library module as an ordinary dependency.
- **Exporter.** `LcnfExport.lean` (about 820 lines) exports code;
  `LcnfInterface.lean` (about 660 lines) chooses what is exported to OxCaml
  and writes the `.mli`. Later, perhaps: export before lowering and lower in
  OxCaml (notes). Open points:
  - `@[export]` is honoured when the target is in an imported module.
    Lean's forward declarations across a module cycle (`lean_whnf` and
    about forty others) are not; they need a table filled at
    initialisation;
  - it runs the initialisers of the modules it loads;
  - the list of names that the runtime itself exports is kept by hand.
- **`meta` imports.** The exporter does not skip them (found by the
  `module` compile test). Worth more than the other exporter points.
- **Lean version coupling.** The exporter uses Lean compiler internals; the
  version it works with is in `lean/tools/lean-toolchain`, a nightly. The
  `_lean` directory records the Lean and compiler versions that made it,
  but nothing checks that the Lean in use is the one named there.
- **Flambda modes.** Only normal mode works; classic mode is refused.
- **Other backends.** Native only; `ocamlc` refuses these files.
- **Tests** need a Lean toolchain, so they are a `make` target and a CI
  job, not part of the testsuite. The `chmod` test assumes it is not run
  as root.
- **Compile tests that `import Lean`** (low priority; 7 of the skipped
  ones). Measured: the import closure is 1,572 library units, 654 of them
  with initialisers; exporting takes about 134 s and 262 MB; compiling is
  estimated at 25 to 45 minutes serially and about 3.5 GB; 159 runtime
  externs those modules name are missing. Needed: an opt-in target and CI
  job; compiling library units in parallel by dependency level from the
  `.deps` files (about 3x on 4 cores, measured); an export-only driver
  flag; handling of required units when `.lcnf` files are compiled
  directly. Best done after, or together with, a prebuilt Lean library.

### 4.7 Left from the code review

A review of the whole prototype found no miscompilation of supported input.
It has been worked through. Fixed, among others: in the driver, stale
interfaces under `-opaque`, several `.lcnf` files per command, the archive
order, rebuilding missing archived units; in the translator, names that
printed alike, applied erased values, byte-array literals, malformed LCNF;
in the runtime, identities across compaction, `deepCopy`,
`isExclusiveUnsafe`, `Expr` budgets and order, `scaleB`, child processes and
pipes, clocks, file locks, `renameIfNew`, thread identifiers, stack
overflows, an `.mli` per runtime module. What is left:

1. **Type safety for OxCaml clients** of generated interfaces and of the
   runtime: an abstract `Lean_obj` type with `to_obj`/`unsafe_of_obj`,
   marking the ABI modules internal, and requiring portability with OxCaml
   modes. A written spec for the modes part exists and awaits a decision;
   nothing is implemented.
2. **Consistency and concurrent use of the `_lean` cache.** A library
   module is skipped when its `.deps` file exists, so a change to a library
   source goes unnoticed. The version file records only the Lean version
   and the `.cmx` format, so a library unit is not recompiled when the
   compiler or the runtime changes. Concurrent compilations sharing `_lean`
   are not coordinated.
3. **Structured dependency metadata** instead of scanning `.lcnf` text in
   the driver; now easy, since `Lcnf` is its own library.
4. **A per-finding audit** that every finding has a named test.

### 4.8 Code review of 2026-12-17

Four reviews covered everything from the merge base (541d77df16c): arrays,
the rest of the runtime, the exporter/reader/translator, and the driver,
build, tests, docs and the block-layout change. No miscompilation, no
ill-formed Flambda, no wrong arithmetic and no GC-safety or data-race bug
in the arrays were found. Already fixed and committed: the false-pass
hazards of the test scripts (signature check, archive order, nonzero
exits, time-outs, stderr and arguments in `run.sh`, stress rebuilds, a
work directory per compiler, demos checked), closed terms and boxed
constants of hygienic declarations, platform detection, string
comparisons, `kill` under the lock, `address_hash`. The confirmed
differences that stay are in `LEAN-SEMANTIC-DIFFERENCES.md`. Open, in
priority order:

1. **Runtime bugs, confirmed by running:**
   - a fatal runtime error in a task (an internal panic, `Nat.pow` with a
     huge exponent, stack overflow, out of memory) does not end the
     program, and on the main domain exits 2 where Lean exits 1: panics
     must print, honour `LEAN_ABORT_ON_PANIC` and exit 1 from any domain;
   - a task started on a waiting worker, or run inline by `Task.get`,
     inherits the waiter's redirected streams; in the first case a stream
     can then be used from two domains (a race). A starting task must get
     no streams (synchronous tasks excepted);
   - a full major collection on every blocking read from a child's pipe
     while a pipe to some child's stdin is open (45 ms per round trip on a
     large heap); `Child.wait` likewise;
   - every dedicated task takes a 64 MiB minor heap (two stop-the-world
     minor collections per task), and a minor heap size given at link
     time is overridden by the default.
2. **Exporter:** constants are not ordered against `initialize` actions
   within a module (fix: put every zero-parameter declaration with code
   into the init order); a closed call to another member of a mutual
   block is computed once (fix: pass the real SCC).
3. **Driver and `_lean` cache** (from reading): an interrupted build can
   leave `lean_lib.cmxa` stale for good (`LIBRARY` is written before the
   archive); cached library units keep the flags of the first compile
   (`-g`, `-lean-stub-missing-externs`, `-for-pack`, `-opaque`); compiler,
   runtime and exporter changes are not detected; concurrent compiles are
   not locked; OxCaml units listed before the first Lean unit cannot use
   the Lean libraries (link order); the forced CFG passes for Lean units
   cannot be turned off by an explicit `-no-...` flag (should be defaults
   that a flag overrides); `-c -o other.cmx Foo.lean` gives an unlinkable
   unit; `-lean-root .` with absolute paths; `ocamlc Foo.lean` prints the
   whole usage; `-a`/`-shared`/`-pack` outputs get no Lean libraries.
4. **Reader robustness:** numbers are not validated (`(u8 300)`,
   negative `Nat`, `0x` forms), ill-kinded input dies inside Flambda
   instead of "malformed LCNF", tags are not range-checked, unknown atoms
   and bad offsets accepted; a reached `unreach` gives a misleading
   message; nothing in the compiler checks a runtime function against the
   Lean extern's signature (only the test script does).
5. **Arrays:** a rollover costs the buffer's capacity, not the array's
   size (a stack that grew large and was popped back reallocates its whole
   buffer every size + 16 updates: cap the new buffer near twice the
   size); `ByteArray.shrink` always copies; `Array.mkEmpty n` zero-fills a
   scanned block; a stale comment on unchecked accesses; the runtime's
   internal array modules are installed and reachable by OxCaml clients.
   Work in progress for the first two (uncommitted in the worktree, also
   saved as a patch) was interrupted.
6. **Array tests are not sufficient.** The existing checker verifies one
   random version on a quarter of the steps and no representation
   invariant, and nothing shows it catches mutants. A replacement
   model-based checker (every kept version after every step, white-box
   invariants, five element kinds, exact rollover boundaries, two domains,
   deep copy and sharing of old versions), differential Lean tests for the
   edges, and 22 mutants of `lean_array.ml`/`lean_sarray.ml` have been
   written in scratch, not yet merged or run beyond two seeds.
7. **Smaller:** `Lean_identity` weak arrays cleaned by their owner domain
   outside the table's lock (very low probability; compact into a fresh
   weak array); `Sys_error` texts outside the table become `otherError`
   with code 0; `lean_version.ml` hard-codes a Darwin version; the
   uncommitted CI change pinning elan to a release was not verified; the
   block-layout heuristic has no test of its own (better as its own PR
   against `main`, with a loop as the test: on `main` today
   `-cfg-block-layout` does not improve such a loop).

### 4.9 Decisions for the owner

1. **Uniqueness for arrays** (the remaining array cost, and Mandelbrot's
   parallel gap).
2. **Sharing re-walks unmarked structure every time** a value is written
   to a shared reference, captured by a task or returned by one (about 50
   ns per block: an `initialize`d reference holding a large list or tree
   that is updated in a loop is quadratic), and **arrays reached through a
   shared reference are copied at every update** (20,000 pushes: 8.8 s).
   Candidates: a record of shared roots (weak table), a mark bit in
   constructors, or thawing an array that a reference hands back.
3. **Chunked array logs** for arrays of boxed elements (2-3x estimated;
   touches the soundness arguments of `lean_array.ml`).
4. **Loop-state tuples** are allocated every iteration because the
   exporter erases structure types; carrying constructor shapes would let
   Simplify unbox them (large change).
5. **Modes spec** (type safety for OxCaml clients, 4.7 item 1).
6. **Missed optimisations in OxCaml** found on the way: draft issues
   written, not posted (division zero test kept after a guard; builtin
   externals still referencing their C symbol; `box (unbox y)` copying;
   polymorphic `max` after `Obj.obj`; `Int64.to_float` of a constant not
   folded and `Int32`/`Nativeint` float conversions as C calls; stdlib
   unsigned division not using the primitives; `Obj.repr` of a constant
   opaque across modules; tracking the CFG passes that are off by
   default). The arm64 `dmb ishld` before every word store is already
   covered by PR #7790 and issues #8187, #8205, #8033, #8035.

## 5. Test status

`make runtest-lean` on the installed compiler at 2026-12-17: the OxCaml
runtime checks, 69 differential tests, the stress runs, the driver checks,
Lean's benchmark programs, Lean's compile suite (101 passed, 24 skipped
with reasons, 0 known failures) and the extern signature check (675 of
675) all pass. The test-script fixes of 4.8 landed after that run.

## 6. Suggested order from here

1. The runtime bugs of 4.8 item 1, then the array tests (item 6, with the
   mutation run) and the array fixes (item 5).
2. Subquadratic bignum text conversion (4.1).
3. The driver and cache fixes (4.8 item 3), then the exporter (item 2) and
   reader robustness (item 4).
4. The decisions of 4.9, in particular uniqueness and sharing.
5. Stack scanning (4.1), once there is a design for x86-64.
6. A prebuilt Lean library, then the compile tests that `import Lean`.
7. More third-party programs: candidates are listed in the notes.
