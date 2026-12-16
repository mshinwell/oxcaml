# Linking Lean code into OxCaml via Flambda 2: plan

Status as of 2026-12-16. `LEAN-USER-GUIDE.md` says how to use it.

The aim is to compile Lean code to ordinary OxCaml compilation units (`.cmx`,
`.o`, `.cmi`) by translating Lean's LCNF intermediate language straight into
Flambda 2, so that Lean code can be linked into, called from and inlined into
OxCaml programs.

See `LEAN-LCNF-NOTES.md` for background notes (in-place updates).

## 1. How it works

```
ocamlopt -c Foo.lean
    lean                      Foo.lean --> _lean/Foo.olean
    lean --run LcnfExport     --> _lean/Foo.lcnf, _lean/Foo.mli, and the same
                              for every module of Lean's libraries that Foo
                              needs (Init__Prelude.lcnf, ...)
    each new library unit U:  U.mli --> _lean/U.cmi;  U.lcnf --> _lean/U.cmx
                              and the archive _lean/lean_lib.cmxa is remade
    Foo.mli --> Foo.cmi;  Foo.lcnf --> Foo.cmx, Foo.o
ocamlopt unix.cmxa lean_runtime.cmxa _lean/lean_lib.cmxa Foo.cmx main.cmx
```

1. **Export (Lean side).** `middle_end/flambda2/from_lcnf/export/` holds a
   Lean script (`lean --run`). For each module it takes the code saved at the
   end of the mono phase (after lambda lifting) and runs Lean's own
   `toImpure` and `explicitBoxing` passes on it. Constructor layouts and
   box/unbox operations are therefore decided by Lean; no reference counting
   has been inserted. The code is written as s-expressions (`.lcnf`), and an
   OxCaml interface for the module is written next to it (`.mli`).
2. **Units.** Every Lean module is one OxCaml unit, modules of Lean's
   libraries included, named as Dune names the modules of a library:
   `Init.Data.List.Basic` is `Init__Data__List__Basic`. `--closure` exports
   the given modules and every module they refer to, transitively, skipping
   those already exported to the directory, and writes the link order. A
   module is always compiled whole. Nothing depends on Dune.
3. **Translation (OxCaml side).** `from_lcnf/lcnf.ml` reads the file;
   `from_lcnf/lcnf_to_flambda.ml` translates code and declarations, building
   a `Flambda_unit.t` directly. Its helpers are modules beside it: names and
   symbols (`lcnf_names`), kinds (`lcnf_types`), constructor layout
   (`lcnf_ctor`), runtime lookup (`lcnf_runtime`), tables of globals
   (`lcnf_globals`), the environment (`lcnf_env`), term building
   (`lcnf_build`), calls (`lcnf_calls`), matching (`lcnf_match`), dependency
   order (`lcnf_dependencies`) and the unit as a whole (`lcnf_unit`).
4. **Driver.** `ocamlopt` accepts `.lean` files (`driver/lean_frontend.ml`):
   it runs Lean and the exporter, which is installed with the compiler, and
   compiles what they produce. Options: `-lean`, `-leanopt`, `-lean-dir`,
   `-lean-root`. A `.lcnf` file can also be compiled by itself: the
   translation, then Simplify, To_cmm and the backend as usual.
5. **Runtime.** Lean's runtime functions are written in OxCaml, in
   `lean_runtime/` (the installed library `lean_runtime`, which needs
   `unix`). The translator looks each `@[extern "c_name"]` up by name in the
   `Lean_runtime` module (through its `.cmi`) and calls it as an ordinary
   OxCaml function, so Simplify can inline it through the `.cmx`. Unboxed
   scalars are passed unboxed. An extern that is not found there is called as
   a C function of that name. `Lean_types` has the types OxCaml code needs
   (`Lean_types.Nat.t`, ...).

Tests: `from_lcnf/tests/run.sh` compiles each test module with the driver
and compares what it prints with what Lean itself prints; a test defines
`results : List String` or `main`. `tests/run_benchmarks.sh` does the same
for the benchmark programs of Lean's repository, against the expected
output kept there. `make runtest-lean` runs both against the installed
compiler, and CI runs it in one job. `from_lcnf/lean-toolchain` names the
Lean version. `tests/build_runtime.sh` builds `unix` and the runtime for the
boot compiler, which has neither.

Licences: files that follow Lean's code are under the Apache License 2.0, as
Lean is: the exporter, and in the runtime the externs, IO, `Expr` functions,
hashing, tasks, references and thunks. The rest is MIT, including the
runtime's arrays, bignums, sharing walk and identity tables.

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
| `Array α` | a versioned array (`lean_runtime/lean_array.ml`): updates happen in place, and an array that has been updated is copied if it is used again |
| `ByteArray` / `FloatArray` | versioned buffers on the same scheme (`lean_runtime/lean_sarray.ml`) |
| `Task`, `IO.Promise`, `IO.Ref`, `Thunk` | cells of the runtime; tasks run on a pool of domains (section 2) |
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
| declaration of another Lean module | symbol of that module's OxCaml unit; calls are resolved by Simplify through its `.cmx` |
| source locations | that of the Lean declaration (generated helpers take their parent's), on the code and everything in it |
| `@[noinline]`, `@[inline]` | `Never_inline`; `Always_inline` when not recursive |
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
- Anything unsupported is a compilation error that lists every such
  construct of the unit; with `-lean-stub-missing-externs` it is compiled to a
  call that fails when run. `Invalid` is used for Lean's `unreach` only.

### Interface generation

The exporter translates the kernel type of each exported declaration,
mirroring Lean's own type erasure:

- inductive types of the module become variants, structures become records,
  with type parameters; trivial structures (one relevant field) become
  aliases;
- a table maps Lean's library types (`Nat` to `Lean_types.Nat.t`, `List` to
  `list`, and so on); `lean_runtime/lean_types.mli` provides them;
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
  named exactly as the C function. Its type is trusted to match the Lean
  declaration.
- **Unchecked accesses tolerate being out of bounds.** Lean hoists closed
  terms out of the conditionals guarding them, so `a[i]` with an
  out-of-range `i` can run at module initialisation; in C this reads
  garbage harmlessly. Here it reads `box(0)`. (The alternatives were to turn
  off closed-term extraction or to make hoisted constants lazy; both cost
  more.)
- **Every Lean module is a unit** (section 1), compiled whole.
- **IO uses `Unix`.**

- **Tasks run on domains**, using the standard library only (`Domain`,
  `Mutex`, `Condition`, `Atomic`). The runtime's task, reference and thunk
  modules are checked as `portable` by the type checker. Lean code is not
  checked, so, as Lean's runtime does (`lean_mark_mt`), a value is visited
  before another domain can reach it: the closure of a task, its result, the
  value of a promise, anything written to a shared reference, and each
  constant of a module when it is initialised. The arrays, references,
  thunks and tasks found are marked as shared. A shared array is never
  updated in place; a shared reference is read and written atomically. The
  visit (`lean_runtime/lean_share.ml`) is the one place where an unchecked
  Lean value is declared fit to share. Ordinary immutable data carries no
  mark, so it is visited again each time it is handed over; this visit is
  tied to the array scheme and goes if arrays stop being updated in place.
- **Parallelism needs a tree configured with** `--enable-multidomain
  --enable-poll-insertion`. Otherwise, or with `LEAN_NUM_THREADS=0`, tasks
  run where they are created.
- **Unported externs are a compiler flag.** With
  `-lean-stub-missing-externs`, a call to an extern that `Lean_runtime` lacks
  fails when run, naming the function, instead of leaving an undefined
  symbol. Without it such an extern is a C function, as a user's own would
  be.

Still to review:

1. **Arrays are versioned** instead of reference counted (see the notes);
   postponed, since they work. `ByteArray` and `FloatArray` use the same
   scheme. Array-heavy code is 3 to 5 times slower than Lean's (section 3).
2. **Small fixed-width integers are `int#`** (untagged immediates), not the
   new `uint8_u` etc. types. Signed ones travel as their unsigned bit
   patterns, as in Lean.
3. **`Nat` and `Int`** are immediates when they fit an OxCaml `int`,
   otherwise an immutable record of 31-bit limbs. The arithmetic is written
   in OxCaml (Karatsuba, Knuth division); there is no GMP.
4. **Panics** print to stderr and return the default, as in Lean; "exponent
   too big" and "invalid numeral" raise `Failure` instead of aborting. A
   failing `initialize` action raises `Failure` from the module initialiser.
5. **`.mli` as text from the exporter**, compiled by `ocamlopt` as usual,
   rather than a signature built inside the compiler.
6. **Lean version constants** (version numbers, git hash, platform target)
   are written into the runtime by hand for the toolchain in use.

## 3. What has been shown to work

All on arm64 macOS, with a tree configured for multiple domains.

- **Tests:** `tests/run.sh`, 31 differential tests against Lean itself, all
  passing (section 5), with `-dflambda-invariants -flambda2-kind-checks` on
  every compilation and no "unsupported" reports. The task tests were also
  run 50 times each, and with 0, 1 and 2 workers, without a failure.
- **Lean's own benchmark programs** (`tests/compile_bench` in Lean's
  repository): 31 of them build and run; the 27 with an expected output
  match it. They include the hash map, tree map and persistent hash map
  benchmarks, a linear arithmetic solver, Lean's new formatter, and a
  round trip through Lean's language-server data structures (119 units).
- **A third-party program:** a ray tracer (`kmill/lean4-raytracer`, two
  modules, floating point, tasks, a shared random generator, file output).
  Run serially its image is byte for byte that of Lean's single-threaded
  build.
- **Lean's parser** (`parser` benchmark, 243 units) compiles, links with
  `-lean-stub-missing-externs` and initialises, but parses nothing: Lean's
  own `main` initialises the whole Lean library, where the command parsers
  are registered, and here only the modules the program imports exist.
- **Cross-unit inlining:** Lean functions into an OxCaml client, runtime
  functions into Lean code, Lean functions of one module into another.
- `-g` backtraces name Lean source lines.

Times against Lean's native code (one run each):

| Program | OxCaml | Lean |
|---|---|---|
| ray tracer, 500x333, 10 tasks | 128s | 596s |
| ray tracer, 60x40, 10 tasks | 1.6s | 8.6s |
| ray tracer, 60x40, one thread | 15.1s | 25.0s |
| `rbmap 2000000` | 0.50s | 0.49s |
| `binarytrees 21` (tasks) | 1.2s | 0.64s |
| `deriv 10` | 1.6s | 0.57s |
| `unionfind 3000000` (arrays) | 4.3s | 1.5s |
| `qsort 400` (arrays) | 7.2s | 1.4s |
| `const_fold 23` (recursion 4 million deep) | 4.5s | 1.0s |
| `io_compute` (byte arrays, boxed `UInt64` array sort) | 33s | 2.7s |
| `nat_string_conversion` (bignums; Lean uses GMP) | 5.4s | 0.18s |
| `fmtFlatten` (deep recursion) | 48s | 1.0s |
| `fmtJson` (deep recursion) | 34s | 0.5s |

What the slow ones have in common:

- **Deep recursion.** Lean code recurses deeply without tail calls, and every
  minor collection scans the whole stack. `fmtFlatten` spends nearly all its
  time there; a minor heap of 32M words (`OCAMLRUNPARAM=s=32M`) takes it
  from 48s to 16s. Such programs also need a large stack: Lean runs `main`
  on a thread with one, and here it takes `ulimit -s` and
  `OCAMLRUNPARAM=Xmain_stack_size=...`.
- **Arrays.** Two small allocations and an indirection per update.
- **Bignum printing and parsing** are quadratic.

Not done: `make -s ci`; any test in the testsuite; anything on Linux; a full
`make -s` since the runtime gained its task modules and C file (the dune
rules for those are unbuilt; the tests build the runtime with a script).

## 4. What remains

### 4.1 Runtime

- **Stack scanning under deep recursion.** Every minor collection visits
  every frame of the stack and looks up its frame descriptor, so a program
  100,000 frames deep pays for all of them at each collection. Two remedies:
  - a larger minor heap by default for Lean programs, which is cheap and
    gives 2 to 4 times. Done: `Lean_types.Program.start` sets 8M words
    unless `OCAMLRUNPARAM` sets a size;
  - in the OxCaml runtime, scanning only the frames that have run since the
    previous minor collection. A frame that has not been returned into since
    then holds no pointer into the minor heap, so the scan can stop at a
    watermark (kept, for instance, by replacing the return address at the
    watermark with a stub that lowers it). This would help any deeply
    recursive OxCaml program, and is a project of its own.
- **Default stack size** for Lean programs.
- **Arrays** and **bignum conversion to and from text**, as in section 3.
- **`main`:** done. When the last unit of a program comes from a Lean
  module that defines `main`, the driver generates the entry point; it also
  adds the libraries Lean code needs to the link.
- **Whole-library initialisation.** Lean's `main` initialises every module of
  the Lean library; here only imported modules are linked. Programs that
  rely on registrations made elsewhere (the parser) do not work.
- **Tasks:** dedicated tasks get a domain each while there are fewer than 96
  domains, then run in the pool; a dropped promise resolves only when the
  collector finalises it; standard-stream redirection is per domain, not per
  task.
- **Blocked tasks stay on their worker's stack.** When no domain can be
  added and every worker is blocked, a blocked worker runs a queued task
  itself, and cannot go back to its own until that one finishes. A task run
  that way which waits on something suspended beneath it deadlocks, and the
  nesting uses stack. The remedy is to take blocked tasks off the stack
  (effects), or to have no limit on domains.
- **Approximations:** `getTID` is the PID; file locks are per process
  (`lockf`), not per handle; the monotonic clock is the wall clock, clamped;
  the platform target is a constant; `ShareCommon` is the identity; standard
  output is flushed at exit and not at each line.
- **Not implemented:** Lean's kernel, elaborator, interpreter and module
  loader (about 55 functions, which `-lean-stub-missing-externs` turns into
  failures when called); the libuv-based asynchronous IO of `Std.Internal`.
- **Process creation** is a C function (`lean_spawn.c`), because `Unix.fork`
  is refused once a second domain exists. It is the only C in the runtime.
- **Inline-pattern externs** (`@[extern c inline "..."]`) are not supported.
- **User `@[extern]` functions** are called as C functions with OxCaml
  values, through `caml_c_call`, with "arbitrary effects".

### 4.2 Interface

- Alias modules, so that OxCaml code can write `Init.Data.List.Basic.foo`
  instead of `Init__Data__List__Basic.foo` (plain generated OxCaml source).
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
- `Lean_types.Array` only offers `length`, `get`, `of_list`, `to_list`.

### 4.3 Translation

- **Large constructors as single blocks** (requested). A constructor with
  more object fields than fit in one Lean object (`maxCtorNumObjs`) is
  lowered by Lean's `toImpure` into a chain: the constructor object keeps
  the first `spillLinkIdx` fields, and its last field points to a "spill"
  object holding the next ones, and so on. Today that chain is what gets
  compiled, such a type has no OxCaml declaration (the interface generator
  gives up on it), and the case is untested. The aim is one OxCaml block
  with all the fields. Two routes:
  - *Recognise Lean's pattern in the translator* (preferred). Construction
    is the easy half: the spill objects are `ctor`s of a constructor named
    `C.spill`, bound just before the `ctor` of `C` that takes the last of
    them as its final argument, so they can be flattened into one
    allocation. Projection is the hard half: `oproj i x` does not say what
    constructor `x` has, so nothing marks `oproj spillLinkIdx x` as a link
    and not a field. Possible handles, none tried:
    - Lean binds every link to a variable named `_spill`
      (`lowerSpillObjs`), in a `let` chain placed right before the
      projection or at the head of a `cases` arm. A `_spill` variable bound
      to `oproj spillLinkIdx x` and used only as the base of further
      `oproj`s can be removed, rewriting `oproj i spill` at depth `d` to
      field `d * spillLinkIdx + i` of `x`. This relies on a binder name and
      on later Lean passes leaving the shape alone, so the translator
      should refuse a `_spill` variable used in any other way;
    - inside a `cases` arm the constructor of the discriminant is known, so
      links can be identified there without the name;
    - the exporter could mark link projections itself, since it runs
      `toImpure`; that needs a hook in a Lean pass, or a patch to it.

    Also to check: updates of object fields beyond the first object, and
    that the mixed-block layout (scalars after all object fields) and the
    constructor's field offsets in the inductive table are computed from
    the flat field list.
  - *A lowering pass of our own*, replacing `toImpure` for these
    constructors (or altogether; see "export before lowering" in the
    notes). Robust, but it is the larger piece of work and has to follow
    Lean's pass as it changes.

  Either way the interface generator can then declare such types.
- Extern constants (zero-parameter externs).
- Byte-array literals.
- Big `Nat` literals are parsed from a string each time they are evaluated.
- Debug information is per declaration (LCNF has no finer positions);
  columns are approximate.
- `@[specialize]` and `@[macro_inline]` are not carried across (Lean has
  already acted on them).
- **Erased and void without `()`** (low priority). Void parameters of Lean
  functions are already nullary unboxed products. Still to do:
  - parameters typed `lcErased` are passed as a tagged zero; they can be
    dropped at direct calls as void ones are (Lean's `_boxed` versions cover
    closure calls). Erased values that land in an object slot stay as zero;
  - a runtime function left with no parameters takes `unit`; it should take
    `unit#`;
  - the `.mli` shows `unit` for such parameters because it describes the
    `_boxed` version. With `unit#` it could describe the function itself.
    Unchecked: how a function whose only parameter is `unit#` behaves as a
    first-class value.

### 4.4 Units and building

- **Code size and start-up.** Whole modules are linked: the JSON test is
  10 MB against 2.6 MB when only what it used was compiled, and every linked
  unit's constants are initialised at start-up.
- **A prebuilt library.** Lean's libraries could be exported and compiled
  once (about 1,200 modules for `Init` and `Std`) into an installed `.cmxa`,
  instead of on demand per program. Needs a Lean toolchain at that point.
- **Build tool.** The driver compiles library units one at a time, in one
  process, and keeps them in `_lean`. A real build wants per-unit
  dependencies (the `.deps` files) and parallel compilation.
- **Stale exports.** A library module is skipped when its `.deps` file
  exists, and `_lean` is tied to one compiler and one Lean version by a
  version file; nothing notices that a library source changed.
- **Link order of user modules.** Units given on the command line are
  initialised in that order, so imported modules have to be listed in
  Lean's import order. Library units that have initialisers are always
  linked, in the order they were first compiled, which need not be Lean's.

- **Linking every imported module.** Lean links and initialises every
  module in the import closure of the program's root, used or not. Here a
  library module is linked only if something refers to it or it has
  `initialize` declarations, so the top-level constants of an unused module
  are never evaluated. That shows only when evaluating one has an effect (a
  panic, `dbgTrace`) or a cost. The driver could require the whole closure,
  from the `.deps` files it already reads (not `ui_force_link`, which would
  take everything in the archive, including modules that this program does
  not import). The cost is compiling and linking all of `Init`, and of
  `Std` or `Lean` when imported, for every program, so this waits on how
  the build of Lean's library turns out: with a prebuilt library only the
  size of the executable is at stake. It is listed in
  `LEAN-SEMANTIC-DIFFERENCES.md`.
- **Going through `LEAN-SEMANTIC-DIFFERENCES.md`** for differences that
  are cheap to remove (low priority). In hand: backtraces on panics, real
  sharing in `ShareCommon.shareCommon'`, a failing initialiser reported as
  Lean reports it, reaping children that nobody waits for, and
  `Runtime.releaseFreeMemory` as `Gc.compact`.

### 4.5 Memory management

Arrays: done as described in the notes, pending review of the approach. A
static uniqueness analysis (notes) would remove the remaining per-update
allocation.

### 4.6 Driver, exporter and testing

- **Where the compiled Lean library comes from.** The modules of `Init`,
  `Std` and `Lean` that a program uses have to be compiled to OxCaml units
  too. The first scheme is for the driver to export and compile them on
  demand into a directory that is reused, with an archive of them to link
  against. Other possibilities, not yet weighed:
  - build all of `Init` and `Std` when the compiler is built, and install
    them as libraries (simplest to use; the compiler's build then needs a
    Lean toolchain, and takes some twenty minutes longer);
  - a separate package, built once per Lean toolchain, outside the compiler;
  - a cache shared between projects, keyed by the Lean and OxCaml versions;
  - leaving it to the build system (rules that export and compile each
    library module as an ordinary dependency).

- **Exporter.** `LcnfExport.lean` (about 550 lines) exports code;
  `LcnfInterface.lean` (about 580 lines) chooses what is exported to OxCaml
  and writes the `.mli`. Later, perhaps: export before lowering and lower in
  OxCaml (notes).
- **Lean version coupling.** The exporter uses Lean compiler internals; the
  version it works with is in `from_lcnf/lean-toolchain`, a nightly. Nothing
  checks that the Lean in use is that one.
- **Flambda modes.** Only normal mode works; classic mode is refused.
- **Other backends.** Native only; `ocamlc` refuses these files.
- **Tests** need a Lean toolchain, so they are a `make` target and a CI
  step, not part of the testsuite. The `chmod` test assumes it is not run
  as root.
- **Never run:** `make ci`; anything on Linux or x86-64 before the CI step's
  first run.

### 4.7 Left from the code review

A review of the whole prototype (2026-12-16) found no miscompilation of
supported input. What mattered is fixed; these are left.

Runtime:

- String append, push and set are quadratic (a growable representation is
  needed), and so is conversion of big numbers to and from decimal.
- Error codes of file operations come from the text of `Sys_error`; opening
  files with `Unix.openfile` would give them exactly.
- Handles opened for reading and writing seek, so they fail on files that
  cannot.
- A blocking read from a child process runs a full major collection while
  one of that child's input pipes is open, and collects unreachable input
  pipes only if the child has not yet written: a parent that drops the
  pipe late can wait for ever.
- Panics are written to the process's standard error, not to Lean's
  redirectable stream.
- An unfinished task that is dropped is not cancelled.
- The visit at task creation goes through immutable data again each time.
- At exit, the pool can look idle just before a woken worker resumes.
- Running out of file descriptors is handled by collecting and retrying
  once; no test reaches it.
- `Lean_runtime` has no `.mli`, so any change to it recompiles every unit.
- `lean_spawn.c` still has a bytecode entry point, now unused.

Translator:

- Large literals: a 20,000-element array literal takes a minute to compile
  and 100,000 does not finish, in the backend after code generation.
- Signed narrow arguments to C functions are not sign-extended.

Exporter:

- `@[export]` is honoured when the target is in an imported module. Lean's
  forward declarations across a module cycle (`lean_whnf` and about forty
  others) are not; they need a table filled at initialisation.
- Closed terms are no longer hoisted, so each use recomputes them. Lean's
  sharing could come back as lazily initialised constants.
- The exporter runs the initialisers of the modules it loads.
- A declaration without code is recorded as `(missing ...)`, not an error.
- The list of names that the runtime itself exports is kept by hand.
- Modules imported for metaprogramming only are exported like others.

## 5. Test status

`from_lcnf/tests/run.sh`:

| Area | Tests |
|---|---|
| Data and control | `Data`, `Closures`, `Programs`, `Jsons` (Lean's JSON library) |
| Numbers | `Nats`, `Bignats`, `Ints`, `Scalars`, `Fixedwidth`, `Floats` |
| Strings and arrays | `Strings`, `Stringops`, `Arrays`, `Sharedarrays`, `Bytearrays`, `Sharedscalararrays` |
| Runtime | `Runtime`, `Runtimeedges`, `Misc`, `Identity`, `Exprs` (Lean's `Expr` and `Level`) |
| Initialisation and modules | `Inits`, `Initorder`, `Closedterms`, `Exports`, `Usesshapes` (imports `Shapes`), `Plugins` (imports modules for their initialisers only) |
| IO (`main` programs) | `Hello`, `Console`, `Files`, `Processes` |
| Tasks | `Tasks`, `Taskarrays`, `Taskrefs` (imports `Taskglobals`), `Taskwait`, `Promises`, `Taskdrops`, `Tasklimits`, `Taskidentity`, `Taskprocesses` |

`Taskwait` needs two workers, so it fails on a tree without multiple
domains.

## 6. Suggested order from here

1. The first CI run on Linux, and `make ci`.
2. A prebuilt library of Lean's `Init` and `Std` (waiting; the generated
   `main` is done).
3. Stack scanning under deep recursion.
4. Review the array scheme (with it, the visit at task creation), and
   blocked tasks off the worker stack.
5. More third-party programs: candidates are listed in the notes.
