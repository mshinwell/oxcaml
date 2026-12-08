# The Rocq development of Flambda 2

The models of Flambda 2 and their proofs: the terms and their semantics,
the types library and what Simplify does with it, the rewrites that the
validation applies, and the validation itself. `rocq/HACKING.md` ("The
semantics of Flambda 2") says how the work is done and how to build it,
`PARALLEL-PLAN.md` here how it is shared out, and `OWNERS.md` who owns
which file.

## Reading the model: the route

The terms and the semantics of Flambda 2, in the order to read them. Each
file opens with a short head (what it defines, in what order, after which
file of the compiler); the longer accounts are in the README of its
folder.

1. `terms/FlambdaKind.v`: kinds and subkinds.
2. `terms/FlambdaPrimitive.v`: the primitives, as syntax.
3. `terms/FlambdaTermLanguage.v`: names, constants, arities, terms and code.
4. `algorithms/FlambdaContainerTypesSpec.v`: finite maps, which the environments
  are.
5. `semantics/FlambdaValueSpec.v`: values, what symbols are bound to, the
   static environment.
6. `semantics/FlambdaPrimitiveSpec.v`: what each primitive computes
   (`eval_prim`).
7. `semantics/FlambdaHeapSpec.v`: the heap, and what each primitive does
   to it (`exec_prim`).
8. `semantics/FlambdaSubkindSpec.v`: when a value is of a subkind.
9. `semantics/FlambdaSemanticsStateSpec.v`: environments,
   continuations, the state of the machine, the result of a step, the
   values of simples.
10. `semantics/FlambdaSemanticsLetSpec.v`: `Let`, `Let_set_of_closures`
    and `Let_static` (`rule_let`, `rule_let_set_of_closures`,
    `rule_let_static`).
11. `semantics/FlambdaSemanticsLetContSpec.v`: `Let_cont`
    (`rule_let_cont_non_recursive`, `rule_let_cont_recursive`).
12. `semantics/FlambdaSemanticsCallSpec.v`: calls: full, partial and
    over-application, tupled code.
13. `semantics/FlambdaSemanticsApplyContSpec.v`: `Apply_cont`;
    exceptions as continuations (`rule_apply_cont`).
14. `semantics/FlambdaSemanticsApplySpec.v`: `Apply` (`rule_apply`).
15. `semantics/FlambdaSemanticsSwitchSpec.v` and
    `semantics/FlambdaSemanticsInvalidSpec.v`: `Switch` and `Invalid`
    (`rule_switch`, `rule_invalid`).
16. `semantics/FlambdaSemanticsStepSpec.v`: `step`, one arm for each
    form of term, each the rule of that form.
17. `semantics/FlambdaSemanticsSpec.v`: `run`; behaviours; `equivalent`
    and `refines`. It exports the machine.

Then, as needed: `semantics/FlambdaImportsSpec.v` (what a unit starts
with), `semantics/FlambdaExitWorldSpec.v` (exits with the statics and
the reads), and `wellformed/FlambdaWellFormedSpec.v` (what a unit must
be). The laws of the route are in files of their own beside it
(`semantics/FlambdaPrimitiveLawsSpec.v`, `FlambdaHeapLawsSpec.v`,
`FlambdaSemanticsLawsSpec.v`, `FlambdaControlFlowLawsSpec.v`); they are
not needed to know what a term does.

Other machines, each beside `step`; the head of each says which machine
it is and how it is tied to `step`:

- `wellformed/FlambdaTrapSpec.v`: a stack of exception handlers, as the
  backend's code goes.
- `semantics/FlambdaCodeAgeCallsSpec.v` and
  `semantics/FlambdaCodeVersionsSpec.v`: direct calls by the versions
  of code.
- `regions/machine/FlambdaRegionsSpec.v`: regions and local allocation.

What has been replaced and is still built is in `deprecated/`: the
prototype of the heap (`deprecated/heap-prototype/`) and the model of
Simplify written before the port (`deprecated/simplify/`). It is not on
the route; `deprecated/README.md` says what takes the place of each.

The accounts in prose: `terms/README.md`, `semantics/README.md`,
`heap/README.md`, `wellformed/README.md`, `regions/machine/README.md`.

## Terms used in the comments

The comments of the model's files use these terms without explaining them
again.

**Statement.** A definition of type `Prop` in a Spec file, with a name that
ends in `_statement`. The theorem of the same name without the suffix, in
the Proofs file beside it, proves it, and `make -C rocq claims` checks that
every statement has its theorem (`rocq/HACKING.md`, "The layout of a
model").

**To be reviewed; needs no review.** The head of a Spec file names what a
reviewer has to check, and what to check it against. A Proofs file needs no
review: Rocq checks its proofs, and nothing in it can change what a Spec
file says.

**Trusted.** "Nothing is trusted here" says that the file and its proofs add
no axiom and no parameter. An argument that is "not trusted" is one for
which the statement holds whatever its value: for example, the list of code
ids whose calls the validation is told not to inline.

**D40, T4-5.** A label such as D40 names a decision about what the model
means. A label such as T4-5 or C3-9 names a discrepancy between the model
and the compiler. `DECISIONS.md` says in a line or two what each label
stands for.

**The machine; a step.** The abstract machine of Flambda 2 is `step`
(`semantics/FlambdaSemanticsSpec.v`), a function from a state to the result
of one step. A state (`state`, `FlambdaSemanticsStateSpec.v`) is an expression
with
the values of its variables, what its continuations stand for, the static
environment, the heap and the read record (see below). A step comes to a
state (`Step`), to an exit (`Exit`) or to `Undefined`, and `run n` takes at
most n steps. Another machine, in the head of a file, is a step function of
its own beside `step`; the head says how the two are tied.

**Undefined; has no step.** Execution is undefined at a state whose step is
`Undefined`, for example at `Invalid`, or where a rule needs the value of a
variable that has none. The comments also say of such a state that it has no
step.

**Behaviour.** What a run of a state comes to (`behaviour`, `behaves`,
`FlambdaSemanticsSpec.v`): it exits, through a continuation with values and
a heap (`Exits`); it goes wrong, when some run of it reaches `Undefined`
(`Goes_wrong`); or it diverges, when a run of any length reaches a state
(`Diverges`). A behaviour does not carry the read record.

**Exit; a way out.** The continuation value `Outer k` is a way out through
`k`, and a continuation `k` that the continuation environment does not bind
stands for `Outer k` (`resolve`, `semantics/FlambdaSemanticsApplyContSpec.v`).
Applying `Outer k` to values ends the run with `Exit`, which carries `k`,
the values, the heap and the read record.

**Refines; source and target.** `refines source target`
(`FlambdaSemanticsSpec.v`) is the statement of correctness of a
transformation: every exit of the source, by a continuation with values and
a heap, is an exit of the target, and a target that exits or goes wrong does
so as the source does, unless the source goes wrong. The heaps of the two
exits must be the same list of entries. `expr_refines` asks this of two
expressions under all environments.

**Equivalent.** Two states are equivalent when they have the same behaviours
(`equivalent`, `FlambdaSemanticsSpec.v`); `expr_equivalent` asks this of two
expressions under all environments.

**Under all environments.** For every environment of variables, environment
of continuations, static environment, heap and read record, the two
expressions being run under the same ones (`expr_refines`,
`expr_equivalent`).

**Run on its own; from its imports.** A unit run on its own starts with no
variable and no continuation bound, the empty heap and the empty read
record, under a static environment that binds nothing (`program_refines`,
`rewrites/statics/FlambdaUnusedStaticsSpec.v`), or that has no code and
binds each import, and nothing else, to `Static_imported` of its class
(`unit_refines`, `imports_statics`, `semantics/FlambdaImportsSpec.v`).
Refinement under all environments implies both.

**The static environment.** The code bound to code ids and what symbols are
bound to (`static_env`, `semantics/FlambdaValueSpec.v`); a `Let_static` can
add to it. It is part of the state and is not kept in closures, and binding
a code id or a symbol that it binds already is undefined.

**Valid static environment.** Every entry for a symbol in the static
environment passes `allocated_valid` (`statics_valid`,
`semantics/FlambdaClosuresSpec.v`), a check of the shape of what the symbol
is bound to. It asks, among other things, that no closure in it is at a
function slot that its set does not have.

**Read record.** A list of places marked as read by a load that reads memory
as immutable: a location with one field, or with the whole cell
(`read_record`, `semantics/FlambdaHeapSpec.v`). Every state and every `Exit`
carries one, and no step adds to it or looks at it (decisions D49 and D52).

**World of an exit; up to locations.** What a run leaves where it exits
(`exit_world`, `semantics/FlambdaExitWorldSpec.v`): the continuation, the
values, the heap and the read record of the exit, and the static environment
of the state that takes the last step. `refines_world R` is `refines` with
the worlds of the two exits related by `R` in the place of the same
continuation, values and heap. `refines_up_to_locations`
(`semantics/FlambdaUpToLocationsSpec.v`) is `refines_world` at a comparison
of exits that asks nothing of a cell that the values do not reach, following
locations through cells and not through symbols, and compares locations up
to a permutation (decision D40). `refines` implies it, and each statement
says which of the two it concludes.
`exits_up_to_static_names symbols code_ids E`
(`semantics/FlambdaRefinesModuloStaticNamesSpec.v`) is a comparison of
exits: a renaming of symbols and of code ids that fixes each member of the
two lists is applied to the values and the heap of the first exit, and the
comparison `E` then relates them to those of the second.

**Observer.** What the continuation of an exit may stand for (`observer`,
`semantics/FlambdaObserversSpec.v`): a way out, or a handler with no
environment of its own whose body has no `Let_static`, names no symbol and
no code id, and projects none of the value slots of a list given. Two worlds
are related by `worlds_observed` when their exits are through the same
continuation and every observer, run in each world on its values, static
environment and heap, comes to results that `observed_refines` relates. That
relation compares exits by their continuation, by the constants and the
locations among their values, and by the locations that their heaps bind. It
is for a pass that changes the values that a unit exits with, such as one
that gives a symbol where there was a block.
`worlds_observed` is reflexive and transitive, at every list of value slots
(`semantics/FlambdaObserversLawsSpec.v`).

**Closed code.** Code is closed when its body has no free variable but its
parameters and `my_closure`, where the code says that it is used, and no
free continuation but its return and exception continuations. `code_closed`
(`terms/FlambdaBindersSpec.v`) asks it of every piece of code in a term, at
any depth.

**In range.** A number is in range when the compiler's type for it holds it
on a 64-bit target: the tag of a block of values is at least 0 and below
251, an immediate is an integer of 63 bits, an int8 one of 8 bits, and so on
(`const_in_range`, `semantics/FlambdaPrimitiveLawsSpec.v`).
`numbers_in_range` (`wellformed/FlambdaWellFormedSpec.v`) is the check of
the numbers of a term, its code and handlers included. A state is in range
(`state_in_range`, `wellformed/FlambdaRangeSpec.v`) when its term passes
that check and its environments, static environment and heap are in range.

**Well-formed unit.** A unit that passes `well_formed_unit`
(`wellformed/FlambdaWellFormedSpec.v`), a check of a term given the return
and exception continuations of the unit. Its conditions say, among others,
that the static bindings are outside loops and code and bind each name once,
that the variables and continuations are in scope, that the names of each
binder are distinct, that the code is closed, that the term passes the check
of numbers in range, and that the exception handlers and the trap actions
follow a discipline.

**Renaming; commutes with renaming.** A renaming is a permutation of
variables and one of continuations, each a list of swaps (`renaming`,
`nominal/FlambdaRenamingSpec.v`); `rename_expr` applies it to bound and free
names alike, so it never captures. A rewrite commutes with renaming when the
result for the renamed term is the result renamed (`rewrite_equivariant`).
It commutes with renaming up to the names that it makes when, on a term
whose code is closed, the result for the renamed term is the result under a
second renaming that renames the free names of the result as the first does
(`equivariant_up_to`,
`validation/names/FlambdaValidatorEquivarianceSpec.v`).

**Keeps scope.** A rewrite keeps scope when, on a term whose code is closed,
the code of the result is closed and every variable and continuation free in
the result is free in the term; symbols and code ids are not counted
(`keeps_scope`, `validation/names/FlambdaValidatorEquivarianceSpec.v`).

**Up to bound names; alpha-equivalent.** Two terms are alpha-equivalent when
one is the other with bound names renamed (`alpha_equivalent`,
`nominal/FlambdaAlphaSpec.v`, whose rules that rename ask that the code is
closed). If both terms have closed code and pass `binders_distinct`
(`terms/FlambdaBindersSpec.v`), the comparison `expr_eqb [] []`
(`nominal/FlambdaCompareSpec.v`) accepts them only if they are
alpha-equivalent (`expr_eqb_alpha_equivalent_statement`,
`nominal/FlambdaCompareConverseSpec.v`).

**The validation; a verdict.** The check of what Simplify did to a unit,
`validate_unit` (`validation/checks/FlambdaValidateSpec.v`), which is
extracted to OCaml and run by the test of
`middle_end/flambda2/tests/semantics/` on the term of a unit before Simplify
and the term after. Its answer, a verdict, names the route by which it
accepted the pair, or is `Not_validated`. Every verdict but `Not_validated`
gives `program_refines` of the two terms (`validate_unit_sound_statement`).
Where, besides, the code of the two terms is closed, every such verdict
gives `refines_world` at `worlds_observed` of the value slots that the
validation is given to remove, from the term before to the term after, each
run on its own (`validate_unit_observed_alone_statement`,
`validation/checks/FlambdaValidateObservedSpec.v`).

**The term before, the term after.** The two terms that the validation is
given: the term of a unit before Simplify and the term after. A rewrite of
the term before gives a term that refines it, and a rewrite of the term
after gives a term that it refines, as the chain of refinements runs from
the one to the other; the normalisations of the term after are equivalences.

**Normalisation; a round.** A normalisation is a rewrite that the validation
applies to a term before it compares the two terms; one that only refines is
applied to the term before only. The validation applies a round of rewrites
at most a number of times that it is given, and stops early after a round
whose result `expr_eqb [] []` accepts as the same as its input (`iterate`,
`FlambdaValidateSpec.v`).

**Valuation; satisfies.** A valuation gives values to variables; it is an
`env`, as the values of the variables of a state are. A valuation satisfies
a typing environment strictly (`typing_env_satisfied_strictly`,
`types/env/FlambdaTypingEnvSpec.v`) when the environment is not bottom,
every name of it that has a value has the type that the environment gives
it, and every name that the environment records as an alias of a canonical
element has the same value as that element, or neither has one
(`aliases_respected`, `types/aliases/FlambdaEnvAliasesSpec.v`).
`typing_env_satisfied` asks the same, except that the value of a name that
holds poison, or whose type is an `Is_int` or `Get_tag` relation on a name
that holds poison, need only have the kind of its type (`exempt_by_poison`,
decision D26).

**Contract.** In `types/`, a contract is a proposition about a function of
the model that has the type of a function of the compiler
(`types/meet/FlambdaMeetSpec.v`). The contract of the meet, `meet_contract`,
is `meet_sound` with conditions on well-formedness, kinds and bottom. Under
premises that include `meet_inputs_well_formed`, a valid static environment,
and a valuation that strictly satisfies the environment and gives a value
both types, `meet_sound` says that a meet that answers does not answer
bottom, and that some valuation that agrees with the first on the variables
that the environment knows satisfies the environment answered and gives the
value the type answered. The contract of a join, `join_scoped_envs_sound`,
is what the meet asks of the join that it is given.

**The transcribed meet; the join that forgets.** `Meet.meet`
(`types/meet/FlambdaMeet.v`) transcribes the compiler's meet, with a join, a
record of choices and the fuel as parameters. With `repaired_choices` it is
`meet_to_prove`, the transcribed meet that the contract is proved of: it has
`meet_contract` for every fuel and every join that has the contract of a
join (`transcription_sound`). With the compiler's choices it is
`compiler_meet`, which at fuel 3 does not have `meet_sound`
(`types/meet/FlambdaMeetChoicesSpec.v`). The join that forgets
(`forgetful_join`, `types/meet/FlambdaMeetExamplesSpec.v`) answers the
environment of the meet and has the contract of a join.

**Fuel.** A number that bounds how far a function of the model goes. `run n`
takes at most n steps, and `Meet.meet_expanded_head`
(`types/meet/FlambdaMeet.v`) recurses on its fuel and answers `None` at
zero.

## The tree

The `.v` files are in folders by subject. The order is an order to read
in.

```
terms/            the terms as data: expressions, kinds, primitives; maps
                  keyed by names; binders
semantics/        the machine, values, primitives, calls, units and exits;
                  refinement and how to prove it
wellformed/       what a unit must be: well-formed, well-kinded, in scope,
                  in range; traps
heap/             terms with no primitive of the heap; what the immutable
                  array as a value leaves as it was
regions/          regions and local allocation
  machine/        the machine of regions, its invariant, calls
  erasure/        relations between runs with regions and runs after erasure
  check/          the check of the regions of a term, and that it is sound
  ends/           the second verdict of the check, about the ends of regions
nominal/          names: renaming, alpha-equivalence, freshness, free names;
                  the comparison of terms and the renaming apart that the
                  validation runs
types/            the model of the types library
  grammar/        the types: grammar, meaning, well-formedness, equality,
                  renaming
  env/            typing environments: meaning, invariant, extensions,
                  binding times, renaming
  aliases/        the aliases of a typing environment; following them
                  through a term, knowing what symbols are bound to
  meet/           the meet of two types (MeetEnv and ExpandHead are here)
  join/           the n-way join of environments and of types (JoinEnv is
                  here)
  provers/        the provers and reification
  primitives/     the types of the values of primitives
  naive/          the first, naive model of types; following aliases through
                  a term
rewrites/         the rewrites that the validation applies, a folder a
                  family
  common/         the first rewrites (inlining calls, folding constants);
                  what the others share
  calls/          inlining and calls
  closures/       closures, code and value slots
  statics/        static bindings and symbols
  lifting/        a Let made a static binding of a symbol
  continuations/  continuations and jumps (LiftConts is here); exception
                  handlers
  switches/       switches: merged arms, the number of an arm, the scrutinee
  params/         parameters of continuations: aliases, unused, dead,
                  constant; returns
  loops/          Loopify, and the rewrites inside recursive continuations
  unboxing/       unboxing and untagging: numbers, parameters, variants
  lets/           Lets: a primitive not computed twice, identities,
                  comparisons, known reads, two Lets exchanged
validation/       the validation of what Simplify did to a unit
  checks/         the checks, that they are sound, the extraction
  names/          the validation commutes with renaming and keeps scope
  examples/       units as Simplify receives and returns them, related by
                  a check
deprecated/       what has been replaced and is still built, for the files
                  that require it (its README.md says which)
  simplify/       the model of Simplify written before the port: a term
                  rewritten from the types
  heap-prototype/ the prototype of the heap, a machine of its own
```

Beside the folders: `status/` (the status of each stream of the work),
`requests/` (the notes of changes to the core), and at the top
`NAMES.md` (how the model treats bound names), `DECISIONS.md` (the index
of the decisions that the files cite), `SEMANTICS-DECISIONS.md` (what
the model says a program means, wherever that was a choice, in short),
`OWNERS.md`, `PARALLEL-PLAN.md`, `EXTERNAL-SOURCES.md` (the sources
outside this repository that were read for the work, kept current:
whoever reads one writes its entry) and `_CoqProject` (for an editor:
see below).

- **A model stays together.** `FlambdaFooSpec.v` and `FlambdaFooProofs.v`
  are side by side, with the Proofs files of lemmas that serve them, and
  examples are beside what they are examples of. A reviewer reads the Spec
  files: `make -C rocq review` typesets them and leaves the Proofs files
  out.
- **`nominal/` is the theory of names**, with the two things written in
  it that the validation runs: the comparison of terms and the renaming
  apart. What says that one rewrite commutes with renaming or keeps scope
  (`...NamesProofs.v`, `...Scope...`, `...Rename...`) is beside that
  rewrite. The files that collect those laws for the validation are
  `validation/names/`.
- **Where the compiler has a directory for the subject, the name is the
  compiler's**: `nominal/`, `terms/`, `types/` with its `env/` and
  `grammar/`, and `simplify/` in `deprecated/`. One difference: the
  compiler has `meet_env` and `join_env` in `types/env/`; here
  `FlambdaMeetEnv*` and `FlambdaJoinEnv*` are with the meet and the join.
- **Two names that invite a mistake.** `FlambdaLiftConts*` moves
  continuations out of a handler and is in `rewrites/continuations/`;
  `rewrites/lifting/` is the lifting of a `Let` to a symbol.
  `types/naive/` is the first, simple model of types, with the following
  of aliases that the validation runs in its rounds (`FlambdaAliases*`).
  The following of aliases that knows what symbols are bound to
  (`FlambdaEnvAliasesFollow*`), which the validation runs when it is asked
  again (`validation/checks/FlambdaValidateKnowing*`), is in
  `types/aliases/`.
- **The folders are not layers of the build.** A file may require a file
  of any folder: the machine of `semantics/` requires
  `semantics/FlambdaHeapSpec.v`.

## The ports of Simplify

Two folders beside the tree above are each for a port of the compiler's
Simplify (`middle_end/flambda2/simplify/`) to Rocq: `simplify/` and
`port/`. `rocq/Makefile` does not build them and its checks do not look
inside them; each has its own `Makefile`, and its `README.md` says what
it holds.

- `simplify/`: the first port. Its Rocq files follow the files of
  Simplify, most of them written by hand, and `against_model/` there has
  theorems about the ported functions.
- `port/`: for the port that a program writes. Its files so far are
  theorems about the model alone (`port/against_model/`).

## The first port of Simplify is parked

The folder `simplify/` of `middle_end/flambda2/rocq/` holds the first port
of Simplify to Rocq, with its theorems about the ported functions, which
are stated from the Spec files of the model. It is parked:

- no file of it changes: each file has the bytes that it has on the
  branch `flambda2-rocq-semantics` at 7b28bc2157;
- its tools are not run, and it is not checked against the compiler;
- no gate builds it.

**What is parked.** 1326 files. Among them are the 78 Rocq files that
follow the files of Simplify, 222 Rocq files of declarations (`decl/`),
38 Rocq files of abbreviations (`abbrev/`), the 78 OCaml files that Rocq
extracts (`extracted/`), and the 782 Rocq files of `against_model/`, with
1393 theorems.

**Why.** The compiler has the fixes of the branch
`flambda2-compiler-fixes`, and they change files that the first port
follows. With the fixes up to 9181b0afd2, the two programs that write
files of the first port (`tools/declgen` and `tools/portgen`) stop, 3 of
the 78 Rocq files do not compile over the declarations made again, and 7
of the port's checks fail. 17 of the 78 are written by hand and follow
files of the compiler that the fixes change. The files that follow the
compiler are written again by a program, in the folder `port/`, over Rocq
modules that have definitions.

**Where it builds.** At 7b28bc2157 the first port builds, its checks
pass, and the 1393 theorems compile against the model.

**What can be run.** The Rocq files of `simplify/` require only one
another and the model, which the fixes do not change. So a run that
compiles them and their theorems, and does not run the port's tools, does
not depend on the fixes. No gate makes that run.

**How a statement comes back.** It is stated again in `port/`, over a
Rocq file that the program wrote, with a line that names the parked file.

**The check of this notice.** The command

    git diff --quiet 7b28bc2157 HEAD -- middle_end/flambda2/rocq/simplify

answers 0.

## The folders are not libraries

The name of a file is its name to Rocq: `FlambdaCseSpec.v` is
`OxCamlFlambda2.FlambdaCseSpec` in any folder of that library.
`rocq/Makefile` gives each folder to Rocq, with `-Q`, under the library
of its files: `OxCamlFlambda2Types` for the folders of `types/` and for
`deprecated/simplify/`, `OxCamlFlambda2` for the others. So a file can
move between the folders of its library with no change to a `Require`
sentence, to the name of a theorem, or to what is extracted. Three rules
follow, and `make -C rocq all` stops, naming the file or the folder, where
one is broken:

- a folder is of one library;
- the folders given to Rocq are not nested, and each `.v` file is
  directly in one of them, so none is at the top (Rocq binds the folders
  under a folder that it is given, so a file of an inner folder would
  have two names);
- the names of the files are unique across the folders.

## Adding or moving a file

- **A new file** goes in the folder of its subject, beside the other file
  of its model. Its line in `FLAMBDA2` or `FLAMBDA2_TYPES` of
  `rocq/Makefile` gives it with its folder (`rewrites/lets/FlambdaFoo.v`),
  at the place of the name of the file in alphabetical order ("Adding a
  module" in `rocq/HACKING.md` says who commits that line). A `.v` file
  under this directory that is in neither list stops `make -C rocq all`,
  whether Git tracks it or not.
- **A file moved to another folder of its library**: `git mv`, and the
  folder in its line of the Makefile. Its compiled files at the old place
  must go, or Rocq stops at "Required library ... matches several files
  in path": `make -C rocq clean` removes the compiled files of every
  folder.
- **A new folder** is added to `FLAMBDA2_FOLDERS` or
  `FLAMBDA2_TYPES_FOLDERS` in `rocq/Makefile`, to `_CoqProject` here, and
  to the tree above.

## Stepping through a file in an editor

`_CoqProject` here gives an editor the flags that `rocq/Makefile` gives
to Rocq (`make -C rocq all` stops if the two differ). Build first
(`make -C rocq all` at the root of the repository): an editor needs the
compiled files of what a file requires.

## Before the folders

The files of `types/` and `deprecated/simplify/` were in
`middle_end/flambda2/types/rocq/`, and the others were side by side at
the top of this directory. A status or a request written then may still
say "in `middle_end/flambda2/types/rocq/`"; no file has changed its name,
so a file named there is found by its name.
