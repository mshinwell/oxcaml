# Phase 0: status

Phase 0 is merged: R1 signed it off and the integration branch took it
at 8b868e3a73. This file is its record and is no longer kept current;
what is open now is in `C0.md`.

Branch `flambda2-rocq/phase0`, on `flambda2-rocq-semantics` at
5035780e42. The task is section 4 of `PARALLEL-PLAN.md`: the eight items
that make the repository safe for parallel work. All eight are done.

## Done

- Item 1, the step lemmas. `FlambdaSemanticsProofs.v` has one equation
  for each construct (`step_let`, ..., `step_invalid`), `step` is opaque
  after them, and every proof goes through them. Checked by one build in
  which `step` was a `Parameter` with only those eight equations: all the
  other proofs built unchanged.
- Item 2, the state as a record. `state` is a `Record` with the
  projections `state_expr`, `state_vars`, `state_conts` and
  `state_statics`; no proof destructs a state by position
  (`FlambdaSemanticsProofs.state_eta` and `simpl_state` are what to use).
- Item 3, finite maps. `FlambdaMapSpec.v` and `FlambdaMapProofs.v`:
  association lists keyed by `positive`, first binding wins, and lists of
  names as sets. `lookup`, `among`, `all_among`, `without` and `distinct`
  moved there; `is_bound`, `unbind`, `map_values`, `domain`, `tabulate`,
  `compact`, `filter_bindings`, `merge`, `union_with`, `inter_with`,
  `inter` and `dedup` are new, each with a statement of what it does to
  `lookup` or `among`; so are the type `finite_map` and the relations
  `same_names`, `map_equal` and `map_included`, which are what the
  statements are written with. The lemmas that were scattered (`lookup_app`,
  `lookup_fresh`, `among_In`, `distinct_NoDup`, ...) are in
  `FlambdaMapProofs.v`. The header of the Spec says why lists and what
  was rejected.

- Item 4, one expected file per example. `X.expected` beside each
  `X.fl` in `tests/semantics/`; the dune rules are generated from the
  directory listing (`gen_rules.sh`, included by `run/dune` with
  `dynamic_include`), so adding an example touches no shared file. The
  eighteen expected files, concatenated in the order the old dune file
  ran the examples, are the old `semantics.expected` byte for byte.

- Item 5, the lists. `FLAMBDA2` and `FLAMBDA2_TYPES` in `rocq/Makefile`
  and the `Separate Extraction` list of `FlambdaExtract.v` have one name
  to a line, in alphabetical order. The order was significant in one
  place, the review document, which showed the files of a library in list
  order; `rocq/review-pdf.pl` now puts the Flambda 2 files in dependency
  order itself, preferring the reading order they had. The lists of the
  other libraries are as they were.

- Item 6, the extracted files. The rule (only the integrator commits
  `tests/semantics/extracted/`; a workstream branch regenerates and does
  not commit) is in `rocq/HACKING.md`, under "Testing Simplify against
  the semantics". This branch commits them, as integrator work.

- Item 7, the trust ledger. `rocq/TRUST-LEDGER.md` lists the 174 axioms
  that Rocq reports, each or each group with its reason, and the trusted
  OCaml of the Flambda 2 tests. `make -C rocq assumptions` fails if Rocq
  reports an axiom that is not listed, if one listed is not reported, or
  if a statement of the Flambda 2 libraries depends on an axiom outside
  the ledger's section "Flambda 2" (seven axioms, all about the
  primitives). Each failure was provoked once to see it fail.

- Item 8, the ownership table. `OWNERS.md`, beside the plan: one section
  for each stream, with its owner and its files, so that two streams
  never edit the same lines of it. What Phase 0 created is C0's, but for
  the trust ledger, which is the reviewers'. S7 is out of scope for now
  and unassigned. Five existing file pairs are given to no stream by the
  plan (see "Open questions").

## Validation

Run on the last commit of the branch.

- `make -C rocq -j16 all` passes, including after `make clean`, and leaves
  `git status` clean.
- `make -C rocq assumptions` passes: the 174 axioms reported are those
  of the ledger, and the Flambda 2 statements depend on the seven of its
  section "Flambda 2" and on no other.
- The semantics tests pass
  (`@middle_end/flambda2/tests/semantics/runtest`).
- `SKIP_80CH=1 make -s fmt` changes nothing.
- `make -s test`: 2768 passed, 222 skipped, 1 failed. The failure is
  `tests/backend/ssa/loop/bounds_check_elim.ml`, an expect test of the
  SSA backend whose expected output numbers some variables one higher
  than the compiler now does. It fails in the same way on the
  integration branch at 5035780e42 (run there with `make test-one`), and
  this branch changes no file that it reads.

## In progress

Nothing.

## To do

Nothing.

## Blocked

Nothing.

## Open questions

For the orchestrator or the human; none blocks anything.

- The plan gives no owner to `FlambdaControlFlow*`, `FlambdaNominal*`,
  `FlambdaAlpha*`, `FlambdaApply*` and `FlambdaStatic*`. `OWNERS.md` puts
  them with C0 and proposes S3 (with S2), N1, N1, S4 and S5.
- The converter (V3) is inside `flsemantics.ml`, which is V2's.
- The statements still build states with the constructor `State`, which
  names every field in order, so a field added to the state (a heap) will
  touch each of them. That is a change of what they say, and a human's
  to design (plan, C4); the record only frees what observes a state.
- `make -s fmt` fails here in `scripts/80ch.sh`, which wants a branch
  `main` that tracks a branch of a remote; `SKIP_80CH=1 make -s fmt`
  is clean.
- `make -C rocq review` stops at LuaLaTeX here (`newunicodechar.sty` is
  not installed); the script gets as far as writing the document.
- `tests/backend/ssa/loop/bounds_check_elim.ml` fails on the integration
  branch (see "Validation"). It is not a Flambda 2 file and no stream
  owns it.

## Spec text changed

Each change keeps the meaning. A reviewer reads the `Spec` diff against
this list.

- `FlambdaSemanticsSpec.state`: an `Inductive` with the one constructor
  `State (e : expr) (vars : env) (conts : cont_env) (statics : static_env)`
  became a `Record` with the same constructor and the fields
  `state_expr`, `state_vars`, `state_conts`, `state_statics`, in that
  order. `step` and every statement that builds a state with `State` are
  as they were.
- `FlambdaWellFormedSpec.statics_of` is gone: it was the projection
  `state_statics`, written as a match. `step_extends_statics_statement`
  and `run_extends_statics_statement` say `state_statics s` where they
  said `statics_of s`.
- `FlambdaWellFormedSpec.static_fault` matches on `state_expr s` and
  reads `state_vars s` and `state_statics s`, where it matched on
  `State e vars _ statics`. The cases and what each answers are the same.
- `lookup` moved, as it was, from `FlambdaSemanticsSpec.v` to
  `FlambdaMapSpec.v`; `among`, `all_among`, `without` and `distinct`
  moved, as they were, from `FlambdaWellFormedSpec.v` to
  `FlambdaMapSpec.v`.
- `FlambdaNormaliseSpec.name_in` is gone: it was the same function as
  `among` (`existsb (Pos.eqb name) names`). `simple_in_scope`,
  `apply_cont_in_scope`, `expr_in_scope` and `var_free_in_handler_b` of
  `FlambdaNormaliseSpec.v`, and `symbol_kept` and `code_kept` of
  `FlambdaUnusedStaticsSpec.v`, say `among` where they said `name_in`.
- New, in `FlambdaMapSpec.v`, sixteen definitions: the type
  `finite_map`; on sets of names, `inter`, `dedup` and the relation
  `same_names`; on maps, `is_bound`, `unbind`, `map_values`, `domain`,
  `tabulate`, `compact`, `filter_bindings`, `merge`, `union_with`,
  `inter_with` and the relations `map_equal` and `map_included`. And
  sixteen statements about them. No statement that existed mentions
  them. (The first version of this list left out `finite_map`,
  `same_names`, `map_equal` and `map_included`; R1 found that.)
- The `Spec` files that use `lookup` or `among` import `FlambdaMapSpec`.
