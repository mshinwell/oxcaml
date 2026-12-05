# The model of Flambda 2: a record of how parts of it came about

This page keeps the history of the files of the model, that is of the
folders of `middle_end/flambda2/rocq/` other than `simplify/`: where a
definition came from, what an earlier form of a statement said and why it
changed, and what was tried and taken out. The comments of the `.v` files
and the pages that describe the tree as it is leave this history out.

## semantics/

- Three items of the prototype of the heap that files outside `deprecated/` used
  were moved out of it, with their text unchanged, before the prototype moved to
  `deprecated/heap-prototype/`: `heap_exec_named` to
  `semantics/FlambdaHeapExecNamedSpec.v`, `exec_named_heap_exec_named` to
  `semantics/FlambdaHeapExecNamedProofs.v`, and the induction on a continuation,
  `cont_value_induction`, to `semantics/FlambdaStateProofs.v`. The two proofs
  came from `deprecated/heap-prototype/FlambdaHeapMachineProofs.v`.

## rewrites/lets/

- `rewrites/lets/FlambdaReadsAfterSpec.v`: the validation applies the passes of
  this file to the term after Simplify, round after round. The length of a known
  immutable array and a load from one were proved as equivalences (the length
  always, a load under a test on the index and on the element) and tried in
  those rounds. They were taken out because with them the validation refused
  units that it accepts. The validation treats the arrays of the term before
  Simplify separately, not in its rounds
  (`validation/checks/FlambdaValidateReadingSpec.v`), so in the rounds the term
  after had a constant where the term before still had the primitive.

## rewrites/unboxing/

- `rewrites/unboxing/FlambdaUnboxVariantsExamplesSpec.v`: the statements whose
  names end in `_not_validated_today_statement`, such as
  `option_heap_not_validated_today_statement`, were written before the
  validation ran the pass of unboxing, and their names were kept after it did.
- `rewrites/unboxing/FlambdaTwinParamsNamesProofs.v`: the law that renaming
  commutes with `twin_settle` (`twin_settle_renamed`) was proved by hand before
  the file used the tactic that proves such laws of renaming
  (`nominal/FlambdaEquivarianceTactic.v`). Proved by the tactic, it was the
  costliest proof of the file, so it is proved by hand again.

## types/join/

- `types/join/FlambdaJoinSpec.v` and `types/join/FlambdaJoinTypes.v`: the n-way
  join of two closure types was found not to be an upper bound where one type
  has no function type for a function, and so puts no condition on its code, and
  the other names a code: a closure that the first type allowed could be
  excluded by the joined type. The compiler's `n_way_join_closures_entry` kept a
  function type that only some of the entries joined had; a program that the
  compiler miscompiled because of it was shown (discrepancies T1-4 and R3-7).
  The contract `n_way_join_type_sound` was not weakened for it, and the compiler
  was changed, on the integration branch, to keep a function type only if every
  entry has one. The examples of `types/grammar/FlambdaTypeMeaningProofs.v` date
  the old join as the one before the compiler's commit f489f9445e.
- `types/join/FlambdaJoinTypes.v`: `n_way_join_function_types_before_fix` is the
  part of `n_way_join_closures_entry` that joins the function types, as the
  compiler had it before that change.
  `n_way_join_function_types_before_fix_unsound_statement` in
  `types/join/FlambdaJoinSpec.v` is the instance on which it fails.
- `types/join/FlambdaJoinTypes.v`: the file had its own copy of `Expanded_type`
  before `types/meet/FlambdaExpandHead.v` could be imported. When the copy went,
  the name `Expanded_type` was kept in this file for
  `FlambdaExpandHead.Expanded_type`, so that what was written against this file
  could stay as it was.
