open FlambdaIdentifiers
open FlambdaPermutationSpec

type renaming =
  { variable_permutation : permutation;
    continuation_permutation : permutation
  }

val identity_renaming : renaming

val rename_variable : renaming -> variable -> variable

val rename_continuation : renaming -> continuation -> continuation
