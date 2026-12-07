open FlambdaIdentifiers
open FlambdaPermutationSpec

type renaming =
  { variable_permutation : permutation;
    continuation_permutation : permutation
  }

(** val identity_renaming : renaming **)

let identity_renaming =
  { variable_permutation = []; continuation_permutation = [] }

(** val rename_variable : renaming -> variable -> variable **)

let rename_variable r x = permute r.variable_permutation x

(** val rename_continuation : renaming -> continuation -> continuation **)

let rename_continuation r k = permute r.continuation_permutation k
