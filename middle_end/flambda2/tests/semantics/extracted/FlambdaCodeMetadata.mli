open BinPos
open Bool
open FlambdaArity
open FlambdaIdentifiers
open FlambdaKind

type code_metadata =
  { cm_params_arity : arity;
    cm_params_subkinds : param_subkind list;
    cm_result_arity : arity;
    cm_result_subkinds : param_subkind list;
    cm_is_tupled : bool;
    cm_is_stub : bool;
    cm_newer_version_of : code_id option;
    cm_is_my_closure_used : bool
  }

val make_code_metadata : arity -> arity -> code_metadata

val make_tupled_code_metadata : arity -> arity -> code_metadata

val stub_code_metadata : code_metadata -> code_metadata

val newer_version_of_eqb : code_id option -> code_id option -> bool

val code_metadata_eqb : code_metadata -> code_metadata -> bool
