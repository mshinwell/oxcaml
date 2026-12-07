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

(** val make_code_metadata : arity -> arity -> code_metadata **)

let make_code_metadata params_arity result_arity =
  { cm_params_arity = params_arity;
    cm_params_subkinds = [];
    cm_result_arity = result_arity;
    cm_result_subkinds = [];
    cm_is_tupled = false;
    cm_is_stub = false;
    cm_newer_version_of = None;
    cm_is_my_closure_used = true
  }

(** val make_tupled_code_metadata : arity -> arity -> code_metadata **)

let make_tupled_code_metadata params_arity result_arity =
  { cm_params_arity = params_arity;
    cm_params_subkinds = [];
    cm_result_arity = result_arity;
    cm_result_subkinds = [];
    cm_is_tupled = true;
    cm_is_stub = false;
    cm_newer_version_of = None;
    cm_is_my_closure_used = true
  }

(** val stub_code_metadata : code_metadata -> code_metadata **)

let stub_code_metadata m =
  { cm_params_arity = m.cm_params_arity;
    cm_params_subkinds = m.cm_params_subkinds;
    cm_result_arity = m.cm_result_arity;
    cm_result_subkinds = m.cm_result_subkinds;
    cm_is_tupled = m.cm_is_tupled;
    cm_is_stub = true;
    cm_newer_version_of = m.cm_newer_version_of;
    cm_is_my_closure_used = m.cm_is_my_closure_used
  }

(** val newer_version_of_eqb : code_id option -> code_id option -> bool **)

let newer_version_of_eqb older older' =
  match older with
  | Some id -> ( match older' with Some id' -> Pos.eqb id id' | None -> false)
  | None -> ( match older' with Some _ -> false | None -> true)

(** val code_metadata_eqb : code_metadata -> code_metadata -> bool **)

let code_metadata_eqb m m' =
  ((((((arity_eqb m.cm_params_arity m'.cm_params_arity
       && param_subkinds_eqb m.cm_params_subkinds m'.cm_params_subkinds)
      && arity_eqb m.cm_result_arity m'.cm_result_arity)
     && param_subkinds_eqb m.cm_result_subkinds m'.cm_result_subkinds)
    && eqb m.cm_is_tupled m'.cm_is_tupled)
   && eqb m.cm_is_stub m'.cm_is_stub)
  && newer_version_of_eqb m.cm_newer_version_of m'.cm_newer_version_of)
  && eqb m.cm_is_my_closure_used m'.cm_is_my_closure_used
