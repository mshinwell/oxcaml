open Datatypes
open FlambdaArity
open FlambdaCodeMetadata
open FlambdaIdentifiers
open FlambdaKind
open FlambdaTermLanguage
open ListDef

(** val code_params : code -> variable list **)

let code_params = function Code (params, _, _, _, _, _) -> params

(** val code_my_closure : code -> variable **)

let code_my_closure = function Code (_, my_closure, _, _, _, _) -> my_closure

(** val code_return_continuation : code -> continuation **)

let code_return_continuation = function
  | Code (_, _, return_continuation, _, _, _) -> return_continuation

(** val code_exn_continuation : code -> continuation **)

let code_exn_continuation = function
  | Code (_, _, _, exn_continuation, _, _) -> exn_continuation

(** val code_params_arity : code -> arity **)

let code_params_arity = function
  | Code (_, _, _, _, metadata, _) -> metadata.cm_params_arity

(** val code_result_arity : code -> arity **)

let code_result_arity = function
  | Code (_, _, _, _, metadata, _) -> metadata.cm_result_arity

(** val code_is_tupled : code -> bool **)

let code_is_tupled = function
  | Code (_, _, _, _, metadata, _) -> metadata.cm_is_tupled

(** val code_is_stub : code -> bool **)

let code_is_stub = function
  | Code (_, _, _, _, metadata, _) -> metadata.cm_is_stub

(** val code_is_my_closure_used : code -> bool **)

let code_is_my_closure_used = function
  | Code (_, _, _, _, metadata, _) -> metadata.cm_is_my_closure_used

(** val my_closure_bound : bool -> variable -> 'a1 -> (variable * 'a1) list **)

let my_closure_bound used my_closure a =
  if used then (my_closure, a) :: [] else []

(** val code_bound_variables : code -> variable list **)

let code_bound_variables c =
  app
    (map fst
       (my_closure_bound (code_is_my_closure_used c) (code_my_closure c) ()))
    (code_params c)

(** val code_params_kinds : code -> flambda_kind list **)

let code_params_kinds c = unarize (code_params_arity c)

(** val code_result_kinds : code -> flambda_kind list **)

let code_result_kinds c = unarize (code_result_arity c)

(** val code_params_subkinds : code -> param_subkind list **)

let code_params_subkinds = function
  | Code (_, _, _, _, metadata, _) -> metadata.cm_params_subkinds

(** val code_body : code -> expr **)

let code_body = function Code (_, _, _, _, _, body) -> body
