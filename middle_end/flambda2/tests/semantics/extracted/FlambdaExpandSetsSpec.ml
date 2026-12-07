open FlambdaClosureTermsSpec
open FlambdaContainerTypesSpec
open FlambdaNormaliseSpec
open FlambdaRecHandlersSpec
open FlambdaSpineWalkSpec
open FlambdaTermLanguage

(** val expand_set : expr -> expr **)

let expand_set e =
  match e with
  | Let_set_of_closures (bound_vars, function_decls, value_slots, body) ->
    if distinct bound_vars
    then
      match let_closures bound_vars function_decls value_slots body with
      | Some expanded -> expanded
      | None -> e
    else e
  | _ -> e

(** val expand_sets_outside_code : expr -> expr **)

let expand_sets_outside_code e =
  rewrite_rec_handlers (walk_spine expand_set) (walk_spine expand_set e)

(** val expand_sets : expr -> expr **)

let expand_sets e =
  rewrite_code expand_sets_outside_code (expand_sets_outside_code e)
