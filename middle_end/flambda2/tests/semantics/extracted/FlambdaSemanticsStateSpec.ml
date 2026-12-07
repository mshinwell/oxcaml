open FlambdaArity
open FlambdaContainerTypesSpec
open FlambdaHeapSpec
open FlambdaIdentifiers
open FlambdaKind
open FlambdaTermLanguage
open FlambdaValueSpec

type env = (variable * value) list

type cont_value =
  | Closure of
      continuation_handler
      * env
      * (continuation * cont_value) list
      * (continuation * continuation_handler) list
  | Outer of continuation
  | Extra_args of cont_value * value list
  | Over_application of value list * arity * arity * cont_value * cont_value
  | Return_at of flambda_kind list * cont_value

type cont_env = (continuation * cont_value) list

type state =
  { state_expr : expr;
    state_vars : env;
    state_conts : cont_env;
    state_statics : static_env;
    state_heap : heap;
    state_reads : read_record
  }

type step_result =
  | Step of state
  | Exit of continuation * value list * heap * read_record
  | Undefined

(** val eval_simple : env -> simple -> value option **)

let eval_simple vars = function
  | Var x -> lookup x vars
  | Symbol sym -> Some (Value_symbol sym)
  | Const c -> Some (Value_const c)

(** val eval_simples : env -> simple list -> value list option **)

let rec eval_simples vars = function
  | [] -> Some []
  | s :: args0 -> (
    match eval_simple vars s with
    | Some v -> (
      match eval_simples vars args0 with
      | Some vs -> Some (v :: vs)
      | None -> None)
    | None -> None)

(** val bind_params : variable list -> value list -> env -> env option **)

let rec bind_params params vs vars =
  match params with
  | [] -> ( match vs with [] -> Some vars | _ :: _ -> None)
  | x :: params0 -> (
    match vs with
    | [] -> None
    | v :: vs0 -> bind_params params0 vs0 ((x, v) :: vars))
