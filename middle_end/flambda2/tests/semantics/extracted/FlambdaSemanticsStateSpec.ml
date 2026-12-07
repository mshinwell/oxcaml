open FlambdaHeapSpec
open FlambdaKindModel
open FlambdaMapSpec
open FlambdaModel
open FlambdaValueSpec
open List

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

(** val binding_binds : static_binding -> bool **)

let binding_binds = function Bind_deleted_code _ -> false | _ -> true

(** val binds_statics : expr -> bool **)

let rec binds_statics = function
  | Let (_, _, _, body) -> binds_statics body
  | Let_set_of_closures (_, _, _, body) -> binds_statics body
  | Let_static (bindings, body) ->
    existsb binding_binds bindings || binds_statics body
  | Let_cont_non_recursive (_, h, body) ->
    handler_binds_statics h || binds_statics body
  | Let_cont_recursive (handlers, body) ->
    existsb
      (fun pat ->
        let _, h = pat in
        handler_binds_statics h)
      handlers
    || binds_statics body
  | _ -> false

(** val handler_binds_statics : continuation_handler -> bool **)

and handler_binds_statics = function
  | Handler (_, _, handler) -> binds_statics handler

(** val handlers_bind_statics : (continuation * continuation_handler) list ->
    bool **)

let handlers_bind_statics handlers =
  existsb
    (fun pat ->
      let _, h = pat in
      handler_binds_statics h)
    handlers
