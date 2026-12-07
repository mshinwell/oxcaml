open BinPos
open FlambdaIdentifiers

type raise_kind =
  | Regular
  | Reraise
  | No_trace

type trap_action =
  | Push of continuation
  | Pop of continuation * raise_kind option

type apply_cont =
  { ac_continuation : continuation;
    ac_args : simple list;
    ac_trap_action : trap_action option
  }

(** val trap_action_handler : trap_action -> continuation **)

let trap_action_handler = function
  | Push exn_handler -> exn_handler
  | Pop (exn_handler, _) -> exn_handler

(** val apply_cont_continuations : apply_cont -> continuation list **)

let apply_cont_continuations ac =
  ac.ac_continuation
  ::
  (match ac.ac_trap_action with
  | Some action -> trap_action_handler action :: []
  | None -> [])

(** val no_trap_action : apply_cont -> bool **)

let no_trap_action ac =
  match ac.ac_trap_action with Some _ -> false | None -> true

(** val is_raise : apply_cont -> bool **)

let is_raise ac =
  match ac.ac_trap_action with
  | Some t -> (
    match t with
    | Push _ -> false
    | Pop (exn_handler, _) -> Pos.eqb ac.ac_continuation exn_handler)
  | None -> false
