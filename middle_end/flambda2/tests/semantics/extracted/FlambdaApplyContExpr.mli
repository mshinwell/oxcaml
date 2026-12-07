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

val trap_action_handler : trap_action -> continuation

val apply_cont_continuations : apply_cont -> continuation list

val no_trap_action : apply_cont -> bool

val is_raise : apply_cont -> bool
