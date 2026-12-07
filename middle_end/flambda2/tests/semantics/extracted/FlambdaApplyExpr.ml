open Datatypes
open FlambdaArity
open FlambdaIdentifiers
open FlambdaKind
open ListDef

type call_kind =
  | Direct of code_id
  | Indirect_unknown_arity
  | Indirect_known_arity of code_id list option

type apply_expr =
  { ap_callee : simple option;
    ap_call_kind : call_kind;
    ap_args : simple list;
    ap_continuation : continuation;
    ap_exn_continuation : continuation;
    ap_exn_extra_args : (simple * flambda_kind) list;
    ap_args_arity : arity;
    ap_return_arity : arity
  }

(** val callee_simples : apply_expr -> simple list **)

let callee_simples ap =
  match ap.ap_callee with Some callee -> callee :: [] | None -> []

(** val exn_extra_simples : apply_expr -> simple list **)

let exn_extra_simples ap = map fst ap.ap_exn_extra_args

(** val no_exn_extra_args : apply_expr -> bool **)

let no_exn_extra_args ap =
  match ap.ap_exn_extra_args with [] -> true | _ :: _ -> false
