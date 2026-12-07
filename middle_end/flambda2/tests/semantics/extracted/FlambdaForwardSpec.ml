open BinPos
open Datatypes
open FlambdaApplyContExpr
open FlambdaApplyExpr
open FlambdaContainerTypesSpec
open FlambdaIdentifiers
open FlambdaParamAliasesSpec
open FlambdaTermLanguage
open List
open ListDef
open PeanoNat

(** val binds_cont : continuation -> expr -> bool **)

let rec binds_cont k = function
  | Let (_, _, _, body) -> binds_cont k body
  | Let_set_of_closures (_, _, _, body) -> binds_cont k body
  | Let_static (_, body) -> binds_cont k body
  | Let_cont_non_recursive (k', h, body) ->
    (Pos.eqb k k' || binds_cont_in_handler k h) || binds_cont k body
  | Let_cont_recursive (handlers, body) ->
    existsb
      (fun pat ->
        let k', h = pat in
        Pos.eqb k k' || binds_cont_in_handler k h)
      handlers
    || binds_cont k body
  | _ -> false

(** val binds_cont_in_handler : continuation -> continuation_handler -> bool **)

and binds_cont_in_handler k = function
  | Handler (_, _, handler) -> binds_cont k handler

(** val subst_simple : variable list -> simple list -> simple -> simple **)

let subst_simple params args s =
  match s with
  | Var x -> (
    match lookup x (combine params args) with Some arg -> arg | None -> s)
  | _ -> s

(** val forwarded : variable list -> simple list -> apply_cont -> apply_cont **)

let forwarded params args target =
  { ac_continuation = target.ac_continuation;
    ac_args = map (subst_simple params args) target.ac_args;
    ac_trap_action = target.ac_trap_action
  }

type forwards = (continuation * (variable list * apply_cont) option) list

(** val forward_of : forwards -> continuation -> (variable list * apply_cont)
    option **)

let forward_of f k = match lookup k f with Some entry -> entry | None -> None

(** val forward_apply_cont : forwards -> apply_cont -> apply_cont **)

let forward_apply_cont f ac =
  match forward_of f ac.ac_continuation with
  | Some p ->
    let params, target = p in
    if
      (Nat.eqb (length ac.ac_args) (length params) && no_trap_action ac)
      && no_trap_action target
    then forwarded params ac.ac_args target
    else ac
  | None -> ac

(** val forwarded_keeping : trap_action option -> variable list -> simple list
    -> apply_cont -> apply_cont **)

let forwarded_keeping action params args target =
  { ac_continuation = target.ac_continuation;
    ac_args = map (subst_simple params args) target.ac_args;
    ac_trap_action = action
  }

(** val forward_apply_cont_keeping : forwards -> apply_cont -> apply_cont **)

let forward_apply_cont_keeping f ac =
  match forward_of f ac.ac_continuation with
  | Some p ->
    let params, target = p in
    if Nat.eqb (length ac.ac_args) (length params) && no_trap_action target
    then forwarded_keeping ac.ac_trap_action params ac.ac_args target
    else ac
  | None -> ac

(** val forward_arm : forwards -> apply_cont -> apply_cont **)

let forward_arm f ac =
  match forward_of f ac.ac_continuation with
  | Some p -> (
    let l, target = p in
    match l with
    | [] -> (
      match ac.ac_args with
      | [] ->
        if no_trap_action ac
        then forwarded [] [] target
        else forward_apply_cont_keeping f ac
      | _ :: _ -> forward_apply_cont_keeping f ac)
    | _ :: _ -> forward_apply_cont_keeping f ac)
  | None -> forward_apply_cont_keeping f ac

(** val passes_on : variable list -> simple list -> bool **)

let rec passes_on params args =
  match params with
  | [] -> ( match args with [] -> true | _ :: _ -> false)
  | p :: params0 -> (
    match args with
    | [] -> false
    | s :: args0 -> (
      match s with
      | Var x -> Pos.eqb x p && passes_on params0 args0
      | _ -> false))

(** val alias_of : forwards -> continuation -> continuation option **)

let alias_of f k =
  match forward_of f k with
  | Some p ->
    let params, target = p in
    if no_trap_action target && passes_on params target.ac_args
    then Some target.ac_continuation
    else None
  | None -> None

(** val forward_apply : forwards -> apply_expr -> apply_expr **)

let forward_apply f ap =
  match alias_of f ap.ap_continuation with
  | Some k' ->
    { ap_callee = ap.ap_callee;
      ap_call_kind = ap.ap_call_kind;
      ap_args = ap.ap_args;
      ap_continuation = k';
      ap_exn_continuation = ap.ap_exn_continuation;
      ap_exn_extra_args = ap.ap_exn_extra_args;
      ap_args_arity = ap.ap_args_arity;
      ap_return_arity = ap.ap_return_arity
    }
  | None -> ap

(** val forwarding : continuation -> variable list -> handler_metadata -> expr
    -> expr -> (variable list * apply_cont) option **)

let forwarding k params metadata handler body =
  match handler with
  | Apply_cont target ->
    if
      (((metadata.hm_is_exn_handler || among k (apply_cont_continuations target))
       || negb (distinct params))
      || existsb (fun j -> binds_cont j body) (apply_cont_continuations target)
      )
      || existsb
           (fun s ->
             match s with
             | Var x -> negb (among x params) && binds_var x body
             | _ -> false)
           target.ac_args
    then None
    else Some (params, target)
  | _ -> None

(** val forward_applications_under : bool -> forwards -> expr -> expr **)

let rec forward_applications_under calls f e =
  match e with
  | Let (x, kind, d, body) ->
    Let (x, kind, d, forward_applications_under calls f body)
  | Let_set_of_closures (xs, decls, slots, body) ->
    Let_set_of_closures
      (xs, decls, slots, forward_applications_under calls f body)
  | Let_static (bindings, body) ->
    Let_static (bindings, forward_applications_under calls f body)
  | Let_cont_non_recursive (k, handler0, body) ->
    let (Handler (params, metadata, handler)) = handler0 in
    let handler1 = forward_applications_under calls f handler in
    Let_cont_non_recursive
      ( k,
        Handler (params, metadata, handler1),
        forward_applications_under calls
          ((k, forwarding k params metadata handler1 body) :: f)
          body )
  | Let_cont_recursive (handlers, body) ->
    let f0 =
      app
        (map
           (fun pat ->
             let k, _ = pat in
             k, None)
           handlers)
        f
    in
    Let_cont_recursive
      ( map
          (fun pat ->
            let k, h = pat in
            k, forward_applications_in_handler calls f0 h)
          handlers,
        forward_applications_under calls f0 body )
  | Apply ap -> Apply (if calls then forward_apply f ap else ap)
  | Apply_cont ac -> Apply_cont (forward_apply_cont_keeping f ac)
  | Switch (scrutinee, arms) ->
    Switch (scrutinee, map (fun arm -> fst arm, forward_arm f (snd arm)) arms)
  | Invalid -> e

(** val forward_applications_in_handler : bool -> forwards ->
    continuation_handler -> continuation_handler **)

and forward_applications_in_handler calls f = function
  | Handler (params, metadata, handler) ->
    Handler (params, metadata, forward_applications_under calls f handler)

(** val forward_applications_with : bool -> expr -> expr **)

let forward_applications_with calls e = forward_applications_under calls [] e

(** val forward_applications : expr -> expr **)

let forward_applications e = forward_applications_with false e
