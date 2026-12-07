open FlambdaApplyExpr
open FlambdaCode
open FlambdaFiniteSupportExprSpec
open FlambdaIdentifiers
open FlambdaKind
open FlambdaRenamingSpec
open FlambdaTermLanguage
open List

(** val let_params : variable list -> flambda_kind list -> simple list -> expr
    -> expr **)

let rec let_params params kinds args body =
  match params with
  | [] -> body
  | param :: params0 -> (
    match args with
    | [] -> body
    | arg :: args0 ->
      Let
        ( param,
          hd Value kinds,
          Simple arg,
          let_params params0 (tl kinds) args0 body ))

(** val inlined_body : code -> renaming -> apply_expr -> expr **)

let inlined_body c r ap =
  let body =
    let_params (code_params c) (code_params_kinds c) ap.ap_args
      (rename_expr r (code_body c))
  in
  match ap.ap_callee with
  | Some callee -> Let (code_my_closure c, Value, Simple callee, body)
  | None -> body

(** val inlinable_variables : code -> apply_expr -> variable list **)

let inlinable_variables c ap =
  match ap.ap_callee with
  | Some _ -> code_bound_variables c
  | None -> code_params c
