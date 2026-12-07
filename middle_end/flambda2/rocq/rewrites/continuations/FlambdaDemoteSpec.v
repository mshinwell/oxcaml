(******************************************************************************
 *                                  OxCaml                                    *
 * -------------------------------------------------------------------------- *
 *                               MIT License                                  *
 *                                                                            *
 * Copyright (c) 2026 Jane Street Group LLC                                   *
 * opensource-contacts@janestreet.com                                         *
 *                                                                            *
 * Permission is hereby granted, free of charge, to any person obtaining a    *
 * copy of this software and associated documentation files (the "Software"), *
 * to deal in the Software without restriction, including without limitation  *
 * the rights to use, copy, modify, merge, publish, distribute, sublicense,   *
 * and/or sell copies of the Software, and to permit persons to whom the      *
 * Software is furnished to do so, subject to the following conditions:       *
 *                                                                            *
 * The above copyright notice and this permission notice shall be included    *
 * in all copies or substantial portions of the Software.                     *
 *                                                                            *
 * THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR *
 * IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,   *
 * FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL    *
 * THE AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER *
 * LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING    *
 * FROM, OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER        *
 * DEALINGS IN THE SOFTWARE.                                                  *
 ******************************************************************************)

(* The demotion of exception handlers that no call can raise to.
   Demotion makes such a handler an ordinary continuation and removes
   the trap actions that name it.

   This file is to be reviewed: [called_with_exn], [binds_continuation],
   [demotable], [strip_traps], [clear_exn_handler] and
   [demote_handlers], against what Simplify does
   (simplify/simplify_let_cont_expr.ml, where a handler whose uses do
   not escape is recorded by [DA.demote_exn_handler] and rebuilt as an
   ordinary one; simplify/simplify_common.ml: [apply_cont_use_kind],
   which says which uses escape, and [clear_demoted_trap_action], which
   removes the trap actions); and the statements.

   [demote_handlers] demotes the handler of [k] at each non-recursive
   [Let_cont] that passes [demotable], which asks, among other things,
   that no call in the body has [k] as its exception continuation.

   Unlike Simplify, the rewrite does not look at the kind of a raise.
   Simplify treats an absent kind as regular, though terms/trap_action.ml
   ([option_to_lambda]) lowers it as [No_trace] (C5-3), and with
   debugging information on it keeps the handler of regular raises and
   reraises (C5-4). Simplify can also replace an unused exception
   argument ([patch_unused_exn_bucket]); the rewrite does not. The model
   has no asynchronous exception ([Break], [Stack_overflow]:
   stdlib/sys.mli).

   The term and the result are equivalent. On the machine with a stack
   of handlers (FlambdaTrapSpec.v), a unit with distinct binders that
   passes [traps_well_formed] behaves as before when run from its imports;
   [demotion_under_call_statement] shows a demotion without [demotable]
   that changes how a unit exits. The other statements say what the
   rewrite keeps, including scope (FlambdaDemoteScopeSpec.v). The
   README.md of middle_end/flambda2/rocq/ explains the terms equivalent
   and keeps scope. The proofs are in FlambdaDemoteProofs.v, which needs
   no review. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaContainerTypesSpec
  FlambdaBindersSpec FlambdaSemanticsSpec FlambdaNominalSpec
  FlambdaWellFormedSpec FlambdaTrapSpec.
Import ListNotations.

(* ======================================================================== *)
(* The condition                                                            *)
(* ======================================================================== *)

(* Whether some call in the expression has [k] as its exception
   continuation. It does not go into code, which is closed. *)
Fixpoint called_with_exn (k : continuation) (e : expr) : bool :=
  match e with
  | Let _ _ _ body | Let_set_of_closures _ _ _ body | Let_static _ body =>
    called_with_exn k body
  | Let_cont_non_recursive _ h body =>
    handler_called_with_exn k h || called_with_exn k body
  | Let_cont_recursive handlers body =>
    existsb (fun '(_, h) => handler_called_with_exn k h) handlers
    || called_with_exn k body
  | Apply ap => Pos.eqb k (ap_exn_continuation ap)
  | Apply_cont _ | Switch _ _ | Invalid => false
  end
with handler_called_with_exn (k : continuation) (h : continuation_handler)
    : bool :=
  match h with
  | Handler _ _ handler => called_with_exn k handler
  end.

(* Whether the expression binds the continuation [k], at any depth
   outside code. *)
Fixpoint binds_continuation (k : continuation) (e : expr) : bool :=
  match e with
  | Let _ _ _ body | Let_set_of_closures _ _ _ body | Let_static _ body =>
    binds_continuation k body
  | Let_cont_non_recursive k' h body =>
    Pos.eqb k k' || handler_binds_continuation k h
    || binds_continuation k body
  | Let_cont_recursive handlers body =>
    existsb
      (fun '(k', h) => Pos.eqb k k' || handler_binds_continuation k h)
      handlers
    || binds_continuation k body
  | Apply _ | Apply_cont _ | Switch _ _ | Invalid => false
  end
with handler_binds_continuation (k : continuation)
    (h : continuation_handler) : bool :=
  match h with
  | Handler _ _ handler => binds_continuation k handler
  end.

(* Whether the handler [h] of [k] around [body] may be demoted: [h] is
   marked as an exception handler, no call in [body] has [k] as its
   exception continuation, and [k] is neither in [scope] nor bound in [body]. *)
Definition demotable (scope : list continuation) (k : continuation)
    (h : continuation_handler) (body : expr) : bool :=
  handler_is_exn_handler h
  && negb (called_with_exn k body)
  && negb (among k scope)
  && negb (binds_continuation k body).

(* ======================================================================== *)
(* The rewrite                                                              *)
(* ======================================================================== *)

(* The [Apply_cont] without its trap action, if that action names [k]. *)
Definition strip_trap (k : continuation) (ac : apply_cont) : apply_cont :=
  if traps k ac then Apply_cont_expr (ac_continuation ac) (ac_args ac) None
  else ac.

(* An expression without the trap actions that name [k]. It does not go
   into code, which is closed. *)
Fixpoint strip_traps (k : continuation) (e : expr) : expr :=
  match e with
  | Let x kind defining_expr body =>
    Let x kind defining_expr (strip_traps k body)
  | Let_set_of_closures xs decls slots body =>
    Let_set_of_closures xs decls slots (strip_traps k body)
  | Let_static bindings body => Let_static bindings (strip_traps k body)
  | Let_cont_non_recursive k' h body =>
    Let_cont_non_recursive k' (strip_traps_handler k h) (strip_traps k body)
  | Let_cont_recursive handlers body =>
    Let_cont_recursive
      (map (fun kh => (fst kh, strip_traps_handler k (snd kh))) handlers)
      (strip_traps k body)
  | Apply ap => Apply ap
  | Apply_cont ac => Apply_cont (strip_trap k ac)
  | Switch scrutinee arms =>
    Switch scrutinee (map (fun arm => (fst arm, strip_trap k (snd arm))) arms)
  | Invalid => Invalid
  end
with strip_traps_handler (k : continuation) (h : continuation_handler)
    : continuation_handler :=
  match h with
  | Handler params metadata handler =>
    Handler params metadata (strip_traps k handler)
  end.

(* The handler without its mark as an exception handler. The kinds and
   subkinds of its parameters are kept. *)
Definition clear_exn_handler (h : continuation_handler)
    : continuation_handler :=
  match h with
  | Handler params metadata handler =>
    Handler params
      {| hm_params_kinds := hm_params_kinds metadata;
         hm_params_subkinds := hm_params_subkinds metadata;
         hm_is_exn_handler := false |}
      handler
  end.

(* Tests each handler of a non-recursive [Let_cont], as given, on the body
   as given. It also visits all handlers and code bodies. Each code body
   starts with only its return and exception continuations in scope. *)
Fixpoint demote_handlers (scope : list continuation) (e : expr) : expr :=
  match e with
  | Let x kind defining_expr body =>
    Let x kind defining_expr (demote_handlers scope body)
  | Let_set_of_closures xs decls slots body =>
    Let_set_of_closures xs decls slots (demote_handlers scope body)
  | Let_static bindings body =>
    Let_static (map demote_handlers_binding bindings)
      (demote_handlers scope body)
  | Let_cont_non_recursive k h body =>
    if demotable scope k h body
    then
      Let_cont_non_recursive k
        (clear_exn_handler (demote_handlers_handler scope h))
        (strip_traps k (demote_handlers (k :: scope) body))
    else
      Let_cont_non_recursive k (demote_handlers_handler scope h)
        (demote_handlers (k :: scope) body)
  | Let_cont_recursive handlers body =>
    let inner := map fst handlers ++ scope in
    Let_cont_recursive
      (map (fun kh => (fst kh, demote_handlers_handler inner (snd kh)))
         handlers)
      (demote_handlers inner body)
  | Apply _ | Apply_cont _ | Switch _ _ | Invalid => e
  end
with demote_handlers_handler (scope : list continuation)
    (h : continuation_handler) : continuation_handler :=
  match h with
  | Handler params metadata handler =>
    Handler params metadata (demote_handlers scope handler)
  end
with demote_handlers_binding (binding : static_binding) : static_binding :=
  match binding with
  | Bind_code id c => Bind_code id (demote_handlers_code c)
  | Bind_deleted_code _ | Bind_symbol _ _ => binding
  end
with demote_handlers_code (c : code) : code :=
  match c with
  | Code params my_closure return_continuation exn_continuation metadata
      body =>
    Code params my_closure return_continuation exn_continuation metadata
      (demote_handlers [return_continuation; exn_continuation] body)
  end.

(* ======================================================================== *)
(* The statements                                                           *)
(* ======================================================================== *)

(* The term and the result are equivalent under all environments. *)
Definition demote_handlers_equivalent_statement : Prop :=
  ∀ (scope : list continuation) (e : expr),
    expr_equivalent e (demote_handlers scope e).

(* The rewrite does not change whether the binders are distinct. *)
Definition demote_handlers_binders_statement : Prop :=
  ∀ (scope : list continuation) (e : expr),
    binders_distinct (demote_handlers scope e) = binders_distinct e.

(* The rewrite commutes with renaming, the names in scope being renamed
   with the term. *)
Definition demote_handlers_equivariant_statement : Prop :=
  ∀ (r : renaming) (scope : list continuation) (e : expr),
    demote_handlers (map (rename_continuation r) scope) (rename_expr r e)
    = rename_expr r (demote_handlers scope e).

(* A unit that passes [unit_exn_handlers_well_formed] still passes it
   after the rewrite, if its exception continuation is among the names
   in scope. *)
Definition demote_handlers_keeps_exn_handlers_statement : Prop :=
  ∀ (unit_exn : continuation) (scope : list continuation) (e : expr),
    In unit_exn scope ->
    unit_exn_handlers_well_formed unit_exn e = true ->
    unit_exn_handlers_well_formed unit_exn (demote_handlers scope e) = true.

(* A unit whose binders are distinct and that passes [traps_well_formed]
   still passes it after the rewrite. *)
Definition demote_handlers_keeps_traps_statement : Prop :=
  ∀ (unit_exn : continuation) (scope : list continuation) (e : expr),
    binders_distinct e = true ->
    traps_well_formed unit_exn e = true ->
    traps_well_formed unit_exn (demote_handlers scope e) = true.

(* On the machine with a stack of handlers, a unit run from the empty
   static environment, whose binders are distinct and that passes
   [traps_well_formed], has the same behaviours after the rewrite. *)
Definition demote_handlers_stack_statement : Prop :=
  ∀ (unit_exn : continuation) (scope : list continuation) (e : expr)
    (b : behaviour),
    binders_distinct e = true ->
    traps_well_formed unit_exn e = true ->
    stack_behaves
      (State (demote_handlers scope e) [] [] empty_static_env empty_heap
         no_reads)
      (initial_stack unit_exn) b
    <-> stack_behaves (State e [] [] empty_static_env empty_heap no_reads)
          (initial_stack unit_exn) b.

(* This is [demote_handlers_stack_statement] for a unit run from a static
   environment that holds no code, as that of its imports does
   (FlambdaTrapSpec.stack_agrees_from_statement). *)
Definition demote_handlers_stack_from_statement : Prop :=
  ∀ (statics : static_env) (unit_exn : continuation)
    (scope : list continuation) (e : expr) (b : behaviour),
    (* CR-someday mshinwell: This premise leaves out runs that start with
       code in the static environment. *)
    static_code statics = [] ->
    binders_distinct e = true ->
    traps_well_formed unit_exn e = true ->
    stack_behaves
      (State (demote_handlers scope e) [] [] statics empty_heap no_reads)
      (initial_stack unit_exn) b
    <-> stack_behaves (State e [] [] statics empty_heap no_reads)
          (initial_stack unit_exn) b.

(* ======================================================================== *)
(* Two examples                                                             *)
(* ======================================================================== *)

(* [try raise with _ -> 2]. With [installed], as the front end makes it,
   the jump into the body installs the handler and the raise pops it;
   without, the handler is not marked and no jump has a trap action. *)
Definition try_raise (installed : bool) : expr :=
  let leave : continuation := 2%positive in
  let handler : continuation := 3%positive in
  let body : continuation := 4%positive in
  let x : variable := 1%positive in
  let action (a : trap_action) : option trap_action :=
    if installed then Some a else None
  in
  Let_cont_non_recursive handler
    (Handler [x]
       (if installed then make_exn_handler_metadata [Value]
        else make_handler_metadata [Value])
       (Apply_cont
          (Apply_cont_expr leave [Const (Tagged_immediate 2%Z)] None)))
    (Let_cont_non_recursive body
       (Handler [] (make_handler_metadata [])
          (Apply_cont
             (Apply_cont_expr handler [Const (Tagged_immediate 0%Z)]
                (action (Pop handler (Some Regular))))))
       (Apply_cont (Apply_cont_expr body [] (action (Push handler))))).

(* The rewrite turns [try_raise true] into [try_raise false]. *)
Definition demote_handlers_try_raise_statement : Prop :=
  let unit_exn : continuation := 1%positive in
  let leave : continuation := 2%positive in
  demote_handlers [leave; unit_exn] (try_raise true) = try_raise false.

(* [try f () with _ -> 2], where [f] raises and the exception continuation
   of the call is the handler: as the front end makes it if [installed],
   and with the handler demoted, which the rewrite does not do, if not. *)
Definition try_around_call (installed : bool) : expr :=
  let leave : continuation := 2%positive in
  let handler : continuation := 3%positive in
  let body : continuation := 4%positive in
  let after : continuation := 5%positive in
  let ret : continuation := 6%positive in
  let exn : continuation := 7%positive in
  let f : variable := 1%positive in
  let x : variable := 2%positive in
  let id : code_id := 1%positive in
  let action (a : trap_action) : option trap_action :=
    if installed then Some a else None
  in
  Let_static
    [Bind_code id
       (Code [] f ret exn (make_code_metadata [] [Singleton Value])
          (Apply_cont
             (Apply_cont_expr exn [Const (Tagged_immediate 0%Z)]
                (Some (Pop exn (Some No_trace))))))]
    (Let f Value (Set_of_closures id [])
       (Let_cont_non_recursive handler
          (Handler [x]
             (if installed then make_exn_handler_metadata [Value]
              else make_handler_metadata [Value])
             (Apply_cont
                (Apply_cont_expr leave [Const (Tagged_immediate 2%Z)] None)))
          (Let_cont_non_recursive body
             (Handler [] (make_handler_metadata [])
                (Let_cont_non_recursive after
                   (Handler [x] (make_handler_metadata [Value])
                      (Apply_cont
                         (Apply_cont_expr leave [Var x]
                            (action (Pop handler None)))))
                   (Apply
                      (Apply_expr (Some (Var f)) (Direct id) [] after handler []
                         [] [Singleton Value]))))
             (Apply_cont (Apply_cont_expr body [] (action (Push handler))))))).

(* [demotable] is needed. [demote_handlers] leaves [try_around_call true]
   alone; on the machine with a stack of handlers it exits with 2, while
   [try_around_call false] exits through the unit's exception continuation. *)
Definition demotion_under_call_statement : Prop :=
  let unit_exn : continuation := 1%positive in
  let leave : continuation := 2%positive in
  let before := try_around_call true in
  let after := try_around_call false in
  binders_distinct before = true
  ∧ traps_well_formed unit_exn before = true
  ∧ demote_handlers [leave; unit_exn] before = before
  ∧ stack_behaves (State before [] [] empty_static_env empty_heap no_reads)
      (initial_stack unit_exn)
      (Exits leave [Value_const (Tagged_immediate 2%Z)] empty_heap)
  ∧ stack_behaves (State after [] [] empty_static_env empty_heap no_reads)
      (initial_stack unit_exn)
      (Exits unit_exn [Value_const (Tagged_immediate 0%Z)] empty_heap).
