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

(* Parameters that a handler does not use, removed with their arguments
   at every application, and unused [Let]s removed: the relation
   between the two terms, and that the second refines the first. A
   lemma of the model.

   This file names the model only; it moves to the model's folder
   later. It is to be reviewed: [dropped], [mask_fits],
   [metadata_kept], the relation [params_dropped] with
   [handlers_dropped], and the two statements.

   Removing a parameter is not a rewrite of two expressions on their
   own: the binder and every application in its scope change together.
   So what is stated is a relation between two whole terms, each rule
   of which is one local step, and that related terms refine.
   FlambdaUnusedParamsSpec.drop_unused_params and
   FlambdaDeadParamsSpec.drop_dead_params are each one way of choosing
   the masks of the relation, and are proved through it; the relation
   was a definition of FlambdaUnusedParamsProofs.v, and is written
   again here, rule for rule, to be reviewed. Simplify chooses the
   masks in a third way, when it rebuilds a term.

   Not covered. A call that returns to a continuation that has lost a
   parameter: Simplify makes the call return to a wrapper
   (FlambdaWrapReturnsSpec.wrap_returns is the model's pass), and the
   relation has no rule for it ([Dropped_apply]). Arguments added to an
   application, and parameters put in another order.

   WRITTEN AGAINST THE MODEL AS IT IS SINCE ITS STAGE 140. The
   relation follows the model's [drops] rule for rule as that
   relation is since that stage, which added one rule to it and
   changed no other: for a [Let] of a set of closures
   ([Let_set_of_closures], a constructor that the stage added), kept
   as it is over two bodies that are related ([Dropped_let_set]).
   Nothing is removed from a set of closures, and a [Let] of one is
   not removed: the rule of a [Let] that goes is for a [Let] of one
   variable only.

   The proofs are in FlambdaModelParamsDroppedProofs.v, which needs no
   review. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaMapSpec
  FlambdaHeapSpec FlambdaSemanticsSpec FlambdaNominalSpec
  FlambdaUnusedParamsSpec.
From OxCamlFlambda2 Require Import FlambdaHeapLawsSpec.
From OxCamlFlambda2Types Require Import FlambdaTypingEnv
  FlambdaTypingEnvRefinementSpec.
Import ListNotations.

(* ======================================================================== *)
(* Masks                                                                    *)
(* ======================================================================== *)

(* A mask says, for each parameter of a continuation in its order,
   whether it is kept (FlambdaUnusedParamsSpec.masks, [keep],
   [keep_all_or], [mask_of], [drop_args]). *)

(* The elements at the positions where the mask says no. *)
Definition dropped {A : Type} (mask : list bool) (l : list A) : list A :=
  keep (map negb mask) l.

(* A mask is one for these parameters and this handler: it has an entry
   for each parameter, and the parameters that it removes are not free
   in the handler. *)
Definition mask_fits (mask : option (list bool)) (params : list variable)
    (handler : expr) : Prop :=
  match mask with
  | None => True
  | Some mask =>
    length mask = length params
    ∧ ∀ x : variable, x ∈ dropped mask params -> ~ var_free_in_expr x handler
  end.

(* The second metadata gives the kinds of the parameters that the mask
   keeps, and what the first states of them. *)
Definition metadata_kept (mask : option (list bool))
    (metadata metadata' : handler_metadata) : Prop :=
  hm_params_kinds metadata' = keep_all_or mask (hm_params_kinds metadata)
  ∧ hm_params_subkinds metadata'
    = keep_all_or mask (hm_params_subkinds metadata).

(* ======================================================================== *)
(* The relation                                                             *)
(* ======================================================================== *)

(* [params_dropped known e e']: [e'] is [e] with parameters and
   arguments removed, and with unused [Let]s removed. [known] gives the
   masks of the continuations in scope, the most recently bound first;
   a continuation that it does not list keeps all its parameters.
   [handlers_dropped inside loop handlers handlers'] relates the
   handlers of a recursive [Let_cont] one with one: [loop] gives their
   masks in their order, and [inside] the masks in scope in their
   expressions. *)
Inductive params_dropped : masks -> expr -> expr -> Prop :=
  (* A [Let] that stays: its body is related. *)
  | Dropped_let (known : masks) (x : variable) (kind : flambda_kind)
      (d : named) (body body' : expr) :
    params_dropped known body body' ->
    params_dropped known (Let x kind d body) (Let x kind d body')
  (* A [Let] of a set of closures stays as it is: its body is
     related. *)
  | Dropped_let_set (known : masks) (xs : list variable)
      (decls : list (function_slot * code_id))
      (slots : list (value_slot * simple)) (body body' : expr) :
    params_dropped known body body' ->
    params_dropped known (Let_set_of_closures xs decls slots body)
      (Let_set_of_closures xs decls slots body')
  (* A [Let_static]: its body is related. The bodies of code stay. *)
  | Dropped_let_static (known : masks) (bindings : list static_binding)
      (body body' : expr) :
    params_dropped known body body' ->
    params_dropped known (Let_static bindings body)
      (Let_static bindings body')
  (* A non-recursive [Let_cont]: the handler loses the parameters that
     [mask] removes, which the second handler does not use, and their
     kinds; in the body the continuation has that mask. *)
  | Dropped_let_cont (known : masks) (k : continuation)
      (params : list variable) (metadata metadata' : handler_metadata)
      (handler handler' : expr) (mask : option (list bool))
      (body body' : expr) :
    params_dropped known handler handler' ->
    mask_fits mask params handler' ->
    metadata_kept mask metadata metadata' ->
    params_dropped ((k, mask) :: known) body body' ->
    params_dropped known
      (Let_cont_non_recursive k (Handler params metadata handler) body)
      (Let_cont_non_recursive k
         (Handler (keep_all_or mask params) metadata' handler') body')
  (* A recursive [Let_cont]: each handler has its mask, in [loop], in
     the handlers and in the body. The handlers do not start or stop
     binding something static. *)
  | Dropped_let_cont_recursive (known loop : masks)
      (handlers handlers' : list (continuation * continuation_handler))
      (body body' : expr) :
    handlers_dropped (loop ++ known) loop handlers handlers' ->
    handlers_bind_statics handlers' = handlers_bind_statics handlers ->
    params_dropped (loop ++ known) body body' ->
    params_dropped known (Let_cont_recursive handlers body)
      (Let_cont_recursive handlers' body')
  (* A call stays as it is, and its two continuations keep all their
     parameters. *)
  | Dropped_apply (known : masks) (ap : apply_expr) :
    mask_of known (ap_continuation ap) = None ->
    mask_of known (ap_exn_continuation ap) = None ->
    params_dropped known (Apply ap) (Apply ap)
  (* An application loses the arguments of the parameters that the mask
     of its continuation removes. *)
  | Dropped_apply_cont (known : masks) (ac : apply_cont) :
    params_dropped known (Apply_cont ac) (Apply_cont (drop_args known ac))
  (* The same of every arm of a [Switch]. *)
  | Dropped_switch (known : masks) (scrutinee : simple)
      (arms : list (Z * apply_cont)) :
    params_dropped known (Switch scrutinee arms)
      (Switch scrutinee
         (map (fun arm => (fst arm, drop_args known (snd arm))) arms))
  (* [Invalid] stays. *)
  | Dropped_invalid (known : masks) : params_dropped known Invalid Invalid
  (* A [Let] goes: its defining expression is not a primitive of the
     heap, and its variable is not free in what its body becomes. *)
  | Dropped_let_unused (known : masks) (x : variable) (kind : flambda_kind)
      (d : named) (body e' : expr) :
    named_changes_heap d = false ->
    params_dropped known body e' ->
    ~ var_free_in_expr x e' ->
    params_dropped known (Let x kind d body) e'
with handlers_dropped :
    masks -> masks -> list (continuation * continuation_handler) ->
    list (continuation * continuation_handler) -> Prop :=
  (* No handler. *)
  | Handlers_dropped_nil (inside : masks) : handlers_dropped inside [] [] []
  (* The first handlers have the same name; the second loses the
     parameters that [mask] removes, which it does not use, and their
     kinds; the handlers that follow are related. *)
  | Handlers_dropped_cons (inside : masks) (k : continuation)
      (mask : option (list bool)) (params : list variable)
      (metadata metadata' : handler_metadata) (handler handler' : expr)
      (loop : masks)
      (handlers handlers' : list (continuation * continuation_handler)) :
    params_dropped inside handler handler' ->
    mask_fits mask params handler' ->
    metadata_kept mask metadata metadata' ->
    handlers_dropped inside loop handlers handlers' ->
    handlers_dropped inside ((k, mask) :: loop)
      ((k, Handler params metadata handler) :: handlers)
      ((k, Handler (keep_all_or mask params) metadata' handler')
       :: handlers').

(* ======================================================================== *)
(* The statements                                                           *)
(* ======================================================================== *)

(* A term is refined by every term that it is so related to with no
   mask in scope: the continuations that the term does not bind keep
   all their parameters. It is a refinement only: an argument that is
   removed is no longer evaluated, and a [Let] that is removed may have
   been undefined. *)
Definition params_dropped_refines_statement : Prop :=
  ∀ e e' : expr, params_dropped [] e e' -> expr_refines e e'.

(* The same under a typing environment: the relation reads no type. *)
Definition params_dropped_refines_under_statement : Prop :=
  ∀ (tenv : Typing_env.t) (e e' : expr),
    params_dropped [] e e' -> expr_refines_under tenv e e'.
