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

(* The relation [params_dropped] between two terms of the model, for the
   removal of parameters. A mask selects the parameters of a continuation
   that are kept. The rules let a handler lose parameters that are not free
   in the rewritten handler, with their arguments at the applications of its
   continuation, and let an unused [Let] go. A binder and every application
   in its scope change together, so the relation is between two whole
   terms, and each of its rules is one local step. README.md explains the
   term model.

   The two statements say that a term is refined by every term related to
   it with no mask in scope, under all environments and under a typing
   environment. [drop_unused_params] (FlambdaUnusedParamsSpec.v) and
   [drop_dead_params] (FlambdaDeadParamsSpec.v) each choose the masks of
   the relation in one way; Simplify chooses them in a third way when it
   rebuilds a term. The proofs are in FlambdaModelParamsDroppedProofs.v. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaBindersSpec.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaContainerTypesSpec
  FlambdaHeapSpec FlambdaSemanticsSpec FlambdaNominalSpec
  FlambdaUnusedParamsSpec.
From OxCamlFlambda2 Require Import FlambdaHeapLawsSpec.
From OxCamlFlambda2Types Require Import FlambdaTypingEnv
  FlambdaTypingEnvRefinementSpec.
Import ListNotations.

(* ======================================================================== *)
(* Masks                                                                    *)
(* ======================================================================== *)

(* A mask says, for each parameter of a continuation in its order, whether
   it is kept ([masks], [keep], [keep_all_or], [mask_of] and [drop_args] of
   FlambdaUnusedParamsSpec.v). *)

(* The elements of the list at the positions where the mask is false. *)
Definition dropped {A : Type} (mask : list bool) (l : list A) : list A :=
  keep (map negb mask) l.

(* The mask fits these parameters and this handler: it has an entry for
   each parameter, and the parameters that it removes are not free in the
   handler. [None] always fits. *)
Definition mask_fits (mask : option (list bool)) (params : list variable)
    (handler : expr) : Prop :=
  match mask with
  | None => True
  | Some mask =>
    length mask = length params
    ∧ ∀ x : variable, x ∈ dropped mask params -> ~ var_free_in_expr x handler
  end.

(* The kinds of the parameters in the second metadata are those in the
   first, kept by the mask, and so are their subkinds. *)
Definition metadata_kept (mask : option (list bool))
    (metadata metadata' : handler_metadata) : Prop :=
  hm_params_kinds metadata' = keep_all_or mask (hm_params_kinds metadata)
  ∧ hm_params_subkinds metadata'
    = keep_all_or mask (hm_params_subkinds metadata).

(* ======================================================================== *)
(* The relation                                                             *)
(* ======================================================================== *)

(* [params_dropped known e e'] relates a term [e] to a rewritten term
   [e']. [known] gives the masks of the
   continuations in scope, the most recently bound first; a continuation
   that it does not list keeps all its parameters. [handlers_dropped inside
   loop] relates the handlers of a recursive [Let_cont] one by one: [loop]
   gives their masks in order, and [inside] the masks in scope in them. *)
Inductive params_dropped : masks -> expr -> expr -> Prop :=
  (* A [Let] stays, and its body is related. *)
  | Dropped_let (known : masks) (x : variable) (kind : flambda_kind)
      (d : named) (body body' : expr) :
    params_dropped known body body' ->
    params_dropped known (Let x kind d body) (Let x kind d body')
  (* A [Let] of a set of closures stays as it is, and its body is
     related. *)
  | Dropped_let_set (known : masks) (xs : list variable)
      (decls : list (function_slot * code_id))
      (slots : list (value_slot * simple)) (body body' : expr) :
    params_dropped known body body' ->
    params_dropped known (Let_set_of_closures xs decls slots body)
      (Let_set_of_closures xs decls slots body')
  (* A [Let_static] stays, and its body is related. The bodies of its
     code stay as they are. *)
  | Dropped_let_static (known : masks) (bindings : list static_binding)
      (body body' : expr) :
    params_dropped known body body' ->
    params_dropped known (Let_static bindings body)
      (Let_static bindings body')
  (* A non-recursive [Let_cont]: the handler loses the parameters that
     [mask] removes, with their kinds, and the new handler does not use
     them. In the body the continuation has that mask. *)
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
  (* A recursive [Let_cont]: the masks of its handlers, in [loop], are in
     scope in the handlers and in the body. Whether the handlers bind
     something static does not change. *)
  | Dropped_let_cont_recursive (known loop : masks)
      (handlers handlers' : list (continuation * continuation_handler))
      (body body' : expr) :
    handlers_dropped (loop ++ known) loop handlers handlers' ->
    handlers_bind_statics handlers' = handlers_bind_statics handlers ->
    params_dropped (loop ++ known) body body' ->
    params_dropped known (Let_cont_recursive handlers body)
      (Let_cont_recursive handlers' body')
  (* A call stays as it is, and its return and exception continuations
     keep all their parameters. *)
  | Dropped_apply (known : masks) (ap : apply_expr) :
    (* CR-someday mshinwell: These two premises leave out a call with a mask
       on its return or its exception continuation. Where Simplify makes a
       call return to a wrapper, the relation has no rule for it
       ([wrap_returns], FlambdaWrapReturnsSpec.v, is the model's pass). *)
    mask_of known (ap_continuation ap) = None ->
    mask_of known (ap_exn_continuation ap) = None ->
    params_dropped known (Apply ap) (Apply ap)
  (* An application loses the arguments of the parameters that the mask
     of its continuation removes. *)
  | Dropped_apply_cont (known : masks) (ac : apply_cont) :
    params_dropped known (Apply_cont ac) (Apply_cont (drop_args known ac))
  (* The same for every arm of a [Switch]. *)
  | Dropped_switch (known : masks) (scrutinee : simple)
      (arms : list (Z * apply_cont)) :
    params_dropped known (Switch scrutinee arms)
      (Switch scrutinee
         (map (fun arm => (fst arm, drop_args known (snd arm))) arms))
  (* [Invalid] stays. *)
  | Dropped_invalid (known : masks) : params_dropped known Invalid Invalid
  (* A [Let] may go when its defining expression is not a primitive of the
     heap and its variable is not free in what its body becomes. *)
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
  (* The first handlers have the same name. The second loses the
     parameters that [mask] removes, with their kinds, and does not use
     them. The handlers that follow are related. *)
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

(* A term is refined by every term related to it with no mask in scope,
   where the continuations that the term does not bind keep all their
   parameters. It is not an equivalence: a removed argument is no longer
   evaluated, and a removed [Let] may have been undefined. *)
Definition params_dropped_refines_statement : Prop :=
  ∀ e e' : expr, params_dropped [] e e' -> expr_refines e e'.

(* The same under a typing environment: the relation looks at no
   type. *)
Definition params_dropped_refines_under_statement : Prop :=
  ∀ (tenv : Typing_env.t) (e e' : expr),
    params_dropped [] e e' -> expr_refines_under tenv e e'.
