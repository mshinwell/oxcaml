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

(* These lemmas describe how to rebuild a recursive [Let_cont] when its handlers
   lose parameters. This is the rule of the way up for a recursive [Let_cont]
   that Simplify rebuilds with fewer parameters at some of its continuations.
   README.md explains the terms model and the way up. The proofs are in
   FlambdaModelLetContRecDroppingProofs.v.

   Each definition and statement restates one of FlambdaModelExitsSpec.v with a
   mask for each continuation of the group. [answers_dropping_among] is
   [answers_same_among] with the values that [world_kept] keeps.
   [handlers_rebuilt_dropping], [handler_rebuilt_dropping] and
   [handlers_dropping_in_order_statement] are [handlers_rebuilt],
   [handler_rebuilt] and [handlers_rebuilt_in_order_statement] with the two
   conditions that [let_cont_dropping_rebuilt_statement] asks of a handler that
   loses parameters, [mask_fits] and [metadata_kept]
   (FlambdaModelParamsDroppedSpec.v). [let_cont_rec_dropping_rebuilt_statement]
   is [let_cont_rec_rebuilt_statement] with them.

   A mask is a list of booleans that selects the positions of a parameter list
   that are kept. [mask_at] gives each continuation its mask, or none; a
   continuation with no mask keeps all its parameters ([keep_all_or],
   FlambdaUnusedParamsSpec.v). At every exit by a continuation of the group,
   [world_kept] keeps the values selected by that continuation's mask.
   [metadata_kept] asks nothing of [hm_is_exn_handler], which the machine of
   FlambdaSemanticsSpec.v does not name, so a rebuilt handler need not have the
   metadata of the handler of the term, even with no mask. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec FlambdaValueSpec FlambdaHeapSpec FlambdaSemanticsSpec
  FlambdaExitWorldSpec FlambdaBindersSpec FlambdaRunUnderSpec
  FlambdaNominalSpec FlambdaUnusedParamsSpec FlambdaWellFormedSpec
  FlambdaRangeSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaBindingTime FlambdaTypingEnv FlambdaTypingEnvSpec.
From SimplifyAgainstModel Require Import FlambdaModelParamsDroppedSpec
  FlambdaModelTagsSpec FlambdaModelExitsSpec.
Import ListNotations.

(* ======================================================================== *)
(* The answers at the exits by the continuations of a group                 *)
(* ======================================================================== *)

(* These answers are [after], except at the exits by the continuations [ks],
   where the rebuilt term leaves by the same continuation with the values that
   the mask of that continuation keeps. *)
(* CR-someday mshinwell: These answers leave out an unchanged call that
   returns or raises to a continuation of [ks] whose mask removes a value:
   the call leaves with all its values. *)
Definition answers_dropping_among (mask_at : continuation -> option (list bool))
    (ks : list continuation) (after : answers) : answers :=
  fun (vars : env) (w : exit_world) (o : ending) =>
    if among (exit_cont w) ks
    then o = Leaves (world_kept (mask_at (exit_cont w)) w)
    else after vars w o.

(* This states the two cases of [answers_dropping_among], so that no proof needs
   to unfold it. *)
Definition dropping_among_parts_statement : Prop :=
  ∀ (mask_at : continuation -> option (list bool)) (ks : list continuation)
    (after : answers) (vars : env) (w : exit_world) (o : ending),
    (among (exit_cont w) ks = true ->
     answers_dropping_among mask_at ks after vars w o
     <-> o = Leaves (world_kept (mask_at (exit_cont w)) w))
    ∧ (among (exit_cont w) ks = false ->
       answers_dropping_among mask_at ks after vars w o <-> after vars w o).

(* With no mask, it is [answers_same_among]. *)
Definition dropping_among_none_statement : Prop :=
  ∀ (ks : list continuation) (after : answers) (vars : env) (w : exit_world)
    (o : ending),
    answers_dropping_among (fun _ => None) ks after vars w o
    <-> answers_same_among ks after vars w o.

(* It keeps the three properties of answers: [answers_avoid],
   [answers_stable] and [answers_fail_any]. *)
Definition dropping_among_avoid_statement : Prop :=
  ∀ (k : continuation) (mask_at : continuation -> option (list bool))
    (ks : list continuation) (after : answers),
    answers_avoid k after ->
    answers_avoid k (answers_dropping_among mask_at ks after).

Definition dropping_among_stable_statement : Prop :=
  ∀ (params : list variable) (mask_at : continuation -> option (list bool))
    (ks : list continuation) (after : answers),
    answers_stable params after ->
    answers_stable params (answers_dropping_among mask_at ks after).

Definition dropping_among_fail_any_statement : Prop :=
  ∀ (mask_at : continuation -> option (list bool)) (ks : list continuation)
    (after : answers),
    answers_fail_any after ->
    answers_fail_any (answers_dropping_among mask_at ks after).

(* At an application of a continuation of the group, the application with the
   arguments that its mask keeps is a rebuilding of it ([rebuilt_under]). It is
   [drop_args] (FlambdaUnusedParamsSpec.v) for masks on which [mask_of] gives
   the mask of [ac_continuation ac]. *)
Definition apply_cont_dropping_among_statement : Prop :=
  ∀ (good : Typing_env.t -> static_env -> env -> Prop) (tenv : Typing_env.t)
    (mask_at : continuation -> option (list bool)) (ks : list continuation)
    (after : answers) (ac : apply_cont),
    among (ac_continuation ac) ks = true ->
    rebuilt_under good tenv (answers_dropping_among mask_at ks after)
      (Apply_cont ac)
      (Apply_cont
         (Apply_cont_expr (ac_continuation ac)
            (keep_all_or (mask_at (ac_continuation ac)) (ac_args ac))
            (ac_trap_action ac))).

(* ======================================================================== *)
(* The handlers rebuilt, with the parameters that the masks keep            *)
(* ======================================================================== *)

(* For each handler whose continuation has an environment in [target], the
   rebuilt group has a handler of that continuation with the parameters, kinds
   and subkinds that its mask keeps, in order ([metadata_kept]). A mask that is
   present has one entry for each parameter, and no dropped parameter is free in
   the rebuilt handler ([mask_fits]), which is a rebuilding of the handler under
   that environment. *)
Definition handlers_rebuilt_dropping
    (good : Typing_env.t -> static_env -> env -> Prop)
    (target : continuation -> option Typing_env.t)
    (mask_at : continuation -> option (list bool)) (after : answers)
    (handlers handlers' : list (continuation * continuation_handler)) : Prop :=
  ∀ (k : continuation) (params : list variable) (metadata : handler_metadata)
    (handler : expr) (target_env : Typing_env.t),
    lookup k handlers = Some (Handler params metadata handler) ->
    target k = Some target_env ->
    ∃ (metadata' : handler_metadata) (handler' : expr),
      lookup k handlers'
      = Some (Handler (keep_all_or (mask_at k) params) metadata' handler')
      ∧ mask_fits (mask_at k) params handler'
      ∧ metadata_kept (mask_at k) metadata metadata'
      ∧ rebuilt_under good target_env after handler handler'.

(* [handlers_rebuilt] implies the case of no mask. The converse needs the
   same metadata, which [handlers_rebuilt_dropping] does not ask. *)
Definition handlers_dropping_none_statement : Prop :=
  ∀ (good : Typing_env.t -> static_env -> env -> Prop)
    (target : continuation -> option Typing_env.t) (after : answers)
    (handlers handlers' : list (continuation * continuation_handler)),
    handlers_rebuilt good target after handlers handlers' ->
    handlers_rebuilt_dropping good target (fun _ => None) after handlers
      handlers'.

(* This relates two handlers at the same place of two groups: they have the same
   continuation, the second has the parameters that the mask keeps, with
   [mask_fits] and [metadata_kept], and where the continuation has an
   environment, the second is a rebuilding of the first under it. *)
Definition handler_rebuilt_dropping
    (good : Typing_env.t -> static_env -> env -> Prop)
    (target : continuation -> option Typing_env.t)
    (mask_at : continuation -> option (list bool)) (after : answers)
    (h h' : continuation * continuation_handler) : Prop :=
  match h, h' with
  | (k, Handler params metadata handler),
    (k', Handler params' metadata' handler') =>
    k' = k
    ∧ params' = keep_all_or (mask_at k) params
    ∧ mask_fits (mask_at k) params handler'
    ∧ metadata_kept (mask_at k) metadata metadata'
    ∧ ∀ target_env : Typing_env.t,
        target k = Some target_env ->
        rebuilt_under good target_env after handler handler'
  end.

(* If the two groups are related handler by handler, in the same order, by
   [handler_rebuilt_dropping], the handlers are rebuilt, and the second group
   binds no continuation that the first does not. *)
Definition handlers_dropping_in_order_statement : Prop :=
  ∀ (good : Typing_env.t -> static_env -> env -> Prop)
    (target : continuation -> option Typing_env.t)
    (mask_at : continuation -> option (list bool)) (after : answers)
    (handlers handlers' : list (continuation * continuation_handler)),
    Forall2 (handler_rebuilt_dropping good target mask_at after) handlers
      handlers' ->
    handlers_rebuilt_dropping good target mask_at after handlers handlers'
    ∧ ∀ k : continuation,
        lookup k handlers = None -> lookup k handlers' = None.

(* ======================================================================== *)
(* The way up                                                               *)
(* ======================================================================== *)

(* The way up. This is [let_cont_rec_rebuilt_statement] of
   FlambdaModelExitsSpec.v with the same premises, except that the body and the
   handlers that have an environment are rebuilt under [answers_dropping_among],
   and each such handler has in the rebuilt group the parameters that its mask
   keeps, as [handlers_rebuilt_dropping] says. The theorem assumes
   [entries_admit]: every entry into a handler starts a run under its
   environment, with all the parameters of the handler of the term bound.
   [let_cont_rec_exits_shown_statement] serves as it is for the way down. *)
(* CR-someday mshinwell: This rule does not identify a group that Simplify
   rebuilds with its rebuilt group, for any choice of masks. *)
Definition let_cont_rec_dropping_rebuilt_statement : Prop :=
  ∀ (good : Typing_env.t -> static_env -> env -> Prop) (tenv : Typing_env.t)
    (target : continuation -> option Typing_env.t)
    (mask_at : continuation -> option (list bool)) (after : answers)
    (handlers handlers' : list (continuation * continuation_handler))
    (body body' : expr),
    code_closed (Let_cont_recursive handlers body) = true ->
    code_closed (Let_cont_recursive handlers' body') = true ->
    (handlers_bind_statics handlers = false ->
     handlers_bind_statics handlers' = false) ->
    (∀ k : continuation,
      lookup k handlers = None -> lookup k handlers' = None) ->
    (∀ k : continuation,
      lookup k handlers' <> None -> answers_avoid k after) ->
    (∀ (k : continuation) (params : list variable)
       (metadata : handler_metadata) (handler : expr),
      lookup k handlers = Some (Handler params metadata handler) ->
      target k <> None ->
      answers_stable params after) ->
    entries_admit good tenv target handlers body ->
    rebuilt_under good tenv
      (answers_dropping_among mask_at (map fst handlers) after) body body' ->
    handlers_rebuilt_dropping good target mask_at
      (answers_dropping_among mask_at (map fst handlers) after) handlers
      handlers' ->
    rebuilt_under good tenv after (Let_cont_recursive handlers body)
      (Let_cont_recursive handlers' body').
