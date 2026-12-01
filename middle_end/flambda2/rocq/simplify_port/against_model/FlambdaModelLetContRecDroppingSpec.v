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

(* THE ORIGIN OF THIS FILE. Every definition and statement here is
   one of FlambdaModelExitsSpec.v, a file of the same writer, said
   with a mask for each continuation of a recursive group:
   [answers_dropping_among] is [answers_same_among] with the values
   that the mask of the continuation keeps ([world_kept], as in
   [answers_dropping]); [handlers_rebuilt_dropping],
   [handler_rebuilt_dropping] and
   [handlers_dropping_in_order_statement] are [handlers_rebuilt],
   [handler_rebuilt] and [handlers_rebuilt_in_order_statement] with
   the two conditions that [let_cont_dropping_rebuilt_statement] asks
   of a handler that loses parameters
   (FlambdaModelParamsDroppedSpec.mask_fits, [metadata_kept]); and
   [let_cont_rec_dropping_rebuilt_statement] is
   [let_cont_rec_rebuilt_statement] with them. The masks are those of
   the model (rewrites/params/FlambdaUnusedParamsSpec.v, [keep_all_or]
   and [mask_of], a file of this project that has the same notice).
   No file of the compiler was read for this file. *)

(* A recursive [Let_cont] whose handlers lose parameters, with their
   arguments where the continuations are applied: the rule of the way
   up. Lemmas of the model, stated with the conditions of
   FlambdaModelExitsSpec.v, which this file requires; nothing of that
   file changes.

   This file names the model only. It is to be reviewed: the
   definitions and the statements.

   WHAT OF SIMPLIFY THE RULE IS FOR: a recursive [Let_cont] that
   Simplify makes again with fewer parameters at some of its
   continuations, each application of such a continuation, in the
   body and in the handlers, having lost the arguments of the
   parameters that went. That Simplify does so, and that it does at
   every recursive [Let_cont] around whose handler it puts a [Let]
   (FlambdaModelLetAddedSpec.v), was told to the writer of the rule
   by the lead of the proofs about Simplify, from a count of the
   tester, and by the writer of the theorems about Simplify's
   [Let_cont]; the writer of the rule read neither the count, nor a
   file of the compiler, nor Simplify's Rocq text. The
   rule is about the model only: that a term which Simplify makes
   reads as the rebuilt term of the rule, with one mask for each
   continuation, is not proved here.

   THE MASKS. [mask_at] gives each continuation its mask, or none: a
   continuation that has none keeps all its parameters
   (FlambdaUnusedParamsSpec.keep_all_or). The model's list of masks
   read by [mask_of] is such a function. ONE MASK FOR A CONTINUATION,
   AT EVERY APPLICATION OF IT: the body and every handler that has an
   environment are rebuilt under answers which say, of each exit by a
   continuation of the group, that the rebuilt term leaves by the
   same continuation with the values that its mask keeps
   ([answers_dropping_among]). With no mask at all,
   [let_cont_rec_rebuilt_statement] is a case of the rule
   ([dropping_among_none_statement] and
   [handlers_dropping_none_statement], which is one way only: see
   the metadata, below).

   THE METADATA OF A REBUILT HANDLER. [metadata_kept] asks of it the
   kinds of the parameters that the mask keeps and what the handler
   of the term states of them. It asks nothing of the third field of
   a metadata, whether the handler is one of an exception
   (FlambdaModel.hm_is_exn_handler): the machine of
   FlambdaSemanticsSpec.v does not name that field (the machine with
   regions, regions/machine/FlambdaRegionsSpec.v, does; nothing here
   is of that machine). It is the condition of
   [let_cont_dropping_rebuilt_statement], as it is there. So here,
   other than in [handlers_rebuilt], a rebuilt handler need not have
   the metadata of the handler of the term, even with no mask.

   WHAT THE USER OWES, MORE THAN FOR THAT RULE. Of each handler that
   has an environment: the rebuilt group has, at the same
   continuation, a handler with the parameters that the mask keeps,
   in their order; its metadata gives their kinds and what the
   handler of the term states of them ([metadata_kept]); the mask
   has an entry for each parameter, and the rebuilt handler uses no
   parameter that goes ([mask_fits]: where a [Let] around it binds
   such a parameter again, the parameter is not free in it). Of the
   body and of each such handler: the rebuilding under the answers
   above; at an application of a continuation of the group it is had
   from the application with the arguments kept
   ([apply_cont_dropping_among_statement]). WHAT IS OWED AS BEFORE,
   and is of the term only: every entry into a handler starts a run
   under the environment of that handler, with ALL its parameters
   bound ([entries_admit]); the environment of a handler may say
   something of a parameter that goes.

   NOT COVERED. A call that returns, or raises, to a continuation of
   the group that loses a parameter: kept, it leaves with all the
   values (FlambdaModelParamsDroppedSpec.v says the same of its
   relation, and that Simplify makes such a call return to a
   wrapper). A handler that gains a parameter (its rules are in
   FlambdaModelLetContExtraSpec.v), or whose parameters are put in
   another order: a rebuilt handler here has some of the parameters
   of the handler of the term, in their order, and no other. A group
   whose continuations are renamed. A handler of an exception. Where
   a handler has no environment, what FlambdaModelExitsSpec.v says
   of the rule of a recursive [Let_cont] stands.

   The proofs are in FlambdaModelLetContRecDroppingProofs.v, which
   needs no review. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaMapSpec FlambdaValueSpec FlambdaHeapSpec FlambdaSemanticsSpec
  FlambdaExitWorldSpec FlambdaBindersSpec FlambdaRunUnderSpec
  FlambdaNominalSpec FlambdaUnusedParamsSpec FlambdaWellFormedSpec
  FlambdaRangeSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaBindingTime FlambdaTypingEnv FlambdaTypingEnvSpec.
From SimplifyPortAgainstModel Require Import FlambdaModelParamsDroppedSpec
  FlambdaModelTagsSpec FlambdaModelExitsSpec.
Import ListNotations.

(* ======================================================================== *)
(* The answers at the exits by the continuations of a group                 *)
(* ======================================================================== *)

(* [after], but for the exits by the continuations [ks], where the
   rebuilt term leaves by the same continuation with the values that
   the mask of that continuation keeps. *)
Definition answers_dropping_among (mask_at : continuation -> option (list bool))
    (ks : list continuation) (after : answers) : answers :=
  fun (vars : env) (w : exit_world) (o : ending) =>
    if among (exit_cont w) ks
    then o = Leaves (world_kept (mask_at (exit_cont w)) w)
    else after vars w o.

(* Stated, so that no proof need unfold it. *)
Definition dropping_among_parts_statement : Prop :=
  ∀ (mask_at : continuation -> option (list bool)) (ks : list continuation)
    (after : answers) (vars : env) (w : exit_world) (o : ending),
    (among (exit_cont w) ks = true ->
     answers_dropping_among mask_at ks after vars w o
     <-> o = Leaves (world_kept (mask_at (exit_cont w)) w))
    ∧ (among (exit_cont w) ks = false ->
       answers_dropping_among mask_at ks after vars w o <-> after vars w o).

(* With no mask it is [answers_same_among]. *)
Definition dropping_among_none_statement : Prop :=
  ∀ (ks : list continuation) (after : answers) (vars : env) (w : exit_world)
    (o : ending),
    answers_dropping_among (fun _ => None) ks after vars w o
    <-> answers_same_among ks after vars w o.

(* It keeps the three properties of answers. *)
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

(* THE LEAF. An application of a continuation of the group: the
   application with the arguments that the mask of the continuation
   keeps is a rebuilding of it. (The application with the arguments
   kept is FlambdaUnusedParamsSpec.drop_args with a list of masks that
   [mask_of] reads so.) An application of another continuation is
   judged by [after] ([apply_cont_answers_at_statement] of
   FlambdaModelExitsSpec.v, with [dropping_among_parts_statement]). *)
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

(* THE HANDLERS REBUILT. Each handler of the group that has an
   environment has, in the rebuilt group, a handler of the same
   continuation with the parameters that the mask of the continuation
   keeps and their kinds; the mask fits that handler, which uses no
   parameter that goes; and that handler is a rebuilding of the
   handler of the group under its environment, where all the
   parameters are bound. Of a handler that has no environment THIS
   asks nothing. *)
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

(* [handlers_rebuilt] is the case of no mask and the same metadata. *)
Definition handlers_dropping_none_statement : Prop :=
  ∀ (good : Typing_env.t -> static_env -> env -> Prop)
    (target : continuation -> option Typing_env.t) (after : answers)
    (handlers handlers' : list (continuation * continuation_handler)),
    handlers_rebuilt good target after handlers handlers' ->
    handlers_rebuilt_dropping good target (fun _ => None) after handlers
      handlers'.

(* Two groups given handler by handler, in the same order: the same
   continuation at each place, the second handler with the parameters
   that the mask of the continuation keeps, a metadata that keeps
   their kinds and a mask that fits, and a rebuilding of the first
   where the continuation has an environment. Then the handlers are
   rebuilt, and the second group binds no continuation that the first
   does not. *)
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

(* THE WAY UP. As [let_cont_rec_rebuilt_statement] of
   FlambdaModelExitsSpec.v, UNDER ALL ITS PREMISES, but each handler
   that has an environment has in the rebuilt group the parameters
   that the mask of its continuation keeps
   ([handlers_rebuilt_dropping]), and the body and those handlers are
   rebuilt with the exits by the continuations of the group become
   exits by the same continuations with the values that the masks
   keep ([answers_dropping_among]). Every entry into a handler starts
   a run under the environment of that handler, with all the
   parameters of the handler of the term bound ([entries_admit]). The
   way down is of the term alone: [let_cont_rec_exits_shown_statement]
   of that file serves as it is. *)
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
