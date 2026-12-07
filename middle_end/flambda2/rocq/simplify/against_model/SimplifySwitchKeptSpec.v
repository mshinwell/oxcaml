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

(* The theorem here is about [rebuild_switch] (Simplify_switch_expr.v), the
   way up of a [Switch], at arms whose continuation stays or is unreachable,
   with no rewrite or with a rewrite whose reading is a mask ([rewrite_mask],
   SimplifyExprRewriteReadingsSpec.v): there are no extra parameters, each
   use has no extra arguments or the empty list, and each Boolean of the mask
   marks an original parameter used or unused. Simplify records a rewrite for
   every continuation whose [Let_cont] handler it rebuilds (the compiler's
   simplify/simplify_let_cont_expr.ml 709 to 712 and 376). README.md explains
   the terms reading, contract, model, Rocq text of Simplify and the way up.

   The theorem assumes the groups of contracts of the way up of an
   [Apply_cont], of a [Switch] and of the rewrites, including [kepts]. It
   assumes that the data of the way down describe the model's
   [Switch] on [s_m] with the arms [arms_m] ([switch_data_described]), that
   [uacc_relates] (SimplifyExprUpRelationSpec.v) relates the accumulator
   [uacc] to the model's answers [after], that [names] is a reading of its
   free names, that no arm has a trap action, [arm_up_kept_ok] of each arm,
   [merge_fails_kept] and [rebuilds_terms].

   Suppose that [after_rebuild] gives [Q] on return for every rebuilt term
   with a reading [e'] that [rebuilt_under] admits as a rebuilding of the
   [Switch] under [tenv] and [after], and for every accumulator [uacc'] with
   the upwards environment and creation accumulator of [uacc], if the free
   names of [uacc'] have as a reading [names] and the free variables of
   [e']. Then [rebuild_switch] gives [Q] on return. *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2 Require FlambdaTermLanguage FlambdaBindersSpec FlambdaValueSpec
  FlambdaSemanticsSpec FlambdaUnusedParamsSpec.
From OxCamlFlambda2Types Require FlambdaTypingEnv.
From Simplify Require Import Port_monad Kit_laws.
Require Simplify.Simplify_switch_expr.
Require Simplify.env.Upwards_acc.
From Simplify.decl Require Continuation_in_env Flambda2_types Or_unknown
  Rebuilt_expr Simple Simplified_expr Simplify_common Target_ocaml_int
  Upwards_acc.
From SimplifyAgainstModel Require FlambdaModelExitsSpec.
From SimplifyAgainstModel Require Export SimplifySwitchMergeSpec
  SimplifyExprUpRelationSpec SimplifySwitchKeptContractsSpec.
Import ListNotations.

(* ======================================================================== *)
(* 1. The premises on the arms                                              *)
(* ======================================================================== *)

(* [k] stays ([stays]: with no rewrite) or stays with a rewrite whose reading
   is a mask ([stays_dropping]). *)
Definition stays_kept (X : expr_readings) (W : rewrite_readings)
    (uacc : Simplify.decl.Upwards_acc.t)
    (k : Simplify.decl.Continuation.t) : Prop :=
  stays X uacc k \/ exists mask, stays_dropping X W uacc k mask.

(* [k] is unreachable ([unreachable]: with no rewrite, and its entry in the
   upwards environment is Invalid) or is so with a rewrite whose reading is a
   mask ([unreachable_dropping]). *)
Definition unreachable_kept (X : expr_readings) (W : rewrite_readings)
    (uacc : Simplify.decl.Upwards_acc.t)
    (k : Simplify.decl.Continuation.t) : Prop :=
  unreachable X uacc k \/ exists mask, unreachable_dropping X W uacc k mask.

(* The use of the arm is not specialised; its continuation stays or is
   unreachable, with no rewrite or a mask as long as the arm's arguments; and
   wherever [RE.to_apply_cont] returns on a known handler of the continuation
   with no parameters, it answers [None]. *)
Definition arm_up_kept_ok (X : expr_readings) (U : up_readings)
    (W : rewrite_readings) (uacc : Simplify.decl.Upwards_acc.t)
    (arm : Simplify.decl.Simplified_expr.arms_tuple) : Prop :=
  match arm with
  | Simplify.decl.Simplified_expr.Arms_tuple action _ id _ _ =>
    let k := fst (fst (ac_parts X action)) in
    (* CR-someday mshinwell: This leaves out an arm whose use is
       specialised. *)
    specialised_to X U uacc k id = None
    (* CR-someday mshinwell: This leaves out a continuation with a shortcut,
       a handler to inline in place, or a rewrite whose reading is no mask,
       including one with extra parameters or arguments. *)
    /\ (stays_kept X W uacc k \/ unreachable_kept X W uacc k)
    /\ (forall mask, rewrite_mask X W uacc k mask ->
          length mask = length (snd (fst (ac_parts X action))))
    (* CR-someday mshinwell: This leaves out a known handler of no parameters
       that [RE.to_apply_cont] may answer as an [Apply_cont], even when the
       arm has arguments before the rewrite. *)
    /\ forall handler : Simplify.decl.Rebuilt_expr.t,
         cont_in_env X uacc k
         = Some (Simplify.decl.Continuation_in_env.Non_inlinable_zero_arity
                   (Simplify.decl.Or_unknown.Known handler)) ->
         if_returns (Simplify.decl.Rebuilt_expr.to_apply_cont handler)
           (fun o => o = None)
  end.

(* The arguments [args] that the rewrite of the continuation of the arm [a]
   keeps: all of them if there is no rewrite, and those that the mask keeps
   if its reading is a mask. *)
Definition arm_args_kept (X : expr_readings) (W : rewrite_readings)
    (uacc : Simplify.decl.Upwards_acc.t)
    (a : Simplify.decl.Simplified_expr.arms_tuple)
    (args : list Simplify.decl.Simple.t) : Prop :=
  (rewrite_of X uacc (data_arm_continuation X a) = None
   /\ args = data_arm_args X a)
  \/ exists mask,
       rewrite_mask X W uacc (data_arm_continuation X a) mask
       /\ args = FlambdaUnusedParamsSpec.keep mask (data_arm_args X a).

(* [sl] is the list of the arms of [l] that stay, with or without a mask,
   in their order. *)
Definition stays_kept_filtered (X : expr_readings) (W : rewrite_readings)
    (uacc : Simplify.decl.Upwards_acc.t)
    (l sl : list (Simplify.decl.Target_ocaml_int.t
                  * Simplify.decl.Simplified_expr.arms_tuple)) : Prop :=
  filtered_as
    (fun _ a o =>
       (stays_kept X W uacc (data_arm_continuation X a) /\ o = Some a)
       \/ (~ stays_kept X W uacc (data_arm_continuation X a) /\ o = None))
    l sl.

(* The arguments [args] of a merge, from those that the rewrites of the arms
   [sl] keep: at each position, a map from the discriminant of each arm to an
   alias set that [find_all_aliases] can return for its argument there. *)
Definition merge_args_kept (X : expr_readings) (W : rewrite_readings)
    (S : switch_readings) (uacc : Simplify.decl.Upwards_acc.t)
    (sl : list (Simplify.decl.Target_ocaml_int.t
                * Simplify.decl.Simplified_expr.arms_tuple))
    (args : list (Simplify.decl.Target_ocaml_int.Map.t
                    Simplify.Simplify_switch_expr.alias_set)) : Prop :=
  (forall b args', In b sl -> arm_args_kept X W uacc (snd b) args' ->
     length args' = length args)
  /\ forall (j : nat) m,
    nth_error args j = Some m ->
    Forall2
      (fun b b' =>
         fst b = fst b'
         /\ exists args' arg,
              arm_args_kept X W uacc (snd b') args'
              /\ nth_error args' j = Some arg
              /\ answer_of
                   (Simplify.Simplify_switch_expr.find_all_aliases
                      (data_arm_env (snd b')) arg)
                   (snd b))
      (ti_bindings S _ m) sl.

(* The merge of the arguments kept fails: [merge_fails]
   (SimplifySwitchUpSpec.v) for the arms that stay, with or without a mask,
   and the arguments that their rewrites keep. *)
Definition merge_fails_kept (X : expr_readings) (W : rewrite_readings)
    (S : switch_readings) (uacc : Simplify.decl.Upwards_acc.t)
    (data : Simplify.decl.Simplified_expr.simplified_switch_) : Prop :=
  forall sl args mw r,
    stays_kept_filtered X W uacc
      (ti_bindings S _ (Simplify.decl.Simplified_expr.arms data)) sl ->
    sl <> [] ->
    (forall b1 b2, In b1 sl -> In b2 sl ->
       data_arm_continuation X (snd b1) = data_arm_continuation X (snd b2)) ->
    merge_args_kept X W S uacc sl args ->
    answer_of
      (Simplify.decl.Flambda2_types.Typing_env.machine_width
         (Simplify.decl.Simplified_expr.typing_env_before_switch data))
      mw ->
    answer_of (Simplify.decl.Upwards_acc.required_names uacc) r ->
    let recognize :=
      Simplify.Simplify_switch_expr.recognize_mergeable_argument mw
        (Simplify.decl.Simplified_expr.scrutinee data) r
        (Simplify.decl.Simplified_expr.condition_dbg data) in
    (exists arg, In arg args /\ if_returns (recognize arg) (fun o => o = None))
    \/ ((length sl < 3)%nat /\ args <> []
        /\ forall arg, In arg args ->
             if_returns (recognize arg)
               (fun o =>
                  match o with
                  | None
                  | Some (Simplify.Simplify_switch_expr
                            .Affine_argument _ _ _)
                  | Some (Simplify.Simplify_switch_expr
                            .Lookup_table_argument _ _ _ _) => True
                  | Some _ => False
                  end)).

(* ======================================================================== *)
(* 2. The statement                                                         *)
(* ======================================================================== *)

Definition rebuild_switch_kept_statement : Prop :=
  forall (R : readings) (X : expr_readings) (S : switch_readings)
    (U : up_readings) (SU : switch_up_readings) (W : rewrite_readings)
    (I : inline_readings),
    cmaps X -> apply_conts X -> lists -> up_texts X -> up_terms R X U ->
    switches R X S -> switches_up R X S U SU -> merges_up R X U ->
    rewrites R X W -> kepts W ->
    forall (good : FlambdaTypingEnv.Typing_env.t ->
                   FlambdaValueSpec.static_env -> FlambdaSemanticsStateSpec.env ->
                   Prop)
      (tenv : FlambdaTypingEnv.Typing_env.t)
      (after : FlambdaModelExitsSpec.answers)
      (handler_of :
         Simplify.decl.Continuation.t -> FlambdaTermLanguage.continuation_handler)
      (names : list FlambdaIdentifiers.variable) (s_m : FlambdaIdentifiers.simple)
      (arms_m : list (Z * FlambdaApplyContExpr.apply_cont))
      (data : Simplify.decl.Simplified_expr.simplified_switch_)
      (uacc : Simplify.decl.Upwards_acc.t)
      (after_rebuild : Simplify.decl.Simplify_common.after_rebuild)
      (Q : Simplify.decl.Rebuilt_expr.t * Simplify.decl.Upwards_acc.t
           -> Prop),
      switch_data_described R X S good tenv s_m arms_m data ->
      (* CR-someday mshinwell: This leaves out a [Switch] with a trap action
         on an arm. *)
      (forall (d : Z) (ac_m : FlambdaApplyContExpr.apply_cont),
         In (d, ac_m) arms_m -> FlambdaApplyContExpr.ac_trap_action ac_m = None) ->
      (forall arm,
         In arm (ti_bindings S _ (Simplify.decl.Simplified_expr.arms data))
         -> arm_up_kept_ok X U W uacc (snd arm)) ->
      (* CR-someday mshinwell: This leaves out a merge that succeeds. *)
      merge_fails_kept X W S uacc data ->
      (* CR-someday mshinwell: This leaves out an accumulator that does not
         rebuild terms. *)
      rebuilds_terms X uacc ->
      uacc_relates R X U W I handler_of uacc after ->
      uacc_names X U uacc names ->
      (forall (re : Simplify.decl.Rebuilt_expr.t)
         (uacc' : Simplify.decl.Upwards_acc.t) (e' : FlambdaTermLanguage.expr),
         rebuilt_reads X re e' ->
         FlambdaModelExitsSpec.rebuilt_under good tenv after
           (FlambdaTermLanguage.Switch s_m arms_m) e' ->
         ue_of X uacc' = ue_of X uacc ->
         Simplify.env.Upwards_acc.creation_dacc (ua_text X uacc')
         = Simplify.env.Upwards_acc.creation_dacc (ua_text X uacc) ->
         uacc_names X U uacc'
           (names ++ FlambdaBindersSpec.free_variables_of_expr e') ->
         if_returns (after_rebuild re uacc') Q) ->
      if_returns
        (Simplify.Simplify_switch_expr.rebuild_switch data uacc
           after_rebuild)
        Q.
