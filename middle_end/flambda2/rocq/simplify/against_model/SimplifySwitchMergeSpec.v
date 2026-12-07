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

(* The merge of the arms of a [Switch]: three theorems about
   [rebuild_switch] (Simplify_switch_expr.v), beside the theorem of the way
   up of a [Switch], [rebuild_switch_up_statement] (SimplifySwitchUpSpec.v).
   The proofs are in SimplifySwitchMergeProofs.v. README.md explains the
   terms reading, contract, model, Rocq text of Simplify, the way up and
   [stays].

   - [distinct_vars_merge_fails_statement] gives a condition on the data of
     the [Switch] for the premise [merge_fails] of the way up.
   - [rebuild_switch_merged_statement] is the way up where the arms merge
     into one [Apply_cont] and every argument of the merge is invariant.
   - [rebuild_switch_stay_statement] is the way up where every arm stays and
     the merge fails, with no arm, one arm or several.

   The last two take the premises of [rebuild_switch_up_statement], with
   [all_stay] instead of [arms_not_single], and add the group [merges_up]
   (SimplifySwitchMergeContractsSpec.v). Only the merged case replaces
   [merge_fails], with [one_continuation] and [merge_invariant]. They
   conclude as it does: suppose that [after_rebuild] gives [Q] on return for
   every rebuilt term with a reading [e'] that [rebuilt_under] admits as a
   rebuilding of the [Switch], and for every accumulator with the upwards
   environment and creation accumulator of [uacc] and the free names
   [names] and those of [e']. Then [rebuild_switch] gives [Q] on return.

   This file follows no file of the compiler. *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2 Require FlambdaTermLanguage FlambdaBindersSpec FlambdaValueSpec
  FlambdaSemanticsSpec.
From OxCamlFlambda2Types Require FlambdaTypingEnv.
From Simplify Require Import Port_monad Kit_laws.
Require Simplify.Simplify_switch_expr.
Require Simplify.env.Upwards_acc.
From Simplify.decl Require Flambda2_types Rebuilt_expr Simple
  Simplified_expr Simplify_common Target_ocaml_int Upwards_acc.
From SimplifyAgainstModel Require FlambdaModelExitsSpec.
From SimplifyAgainstModel Require Export SimplifySwitchMergeContractsSpec
  SimplifySwitchUpSpec.
Import ListNotations.

(* Two arms of the data whose continuations stay have at one place [j]
   arguments whose readings are two distinct variables [x1] and [x2] of the
   model. *)
Definition distinct_variables (R : readings) (X : expr_readings)
    (S : switch_readings) (uacc : Simplify.decl.Upwards_acc.t)
    (data : Simplify.decl.Simplified_expr.simplified_switch_) : Prop :=
  exists (b1 b2 : Simplify.decl.Target_ocaml_int.t
                  * Simplify.decl.Simplified_expr.arms_tuple)
    (j : nat) (s1 s2 : Simplify.decl.Simple.t)
    (x1 x2 : FlambdaIdentifiers.variable),
    In b1 (ti_bindings S _ (Simplify.decl.Simplified_expr.arms data))
    /\ In b2 (ti_bindings S _ (Simplify.decl.Simplified_expr.arms data))
    /\ stays X uacc (data_arm_continuation X (snd b1))
    /\ stays X uacc (data_arm_continuation X (snd b2))
    /\ nth_error (data_arm_args X (snd b1)) j = Some s1
    /\ nth_error (data_arm_args X (snd b2)) j = Some s2
    /\ simple_reads R s1 (FlambdaIdentifiers.Var x1)
    /\ simple_reads R s2 (FlambdaIdentifiers.Var x2)
    /\ x1 <> x2.

(* Under the groups [switches] and [merges], [distinct_variables] implies
   [merge_fails]. The two variables have no common alias at that place
   ([find_all_aliases], Simplify_switch_expr.v 112 to 148, 963 to 985), and
   the lookup table rejects variables (1044 to 1056, 1114 to 1117). *)
Definition distinct_vars_merge_fails_statement : Prop :=
  forall (R : readings) (X : expr_readings) (S : switch_readings)
    (AR : alias_readings) (uacc : Simplify.decl.Upwards_acc.t)
    (data : Simplify.decl.Simplified_expr.simplified_switch_),
    switches R X S -> merges R AR ->
    distinct_variables R X S uacc data ->
    merge_fails X S uacc data.

(* ======================================================================== *)
(* The merge where every argument is invariant                              *)
(* ======================================================================== *)

(* Every arm of the data goes to a continuation that stays. *)
(* CR-someday mshinwell: This leaves out arms whose continuations are
   unreachable. Where the [Switch] can still take such an arm,
   [uacc_answers] does not show that a collapse of the arms to one
   [Apply_cont] is a right rebuilding (see [arms_not_single]). *)
Definition all_stay (X : expr_readings) (S : switch_readings)
    (uacc : Simplify.decl.Upwards_acc.t)
    (data : Simplify.decl.Simplified_expr.simplified_switch_) : Prop :=
  forall b,
    In b (ti_bindings S _ (Simplify.decl.Simplified_expr.arms data)) ->
    stays X uacc (data_arm_continuation X (snd b)).

(* The data has an arm, and all its arms go to one continuation. *)
Definition one_continuation (X : expr_readings) (S : switch_readings)
    (data : Simplify.decl.Simplified_expr.simplified_switch_) : Prop :=
  let arms := ti_bindings S _ (Simplify.decl.Simplified_expr.arms data) in
  arms <> []
  /\ forall b1 b2, In b1 arms -> In b2 arms ->
       data_arm_continuation X (snd b1) = data_arm_continuation X (snd b2).

(* Every argument of the merge is invariant. For the arms [sl] that stay,
   every merge [args] that [merge_args] gives, every answer of the machine
   width and of the names required, and every place [j], wherever
   [recognize_mergeable_argument] returns on the argument at [j], it answers
   [Invariant_argument y], where [y] has a reading [y_m] that satisfies
   [simple_as] for each reading of an arm and of its argument at [j]. *)
(* CR-someday mshinwell: This premise leaves out a merge in which some
   argument is not invariant, such as an affine function of the scrutinee
   or a lookup table. *)
Definition merge_invariant (R : readings) (X : expr_readings)
    (S : switch_readings)
    (good : FlambdaTypingEnv.Typing_env.t -> FlambdaValueSpec.static_env ->
            FlambdaSemanticsStateSpec.env -> Prop)
    (uacc : Simplify.decl.Upwards_acc.t)
    (data : Simplify.decl.Simplified_expr.simplified_switch_) : Prop :=
  forall sl args mw r,
    stays_filtered X uacc
      (ti_bindings S _ (Simplify.decl.Simplified_expr.arms data)) sl ->
    merge_args X S sl args ->
    answer_of
      (Simplify.decl.Flambda2_types.Typing_env.machine_width
         (Simplify.decl.Simplified_expr.typing_env_before_switch data))
      mw ->
    answer_of (Simplify.decl.Upwards_acc.required_names uacc) r ->
    forall (j : nat) m,
      nth_error args j = Some m ->
      if_returns
        (Simplify.Simplify_switch_expr.recognize_mergeable_argument mw
           (Simplify.decl.Simplified_expr.scrutinee data) r
           (Simplify.decl.Simplified_expr.condition_dbg data) m)
        (fun o =>
           exists (y : Simplify.decl.Simple.t) (y_m : FlambdaIdentifiers.simple),
             o = Some (Simplify.Simplify_switch_expr.Invariant_argument y)
             /\ simple_reads R y y_m
             /\ forall b a a_m d ac tenv_b,
                  In b sl ->
                  nth_error (data_arm_args X (snd b)) j = Some a ->
                  simple_reads R a a_m ->
                  data_arm_reads R X S b d ac tenv_b ->
                  (* CR-someday mshinwell: When [inter_alias_set] combines a
                     poison with an alias set, it keeps the alias set
                     (simplify/simplify_switch_expr.ml). If the compiler chooses
                     an invariant this way, [simple_as] leaves out the merge
                     when, at some start under [good] in the poison arm's
                     environment, the invariant's model simple and the poison
                     argument's model simple have different evaluations. *)
                  FlambdaModelExitsSpec.simple_as good tenv_b a_m y_m).

(* This is the way up of a [Switch] whose arms are merged into one
   [Apply_cont]. The theorem takes the premises of
   [rebuild_switch_up_statement] except [arms_not_single] and [merge_fails];
   in their place it takes [all_stay], [one_continuation] and
   [merge_invariant], and the group [merges_up]. *)
Definition rebuild_switch_merged_statement : Prop :=
  forall (R : readings) (X : expr_readings) (S : switch_readings)
    (U : up_readings) (SU : switch_up_readings),
    cmaps X -> apply_conts X -> lists -> up_texts X -> up_terms R X U ->
    switches R X S -> switches_up R X S U SU -> merges_up R X U ->
    forall (good : FlambdaTypingEnv.Typing_env.t ->
                   FlambdaValueSpec.static_env -> FlambdaSemanticsStateSpec.env ->
                   Prop)
      (tenv : FlambdaTypingEnv.Typing_env.t)
      (after : FlambdaModelExitsSpec.answers)
      (names : list FlambdaIdentifiers.variable) (s_m : FlambdaIdentifiers.simple)
      (arms_m : list (Z * FlambdaApplyContExpr.apply_cont))
      (data : Simplify.decl.Simplified_expr.simplified_switch_)
      (uacc : Simplify.decl.Upwards_acc.t)
      (after_rebuild : Simplify.decl.Simplify_common.after_rebuild)
      (Q : Simplify.decl.Rebuilt_expr.t * Simplify.decl.Upwards_acc.t
           -> Prop),
      switch_data_described R X S good tenv s_m arms_m data ->
      (forall (d : Z) (ac_m : FlambdaApplyContExpr.apply_cont),
         In (d, ac_m) arms_m -> FlambdaApplyContExpr.ac_trap_action ac_m = None) ->
      (forall arm,
         In arm (ti_bindings S _ (Simplify.decl.Simplified_expr.arms data))
         -> arm_up_ok X U uacc (snd arm)) ->
      all_stay X S uacc data -> one_continuation X S data ->
      merge_invariant R X S good uacc data ->
      rebuilds_terms X uacc ->
      uacc_answers X uacc after ->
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

(* ======================================================================== *)
(* Every arm stays: the arms may collapse to one [Apply_cont]               *)
(* ======================================================================== *)

(* This is the way up of a [Switch] all of whose arms stay. The theorem
   takes the premises of [rebuild_switch_up_statement], with [all_stay] in
   the place of [arms_not_single], and the group [merges_up]. *)
Definition rebuild_switch_stay_statement : Prop :=
  forall (R : readings) (X : expr_readings) (S : switch_readings)
    (U : up_readings) (SU : switch_up_readings),
    cmaps X -> apply_conts X -> lists -> up_texts X -> up_terms R X U ->
    switches R X S -> switches_up R X S U SU -> merges_up R X U ->
    forall (good : FlambdaTypingEnv.Typing_env.t ->
                   FlambdaValueSpec.static_env -> FlambdaSemanticsStateSpec.env ->
                   Prop)
      (tenv : FlambdaTypingEnv.Typing_env.t)
      (after : FlambdaModelExitsSpec.answers)
      (names : list FlambdaIdentifiers.variable) (s_m : FlambdaIdentifiers.simple)
      (arms_m : list (Z * FlambdaApplyContExpr.apply_cont))
      (data : Simplify.decl.Simplified_expr.simplified_switch_)
      (uacc : Simplify.decl.Upwards_acc.t)
      (after_rebuild : Simplify.decl.Simplify_common.after_rebuild)
      (Q : Simplify.decl.Rebuilt_expr.t * Simplify.decl.Upwards_acc.t
           -> Prop),
      switch_data_described R X S good tenv s_m arms_m data ->
      (forall (d : Z) (ac_m : FlambdaApplyContExpr.apply_cont),
         In (d, ac_m) arms_m -> FlambdaApplyContExpr.ac_trap_action ac_m = None) ->
      (forall arm,
         In arm (ti_bindings S _ (Simplify.decl.Simplified_expr.arms data))
         -> arm_up_ok X U uacc (snd arm)) ->
      all_stay X S uacc data -> merge_fails X S uacc data ->
      rebuilds_terms X uacc ->
      uacc_answers X uacc after ->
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
