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


(* The way up of a [Switch]: the theorem [rebuild_switch_up] about
   [rebuild_switch] (Simplify_switch_expr.v), in the form of the theorems
   about the way up of an [Apply_cont]. The proof is in
   SimplifySwitchUpProofs.v. README.md explains the terms reading,
   contract, model, Rocq text of Simplify, the way up and [stays].

   The theorem assumes the groups of contracts that it names. It assumes
   that Simplify's data of the [Switch] describe the model's
   [Switch s_m arms_m] under [tenv] ([switch_data_described]). It assumes
   that at an exit by a continuation that stays, [after] permits only that
   exit, and at an exit by an unreachable continuation only [Fails]
   ([uacc_answers]). It assumes that the free names of what the
   accumulator has rebuilt have the reading [names] ([uacc_names]), and
   the premises on the arms, the merge and the accumulator that the
   definitions below state.

   Suppose that [after_rebuild] satisfies [Q] wherever it returns, for
   every rebuilt term with a reading [e'] such that [rebuilt_under] holds
   of the [Switch] and [e'] under [tenv] and [after], and for every
   accumulator with the upwards environment and the creation accumulator
   of [uacc] and the free names [names] and those of [e']. Then
   [rebuild_switch] satisfies [Q] wherever it returns.

   This file follows no file of the compiler. [arms_not_merged_covered]
   shows that [arms_not_merged] gives [arms_not_single] and [merge_fails]. *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2 Require FlambdaTermLanguage FlambdaBindersSpec FlambdaValueSpec
  FlambdaSemanticsSpec.
From OxCamlFlambda2Types Require FlambdaTypingEnv
  FlambdaTypingEnvRefinementSpec.
From Simplify Require Import Port_monad Kit_laws.
Require Simplify.Simplify_switch_expr.
Require Simplify.env.Upwards_acc.
From Simplify.decl Require Are_rebuilding_terms Continuation_in_env
  Flambda2_types Or_unknown Rebuilt_expr Simple Simplified_expr
  Simplify_common Upwards_acc.
From SimplifyAgainstModel Require FlambdaModelExitsSpec.
From SimplifyAgainstModel Require Export SimplifySwitchUpContractsSpec
  SimplifySwitchContractsSpec SimplifyContractsSpec.
Import ListNotations.

(* ======================================================================== *)
(* 1. What is asked                                                         *)
(* ======================================================================== *)

(* Simplify's data of a [Switch] describe [Switch s_m arms_m] under [tenv]
   as the way down gives them (the first case of [switch_described],
   SimplifySwitchSpec.v). Each arm kept is an arm of [arms_m], and a start
   that takes it gives a start under its environment ([arm_starts]); every
   other arm is not taken. *)
Definition switch_data_described (R : readings) (X : expr_readings)
    (S : switch_readings)
    (good : FlambdaTypingEnv.Typing_env.t -> FlambdaValueSpec.static_env ->
            FlambdaSemanticsStateSpec.env -> Prop)
    (tenv : FlambdaTypingEnv.Typing_env.t) (s_m : FlambdaIdentifiers.simple)
    (arms_m : list (Z * FlambdaApplyContExpr.apply_cont))
    (data : Simplify.decl.Simplified_expr.simplified_switch_) : Prop :=
  exists (c_m : FlambdaIdentifiers.simple)
    (kept : list (Z * FlambdaApplyContExpr.apply_cont
                  * FlambdaTypingEnv.Typing_env.t)),
    switch_data_reads R X S tenv data c_m kept
    /\ FlambdaTypingEnvRefinementSpec.canonical_in_terms tenv s_m c_m
    /\ (forall (d : Z) (ac_m : FlambdaApplyContExpr.apply_cont)
          (tenv_d : FlambdaTypingEnv.Typing_env.t),
          In (d, ac_m, tenv_d) kept ->
          FlambdaSemanticsSwitchSpec.find_arm d arms_m = Some ac_m
          /\ FlambdaModelExitsSpec.arm_starts good good tenv s_m d tenv_d)
    /\ (forall (d : Z) (ac_m : FlambdaApplyContExpr.apply_cont),
          FlambdaSemanticsSwitchSpec.find_arm d arms_m = Some ac_m ->
          (forall a e, ~ In (d, a, e) kept) ->
          FlambdaModelExitsSpec.arm_not_taken good tenv s_m d).

(* The continuation of an arm of the data. *)
Definition data_arm_continuation (X : expr_readings)
    (arm : Simplify.decl.Simplified_expr.arms_tuple)
    : Simplify.decl.Continuation.t :=
  match arm with
  | Simplify.decl.Simplified_expr.Arms_tuple action _ _ _ _ =>
    fst (fst (ac_parts X action))
  end.

(* What the theorem asks of an arm of the data. *)
Definition arm_up_ok (X : expr_readings) (U : up_readings)
    (uacc : Simplify.decl.Upwards_acc.t)
    (arm : Simplify.decl.Simplified_expr.arms_tuple) : Prop :=
  match arm with
  | Simplify.decl.Simplified_expr.Arms_tuple action _ id _ _ =>
    let k := fst (fst (ac_parts X action)) in
    (* CR-someday mshinwell: This leaves out an arm whose use is
       specialised. *)
    specialised_to X U uacc k id = None
    (* CR-someday mshinwell: This leaves out an arm whose continuation has
       a shortcut, a rewrite or a handler to inline. Simplify records a
       rewrite for every continuation whose [Let_cont] handler it rebuilds
       (simplify/simplify_let_cont_expr.ml 709 to 712 for a non-recursive
       handler, 376 for a recursive one), so an arm can be covered only
       where it goes to the return or exception continuation of a function
       or of the unit (simplify/simplify_expr.ml 127 and 136). *)
    /\ (stays X uacc k \/ unreachable X uacc k)
    (* CR-someday mshinwell: This leaves out an arm with no arguments whose
       continuation has a known handler on which [RE.to_apply_cont] may
       answer one [Apply_cont]. *)
    /\ forall handler : Simplify.decl.Rebuilt_expr.t,
         cont_in_env X uacc k
         = Some (Simplify.decl.Continuation_in_env.Non_inlinable_zero_arity
                   (Simplify.decl.Or_unknown.Known handler)) ->
         snd (fst (ac_parts X action)) = [] ->
         if_returns (Simplify.decl.Rebuilt_expr.to_apply_cont handler)
           (fun o => o = None)
  end.

(* The [Apply_cont], the arguments and the environment of an arm of the
   data. *)
Definition data_action (a : Simplify.decl.Simplified_expr.arms_tuple)
    : Simplify.decl.Apply_cont_expr.t :=
  match a with
  | Simplify.decl.Simplified_expr.Arms_tuple action _ _ _ _ => action
  end.

Definition data_arm_args (X : expr_readings)
    (a : Simplify.decl.Simplified_expr.arms_tuple)
    : list Simplify.decl.Simple.t :=
  snd (fst (ac_parts X (data_action a))).

Definition data_arm_env (a : Simplify.decl.Simplified_expr.arms_tuple)
    : Simplify.decl.Flambda2_types.Typing_env.t :=
  match a with
  | Simplify.decl.Simplified_expr.Arms_tuple _ _ _ _ env => env
  end.

(* The arms are not one [Apply_cont]: every arm is unreachable, or two arms
   that stay have [Apply_cont]s with different parts. Where the arms that
   stay have one [Apply_cont], [EB.create_switch] makes that [Apply_cont]. *)
Definition arms_not_single (X : expr_readings) (S : switch_readings)
    (uacc : Simplify.decl.Upwards_acc.t)
    (data : Simplify.decl.Simplified_expr.simplified_switch_) : Prop :=
  let arms := ti_bindings S _ (Simplify.decl.Simplified_expr.arms data) in
  (forall arm, In arm arms ->
     unreachable X uacc (data_arm_continuation X (snd arm)))
  \/ exists arm1 arm2,
       In arm1 arms /\ In arm2 arms
       /\ stays X uacc (data_arm_continuation X (snd arm1))
       /\ stays X uacc (data_arm_continuation X (snd arm2))
       /\ ac_parts X (data_action (snd arm1))
          <> ac_parts X (data_action (snd arm2)).

(* [sl] is the list of the arms of [l] that stay, in their order. *)
Definition stays_filtered (X : expr_readings)
    (uacc : Simplify.decl.Upwards_acc.t)
    (l sl : list (Simplify.decl.Target_ocaml_int.t
                  * Simplify.decl.Simplified_expr.arms_tuple)) : Prop :=
  filtered_as
    (fun _ a o =>
       (stays X uacc (data_arm_continuation X a) /\ o = Some a)
       \/ (~ stays X uacc (data_arm_continuation X a) /\ o = None))
    l sl.

(* The arguments of a merge, one map for each place [j] of the arguments
   of the arms [sl]: it takes the number of each arm, in order, to an
   answer of [find_all_aliases] for the arm's argument at [j]. *)
Definition merge_args (X : expr_readings) (S : switch_readings)
    (sl : list (Simplify.decl.Target_ocaml_int.t
                * Simplify.decl.Simplified_expr.arms_tuple))
    (args : list (Simplify.decl.Target_ocaml_int.Map.t
                    Simplify.Simplify_switch_expr.alias_set)) : Prop :=
  (forall b, In b sl -> length (data_arm_args X (snd b)) = length args)
  /\ forall (j : nat) m,
    nth_error args j = Some m ->
    Forall2
      (fun b b' =>
         fst b = fst b'
         /\ exists arg,
              nth_error (data_arm_args X (snd b')) j = Some arg
              /\ answer_of
                   (Simplify.Simplify_switch_expr.find_all_aliases
                      (data_arm_env (snd b')) arg)
                   (snd b))
      (ti_bindings S _ m) sl.

(* The merge fails: where some arm stays and all that stay go to one
   continuation, for every merge that [merge_args] describes and every
   answer of the machine width and of the names required ([answer_of]: of
   any run), either one argument gives [None] wherever recognition returns
   on it, or fewer than three arms stay, there is an argument, and every
   return on each argument gives [None], an affine argument or a lookup
   table. *)
Definition merge_fails (X : expr_readings) (S : switch_readings)
    (uacc : Simplify.decl.Upwards_acc.t)
    (data : Simplify.decl.Simplified_expr.simplified_switch_) : Prop :=
  forall sl args mw r,
    stays_filtered X uacc
      (ti_bindings S _ (Simplify.decl.Simplified_expr.arms data)) sl ->
    sl <> [] ->
    (forall b1 b2, In b1 sl -> In b2 sl ->
       data_arm_continuation X (snd b1) = data_arm_continuation X (snd b2)) ->
    merge_args X S sl args ->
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

(* The accumulator rebuilds terms: wherever the Rocq text of
   [UA.are_rebuilding_terms] returns on it, [do_rebuild_terms] answers
   [true] wherever it returns. The text uses only the creation accumulator,
   which the later accumulator that the run asks it of shares. *)
Definition rebuilds_terms (X : expr_readings)
    (uacc : Simplify.decl.Upwards_acc.t) : Prop :=
  if_returns
    (Simplify.env.Upwards_acc.are_rebuilding_terms (ua_text X uacc))
    (fun art =>
       if_returns (Simplify.decl.Are_rebuilding_terms.do_rebuild_terms art)
         (fun b => b = true)).

(* The arms are not merged: every arm is unreachable, or two arms that stay
   go to two continuations. *)
Definition arms_not_merged (X : expr_readings) (S : switch_readings)
    (uacc : Simplify.decl.Upwards_acc.t)
    (data : Simplify.decl.Simplified_expr.simplified_switch_) : Prop :=
  let arms := ti_bindings S _ (Simplify.decl.Simplified_expr.arms data) in
  (forall arm, In arm arms ->
     unreachable X uacc (data_arm_continuation X (snd arm)))
  \/ exists arm1 arm2,
       In arm1 arms /\ In arm2 arms
       /\ stays X uacc (data_arm_continuation X (snd arm1))
       /\ stays X uacc (data_arm_continuation X (snd arm2))
       /\ data_arm_continuation X (snd arm1)
          <> data_arm_continuation X (snd arm2).

(* [arms_not_merged] gives [arms_not_single] and [merge_fails]. *)
Definition arms_not_merged_covered_statement : Prop :=
  forall (X : expr_readings) (S : switch_readings)
    (uacc : Simplify.decl.Upwards_acc.t)
    (data : Simplify.decl.Simplified_expr.simplified_switch_),
    arms_not_merged X S uacc data ->
    arms_not_single X S uacc data /\ merge_fails X S uacc data.

(* ======================================================================== *)
(* 2. The theorem                                                           *)
(* ======================================================================== *)

Definition rebuild_switch_up_statement : Prop :=
  forall (R : readings) (X : expr_readings) (S : switch_readings)
    (U : up_readings) (SU : switch_up_readings),
    cmaps X -> apply_conts X -> lists -> up_texts X -> up_terms R X U ->
    switches R X S -> switches_up R X S U SU ->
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
      (* CR-someday mshinwell: This premise leaves out an arm with a trap
         action. *)
      (forall (d : Z) (ac_m : FlambdaApplyContExpr.apply_cont),
         In (d, ac_m) arms_m -> FlambdaApplyContExpr.ac_trap_action ac_m = None) ->
      (forall arm,
         In arm (ti_bindings S _ (Simplify.decl.Simplified_expr.arms data))
         -> arm_up_ok X U uacc (snd arm)) ->
      (* CR-someday mshinwell: These premises leave out a merge that
         succeeds and arms rebuilt to one [Apply_cont]. For the second, an
         arm kept whose continuation is unreachable may still be taken,
         [after] permits only [Fails] there, and the model's rules give no
         rebuilding of the [Switch] to that one [Apply_cont]. *)
      arms_not_single X S uacc data -> merge_fails X S uacc data ->
      (* CR-someday mshinwell: This premise leaves out an accumulator that
         does not rebuild terms. *)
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
