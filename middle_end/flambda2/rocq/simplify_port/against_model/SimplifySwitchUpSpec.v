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


(* THE WAY UP OF A [Switch], FIRST UNIT: the statement of
   [rebuild_switch] of Simplify (Simplify_switch_expr.v), in the form of
   a theorem about a function of Simplify on expressions.

   (U) IT IS NOT A THEOREM THAT [after_rebuild] IS CALLED. UNDER ALL
   THE PREMISES: the readings (SimplifyReadingsSpec.v,
   SimplifyExprReadingsSpec.v, SimplifyExprUpReadingsSpec.v,
   SimplifySwitchReadingsSpec.v, and the reading of a set of
   SimplifySwitchUpContractsSpec.v), the groups of contracts that it
   shows, and the premises below. Let Simplify's data of a [Switch]
   describe the model's [Switch s_m arms_m] under [tenv] as the way
   down gives them ([switch_data_described]: a [Switch] on the
   canonical element, each arm kept an arm of the source with an
   environment that follows the [Switch] into it, the arms left out
   not taken; an arm kept may still be unreachable), and let the
   accumulator read as [after] and its free names as [names]. Let
   [after_rebuild] give [Q] on return for every rebuilt term that
   reads as a term [e'] that is a right rebuilding of the [Switch]
   under [tenv] and [after] (FlambdaModelExitsSpec.rebuilt_under, of
   the starts with [good], closed static code and in range), and for
   every accumulator whose upwards environment and creation
   accumulator are those of [uacc] and whose free names are [names]
   and those of [e']. Then [rebuild_switch] gives [Q] on return.

   NOT COVERED, each by a premise of the statement:
   - an arm with a trap action;
   - an arm whose use the specialisation map sends to another
     continuation, or whose continuation has a shortcut, a rewrite of
     its arguments, or a handler to inline in place: each continuation
     of an arm stays or is unreachable (SimplifyExprUpReadingsSpec.v);
   - an arm that is a goto to a continuation whose handler is one
     [Apply_cont] (the arm would be that [Apply_cont]);
   - arms that may be merged: some arm stays, and those that stay all go
     to one continuation (the merge of their arguments, a lookup table,
     or one [Apply_cont]);
   - an accumulator that does not rebuild terms ([rebuilds_terms]).
   So [EB.rewrite_switch_arm] makes no wrapper.
   [rebuilds_terms] IS A PREMISE ABOUT THIS RUN'S ACCUMULATOR, read
   through the TEXT of [UA.are_rebuilding_terms]: the run asks it of
   a later accumulator (with the free names and the size of the
   [Switch] added), and a premise on the declared function for the
   accumulator given says nothing of that one, as the declared function
   is not known to answer the same for both; the text reads the
   creation accumulator only, which the two steps keep.
   [rebuilds_terms] and the clause of [arm_up_ok] on a goto are
   OBLIGATIONS ON WHAT EACH CALL RETURNS, wherever it returns (nested,
   for [rebuilds_terms]): not answers observed ([true], [None]), and
   not that the calls return.

   WHERE [rebuild_switch] STOPS, nothing is said ("if it returns"). NOT
   SAID: that it returns. The limits of every theorem over the
   contracts are in the head of SimplifyContractsSpec.v.

   The proof is in SimplifySwitchUpProofs.v.

   This file follows no file of the compiler. *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2 Require FlambdaModel FlambdaBindersSpec FlambdaValueSpec
  FlambdaSemanticsSpec.
From OxCamlFlambda2Types Require FlambdaTypingEnv
  FlambdaTypingEnvRefinementSpec.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Simplify_switch_expr.
Require SimplifyPort.env.Upwards_acc.
From SimplifyPort.decl Require Are_rebuilding_terms Continuation_in_env
  Or_unknown Rebuilt_expr Simplified_expr Simplify_common Upwards_acc.
From SimplifyPortAgainstModel Require FlambdaModelExitsSpec.
From SimplifyPortAgainstModel Require Export SimplifySwitchUpContractsSpec
  SimplifySwitchContractsSpec.
Import ListNotations.

(* ======================================================================== *)
(* 1. What is asked                                                         *)
(* ======================================================================== *)

(* SIMPLIFY'S DATA OF A [Switch] DESCRIBE [Switch s_m arms_m] UNDER
   [tenv], as the way down gives them (SimplifySwitchSpec.v,
   [switch_described], its first case): the data read, with the
   canonical element [c_m] of the scrutinee and the arms [kept]; each
   arm kept is an arm of the [Switch] with an environment that follows
   the [Switch] into it ([arm_starts], a conditional: from a start
   where the scrutinee has the number of the arm, a run starts under
   that environment; it does not say that such a start exists, and an
   arm kept may still be unreachable); every other arm is not
   taken. *)
Definition switch_data_described (R : readings) (X : expr_readings)
    (S : switch_readings)
    (good : FlambdaTypingEnv.Typing_env.t -> FlambdaValueSpec.static_env ->
            FlambdaSemanticsSpec.env -> Prop)
    (tenv : FlambdaTypingEnv.Typing_env.t) (s_m : FlambdaModel.simple)
    (arms_m : list (Z * FlambdaModel.apply_cont))
    (data : SimplifyPort.decl.Simplified_expr.simplified_switch_) : Prop :=
  exists (c_m : FlambdaModel.simple)
    (kept : list (Z * FlambdaModel.apply_cont
                  * FlambdaTypingEnv.Typing_env.t)),
    switch_data_reads R X S tenv data c_m kept
    /\ FlambdaTypingEnvRefinementSpec.canonical_in_terms tenv s_m c_m
    /\ (forall (d : Z) (ac_m : FlambdaModel.apply_cont)
          (tenv_d : FlambdaTypingEnv.Typing_env.t),
          In (d, ac_m, tenv_d) kept ->
          FlambdaSemanticsSpec.find_arm d arms_m = Some ac_m
          /\ FlambdaModelExitsSpec.arm_starts good good tenv s_m d tenv_d)
    /\ (forall (d : Z) (ac_m : FlambdaModel.apply_cont),
          FlambdaSemanticsSpec.find_arm d arms_m = Some ac_m ->
          (forall a e, ~ In (d, a, e) kept) ->
          FlambdaModelExitsSpec.arm_not_taken good tenv s_m d).

(* The continuation of an arm of the data. *)
Definition data_arm_continuation (X : expr_readings)
    (arm : SimplifyPort.decl.Simplified_expr.arms_tuple)
    : SimplifyPort.decl.Continuation.t :=
  match arm with
  | SimplifyPort.decl.Simplified_expr.Arms_tuple action _ _ _ _ =>
    fst (fst (ac_parts X action))
  end.

(* WHAT IS ASKED OF AN ARM OF THE DATA: no use of it is specialised; its
   continuation stays or is unreachable; and where it is a goto to a
   continuation whose handler is known, [RE.to_apply_cont] of that
   handler answers [None] WHEREVER IT RETURNS: an obligation on every
   answer, not an answer observed, and not that the call returns. *)
Definition arm_up_ok (X : expr_readings) (U : up_readings)
    (uacc : SimplifyPort.decl.Upwards_acc.t)
    (arm : SimplifyPort.decl.Simplified_expr.arms_tuple) : Prop :=
  match arm with
  | SimplifyPort.decl.Simplified_expr.Arms_tuple action _ id _ _ =>
    let k := fst (fst (ac_parts X action)) in
    specialised_to X U uacc k id = None
    /\ (stays X uacc k \/ unreachable X uacc k)
    /\ forall handler : SimplifyPort.decl.Rebuilt_expr.t,
         cont_in_env X uacc k
         = Some (SimplifyPort.decl.Continuation_in_env.Non_inlinable_zero_arity
                   (SimplifyPort.decl.Or_unknown.Known handler)) ->
         snd (fst (ac_parts X action)) = [] ->
         if_returns (SimplifyPort.decl.Rebuilt_expr.to_apply_cont handler)
           (fun o => o = None)
  end.

(* THE ARMS ARE NOT MERGED: none stays, or two that stay go to two
   continuations. *)
Definition arms_not_merged (X : expr_readings) (S : switch_readings)
    (uacc : SimplifyPort.decl.Upwards_acc.t)
    (data : SimplifyPort.decl.Simplified_expr.simplified_switch_) : Prop :=
  let arms := ti_bindings S _ (SimplifyPort.decl.Simplified_expr.arms data) in
  (forall arm, In arm arms ->
     unreachable X uacc (data_arm_continuation X (snd arm)))
  \/ exists arm1 arm2,
       In arm1 arms /\ In arm2 arms
       /\ stays X uacc (data_arm_continuation X (snd arm1))
       /\ stays X uacc (data_arm_continuation X (snd arm2))
       /\ data_arm_continuation X (snd arm1)
          <> data_arm_continuation X (snd arm2).

(* The accumulator rebuilds terms: wherever the text of
   [UA.are_rebuilding_terms] returns for it, and then wherever
   [do_rebuild_terms] returns, the answer is [true]. An obligation on
   every answer, nested, not an answer observed, and not that the calls
   return; a premise about this run's accumulator (the head says why
   the text). *)
Definition rebuilds_terms (X : expr_readings)
    (uacc : SimplifyPort.decl.Upwards_acc.t) : Prop :=
  if_returns
    (SimplifyPort.env.Upwards_acc.are_rebuilding_terms (ua_text X uacc))
    (fun art =>
       if_returns (SimplifyPort.decl.Are_rebuilding_terms.do_rebuild_terms art)
         (fun b => b = true)).

(* ======================================================================== *)
(* 2. (U)                                                                   *)
(* ======================================================================== *)

Definition rebuild_switch_up_statement : Prop :=
  forall (R : readings) (X : expr_readings) (S : switch_readings)
    (U : up_readings) (SU : switch_up_readings),
    cmaps X -> apply_conts X -> up_texts X -> up_terms R X U ->
    switches R X S -> switches_up R X S U SU ->
    forall (good : FlambdaTypingEnv.Typing_env.t ->
                   FlambdaValueSpec.static_env -> FlambdaSemanticsSpec.env ->
                   Prop)
      (tenv : FlambdaTypingEnv.Typing_env.t)
      (after : FlambdaModelExitsSpec.answers)
      (names : list FlambdaModel.variable) (s_m : FlambdaModel.simple)
      (arms_m : list (Z * FlambdaModel.apply_cont))
      (data : SimplifyPort.decl.Simplified_expr.simplified_switch_)
      (uacc : SimplifyPort.decl.Upwards_acc.t)
      (after_rebuild : SimplifyPort.decl.Simplify_common.after_rebuild)
      (Q : SimplifyPort.decl.Rebuilt_expr.t * SimplifyPort.decl.Upwards_acc.t
           -> Prop),
      switch_data_described R X S good tenv s_m arms_m data ->
      (forall (d : Z) (ac_m : FlambdaModel.apply_cont),
         In (d, ac_m) arms_m -> FlambdaModel.ac_trap_action ac_m = None) ->
      (forall arm,
         In arm (ti_bindings S _ (SimplifyPort.decl.Simplified_expr.arms data))
         -> arm_up_ok X U uacc (snd arm)) ->
      arms_not_merged X S uacc data ->
      rebuilds_terms X uacc ->
      uacc_answers X uacc after ->
      uacc_names X U uacc names ->
      (forall (re : SimplifyPort.decl.Rebuilt_expr.t)
         (uacc' : SimplifyPort.decl.Upwards_acc.t) (e' : FlambdaModel.expr),
         rebuilt_reads X re e' ->
         FlambdaModelExitsSpec.rebuilt_under good tenv after
           (FlambdaModel.Switch s_m arms_m) e' ->
         ue_of X uacc' = ue_of X uacc ->
         SimplifyPort.env.Upwards_acc.creation_dacc (ua_text X uacc')
         = SimplifyPort.env.Upwards_acc.creation_dacc (ua_text X uacc) ->
         uacc_names X U uacc'
           (names ++ FlambdaBindersSpec.free_variables_of_expr e') ->
         if_returns (after_rebuild re uacc') Q) ->
      if_returns
        (SimplifyPort.Simplify_switch_expr.rebuild_switch data uacc
           after_rebuild)
        Q.
