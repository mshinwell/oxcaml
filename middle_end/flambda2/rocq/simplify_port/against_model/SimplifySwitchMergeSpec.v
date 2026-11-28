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

(* THE MERGE OF THE ARMS OF A [Switch]: three theorems about
   [rebuild_switch] of Simplify (Simplify_switch_expr.v), beside the
   way up (U) of SimplifySwitchUpSpec.v.

   REACH: reach not shown, for each of the three. (No run of Simplify
   on a term in which all the premises of one of them were checked
   together is recorded; the runs W1 and C of the test t46 are on
   states built by hand.)
   - (M1) a sufficient condition, in terms of the data, for the premise
     [merge_fails] of (U);
   - (M2) the arms merged into one [Apply_cont], every argument of the
     merge invariant;
   - (M4) every arm stays and the merge fails, with no arm, one arm or
     several. With (U), and each under all its other stated premises
     (the readings, the contracts, [arm_up_ok], the premise on [Q]),
     the way up then covers every case where the arms stay or are
     unreachable and the merge fails or is invariant, but a kept arm
     that is unreachable while the arms collapse (the way up with a
     mask rewrite, SimplifySwitchKeptSpec.v, covers it).
   M2 and M4 conclude as (U) does, only [Q] on return, under the same
   [after] that [uacc_answers] reads: [after_rebuild] gives [Q] for
   every right rebuilding of the [Switch]. The terms that the proofs
   build for it are no part of the statements: one [Apply_cont] for
   (M2); for (M4), [Invalid] where no arm is rebuilt (the data has no
   arm), a [Switch], or one [Apply_cont] where [EB.create_switch] finds
   one arm or [Apply_cont]s that compare equal in all the arms (the
   same parts; the debugging information may differ where the
   comparison ignores it). IT IS NOT A THEOREM THAT [after_rebuild] IS
   CALLED.

   OF [rebuild_switch_merged]: COUNTEREXAMPLE AT A STORE OR HISTORY NOT
   ADMITTED BY THIS COUNT: A claim that it assumes has a witness in
   which the compiler returns, at a store that is well typed and whose
   table entry for a handle of an auxiliary simple holds a bare
   constant. The fixed reading reads that handle as a variable, and
   gives the readings of structure, of names and of substitution that
   the witness needs. No history of the compiler's public calls is shown
   to make that particular store; a reading that refuses flagged simples
   excludes it. This does not say that no history of public calls can
   give a witness against the claim. The formal statement has no
   explicit guard requiring an admitted public-call history.

   OF [rebuild_switch_stay]: COUNTEREXAMPLE AT A STORE OR HISTORY NOT
   ADMITTED BY THIS COUNT: A claim that it assumes has a witness in
   which the compiler returns, at a store that is well typed and whose
   table entry for a handle of an auxiliary simple holds a bare
   constant. The fixed reading reads that handle as a variable, and
   gives the readings of structure, of names and of substitution that
   the witness needs. No history of the compiler's public calls is shown
   to make that particular store; a reading that refuses flagged simples
   excludes it. This does not say that no history of public calls can
   give a witness against the claim. The formal statement has no
   explicit guard requiring an admitted public-call history.

   AN ARM WHOSE CONTINUATION HAS A REWRITE IS LEFT OUT (by
   [arm_up_ok], as in (U)), AND SIMPLIFY RECORDS A REWRITE FOR EVERY
   CONTINUATION WHOSE [Let_cont] HANDLER IT REBUILDS (the compiler's
   simplify/simplify_let_cont_expr.ml 709 to 712 for a non-recursive
   handler, 376 for a recursive one): an arm can be covered only where
   it goes to the return or exception continuation of a function or of
   the unit (simplify/simplify_expr.ml 127 and 136, which record no
   rewrite), and then subject to all the other premises. An account of
   the compiler's paths, not a theorem; how often it holds was not
   measured.

   (M1) UNDER the readings, the group [switches]
   (SimplifySwitchContractsSpec.v) and the group [merges]
   (SimplifySwitchMergeContractsSpec.v): where two arms of the data
   stay and their arguments at one place read as two distinct variables
   of the model, the merge of the arguments fails ([merge_fails]): on
   that place, [recognize_mergeable_argument] answers [None] wherever
   it returns. (M1) alone gives only [merge_fails]. With it, under the
   other premises of (U), [rebuild_switch] gives [Q] if it returns, and
   the term that the proof of (U) builds is a [Switch] whose arms are
   not merged.

   Why: the alias set of a variable is that variable alone
   ([find_all_aliases], Simplify_switch_expr.v 112 to 148), so the
   intersection of the alias sets of the arms holds nothing, and the
   argument is not invariant (963 to 985); and the lookup table needs a
   constant or a symbol in each arm, so the fold over the arms never
   returns once it reaches the first of the two arms (1044 to 1056:
   the variable raises [Argument_cannot_be_used_in_lookup_table]), and
   the handler answers [None] (1114 to 1117).

   It says nothing of an argument that is a constant or a symbol, nor
   of two arms with one variable at that place.

   THE WITNESSES. Outside this tree, on states built by hand, the run
   W1 of the test t46 (a test outside this tree, with the converter's
   readings) has two arms that stay whose arguments at the place 0
   read as two distinct variables: the data condition of (M1)
   ([distinct_variables]). The test prints the answer [None] of
   [recognize_mergeable_argument] from ITS COPY of the compiler's text;
   the extracted text is run only through [rebuild_switch]. Its control
   C (both arguments read as one variable, all names required) is
   answered [Invariant_argument xx] by that copy, and the compiler's
   and the extracted [rebuild_switch] both rebuild one [Apply_cont]
   k xx: the case of (M2). THE SHAPE OF THE TERM ALONE SHOWS NO MERGE:
   with no name required the copy answers [None], and both still
   rebuild one [Apply_cont], by the collapse of [EB.create_switch]. The
   test prints these outcomes and its comparisons; its count of
   failures does not check them. A run is a witness, not a proof: one
   state, those inputs; it reads neither the effects nor the whole
   state, nor all the premises together; the premise [merge_invariant]
   of (M2) is over all answers, and no run shows that it holds. The
   premise [all_stay] of (M4) is immediate: every arm of W1 stays.

   A PREMISE MENDED. As first landed (from the commit "Flambda 2 Rocq:
   Simplify: the merge of the arms of a Switch"), (M2) and (M4) TOOK the
   group [merges_up X], whose field [ac_import_free_names] took every
   reading [U] of names and held of nothing
   (SimplifySwitchMergeContractsSpec.v): the statements were true for
   want of an instance. They now take [merges_up R X U], at the
   readings of the statements, and so assume less; their printed
   premise changes. The group [switches_up] is the same with [ac_set_add]
   mended (SimplifySwitchUpContractsSpec.v); the other fields of both
   groups remain assumed.

   This file follows no file of the compiler. *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2 Require FlambdaModel FlambdaBindersSpec FlambdaValueSpec
  FlambdaSemanticsSpec.
From OxCamlFlambda2Types Require FlambdaTypingEnv.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Simplify_switch_expr.
Require SimplifyPort.env.Upwards_acc.
From SimplifyPort.decl Require Flambda2_types Rebuilt_expr Simple
  Simplified_expr Simplify_common Target_ocaml_int Upwards_acc.
From SimplifyPortAgainstModel Require FlambdaModelExitsSpec.
From SimplifyPortAgainstModel Require Export SimplifySwitchMergeContractsSpec
  SimplifySwitchUpSpec.
Import ListNotations.

(* TWO ARMS THAT STAY HAVE TWO DISTINCT VARIABLES AT ONE PLACE: two
   arms of the data, each going to a continuation that stays, whose
   arguments at the place [j] read as the variables [x1] and [x2] of
   the model, which are not one. *)
Definition distinct_variables (R : readings) (X : expr_readings)
    (S : switch_readings) (uacc : SimplifyPort.decl.Upwards_acc.t)
    (data : SimplifyPort.decl.Simplified_expr.simplified_switch_) : Prop :=
  exists (b1 b2 : SimplifyPort.decl.Target_ocaml_int.t
                  * SimplifyPort.decl.Simplified_expr.arms_tuple)
    (j : nat) (s1 s2 : SimplifyPort.decl.Simple.t)
    (x1 x2 : FlambdaModel.variable),
    In b1 (ti_bindings S _ (SimplifyPort.decl.Simplified_expr.arms data))
    /\ In b2 (ti_bindings S _ (SimplifyPort.decl.Simplified_expr.arms data))
    /\ stays X uacc (data_arm_continuation X (snd b1))
    /\ stays X uacc (data_arm_continuation X (snd b2))
    /\ nth_error (data_arm_args X (snd b1)) j = Some s1
    /\ nth_error (data_arm_args X (snd b2)) j = Some s2
    /\ simple_reads R s1 (FlambdaModel.Var x1)
    /\ simple_reads R s2 (FlambdaModel.Var x2)
    /\ x1 <> x2.

(* (M1) *)
Definition distinct_vars_merge_fails_statement : Prop :=
  forall (R : readings) (X : expr_readings) (S : switch_readings)
    (AR : alias_readings) (uacc : SimplifyPort.decl.Upwards_acc.t)
    (data : SimplifyPort.decl.Simplified_expr.simplified_switch_),
    switches R X S -> merges R AR ->
    distinct_variables R X S uacc data ->
    merge_fails X S uacc data.

(* ======================================================================== *)
(* (M2) The merge where every argument is invariant                        *)
(* ======================================================================== *)

(* EVERY ARM OF THE DATA STAYS: none is unreachable. (Where one is,
   these premises, under this reading of [uacc_answers], give no
   general reason that the collapse of the arms to one [Apply_cont] is
   a right rebuilding; that is not a claim that it never is, nor a
   counterexample. See [arms_not_single] of SimplifySwitchUpSpec.v.) *)
Definition all_stay (X : expr_readings) (S : switch_readings)
    (uacc : SimplifyPort.decl.Upwards_acc.t)
    (data : SimplifyPort.decl.Simplified_expr.simplified_switch_) : Prop :=
  forall b,
    In b (ti_bindings S _ (SimplifyPort.decl.Simplified_expr.arms data)) ->
    stays X uacc (data_arm_continuation X (snd b)).

(* THE DATA HAS AN ARM, AND ALL ITS ARMS GO TO ONE CONTINUATION. *)
Definition one_continuation (X : expr_readings) (S : switch_readings)
    (data : SimplifyPort.decl.Simplified_expr.simplified_switch_) : Prop :=
  let arms := ti_bindings S _ (SimplifyPort.decl.Simplified_expr.arms data) in
  arms <> []
  /\ forall b1 b2, In b1 arms -> In b2 arms ->
       data_arm_continuation X (snd b1) = data_arm_continuation X (snd b2).

(* EVERY ARGUMENT OF THE MERGE IS INVARIANT, A PREMISE ABOUT THE DATA OF
   THIS RUN in the nested form of [merge_fails]: for every list of
   arguments of a merge that the fold may make, every answer of the
   machine width and of the names required, and every place [j],
   wherever [recognize_mergeable_argument] returns on the argument at
   [j], it answers [Invariant_argument y], where [y] reads as a simple
   [y_m] of the model that has, from every start of the environment of
   each arm that stays, the value of that arm's argument at [j]. *)
Definition merge_invariant (R : readings) (X : expr_readings)
    (S : switch_readings)
    (good : FlambdaTypingEnv.Typing_env.t -> FlambdaValueSpec.static_env ->
            FlambdaSemanticsSpec.env -> Prop)
    (uacc : SimplifyPort.decl.Upwards_acc.t)
    (data : SimplifyPort.decl.Simplified_expr.simplified_switch_) : Prop :=
  forall sl args mw r,
    stays_filtered X uacc
      (ti_bindings S _ (SimplifyPort.decl.Simplified_expr.arms data)) sl ->
    merge_args X S sl args ->
    answer_of
      (SimplifyPort.decl.Flambda2_types.Typing_env.machine_width
         (SimplifyPort.decl.Simplified_expr.typing_env_before_switch data))
      mw ->
    answer_of (SimplifyPort.decl.Upwards_acc.required_names uacc) r ->
    forall (j : nat) m,
      nth_error args j = Some m ->
      if_returns
        (SimplifyPort.Simplify_switch_expr.recognize_mergeable_argument mw
           (SimplifyPort.decl.Simplified_expr.scrutinee data) r
           (SimplifyPort.decl.Simplified_expr.condition_dbg data) m)
        (fun o =>
           exists (y : SimplifyPort.decl.Simple.t) (y_m : FlambdaModel.simple),
             o = Some (SimplifyPort.Simplify_switch_expr.Invariant_argument y)
             /\ simple_reads R y y_m
             /\ forall b a a_m d ac tenv_b,
                  In b sl ->
                  nth_error (data_arm_args X (snd b)) j = Some a ->
                  simple_reads R a a_m ->
                  data_arm_reads R X S b d ac tenv_b ->
                  FlambdaModelExitsSpec.simple_as good tenv_b a_m y_m).

(* (M2) THE WAY UP OF A [Switch] WHOSE ARMS ARE MERGED INTO ONE
   [Apply_cont]: under the premises of (U) of SimplifySwitchUpSpec.v but
   [arms_not_single] and [merge_fails], and with [all_stay],
   [one_continuation] and [merge_invariant] in their place, and the
   group [merges_up]: [rebuild_switch] gives [Q] on return. (The term
   that the proof rebuilds is one [Apply_cont] of the continuation of
   the arms, with the invariant arguments; the statement says only
   [Q].) *)
Definition rebuild_switch_merged_statement : Prop :=
  forall (R : readings) (X : expr_readings) (S : switch_readings)
    (U : up_readings) (SU : switch_up_readings),
    cmaps X -> apply_conts X -> lists -> up_texts X -> up_terms R X U ->
    switches R X S -> switches_up R X S U SU -> merges_up R X U ->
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
      all_stay X S uacc data -> one_continuation X S data ->
      merge_invariant R X S good uacc data ->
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

(* ======================================================================== *)
(* (M4) Every arm stays: the arms may collapse to one [Apply_cont]          *)
(* ======================================================================== *)

(* (M4) THE WAY UP OF A [Switch] ALL OF WHOSE ARMS STAY: under the
   premises of (U) of SimplifySwitchUpSpec.v but [arms_not_single],
   with [all_stay] in its place, and with the group [merges_up]
   (SimplifySwitchMergeContractsSpec.v), [rebuild_switch] gives [Q] on
   return.
   (The term that the proof rebuilds is [Invalid] where no arm is
   rebuilt, a [Switch], or one [Apply_cont] where [EB.create_switch]
   finds one arm or [Apply_cont]s that compare equal in all the arms;
   the statement says only [Q].) *)
Definition rebuild_switch_stay_statement : Prop :=
  forall (R : readings) (X : expr_readings) (S : switch_readings)
    (U : up_readings) (SU : switch_up_readings),
    cmaps X -> apply_conts X -> lists -> up_texts X -> up_terms R X U ->
    switches R X S -> switches_up R X S U SU -> merges_up R X U ->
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
      all_stay X S uacc data -> merge_fails X S uacc data ->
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
