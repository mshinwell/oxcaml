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

   REACH: reach not shown. On runs of Simplify on the tree's test units
   (a count outside this tree: the tester's table of reach, version 7,
   at the default flags, 975 units simplified), the premises that a run
   decides hold together on 36 of the 925 calls of [rebuild_switch]: on
   the others an arm's continuation has a rewrite or a shortcut, or
   another premise fails. [uacc_answers] and the premises of the model
   in [switch_data_described] ([arm_starts], [arm_not_taken]) are
   decided by no run there, and [merge_fails], the readings of the
   environments of all but three arms and [uacc_names] only in part.
   [arms_not_merged_covered] is a theorem about premises: it says
   nothing of a run. The runs of the test t46 are on states built by
   hand and check the merge only.

   OF [rebuild_switch_up]: COUNTEREXAMPLE AT A STORE OR HISTORY NOT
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

   THE STATEMENT IS STATED AGAIN (as first committed it had the premise
   [arms_not_merged]): that premise goes, [arms_not_single] and
   [merge_fails] come, and the statement takes the group [lists] and
   five more fields of [switches_up]. [arms_not_merged_covered] shows
   that the old premise gives the two new ones; so every run that the
   first statement covered, the second covers under the wider
   contracts.

   NOT COVERED, each by a premise of the statement:
   - AN ARM WHOSE CONTINUATION HAS A REWRITE IS LEFT OUT, AND
     SIMPLIFY RECORDS A REWRITE FOR EVERY CONTINUATION WHOSE [Let_cont]
     HANDLER IT REBUILDS (the compiler's
     simplify/simplify_let_cont_expr.ml 709 to 712 for a non-recursive
     handler, 376 for a recursive one): an arm can be covered only
     where it goes to the return or exception continuation of a
     function or of the unit (simplify/simplify_expr.ml 127 and 136,
     which record no rewrite), and then subject to all the other
     premises. This is an account of the compiler's paths, not a
     theorem, and how often it holds was not measured;
   - an arm with a trap action;
   - an arm whose use the specialisation map sends to another
     continuation, or whose continuation has a shortcut, a rewrite of
     its arguments, or a handler to inline in place: each continuation
     of an arm stays or is unreachable (SimplifyExprUpReadingsSpec.v);
   - an arm that is a goto to a continuation whose handler is one
     [Apply_cont] (the arm would be that [Apply_cont]);
   - A MERGE THAT SUCCEEDS: where every arm that stays goes to one
     continuation, Simplify tries to merge their arguments (an argument
     the same in every arm, an affine function of the scrutinee, or a
     lookup table); [merge_fails] asks that the merge fails, and the
     [Switch] is then rebuilt as it is;
   - arms rebuilt to one [Apply_cont]: one arm stays, or those that
     stay have one [Apply_cont] ([arms_not_single]). WHY: an arm kept
     whose continuation is unreachable may still be taken, and there
     [after] permits only [Fails]; the model's rules then give no
     rebuilding of the [Switch] to that one [Apply_cont]. It is a
     question for the model's reading of an unreachable continuation;
   - an accumulator that does not rebuild terms ([rebuilds_terms]).
   So [EB.rewrite_switch_arm] makes no wrapper.
   [rebuilds_terms] IS A PREMISE ABOUT THIS RUN'S ACCUMULATOR, read
   through the TEXT of [UA.are_rebuilding_terms]: the run asks it of
   a later accumulator (with the free names and the size of the
   [Switch] added), and a premise on the declared function for the
   accumulator given says nothing of that one, as the declared function
   is not known to answer the same for both; the text reads the
   creation accumulator only, which the two steps keep.
   [merge_fails] IS A PREMISE ABOUT THE DATA OF THIS RUN, in the nested
   form of what the calls return: for every list of arguments of a merge
   that the fold may make, and every answer of the machine width and of
   the names required, some argument is not recognised, or there are not
   enough arms. ITS ANSWERS ARE THOSE OF ANY RUN ([answer_of]: some fuel
   and some state), not only those of the run of [rebuild_switch]: so it
   asks more than what this run's calls give. No contract gives it:
   whether an argument is recognised depends on the alias sets that the
   environments of the arms answer and on the names required, and no
   field reads them.
   THE TESTED CALLS SHOW THE TWO WAYS THE MERGE FAILS: on the runs W1
   and W2 of a test outside this tree (t46_merge_fails), of the
   compiler's own text of the calls, copied into the test
   (recognize_mergeable_argument is not exported): W1, two arms that
   stay and go to one continuation with two distinct variables, answers
   None (its first case); W2, two arms with the constants 5 and 9, an
   affine argument with not enough arms (its second case). On the
   control C (one variable in both arms, required) and on three arms
   with 5, 9 and 13 the merge succeeds and the premise is false. This
   shows the patterns, of one state and those inputs; it does not show
   that the premise, which is over all answers, holds.
   [merge_fails] alone does not give a [Switch]: where the arms that
   stay have one [Apply_cont], [EB.create_switch] makes that
   [Apply_cont] (C with the variable not required); that case is the
   one [arms_not_single] shuts out. THE WITNESS OF
   [arms_not_single] IS IMMEDIATE: two arms that stay with two
   [Apply_cont]s are its second case.
   [rebuilds_terms], [merge_fails] and the clause of [arm_up_ok] on a
   goto are OBLIGATIONS ON WHAT EACH CALL RETURNS, wherever it returns
   (nested, for [rebuilds_terms] and [merge_fails]): not answers
   observed ([true], [None]), and not that the calls return.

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
  Flambda2_types Or_unknown Rebuilt_expr Simple Simplified_expr
  Simplify_common Upwards_acc.
From SimplifyPortAgainstModel Require FlambdaModelExitsSpec.
From SimplifyPortAgainstModel Require Export SimplifySwitchUpContractsSpec
  SimplifySwitchContractsSpec SimplifyContractsSpec.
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

(* The [Apply_cont], the arguments and the environment of an arm of the
   data. *)
Definition data_action (a : SimplifyPort.decl.Simplified_expr.arms_tuple)
    : SimplifyPort.decl.Apply_cont_expr.t :=
  match a with
  | SimplifyPort.decl.Simplified_expr.Arms_tuple action _ _ _ _ => action
  end.

Definition data_arm_args (X : expr_readings)
    (a : SimplifyPort.decl.Simplified_expr.arms_tuple)
    : list SimplifyPort.decl.Simple.t :=
  snd (fst (ac_parts X (data_action a))).

Definition data_arm_env (a : SimplifyPort.decl.Simplified_expr.arms_tuple)
    : SimplifyPort.decl.Flambda2_types.Typing_env.t :=
  match a with
  | SimplifyPort.decl.Simplified_expr.Arms_tuple _ _ _ _ env => env
  end.

(* THE ARMS ARE NOT ONE: none stays, or two that stay have two
   [Apply_cont]s (their parts differ). So the rebuilt arms are no one
   [Apply_cont]. *)
Definition arms_not_single (X : expr_readings) (S : switch_readings)
    (uacc : SimplifyPort.decl.Upwards_acc.t)
    (data : SimplifyPort.decl.Simplified_expr.simplified_switch_) : Prop :=
  let arms := ti_bindings S _ (SimplifyPort.decl.Simplified_expr.arms data) in
  (forall arm, In arm arms ->
     unreachable X uacc (data_arm_continuation X (snd arm)))
  \/ exists arm1 arm2,
       In arm1 arms /\ In arm2 arms
       /\ stays X uacc (data_arm_continuation X (snd arm1))
       /\ stays X uacc (data_arm_continuation X (snd arm2))
       /\ ac_parts X (data_action (snd arm1))
          <> ac_parts X (data_action (snd arm2)).

(* The arms of the data that stay, in their order: [sl]. *)
Definition stays_filtered (X : expr_readings)
    (uacc : SimplifyPort.decl.Upwards_acc.t)
    (l sl : list (SimplifyPort.decl.Target_ocaml_int.t
                  * SimplifyPort.decl.Simplified_expr.arms_tuple)) : Prop :=
  filtered_as
    (fun _ a o =>
       (stays X uacc (data_arm_continuation X a) /\ o = Some a)
       \/ (~ stays X uacc (data_arm_continuation X a) /\ o = None))
    l sl.

(* THE ARGUMENTS OF A MERGE, as the fold of the arms makes them: one for
   each argument of each arm that stays (the list has the length of the
   arguments of each such arm); and for each place [j] of the arguments,
   a map from the number of each arm that stays, in their order, to an
   answer of [find_all_aliases] of that arm's argument at [j] under the
   arm's environment. *)
Definition merge_args (X : expr_readings) (S : switch_readings)
    (sl : list (SimplifyPort.decl.Target_ocaml_int.t
                * SimplifyPort.decl.Simplified_expr.arms_tuple))
    (args : list (SimplifyPort.decl.Target_ocaml_int.Map.t
                    SimplifyPort.Simplify_switch_expr.alias_set)) : Prop :=
  (forall b, In b sl -> length (data_arm_args X (snd b)) = length args)
  /\ forall (j : nat) m,
    nth_error args j = Some m ->
    Forall2
      (fun b b' =>
         fst b = fst b'
         /\ exists arg,
              nth_error (data_arm_args X (snd b')) j = Some arg
              /\ answer_of
                   (SimplifyPort.Simplify_switch_expr.find_all_aliases
                      (data_arm_env (snd b')) arg)
                   (snd b))
      (ti_bindings S _ m) sl.

(* THE MERGE FAILS, A PREMISE ABOUT THE DATA OF THIS RUN, in the nested
   form of what the calls return (an answer is one of any run, at any
   fuel and state: [answer_of]): where some arm stays and all those
   that stay go to one continuation, for every list of arguments of a
   merge that the fold may make, every answer of the machine width and
   every answer of the names required, SOME ARGUMENT IS NOT RECOGNISED (wherever
   [recognize_mergeable_argument] returns on it, it answers [None]), OR
   THERE ARE NOT ENOUGH ARMS (fewer than three stay, there is an
   argument, and wherever it returns on each argument it answers
   [None], an affine argument or a lookup table). *)
Definition merge_fails (X : expr_readings) (S : switch_readings)
    (uacc : SimplifyPort.decl.Upwards_acc.t)
    (data : SimplifyPort.decl.Simplified_expr.simplified_switch_) : Prop :=
  forall sl args mw r,
    stays_filtered X uacc
      (ti_bindings S _ (SimplifyPort.decl.Simplified_expr.arms data)) sl ->
    sl <> [] ->
    (forall b1 b2, In b1 sl -> In b2 sl ->
       data_arm_continuation X (snd b1) = data_arm_continuation X (snd b2)) ->
    merge_args X S sl args ->
    answer_of
      (SimplifyPort.decl.Flambda2_types.Typing_env.machine_width
         (SimplifyPort.decl.Simplified_expr.typing_env_before_switch data))
      mw ->
    answer_of (SimplifyPort.decl.Upwards_acc.required_names uacc) r ->
    let recognize :=
      SimplifyPort.Simplify_switch_expr.recognize_mergeable_argument mw
        (SimplifyPort.decl.Simplified_expr.scrutinee data) r
        (SimplifyPort.decl.Simplified_expr.condition_dbg data) in
    (exists arg, In arg args /\ if_returns (recognize arg) (fun o => o = None))
    \/ ((length sl < 3)%nat /\ args <> []
        /\ forall arg, In arg args ->
             if_returns (recognize arg)
               (fun o =>
                  match o with
                  | None
                  | Some (SimplifyPort.Simplify_switch_expr
                            .Affine_argument _ _ _)
                  | Some (SimplifyPort.Simplify_switch_expr
                            .Lookup_table_argument _ _ _ _) => True
                  | Some _ => False
                  end)).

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

(* THE PREMISE OF THE FIRST STATEMENT (as first committed): the arms are not
   merged, as none stays, or two that stay go to two continuations. *)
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

(* THE OLD PREMISE GIVES THE TWO NEW ONES: [arms_not_merged] gives
   [arms_not_single] and [merge_fails]. So every run that the first
   statement covered, the second covers UNDER THE WIDER CONTRACTS: the
   second also takes the group [lists] and five more fields of
   [switches_up], which the first did not; this theorem says nothing of
   them. *)
Definition arms_not_merged_covered_statement : Prop :=
  forall (X : expr_readings) (S : switch_readings)
    (uacc : SimplifyPort.decl.Upwards_acc.t)
    (data : SimplifyPort.decl.Simplified_expr.simplified_switch_),
    arms_not_merged X S uacc data ->
    arms_not_single X S uacc data /\ merge_fails X S uacc data.

(* ======================================================================== *)
(* 2. (U)                                                                   *)
(* ======================================================================== *)

Definition rebuild_switch_up_statement : Prop :=
  forall (R : readings) (X : expr_readings) (S : switch_readings)
    (U : up_readings) (SU : switch_up_readings),
    cmaps X -> apply_conts X -> lists -> up_texts X -> up_terms R X U ->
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
      arms_not_single X S uacc data -> merge_fails X S uacc data ->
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
