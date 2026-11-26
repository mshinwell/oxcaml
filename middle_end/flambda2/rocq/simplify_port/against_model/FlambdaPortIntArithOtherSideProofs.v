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


(* Proofs of the statements of FlambdaPortIntArithOtherSideSpec.v. Nothing
   here needs review but that each theorem has the statement of its name.
   This file follows no file of the compiler.

   No [Axiom], no [Parameter], no [Admitted]. The contracts, the clause
   and the premises of the case are premises of the theorems, as the
   statements have them: they are not theorems, and [Print Assumptions]
   does not list them. *)

From Stdlib Require Import ZArith Bool List Permutation.
From OxCamlFlambda2 Require Import FlambdaKindModel FlambdaPrimitiveModel
  FlambdaPrimitiveSpec.
From OxCamlFlambda2 Require FlambdaModel.
From OxCamlFlambda2Types Require Import FlambdaSimplifyArithSpec.
From OxCamlFlambda2Types Require FlambdaTypeGrammar FlambdaTypingEnv
  FlambdaTypingEnvInvariantSpec FlambdaTypingEnvRefinementSpec
  FlambdaProversSpec FlambdaSimplifyPrimitivesSpec
  FlambdaSimplifyArithProofs FlambdaTypeWellFormedSpec
  FlambdaTypeWellFormedProofs FlambdaSimplifyProjectionsProofs.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Simplify_binary_primitive
  SimplifyPort.Simplify_primitive_result.
From SimplifyPort.decl Require Bound_var Debuginfo Downwards_acc
  Downwards_env Flambda Flambda2_types Flambda_kind Flambda_primitive
  Number_adjuncts Or_invalid Simple Simplified_named
  Simplify_primitive_result Target_system.
From SimplifyPortAgainstModel Require Import FlambdaPortIntArithTableSpec
  FlambdaPortIntArithTableProofs FlambdaPortIntArithInvalidSpec
  FlambdaPortIntArithInvalidProofs FlambdaPortIntArithInvalidTermSpec
  FlambdaPortIntArithInvalidTermProofs FlambdaPortIntArithOtherSideSpec.
From SimplifyPortAgainstModel Require Simplify_binary_primitive_named_locals.
Import ListNotations.

Local Open Scope Z_scope.

(* ======================================================================== *)
(* A type of an argument is well formed                                     *)
(* ======================================================================== *)

(* By two results of the model. What [type_simple_in_term_exn] answers is
   an alias type: [type_simple_in_term_alias], a lemma of the model's
   FlambdaSimplifyProjectionsProofs.v that has no statement in a Spec
   file of the model. An alias type is well formed: the model's theorem
   [alias_type_of_well_formed], whose statement is in
   FlambdaTypeWellFormedSpec.v. The head of the Spec file of these
   proofs says what follows from this, and what does not. *)
Lemma argument_type_is_well_formed (tenv : FlambdaTypingEnv.Typing_env.t)
    (arg : FlambdaModel.simple) (ty : FlambdaTypeGrammar.flambda_type) :
  FlambdaSimplifyPrimitivesSpec.argument_type tenv arg ty ->
  FlambdaTypeWellFormedSpec.type_well_formed ty = true.
Proof.
  intros [_ [canonical Heq]].
  destruct (FlambdaSimplifyProjectionsProofs.type_simple_in_term_alias tenv
              _ arg canonical ty Heq) as [kind ->].
  apply FlambdaTypeWellFormedProofs.alias_type_of_well_formed.
Qed.

(* ======================================================================== *)
(* The model's theorem, as it is used                                       *)
(* ======================================================================== *)

(* The third conclusion of the model's [let_int_arith_tagged], at the
   port's operation read as the model's. *)
Lemma model_first_argument (tenv : FlambdaTypingEnv.Typing_env.t)
    (op : P.binary_int_arith_op) (arg1_m arg2_m : FlambdaModel.simple)
    (ty1_m ty2_m : FlambdaTypeGrammar.flambda_type) :
  FlambdaSimplifyPrimitivesSpec.argument_type tenv arg1_m ty1_m ->
  FlambdaSimplifyPrimitivesSpec.argument_type tenv arg2_m ty2_m ->
  FlambdaTypingEnvInvariantSpec.types_well_formed tenv ->
  (forall i1 i2 : Z,
     possible_tagged_immediate tenv ty1_m i1 ->
     possible_tagged_immediate tenv ty2_m i2 ->
     forall r' : Z,
       eval_int_arith tagged_width (int_arith_op_of_port op) i1 i2 = Some r' ->
       r' = i1) ->
  model_let_is_its_first_argument tenv op arg1_m arg2_m.
Proof.
  intros Hat1 Hat2 Htwf Hresults x declared body.
  exact (proj1 (proj2 (proj2
           (FlambdaSimplifyArithProofs.let_int_arith_tagged tenv x declared
              (int_arith_op_of_port op) arg1_m arg2_m ty1_m ty2_m body Hat1
              Hat2
              (conj Htwf (argument_type_is_well_formed tenv arg1_m ty1_m Hat1))
              (conj Htwf
                 (argument_type_is_well_formed tenv arg2_m ty2_m Hat2)))))
           Hresults).
Qed.

(* The second conclusion. *)
Lemma model_second_argument (tenv : FlambdaTypingEnv.Typing_env.t)
    (op : P.binary_int_arith_op) (arg1_m arg2_m : FlambdaModel.simple)
    (ty1_m ty2_m : FlambdaTypeGrammar.flambda_type) :
  FlambdaSimplifyPrimitivesSpec.argument_type tenv arg1_m ty1_m ->
  FlambdaSimplifyPrimitivesSpec.argument_type tenv arg2_m ty2_m ->
  FlambdaTypingEnvInvariantSpec.types_well_formed tenv ->
  (forall i1 i2 : Z,
     possible_tagged_immediate tenv ty1_m i1 ->
     possible_tagged_immediate tenv ty2_m i2 ->
     forall r' : Z,
       eval_int_arith tagged_width (int_arith_op_of_port op) i1 i2 = Some r' ->
       r' = i2) ->
  model_let_is_its_second_argument tenv op arg1_m arg2_m.
Proof.
  intros Hat1 Hat2 Htwf Hresults x declared body.
  exact (proj1 (proj2
           (FlambdaSimplifyArithProofs.let_int_arith_tagged tenv x declared
              (int_arith_op_of_port op) arg1_m arg2_m ty1_m ty2_m body Hat1
              Hat2
              (conj Htwf (argument_type_is_well_formed tenv arg1_m ty1_m Hat1))
              (conj Htwf
                 (argument_type_is_well_formed tenv arg2_m ty2_m Hat2))))
           Hresults).
Qed.

(* ======================================================================== *)
(* The fold, where a call of the table that returns, returns the other side *)
(* ======================================================================== *)

(* THE INVARIANT OF THE FOLD, for a property [other] of a known number:
   what the fold has so far is a set of possible results ([Some]), and
   every number of the list [seen] has the property. *)
Definition other_side_inv (other : Num.t -> Prop) (seen : list Num.t)
    (possible_results : option Possible_result.Set_.t) : Prop :=
  possible_results <> None /\ forall c : Num.t, In c seen -> other c.

(* The copy of [only_one_side_known] with the table [op_lhs_unknown], for
   any two continuations: if it returns, then for every number [c] of
   [known] the model's operation on a number in range and [value c] is
   that number. The rule of the fold gives the invariant of a fold that
   RETURNS; it does not say that the step was called on each number. A
   step keeps the invariant: if its call of the table returns, the call
   has two facts on that run: its answer is sound (the theorem about
   the table), and its answer is [The_other_side] (the premise of the
   case). Nothing is asked of the set that the step returns. *)
Lemma other_side_lhs_unknown_step
    (machine_width : Target_system.Machine_width.t) (value : Num.t -> Z)
    (compatible : Num.t -> Prop) :
  zero_is_0 machine_width value compatible ->
  one_is_1 machine_width value compatible ->
  minus_one_is_m1 machine_width value compatible ->
  equal_is_equality value compatible ->
  forall (nums : Num.Set_.t) (known : list Num.t),
    fold_visits Num.t Num.Set_.t (@Num.Set_.fold) nums known ->
    (forall c : Num.t, In c known -> compatible c) ->
    forall (denv : DE.t) (op : P.binary_int_arith_op) (other_side : Simple.t)
      (check : Possible_result.Set_.t -> M SPR.t) (unknown : unit -> M SPR.t),
      (forall c : Num.t,
         In c known ->
         if_returns (Tagged.op_lhs_unknown machine_width op c)
           (fun a =>
              a = SimplifyPort.Simplify_binary_primitive.The_other_side)) ->
      if_returns
        (Locals.only_one_side_known denv check unknown Num.t Num.Set_.t
           (fun i => Tagged.op_lhs_unknown machine_width op i)
           nums
           (@Num.Set_.fold (option Possible_result.Set_.t))
           other_side)
        (fun _ =>
           forall c : Num.t,
             In c known ->
             forall j : Z,
               in_range tagged_width j = true ->
               eval_int_arith tagged_width (int_arith_op_of_port op) j
                 (value c)
               = Some j).
Proof.
  intros Hzero Hone Hminus_one Hequal nums known Hfold Hknown denv op
    other_side check unknown Hlines.
  pose (other := fun c : Num.t =>
          forall j : Z,
            in_range tagged_width j = true ->
            eval_int_arith tagged_width (int_arith_op_of_port op) j (value c)
            = Some j).
  unfold Locals.only_one_side_known.
  apply (if_returns_bind _ _
           (fun possible_results =>
              exists seen : list Num.t,
                Permutation seen known
                /\ other_side_inv other seen possible_results)).
  - (* The fold. *)
    refine (Hfold _ _ _ (other_side_inv other) _ _).
    + split; [discriminate | intros c Hc; destruct Hc].
    + intros c seen possible_results Hc [Hsome Hseen].
      destruct possible_results as [s | ]; [ | destruct (Hsome eq_refl)].
      cbv beta iota.
      eapply if_returns_bind.
      { exact (if_returns_both _ _ _
                 (pure_if_returns_if_returns _ _
                    (op_lhs_unknown_sound machine_width value compatible
                       Hzero Hone Hminus_one Hequal op c (Hknown c Hc)))
                 (Hlines c Hc)). }
      intros a [Ha ->]. unfold answer_is_sound in Ha. cbv beta iota.
      apply if_returns_bind_any. intro s'. apply if_returns_ret.
      split; [discriminate | ].
      intros c' [<- | Hc'] j Hj; [exact (Ha j Hj) | exact (Hseen c' Hc' j Hj)].
  - (* After the fold: whatever is returned. *)
    intros possible_results (seen & Hperm & Hinv).
    destruct Hinv as [_ Hseen].
    apply if_returns_any. intros _ c Hc.
    exact (Hseen c (Permutation_in c (Permutation_sym Hperm) Hc)).
Qed.

(* The same with the table [op_rhs_unknown]: the known number is on the
   left. *)
Lemma other_side_rhs_unknown_step
    (machine_width : Target_system.Machine_width.t) (value : Num.t -> Z)
    (compatible : Num.t -> Prop) :
  zero_is_0 machine_width value compatible ->
  one_is_1 machine_width value compatible ->
  minus_one_is_m1 machine_width value compatible ->
  equal_is_equality value compatible ->
  forall (nums : Num.Set_.t) (known : list Num.t),
    fold_visits Num.t Num.Set_.t (@Num.Set_.fold) nums known ->
    (forall c : Num.t, In c known -> compatible c) ->
    forall (denv : DE.t) (op : P.binary_int_arith_op) (other_side : Simple.t)
      (check : Possible_result.Set_.t -> M SPR.t) (unknown : unit -> M SPR.t),
      (forall c : Num.t,
         In c known ->
         if_returns (Tagged.op_rhs_unknown machine_width op c)
           (fun a =>
              a = SimplifyPort.Simplify_binary_primitive.The_other_side)) ->
      if_returns
        (Locals.only_one_side_known denv check unknown Num.t Num.Set_.t
           (fun i => Tagged.op_rhs_unknown machine_width op i)
           nums
           (@Num.Set_.fold (option Possible_result.Set_.t))
           other_side)
        (fun _ =>
           forall c : Num.t,
             In c known ->
             forall j : Z,
               in_range tagged_width j = true ->
               eval_int_arith tagged_width (int_arith_op_of_port op)
                 (value c) j
               = Some j).
Proof.
  intros Hzero Hone Hminus_one Hequal nums known Hfold Hknown denv op
    other_side check unknown Hlines.
  pose (other := fun c : Num.t =>
          forall j : Z,
            in_range tagged_width j = true ->
            eval_int_arith tagged_width (int_arith_op_of_port op) (value c) j
            = Some j).
  unfold Locals.only_one_side_known.
  apply (if_returns_bind _ _
           (fun possible_results =>
              exists seen : list Num.t,
                Permutation seen known
                /\ other_side_inv other seen possible_results)).
  - (* The fold. *)
    refine (Hfold _ _ _ (other_side_inv other) _ _).
    + split; [discriminate | intros c Hc; destruct Hc].
    + intros c seen possible_results Hc [Hsome Hseen].
      destruct possible_results as [s | ]; [ | destruct (Hsome eq_refl)].
      cbv beta iota.
      eapply if_returns_bind.
      { exact (if_returns_both _ _ _
                 (pure_if_returns_if_returns _ _
                    (op_rhs_unknown_sound machine_width value compatible
                       Hzero Hone Hminus_one Hequal op c (Hknown c Hc)))
                 (Hlines c Hc)). }
      intros a [Ha ->]. unfold answer_is_sound in Ha. cbv beta iota.
      apply if_returns_bind_any. intro s'. apply if_returns_ret.
      split; [discriminate | ].
      intros c' [<- | Hc'] j Hj; [exact (Ha j Hj) | exact (Hseen c' Hc' j Hj)].
  - (* After the fold: whatever is returned. *)
    intros possible_results (seen & Hperm & Hinv).
    destruct Hinv as [_ Hseen].
    apply if_returns_any. intros _ c Hc.
    exact (Hseen c (Permutation_in c (Permutation_sym Hperm) Hc)).
Qed.

(* ======================================================================== *)
(* 1. The right argument has known numbers, the left is not known           *)
(* ======================================================================== *)

Theorem term_other_side_right_known : term_other_side_right_known_statement.
Proof.
  intros numbering env_reads type_reads n machine_width value compatible
    Hzero Hone Hminus_one Hequal nums known Hfold Hknown Hcovers op dacc
    original_term dbg arg1 arg1_ty arg2 arg2_ty result_var denv te Hdenv Hte
    Hlhs Hrhs Hwidth Hlines tenv ty1_m ty2_m Henv Hty1 Hty2 arg1_m arg2_m
    Hat1 Hat2 Htwf.
  (* The coverage, on a run of [simplify] that returns. *)
  assert (Hcoverage :
    if_returns
      (SimplifyPort.Simplify_binary_primitive
         .Binary_int_arith_tagged_immediate.simplify op dacc original_term
         dbg arg1 arg1_ty arg2 arg2_ty result_var)
      (fun _ =>
         forall i : Z,
           possible_tagged_immediate tenv ty2_m i ->
           exists c : Num.t, In c known /\ value c = i)).
  { rewrite (simplify_is_its_named_locals op dacc original_term dbg arg1
               arg1_ty arg2 arg2_ty result_var).
    unfold Locals.simplify_with_named_locals.
    apply (if_returns_bind_value _ _ denv); [exact Hdenv | ].
    apply (if_returns_bind_value _ _ te); [exact Hte | ].
    (* The prover of the left argument: whatever it answers. *)
    apply if_returns_bind_any. intros proof1.
    (* The prover of the right argument: its answer, and the clause. *)
    eapply if_returns_bind.
    - exact (if_returns_both _ _ _ Hrhs
               (Hcovers te arg2_ty tenv ty2_m Henv Hty2)).
    - intros answer [Hanswer Hc]. apply if_returns_any. intros _.
      exact (Hc Hanswer). }
  (* For every number of [known], the numeric property that the invariant
     of the fold gives on a run of [simplify] that returns. It is no
     trace of calls of the table. *)
  assert (Hother :
    if_returns
      (SimplifyPort.Simplify_binary_primitive
         .Binary_int_arith_tagged_immediate.simplify op dacc original_term
         dbg arg1 arg1_ty arg2 arg2_ty result_var)
      (fun _ =>
         forall c : Num.t,
           In c known ->
           forall j : Z,
             in_range tagged_width j = true ->
             eval_int_arith tagged_width (int_arith_op_of_port op) j
               (value c)
             = Some j)).
  { rewrite (simplify_is_its_named_locals op dacc original_term dbg arg1
               arg1_ty arg2 arg2_ty result_var).
    unfold Locals.simplify_with_named_locals.
    (* The four calls that choose the case. *)
    apply (if_returns_bind_value _ _ denv); [exact Hdenv | ].
    apply (if_returns_bind_value _ _ te); [exact Hte | ].
    apply (if_returns_bind_value _ _ T.Need_meet); [exact Hlhs | ].
    apply (if_returns_bind_value _ _ (T.Known_result nums)); [exact Hrhs | ].
    cbv zeta beta iota.
    (* [N.ok_to_evaluate] is ported, and answers yes. *)
    apply (if_returns_bind_value _ _ true);
      [apply if_returns_ret; reflexivity | ].
    cbv beta iota. unfold seq.
    (* The assertion that the set is not empty: whatever it does. *)
    apply if_returns_bind_any. intros _.
    apply (if_returns_bind_value _ _ machine_width); [exact Hwidth | ].
    (* The step. *)
    exact (other_side_lhs_unknown_step machine_width value compatible Hzero
             Hone Hminus_one Hequal nums known Hfold Hknown denv op arg1 _ _
             Hlines). }
  (* Both on one run, and the model's theorem. *)
  eapply if_returns_weaken.
  - exact (if_returns_both _ _ _ Hother Hcoverage).
  - intros r [Hl Hc].
    apply (model_first_argument tenv op arg1_m arg2_m ty1_m ty2_m Hat1 Hat2
             Htwf).
    intros i1 i2 [Hrange _] Hi2 r' Hr'.
    destruct (Hc i2 Hi2) as (c & Hin & <-).
    specialize (Hl c Hin i1 Hrange). congruence.
Qed.

(* ======================================================================== *)
(* 2. The left argument has known numbers, the right is not known           *)
(* ======================================================================== *)

Theorem term_other_side_left_known : term_other_side_left_known_statement.
Proof.
  intros numbering env_reads type_reads n machine_width value compatible
    Hzero Hone Hminus_one Hequal nums known Hfold Hknown Hcovers op dacc
    original_term dbg arg1 arg1_ty arg2 arg2_ty result_var denv te Hdenv Hte
    Hlhs Hrhs Hwidth Hlines tenv ty1_m ty2_m Henv Hty1 Hty2 arg1_m arg2_m
    Hat1 Hat2 Htwf.
  (* The coverage, on a run of [simplify] that returns. *)
  assert (Hcoverage :
    if_returns
      (SimplifyPort.Simplify_binary_primitive
         .Binary_int_arith_tagged_immediate.simplify op dacc original_term
         dbg arg1 arg1_ty arg2 arg2_ty result_var)
      (fun _ =>
         forall i : Z,
           possible_tagged_immediate tenv ty1_m i ->
           exists c : Num.t, In c known /\ value c = i)).
  { rewrite (simplify_is_its_named_locals op dacc original_term dbg arg1
               arg1_ty arg2 arg2_ty result_var).
    unfold Locals.simplify_with_named_locals.
    apply (if_returns_bind_value _ _ denv); [exact Hdenv | ].
    apply (if_returns_bind_value _ _ te); [exact Hte | ].
    (* The prover of the left argument: its answer, and the clause. *)
    eapply if_returns_bind.
    - exact (if_returns_both _ _ _ Hlhs
               (Hcovers te arg1_ty tenv ty1_m Henv Hty1)).
    - intros answer [Hanswer Hc]. apply if_returns_any. intros _.
      exact (Hc Hanswer). }
  (* For every number of [known], the numeric property that the invariant
     of the fold gives on a run of [simplify] that returns. It is no
     trace of calls of the table. *)
  assert (Hother :
    if_returns
      (SimplifyPort.Simplify_binary_primitive
         .Binary_int_arith_tagged_immediate.simplify op dacc original_term
         dbg arg1 arg1_ty arg2 arg2_ty result_var)
      (fun _ =>
         forall c : Num.t,
           In c known ->
           forall j : Z,
             in_range tagged_width j = true ->
             eval_int_arith tagged_width (int_arith_op_of_port op)
               (value c) j
             = Some j)).
  { rewrite (simplify_is_its_named_locals op dacc original_term dbg arg1
               arg1_ty arg2 arg2_ty result_var).
    unfold Locals.simplify_with_named_locals.
    (* The four calls that choose the case. *)
    apply (if_returns_bind_value _ _ denv); [exact Hdenv | ].
    apply (if_returns_bind_value _ _ te); [exact Hte | ].
    apply (if_returns_bind_value _ _ (T.Known_result nums)); [exact Hlhs | ].
    apply (if_returns_bind_value _ _ T.Need_meet); [exact Hrhs | ].
    cbv zeta beta iota.
    (* [N.ok_to_evaluate] is ported, and answers yes. *)
    apply (if_returns_bind_value _ _ true);
      [apply if_returns_ret; reflexivity | ].
    cbv beta iota. unfold seq.
    (* The assertion that the set is not empty: whatever it does. *)
    apply if_returns_bind_any. intros _.
    apply (if_returns_bind_value _ _ machine_width); [exact Hwidth | ].
    (* The step. *)
    exact (other_side_rhs_unknown_step machine_width value compatible Hzero
             Hone Hminus_one Hequal nums known Hfold Hknown denv op arg2 _ _
             Hlines). }
  (* Both on one run, and the model's theorem. *)
  eapply if_returns_weaken.
  - exact (if_returns_both _ _ _ Hother Hcoverage).
  - intros r [Hl Hc].
    apply (model_second_argument tenv op arg1_m arg2_m ty1_m ty2_m Hat1 Hat2
             Htwf).
    intros i1 i2 Hi1 [Hrange _] r' Hr'.
    destruct (Hc i1 Hi1) as (c & Hin & <-).
    specialize (Hl c Hin i2 Hrange). congruence.
Qed.
