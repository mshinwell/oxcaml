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


(* Proofs of the statements of FlambdaPortIntArithExactlyResultSpec.v.
   Nothing here needs review but that each theorem has the statement of
   its name. This file follows no file of the compiler.

   Nothing is assumed in this file. The contracts, the claims, the rule
   of the fold, the clause, the law and the premises of the case are
   premises of the theorems, as the statements have them: they are not
   theorems, and a list of what a theorem rests on does not show them. *)

From Stdlib Require Import ZArith Bool List Permutation.
From OxCamlFlambda2 Require FlambdaModel FlambdaKindModel.
From OxCamlFlambda2Types Require Import FlambdaSimplifyArithSpec.
From OxCamlFlambda2Types Require FlambdaTypeGrammar FlambdaTypingEnv
  FlambdaTypingEnvInvariantSpec FlambdaTypingEnvRefinementSpec
  FlambdaSimplifyPrimitivesSpec.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Simplify_binary_primitive.
From SimplifyPort.contracts Require List.
From SimplifyPort.decl Require Bound_var Debuginfo Downwards_acc
  Downwards_env Flambda Flambda2_types Flambda_kind Flambda_primitive
  Number_adjuncts Simple Simplify_primitive_result Target_system.
From SimplifyPortAgainstModel Require Import FlambdaPortIntArithTableSpec
  FlambdaPortIntArithInvalidSpec FlambdaPortIntArithInvalidProofs
  FlambdaPortIntArithInvalidTermSpec FlambdaPortIntArithInvalidTermProofs
  FlambdaPortIntArithOtherSideResultSpec FlambdaPortIntArithExactlySpec
  FlambdaPortIntArithExactlyProofs FlambdaPortIntArithExactlyKernelSpec
  FlambdaPortIntArithExactlyKernelProofs
  FlambdaPortIntArithExactlyResultSpec.
Import ListNotations.

Local Open Scope Z_scope.

(* ======================================================================== *)
(* 1 and 2. The fold of one number, and [simplify]                          *)
(* ======================================================================== *)

(* THE INVARIANT OF THE FOLD, by the length of the list seen: nothing
   seen, the empty set; one number seen, the set of the one element
   [Exactly e] for a number [e] that has the property; more, nothing is
   said. *)
Definition one_exactly_inv (number_has : Num.t -> Prop) (seen : list Num.t)
    (possible_results : option Possible_result.Set_.t) : Prop :=
  match seen with
  | [] => possible_results = Some Possible_result.Set_.empty
  | [_] =>
    exists e : Num.t,
      number_has e /\ possible_results = Some [Possible_result.Exactly e]
  | _ :: _ :: _ => True
  end.

(* The port's [simplify_only_one_side_known] at the tagged immediates,
   with ANY table of which the call on [c], if it returns, returns
   [Exactly e] for a number [e] that has the property, with ANY check
   that, on the set of the one element [Exactly e], if it returns,
   returns the term of a simple that [num_simple] relates to [e], and
   with any function in the place of [result_unknown]: if it returns,
   the result is the term of a simple that [num_simple] relates to a
   number that has the property. The rule of the fold for the list of
   [c] gives, of a fold that returns, the invariant at a list that is
   [c] in some order: the list of [c]. So the fold returned the set of
   one element [Exactly e], and the premise on the check applies. The
   rule does not say that the step was called. NO FUNCTION OF THE
   PORT'S TEXT IS WRITTEN HERE: the table and the check are variables,
   and the theorems below give the lemma those of the port's
   [simplify], which Rocq takes from the goal. *)
Lemma one_exactly_step (num_simple : Num.t -> Simple.t -> Prop)
    (number_has : Num.t -> Prop) (nums : Num.Set_.t) (c : Num.t)
    (table :
       Num.t ->
       M (SimplifyPort.Simplify_binary_primitive
            .binary_arith_outcome_for_one_side_only Num.t))
    (check : Possible_result.Set_.t -> M SPR.t) :
  fold_visits Num.t Num.Set_.t (@Num.Set_.fold) nums [c] ->
  (forall e : Num.t,
     if_returns (check [Possible_result.Exactly e])
       (fun r : SPR.t =>
          exists s : Simple.t, num_simple e s /\ is_simple_result s r)) ->
  forall (denv : DE.t) (unknown : unit -> M SPR.t) (other_side : Simple.t),
    if_returns (table c)
      (fun a =>
         exists e : Num.t,
           a = SimplifyPort.Simplify_binary_primitive.Exactly e
           /\ number_has e) ->
    if_returns
      (Tagged_arith.simplify_only_one_side_known (num := Num.t)
         (nums_t := Num.Set_.t) denv unknown check table nums
         (@Num.Set_.fold _)
         other_side)
      (fun r : SPR.t =>
         exists (e : Num.t) (s : Simple.t),
           number_has e /\ num_simple e s /\ is_simple_result s r).
Proof.
  intros Hfold Hcheck denv unknown other_side Hline.
  unfold Tagged_arith.simplify_only_one_side_known.
  apply (if_returns_bind _ _
           (fun possible_results =>
              exists seen : list Num.t,
                Permutation seen [c]
                /\ one_exactly_inv number_has seen possible_results)).
  - (* The fold. *)
    refine (Hfold _ _ _ (one_exactly_inv number_has) _ _).
    + reflexivity.
    + intros c' seen possible_results Hc' Hinv.
      destruct Hc' as [<- | []].
      destruct seen as [ | x [ | y rest]].
      * (* Nothing seen: the empty set, and the table's answer. *)
        cbn in Hinv. subst possible_results. cbv beta iota.
        apply (if_returns_bind _ _
                 (fun a =>
                    exists e : Num.t,
                      a = SimplifyPort.Simplify_binary_primitive.Exactly e
                      /\ number_has e));
          [exact Hline | ].
        intros a (e & -> & He). cbv beta iota.
        cbn [Possible_result.Set_.add Possible_result.Set_.empty].
        apply (if_returns_bind_value _ _ [Possible_result.Exactly e]);
          [apply if_returns_ret; reflexivity | ].
        cbv beta.
        apply if_returns_ret. exists e. split; [exact He | reflexivity].
      * (* One seen: two now, and nothing is said. *)
        apply if_returns_any. intro a. exact I.
      * apply if_returns_any. intro a. exact I.
  - (* After the fold: the list seen is the list of [c]. *)
    intros possible_results (seen & Hperm & Hinv).
    apply Permutation_sym in Hperm.
    apply Permutation_length_1_inv in Hperm. subst seen.
    cbn in Hinv. destruct Hinv as (e & He & ->). cbv beta iota.
    eapply if_returns_weaken.
    + exact (Hcheck e).
    + intros r (s & Hs & Hr). exists e, s.
      split; [exact He | split; [exact Hs | exact Hr]].
Qed.

Theorem gives_exactly_right_known : gives_exactly_right_known_statement.
Proof.
  intros num_simple Hlength Hfilter Hcreate_simple Hcreate Hset Hterm
    Hconst machine_width nums c Hfold op dacc original_term dbg arg1
    arg1_ty arg2 arg2_ty result_var denv te number_has Hdenv Hte Hlhs Hrhs
    Hwidth Hline.
  (* The port's [simplify], which calls the step. *)
  unfold Tagged_arith.simplify.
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
  (* The step: the table and the check are those of the goal. *)
  refine (one_exactly_step num_simple number_has nums c _ _ Hfold _ denv _
            arg1 Hline).
  (* The check on the set of one number: the kernel. *)
  intro e.
  exact (check_of_one_number num_simple Hlength Hfilter Hcreate_simple
           Hcreate Hset Hterm Hconst op dacc original_term dbg result_var
           denv _ _ e).
Qed.

Theorem gives_exactly_left_known : gives_exactly_left_known_statement.
Proof.
  intros num_simple Hlength Hfilter Hcreate_simple Hcreate Hset Hterm
    Hconst machine_width nums c Hfold op dacc original_term dbg arg1
    arg1_ty arg2 arg2_ty result_var denv te number_has Hdenv Hte Hlhs Hrhs
    Hwidth Hline.
  (* The port's [simplify], which calls the step. *)
  unfold Tagged_arith.simplify.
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
  (* The step: the table and the check are those of the goal. *)
  refine (one_exactly_step num_simple number_has nums c _ _ Hfold _ denv _
            arg2 Hline).
  (* The check on the set of one number: the kernel. *)
  intro e.
  exact (check_of_one_number num_simple Hlength Hfilter Hcreate_simple
           Hcreate Hset Hterm Hconst op dacc original_term dbg result_var
           denv _ _ e).
Qed.

(* ======================================================================== *)
(* 3 and 4. Both together                                                   *)
(* ======================================================================== *)

(* The two halves on one run of [simplify]: 1 of this file at the
   property [fun e => value e = result], and the first theorem of
   FlambdaPortIntArithExactlyProofs.v at the list of the one number [c].
   The law is used once: at the number and the simple of 1. *)
Theorem both_exactly_right_known : both_exactly_right_known_statement.
Proof.
  intros num_simple Hlength Hfilter Hcreate_simple Hcreate Hset Hterm
    Hconst numbering env_reads type_reads simple_reads n machine_width
    value compatible Hzero Hone Hminus_one Hequal Hlaw nums c Hfold
    Hcompatible Hcovers op dacc original_term dbg arg1 arg1_ty arg2
    arg2_ty result_var denv te result Hdenv Hte Hlhs Hrhs Hwidth Hline
    tenv ty1_m ty2_m Henv Hty1 Hty2 arg1_m arg2_m Hat1 Hat2 Htwf.
  apply (if_returns_both _
           (fun r : SPR.t =>
              exists s : Simple.t,
                is_simple_result s r
                /\ simple_reads n s
                     (FlambdaModel.Const
                        (FlambdaModel.Tagged_immediate result)))
           (fun _ => model_let_is_the_constant tenv op arg1_m arg2_m result)).
  - eapply if_returns_weaken.
    + exact (gives_exactly_right_known num_simple Hlength Hfilter
               Hcreate_simple Hcreate Hset Hterm Hconst machine_width nums
               c Hfold op dacc original_term dbg arg1 arg1_ty arg2 arg2_ty
               result_var denv te (fun e => value e = result) Hdenv Hte
               Hlhs Hrhs Hwidth Hline).
    + intros r (e & s & He & Hs & Hr). exists s.
      split; [exact Hr | ].
      cbv beta in He. rewrite <- He. exact (Hlaw e s Hs).
  - refine (term_exactly_right_known numbering env_reads type_reads n
              machine_width value compatible Hzero Hone Hminus_one Hequal
              nums [c] Hfold _ Hcovers op dacc original_term dbg arg1
              arg1_ty arg2 arg2_ty result_var denv te result Hdenv Hte Hlhs
              Hrhs Hwidth _ tenv ty1_m ty2_m Henv Hty1 Hty2 arg1_m arg2_m
              Hat1 Hat2 Htwf).
    + intros c' [<- | []]. exact Hcompatible.
    + intros c' [<- | []]. exact Hline.
Qed.

Theorem both_exactly_left_known : both_exactly_left_known_statement.
Proof.
  intros num_simple Hlength Hfilter Hcreate_simple Hcreate Hset Hterm
    Hconst numbering env_reads type_reads simple_reads n machine_width
    value compatible Hzero Hone Hminus_one Hequal Hlaw nums c Hfold
    Hcompatible Hcovers op dacc original_term dbg arg1 arg1_ty arg2
    arg2_ty result_var denv te result Hdenv Hte Hlhs Hrhs Hwidth Hline
    tenv ty1_m ty2_m Henv Hty1 Hty2 arg1_m arg2_m Hat1 Hat2 Htwf.
  apply (if_returns_both _
           (fun r : SPR.t =>
              exists s : Simple.t,
                is_simple_result s r
                /\ simple_reads n s
                     (FlambdaModel.Const
                        (FlambdaModel.Tagged_immediate result)))
           (fun _ => model_let_is_the_constant tenv op arg1_m arg2_m result)).
  - eapply if_returns_weaken.
    + exact (gives_exactly_left_known num_simple Hlength Hfilter
               Hcreate_simple Hcreate Hset Hterm Hconst machine_width nums
               c Hfold op dacc original_term dbg arg1 arg1_ty arg2 arg2_ty
               result_var denv te (fun e => value e = result) Hdenv Hte
               Hlhs Hrhs Hwidth Hline).
    + intros r (e & s & He & Hs & Hr). exists s.
      split; [exact Hr | ].
      cbv beta in He. rewrite <- He. exact (Hlaw e s Hs).
  - refine (term_exactly_left_known numbering env_reads type_reads n
              machine_width value compatible Hzero Hone Hminus_one Hequal
              nums [c] Hfold _ Hcovers op dacc original_term dbg arg1
              arg1_ty arg2 arg2_ty result_var denv te result Hdenv Hte Hlhs
              Hrhs Hwidth _ tenv ty1_m ty2_m Henv Hty1 Hty2 arg1_m arg2_m
              Hat1 Hat2 Htwf).
    + intros c' [<- | []]. exact Hcompatible.
    + intros c' [<- | []]. exact Hline.
Qed.
