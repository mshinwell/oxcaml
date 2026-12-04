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


(* Proofs of the statement of FlambdaPortIntArithBothKnownSpec.v.
   Nothing here needs review but that the theorem has the statement of
   its name. This file follows no file of the compiler.

   Nothing is assumed in this file. The contracts, the claims, the rule
   of the fold and the premises of the case are premises of the
   theorem, as the statement has them: they are not theorems, and a
   list of what a theorem rests on does not show them. *)

From Stdlib Require Import ZArith Bool List Permutation.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Simplify_binary_primitive.
From SimplifyPort.contracts Require List.
From SimplifyPort.decl Require Bound_var Debuginfo Downwards_acc
  Downwards_env Flambda Flambda2_types Flambda_kind Flambda_primitive
  Number_adjuncts Simple Simplify_primitive_result Target_system.
From SimplifyPortAgainstModel Require Import FlambdaPortIntArithTableSpec
  FlambdaPortIntArithInvalidSpec FlambdaPortIntArithInvalidProofs
  FlambdaPortIntArithOtherSideResultSpec
  FlambdaPortIntArithExactlyKernelSpec
  FlambdaPortIntArithExactlyKernelProofs FlambdaPortIntArithBothKnownSpec.
Import ListNotations.

Local Open Scope Z_scope.

(* ======================================================================== *)
(* The fold of a set that has the rule for the list of one element          *)
(* ======================================================================== *)

(* THE INVARIANT, by the length of the list seen: nothing seen, the
   first accumulator; one element seen, an accumulator that has the
   property; more, nothing is said. *)
Definition one_element_inv {elt A : Type} (init : A) (has : A -> Prop)
    (seen : list elt) (a : A) : Prop :=
  match seen with
  | [] => a = init
  | [_] => has a
  | _ :: _ :: _ => True
  end.

(* Of ANY fold, ANY step and ANY first accumulator. If the fold has the
   rule for the list of the one element [c], and the step on [c] and
   the first accumulator, if it returns, returns an accumulator that
   has a property, then the fold, if it returns, returns an accumulator
   that has the property. The rule gives the invariant at a list that
   is [c] in some order: the list of [c]. The rule does not say that
   the step was called. NO FUNCTION OF THE PORT'S TEXT IS WRITTEN HERE:
   the theorem below gives the lemma the fold and the step of the
   port's [simplify], which Rocq takes from the goal. *)
Lemma fold_of_one_element (elt set : Type)
    (fold : forall A : Type, (elt -> A -> M A) -> set -> A -> M A)
    (nums : set) (c : elt) (A : Type) (f : elt -> A -> M A) (init : A)
    (has : A -> Prop) :
  fold_visits elt set fold nums [c] ->
  if_returns (f c init) has ->
  if_returns (fold A f nums init) has.
Proof.
  intros Hfold Hstep.
  apply (if_returns_weaken _
           (fun a =>
              exists seen : list elt,
                Permutation seen [c] /\ one_element_inv init has seen a)).
  - refine (Hfold A f init (one_element_inv init has) _ _).
    + reflexivity.
    + intros c' seen a Hc' Hinv.
      destruct Hc' as [<- | []].
      destruct seen as [ | x [ | y rest]].
      * (* Nothing seen: the step from the first accumulator. *)
        cbn in Hinv. subst a. exact Hstep.
      * (* One seen: two now, and nothing is said. *)
        apply if_returns_any. intro a'. exact I.
      * apply if_returns_any. intro a'. exact I.
  - (* After the fold: the list seen is the list of [c]. *)
    intros a (seen & Hperm & Hinv).
    apply Permutation_sym in Hperm.
    apply Permutation_length_1_inv in Hperm. subst seen.
    exact Hinv.
Qed.

(* ======================================================================== *)
(* The bound                                                                *)
(* ======================================================================== *)

(* An integer that is at most a bound is not more than it. *)
Lemma not_more_than (n bound : Z) : n <= bound -> (n >? bound) = false.
Proof. intro H. rewrite Z.gtb_ltb. apply Z.ltb_ge. exact H. Qed.

(* The kit's [or_else] of a boolean that is no and of a call that, if
   it returns, answers no: if it returns, it answers no. *)
Lemma or_else_answers_no (a : bool) (b : M bool) :
  a = false ->
  if_returns b (fun more => more = false) ->
  if_returns (or_else a b) (fun more => more = false).
Proof. intros Ha Hb. subst a. exact Hb. Qed.

(* ======================================================================== *)
(* 1. [simplify] where both arguments have one known number                 *)
(* ======================================================================== *)

Theorem gives_number_both_known : gives_number_both_known_statement.
Proof.
  intros num_simple Hlength Hfilter Hcreate_simple Hcreate Hset Hterm
    Hconst Hcross machine_width nums1 nums2 c1 c2 Hfold1 Hfold2 op dacc
    original_term dbg arg1 arg1_ty arg2 arg2_ty result_var denv te
    number_has Hdenv Hte Hlhs Hrhs Hcard1 Hcard2 Hwidth Hop.
  (* The port's [simplify]. *)
  unfold Tagged_arith.simplify.
  (* The four calls that choose the case. *)
  apply (if_returns_bind_value _ _ denv); [exact Hdenv | ].
  apply (if_returns_bind_value _ _ te); [exact Hte | ].
  apply (if_returns_bind_value _ _ (T.Known_result nums1)); [exact Hlhs | ].
  apply (if_returns_bind_value _ _ (T.Known_result nums2)); [exact Hrhs | ].
  cbv zeta beta iota.
  (* [N.ok_to_evaluate] is ported, and answers yes. *)
  apply (if_returns_bind_value _ _ true);
    [apply if_returns_ret; reflexivity | ].
  cbv beta iota. unfold seq.
  (* The two assertions that the sets are not empty: whatever they do. *)
  apply if_returns_bind_any. intros _.
  apply if_returns_bind_any. intros _.
  (* The bound: neither [cardinal] is more than it. *)
  apply (if_returns_bind _ _ (fun n => n <= 10)); [exact Hcard1 | ].
  intros n1 Hn1. cbv beta.
  apply (if_returns_bind_value _ _ false).
  { apply or_else_answers_no; [exact (not_more_than n1 10 Hn1) | ].
    apply (if_returns_bind _ _ (fun n => n <= 10)); [exact Hcard2 | ].
    intros n2 Hn2. cbv beta. apply if_returns_ret.
    exact (not_more_than n2 10 Hn2). }
  cbv beta iota.
  (* [cross_product]: the new claim, with the two rules of the fold. *)
  eapply if_returns_bind;
    [exact (Hcross nums1 nums2 c1 c2 Hfold1 Hfold2) | ].
  intros all_pairs Hpairs. cbv beta in Hpairs. cbv beta.
  (* The fold of the one pair, and then the check. *)
  apply (if_returns_bind _ _
           (fun possible_results =>
              exists e : Num.t,
                number_has e
                /\ possible_results = [Possible_result.Exactly e])).
  - (* The fold: its step on the pair, from the empty set. Rocq takes
       the step from the goal. *)
    refine (fold_of_one_element _ _ _ _ _ _ _ _ _ Hpairs _).
    cbv beta iota.
    apply (if_returns_bind_value _ _ machine_width); [exact Hwidth | ].
    cbv beta.
    apply (if_returns_bind _ _
             (fun a => exists e : Num.t, a = Some e /\ number_has e));
      [exact Hop | ].
    intros a (e & -> & He). cbv beta iota.
    cbn [Possible_result.Set_.add Possible_result.Set_.empty].
    apply if_returns_ret. exists e. split; [exact He | reflexivity].
  - (* The check on the set of one number: the kernel. *)
    intros possible_results (e & He & ->). cbv beta.
    eapply if_returns_weaken.
    + exact (check_of_one_number num_simple Hlength Hfilter Hcreate_simple
               Hcreate Hset Hterm Hconst op dacc original_term dbg
               result_var denv _ _ e).
    + intros r (s & Hs & Hr). exists e, s.
      split; [exact He | split; [exact Hs | exact Hr]].
Qed.
