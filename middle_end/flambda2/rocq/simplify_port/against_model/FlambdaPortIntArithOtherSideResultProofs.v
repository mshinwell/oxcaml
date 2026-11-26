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


(* Proofs of the statements of FlambdaPortIntArithOtherSideResultSpec.v.
   Nothing here needs review but that each theorem has the statement of
   its name. This file follows no file of the compiler.

   Nothing is assumed in this file. The four claims, the contracts, the
   clause and the premises of the case are premises of the theorems, as
   the statements have them: they are not theorems, and a list of what a
   theorem rests on does not show them. *)

From Stdlib Require Import ZArith Bool List Permutation.
From OxCamlFlambda2 Require FlambdaModel FlambdaKindModel.
From OxCamlFlambda2Types Require Import FlambdaSimplifyArithSpec.
From OxCamlFlambda2Types Require FlambdaTypeGrammar FlambdaTypingEnv
  FlambdaTypingEnvInvariantSpec FlambdaTypingEnvRefinementSpec
  FlambdaSimplifyPrimitivesSpec.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Simplify_binary_primitive
  SimplifyPort.Simplify_primitive_result SimplifyPort.Simplified_named.
From SimplifyPort.decl Require Bound_var Debuginfo Downwards_acc
  Downwards_env Flambda Flambda2_types Flambda_kind Flambda_primitive List
  Number_adjuncts Or_invalid Simple Simplified_named
  Simplify_primitive_result Target_system.
From SimplifyPortAgainstModel Require Import FlambdaPortIntArithTableSpec
  FlambdaPortIntArithInvalidSpec FlambdaPortIntArithInvalidProofs
  FlambdaPortIntArithInvalidTermSpec FlambdaPortIntArithInvalidTermProofs
  FlambdaPortIntArithOtherSideSpec FlambdaPortIntArithOtherSideProofs
  FlambdaPortIntArithOtherSideResultSpec.
Import ListNotations.

Local Open Scope Z_scope.

(* ======================================================================== *)
(* 1. The kernel: the set of the one element [Simple s]                     *)
(* ======================================================================== *)

(* The port's definition on the list of the one element, call by call.
   What the port's own functions on its list return, Rocq computes. The
   four claims are used where the declared functions are called: the
   filter, the two lengths, and the two makers at the end. *)
Theorem check_of_one_simple : check_of_one_simple_statement.
Proof.
  intros Hcreate_simple Hcreate Hfilter Hlength op dacc original_term dbg
    result_var denv kind result_invalid s.
  unfold Tagged_arith.simplify_check_possible_results.
  (* The set is not empty. *)
  cbn [Possible_result.Set_.is_empty].
  apply (if_returns_bind_value _ _ false);
    [apply if_returns_ret; reflexivity | ].
  cbv beta iota.
  (* The first term: whatever it is. *)
  apply if_returns_bind_any. intro named1.
  (* The type and the simple: the simple is [Some s]. *)
  apply (if_returns_bind _ _
           (fun p : T.t * option Simple.t => snd p = Some s)).
  - (* The numbers of the set: none. *)
    apply (if_returns_bind _ _ (fun is_ : list Num.t => is_ = [])).
    + cbn [Possible_result.Set_.elements].
      apply (if_returns_bind_value _ _ [Possible_result.Simple s]);
        [apply if_returns_ret; reflexivity | ].
      cbv beta.
      apply Hfilter. intros a [<- | []]. reflexivity.
    + intros is_ ->.
      (* The two lengths: 1 and 0. *)
      cbn [Possible_result.Set_.cardinal].
      apply (if_returns_bind_value _ _ 1);
        [exact (Hlength _ [Possible_result.Simple s]) | ].
      cbv beta.
      apply (if_returns_bind_value _ _ 0);
        [exact (Hlength Num.t []) | ].
      cbv beta.
      change (0 =? 1) with false. cbv beta iota.
      (* The one element again. *)
      cbn [Possible_result.Set_.get_singleton].
      apply (if_returns_bind_value _ _ (Some (Possible_result.Simple s)));
        [apply if_returns_ret; reflexivity | ].
      cbv beta iota.
      apply if_returns_bind_any. intro ty.
      apply if_returns_ret. reflexivity.
  - intros [ty simple_opt] Hsimple. cbn in Hsimple. subst simple_opt.
    cbv beta iota.
    (* The type of the result variable: whatever comes back. *)
    apply if_returns_bind_any. intro dacc'.
    (* The two makers. *)
    eapply if_returns_bind; [exact (Hcreate_simple s) | ].
    intros named2 ->.
    exact (Hcreate s false dacc').
Qed.

(* ======================================================================== *)
(* 2 and 3. The fold of one number, and [simplify]                          *)
(* ======================================================================== *)

(* THE INVARIANT OF THE FOLD, by the length of the list seen: nothing
   seen, the empty set; one number seen, the set of the one element
   [Simple other_side]; more, nothing is said. *)
Definition one_other_side_inv (other_side : Simple.t) (seen : list Num.t)
    (possible_results : option Possible_result.Set_.t) : Prop :=
  match seen with
  | [] => possible_results = Some Possible_result.Set_.empty
  | [_] => possible_results = Some [Possible_result.Simple other_side]
  | _ :: _ :: _ => True
  end.

(* The port's [simplify_only_one_side_known] at the tagged immediates,
   with any table of which the call on [c], if it returns, returns
   [The_other_side], with the port's check of the possible results in
   its place, and any function in the place of [result_unknown]: if it
   returns, the result is the term of [other_side]. The rule of the fold
   for the list of [c] gives, of a fold that returns, the invariant at a
   list that is [c] in some order: the list of [c]. So the fold returned
   the set of the one element, and the kernel applies. The rule does
   not say that the step was called. *)
Lemma one_other_side_step (nums : Num.Set_.t) (c : Num.t)
    (table :
       Num.t ->
       M (SimplifyPort.Simplify_binary_primitive
            .binary_arith_outcome_for_one_side_only Num.t)) :
  create_simple_is_simple ->
  create_of_simple_is_simple ->
  filter_map_of_none ->
  length_is_length ->
  fold_visits Num.t Num.Set_.t (@Num.Set_.fold) nums [c] ->
  forall (op : P.binary_int_arith_op) (dacc : DA.t)
    (original_term : Named.t) (dbg : Debuginfo.t)
    (result_var : Bound_var.t) (denv : DE.t) (kind : K.t)
    (result_invalid unknown : unit -> M SPR.t) (other_side : Simple.t),
    if_returns (table c)
      (fun a => a = SimplifyPort.Simplify_binary_primitive.The_other_side) ->
    if_returns
      (Tagged_arith.simplify_only_one_side_known (num := Num.t)
         (nums_t := Num.Set_.t) denv unknown
         (fun possible_results : Possible_result.Set_.t =>
            Tagged_arith.simplify_check_possible_results op dacc
              original_term dbg result_var denv kind result_invalid
              possible_results)
         table nums
         (@Num.Set_.fold (option Possible_result.Set_.t))
         other_side)
      (is_simple_result other_side).
Proof.
  intros Hcreate_simple Hcreate Hfilter Hlength Hfold op dacc original_term
    dbg result_var denv kind result_invalid unknown other_side Hline.
  unfold Tagged_arith.simplify_only_one_side_known.
  apply (if_returns_bind _ _
           (fun possible_results =>
              exists seen : list Num.t,
                Permutation seen [c]
                /\ one_other_side_inv other_side seen possible_results)).
  - (* The fold. *)
    refine (Hfold _ _ _ (one_other_side_inv other_side) _ _).
    + reflexivity.
    + intros c' seen possible_results Hc' Hinv.
      destruct Hc' as [<- | []].
      destruct seen as [ | x [ | y rest]].
      * (* Nothing seen: the empty set, and the table's answer. *)
        cbn in Hinv. subst possible_results. cbv beta iota.
        apply (if_returns_bind_value _ _
                 SimplifyPort.Simplify_binary_primitive.The_other_side);
          [exact Hline | ].
        cbv beta iota.
        cbn [Possible_result.Set_.add Possible_result.Set_.empty].
        apply (if_returns_bind_value _ _ [Possible_result.Simple other_side]);
          [apply if_returns_ret; reflexivity | ].
        cbv beta.
        apply if_returns_ret. reflexivity.
      * (* One seen: two now, and nothing is said. *)
        apply if_returns_any. intro a. exact I.
      * apply if_returns_any. intro a. exact I.
  - (* After the fold: the list seen is the list of [c]. *)
    intros possible_results (seen & Hperm & Hinv).
    apply Permutation_sym in Hperm.
    apply Permutation_length_1_inv in Hperm. subst seen.
    cbn in Hinv. subst possible_results. cbv beta iota.
    exact (check_of_one_simple Hcreate_simple Hcreate Hfilter Hlength op dacc
             original_term dbg result_var denv kind result_invalid
             other_side).
Qed.

Theorem gives_other_side_right_known : gives_other_side_right_known_statement.
Proof.
  intros Hcreate_simple Hcreate Hfilter Hlength machine_width nums c Hfold
    op dacc original_term dbg arg1 arg1_ty arg2 arg2_ty result_var denv te
    Hdenv Hte Hlhs Hrhs Hwidth Hline.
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
  (* The step. *)
  exact (one_other_side_step nums c _ Hcreate_simple Hcreate Hfilter Hlength
           Hfold op dacc original_term dbg result_var denv _ _ _ arg1 Hline).
Qed.

Theorem gives_other_side_left_known : gives_other_side_left_known_statement.
Proof.
  intros Hcreate_simple Hcreate Hfilter Hlength machine_width nums c Hfold
    op dacc original_term dbg arg1 arg1_ty arg2 arg2_ty result_var denv te
    Hdenv Hte Hlhs Hrhs Hwidth Hline.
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
  (* The step. *)
  exact (one_other_side_step nums c _ Hcreate_simple Hcreate Hfilter Hlength
           Hfold op dacc original_term dbg result_var denv _ _ _ arg2 Hline).
Qed.

(* ======================================================================== *)
(* 4 and 5. The ported texts of the two makers                              *)
(* ======================================================================== *)

(* The port's text of [create]: two declared calls of which nothing is
   needed, the declared [Simplified_named.create], and a record made of
   what it returns. *)
Theorem ported_create_keeps : ported_create_keeps_statement.
Proof.
  intros R named try_reify dacc Hnamed.
  unfold SimplifyPort.Simplify_primitive_result.create.
  apply if_returns_bind_any. intro machine_width.
  eapply if_returns_bind; [exact (Hnamed machine_width) | ].
  intros sn Hsn. apply if_returns_ret. cbn. exact Hsn.
Qed.

(* The port's text of [Simplified_named.create] on the named [Simple s]:
   two declared calls for the cost, of which nothing is needed, and the
   pair of [Simple s] and the cost; then the free names, and the
   record. *)
Theorem ported_named_of_simple : ported_named_of_simple_statement.
Proof.
  intros machine_width s.
  unfold SimplifyPort.Simplified_named.create.
  apply (if_returns_bind _ _
           (fun p => fst p = SimplifyPort.Simplified_named.Simple s)).
  - cbv beta iota.
    apply if_returns_bind_any. intro size.
    apply if_returns_bind_any. intro cost.
    apply if_returns_ret. reflexivity.
  - intros [simplified_named cost] Hpair. cbn in Hpair.
    subst simplified_named. cbv beta iota.
    apply if_returns_bind_any. intro free_names.
    apply if_returns_ret. reflexivity.
Qed.

(* ======================================================================== *)
(* 6 and 7. Both together                                                   *)
(* ======================================================================== *)

(* The two halves on one run of [simplify]: 2 of this file, and the
   first theorem of FlambdaPortIntArithOtherSideProofs.v at the list of
   the one number [c]. The two premises of [simple_reads] are not
   used. *)
Theorem both_other_side_right_known : both_other_side_right_known_statement.
Proof.
  intros Hcreate_simple Hcreate Hfilter Hlength numbering env_reads
    type_reads simple_reads n machine_width value compatible Hzero Hone
    Hminus_one Hequal nums c Hfold Hcompatible Hcovers op dacc original_term
    dbg arg1 arg1_ty arg2 arg2_ty result_var denv te Hdenv Hte Hlhs Hrhs
    Hwidth Hline tenv ty1_m ty2_m arg1_m arg2_m Henv Hty1 Hty2 Hsimple1
    Hsimple2 Hat1 Hat2 Htwf.
  apply (if_returns_both _ (is_simple_result arg1)
           (fun _ => model_let_is_its_first_argument tenv op arg1_m arg2_m)).
  - exact (gives_other_side_right_known Hcreate_simple Hcreate Hfilter
             Hlength machine_width nums c Hfold op dacc original_term dbg
             arg1 arg1_ty arg2 arg2_ty result_var denv te Hdenv Hte Hlhs
             Hrhs Hwidth Hline).
  - refine (term_other_side_right_known numbering env_reads type_reads n
              machine_width value compatible Hzero Hone Hminus_one Hequal
              nums [c] Hfold _ Hcovers op dacc original_term dbg arg1
              arg1_ty arg2 arg2_ty result_var denv te Hdenv Hte Hlhs Hrhs
              Hwidth _ tenv ty1_m ty2_m Henv Hty1 Hty2 arg1_m arg2_m Hat1
              Hat2 Htwf).
    + intros c' [<- | []]. exact Hcompatible.
    + intros c' [<- | []]. exact Hline.
Qed.

Theorem both_other_side_left_known : both_other_side_left_known_statement.
Proof.
  intros Hcreate_simple Hcreate Hfilter Hlength numbering env_reads
    type_reads simple_reads n machine_width value compatible Hzero Hone
    Hminus_one Hequal nums c Hfold Hcompatible Hcovers op dacc original_term
    dbg arg1 arg1_ty arg2 arg2_ty result_var denv te Hdenv Hte Hlhs Hrhs
    Hwidth Hline tenv ty1_m ty2_m arg1_m arg2_m Henv Hty1 Hty2 Hsimple1
    Hsimple2 Hat1 Hat2 Htwf.
  apply (if_returns_both _ (is_simple_result arg2)
           (fun _ => model_let_is_its_second_argument tenv op arg1_m arg2_m)).
  - exact (gives_other_side_left_known Hcreate_simple Hcreate Hfilter
             Hlength machine_width nums c Hfold op dacc original_term dbg
             arg1 arg1_ty arg2 arg2_ty result_var denv te Hdenv Hte Hlhs
             Hrhs Hwidth Hline).
  - refine (term_other_side_left_known numbering env_reads type_reads n
              machine_width value compatible Hzero Hone Hminus_one Hequal
              nums [c] Hfold _ Hcovers op dacc original_term dbg arg1
              arg1_ty arg2 arg2_ty result_var denv te Hdenv Hte Hlhs Hrhs
              Hwidth _ tenv ty1_m ty2_m Henv Hty1 Hty2 arg1_m arg2_m Hat1
              Hat2 Htwf).
    + intros c' [<- | []]. exact Hcompatible.
    + intros c' [<- | []]. exact Hline.
Qed.
