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


(* Proofs of the statements of FlambdaPortIntArithTwoNumbersResultSpec.v.
   Nothing here needs review but that each theorem has the statement of
   its name. This file follows no file of the compiler.

   Nothing is assumed in this file. The contracts, the claims, the rule
   of the fold, the equation of the machine width, the clause, the law
   and the premises of the case are premises of the theorems, as the
   statements have them: they are not theorems, and a list of what a
   theorem rests on does not show them.

   Three theorems of the files before are used as they are:
   [gives_number_both_known] of FlambdaPortIntArithBothKnownProofs.v,
   and [model_let_of_two_numbers] and [op_answers_a_number] of
   FlambdaPortIntArithTwoNumbersProofs.v. *)

From Stdlib Require Import ZArith Bool List.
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
  FlambdaPortIntArithExactlyKernelSpec FlambdaPortIntArithExactlyResultSpec
  FlambdaPortIntArithBothKnownSpec FlambdaPortIntArithBothKnownProofs
  FlambdaPortIntArithTwoNumbersSpec FlambdaPortIntArithTwoNumbersProofs
  FlambdaPortIntArithTwoNumbersResultSpec.
Import ListNotations.

Local Open Scope Z_scope.

(* ======================================================================== *)
(* 1. Both together, where [op] answers a number                            *)
(* ======================================================================== *)

(* Three facts about one run of [simplify] that returns. The two covers:
   the first four calls of [simplify] are passed, each prover with its
   answer and the clause, and what follows them is whatever it is. The
   port's answer: the theorem of FlambdaPortIntArithBothKnownProofs.v
   at the property of the model's side, which the third theorem of
   FlambdaPortIntArithTwoNumbersProofs.v gives of a number that [op]
   returned. Then the property at the two covers is the model's
   refinement, and the law is used once, at the number and the simple
   of the port's answer. *)
Theorem both_of_two_numbers : both_of_two_numbers_statement.
Proof.
  intros num_simple Hlength Hfilter Hcreate_simple Hcreate Hset Hterm
    Hconst Hcross numbering env_reads type_reads simple_reads n
    machine_width value compatible Hsixty Hadd Hsub Hmul Hand Hor Hxor
    Hdiv Hmod Hudiv Humod Hlaw nums1 nums2 c1 c2 Hfold1 Hfold2 Hc1 Hc2
    Hcovers1 Hcovers2 op dacc original_term dbg arg1 arg1_ty arg2 arg2_ty
    result_var denv te Hdenv Hte Hlhs Hrhs Hcard1 Hcard2 Hwidth Hop tenv
    ty1_m ty2_m Henv Hty1 Hty2 arg1_m arg2_m Hat1 Hat2 Htwf.
  (* The two covers, on a run of [simplify] that returns. *)
  assert (Hcoverage :
    if_returns
      (SimplifyPort.Simplify_binary_primitive
         .Binary_int_arith_tagged_immediate.simplify op dacc original_term
         dbg arg1 arg1_ty arg2 arg2_ty result_var)
      (fun _ =>
         one_number_covers value tenv ty1_m c1
         /\ one_number_covers value tenv ty2_m c2)).
  { unfold Tagged_arith.simplify.
    apply (if_returns_bind_value _ _ denv); [exact Hdenv | ].
    apply (if_returns_bind_value _ _ te); [exact Hte | ].
    (* The prover of the left argument: its answer, and the clause. *)
    eapply if_returns_bind.
    { exact (if_returns_both _ _ _ Hlhs
               (Hcovers1 te arg1_ty tenv ty1_m Henv Hty1)). }
    intros answer1 [Hanswer1 Hk1].
    (* The prover of the right argument: the same. *)
    eapply if_returns_bind.
    { exact (if_returns_both _ _ _ Hrhs
               (Hcovers2 te arg2_ty tenv ty2_m Henv Hty2)). }
    intros answer2 [Hanswer2 Hk2].
    (* What follows the two provers: whatever it returns. *)
    apply if_returns_any. intros _. split.
    - intros i Hi. destruct (Hk1 Hanswer1 i Hi) as (c & [<- | []] & Hc).
      exact Hc.
    - intros i Hi. destruct (Hk2 Hanswer2 i Hi) as (c & [<- | []] & Hc).
      exact Hc. }
  (* The port's answer, at the property of the model's side. *)
  assert (Hnumber :
    if_returns
      (SimplifyPort.Simplify_binary_primitive
         .Binary_int_arith_tagged_immediate.simplify op dacc original_term
         dbg arg1 arg1_ty arg2 arg2_ty result_var)
      (fun r : SPR.t =>
         exists (e : Num.t) (s : Simple.t),
           model_let_is_the_number value op c1 c2 e
           /\ num_simple e s /\ is_simple_result s r)).
  { refine (gives_number_both_known num_simple Hlength Hfilter
              Hcreate_simple Hcreate Hset Hterm Hconst Hcross machine_width
              nums1 nums2 c1 c2 Hfold1 Hfold2 op dacc original_term dbg arg1
              arg1_ty arg2 arg2_ty result_var denv te
              (model_let_is_the_number value op c1 c2) Hdenv Hte Hlhs Hrhs
              Hcard1 Hcard2 Hwidth _).
    (* The call of [op]: it returns a number, and a number that it
       returns has the property. *)
    eapply if_returns_weaken.
    - exact (if_returns_both _ _ _ Hop
               (model_let_of_two_numbers machine_width value compatible
                  Hsixty Hadd Hsub Hmul Hand Hor Hxor Hdiv Hmod Hudiv Humod
                  op c1 c2 Hc1 Hc2)).
    - intros a [(e & ->) Hall]. exists e.
      split; [reflexivity | exact (Hall e eq_refl)]. }
  (* Both on one run. *)
  eapply if_returns_weaken.
  - exact (if_returns_both _ _ _ Hnumber Hcoverage).
  - intros r [(e & s & He & Hs & Hr) [Hk1 Hk2]].
    exists (value e). split.
    + exists s. split; [exact Hr | exact (Hlaw e s Hs)].
    + exact (He tenv ty1_m ty2_m Hk1 Hk2 arg1_m arg2_m Hat1 Hat2 Htwf).
Qed.

(* ======================================================================== *)
(* 2. Both together, for the six operations that are no division            *)
(* ======================================================================== *)

(* The first theorem, with the second theorem of
   FlambdaPortIntArithTwoNumbersProofs.v in the place of the premise of
   the case on the port's [op]. *)
Theorem both_of_two_numbers_no_div : both_of_two_numbers_no_div_statement.
Proof.
  intros num_simple Hlength Hfilter Hcreate_simple Hcreate Hset Hterm
    Hconst Hcross numbering env_reads type_reads simple_reads n
    machine_width value compatible Hsixty Hadd Hsub Hmul Hand Hor Hxor
    Hdiv Hmod Hudiv Humod Hlaw nums1 nums2 c1 c2 Hfold1 Hfold2 Hc1 Hc2
    Hcovers1 Hcovers2 op dacc original_term dbg arg1 arg1_ty arg2 arg2_ty
    result_var denv te Hnot Hdenv Hte Hlhs Hrhs Hcard1 Hcard2 Hwidth tenv
    ty1_m ty2_m Henv Hty1 Hty2 arg1_m arg2_m Hat1 Hat2 Htwf.
  exact (both_of_two_numbers num_simple Hlength Hfilter Hcreate_simple
           Hcreate Hset Hterm Hconst Hcross numbering env_reads type_reads
           simple_reads n machine_width value compatible Hsixty Hadd Hsub
           Hmul Hand Hor Hxor Hdiv Hmod Hudiv Humod Hlaw nums1 nums2 c1 c2
           Hfold1 Hfold2 Hc1 Hc2 Hcovers1 Hcovers2 op dacc original_term
           dbg arg1 arg1_ty arg2 arg2_ty result_var denv te Hdenv Hte Hlhs
           Hrhs Hcard1 Hcard2 Hwidth
           (op_answers_a_number machine_width op c1 c2 Hnot) tenv ty1_m
           ty2_m Henv Hty1 Hty2 arg1_m arg2_m Hat1 Hat2 Htwf).
Qed.
