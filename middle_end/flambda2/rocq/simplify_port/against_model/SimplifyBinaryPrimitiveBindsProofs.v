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


(* The proof of the statement of SimplifyBinaryPrimitiveBindsSpec.v.
   Nothing here needs review but that the theorem has the statement of
   its name. Nothing is assumed in this file: the readings, the groups
   of contracts and the premises of the statement are premises of the
   theorem, as the statement has them. This file follows no file of the
   compiler: it steps through the Rocq text of Simplify by the names of
   that text, and writes out no function of it.

   The way is that of SimplifyBinaryPrimitiveProofs.v: by the
   primitive, nothing to show, or [recover_comparison_primitive]
   answers none (by the premise or by its text), the term is made, and
   the theorem of the function that the dispatcher calls gives the
   rest. *)

From Stdlib Require Import ZArith List.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Simplify_binary_primitive.
From SimplifyPort.decl Require Bound_var Debuginfo Downwards_acc Flambda
  Flambda2_types Flambda_kind Flambda_primitive Name Simple
  Simplify_primitive_result Variable_.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaValueSpec FlambdaSemanticsSpec FlambdaSubkindSpec.
From OxCamlFlambda2Types Require Import FlambdaBindingTime
  FlambdaTypeGrammar FlambdaTypingEnv FlambdaTypingEnvInvariantSpec
  FlambdaMeetSpec.
From OxCamlFlambda2Types Require FlambdaProversSpec.
From SimplifyPortAgainstModel Require Import FlambdaPortIntArithInvalidSpec
  FlambdaPortIntArithInvalidProofs FlambdaPortIntArithInvalidTermProofs
  SimplifyTactics SimplifyIntArithTaggedBindsProofs
  SimplifyIntCompTaggedBindsProofs SimplifyPhysEqualBindsProofs
  SimplifyBinaryPrimitiveProofs SimplifyBinaryPrimitiveBindsSpec.

Module B := SimplifyPort.Simplify_binary_primitive.

(* A case that is not covered: nothing to show. *)
Ltac not_covered :=
  unfold binary_binds_answer; cbv beta iota zeta; apply if_returns_any;
  intros _; exact I.

(* The premises of a case, with its primitive known. *)
Ltac case_of_premises H :=
  unfold binary_binds_premises in H; cbv beta iota zeta in H.

(* The first steps of the dispatcher, where
   [recover_comparison_primitive] answers none: the term is made. *)
Ltac to_the_function R Hm Hrec prim a1 a2 dbg :=
  let answer := fresh "answer" in
  let Hanswer := fresh "Hanswer" in
  let term := fresh "term" in
  let Hterm := fresh "Hterm" in
  unfold B.simplify_binary_primitive;
  m_assoc; m_with Hrec as answer Hanswer; cbv beta in Hanswer;
  subst answer; m_pure;
  unfold B.simplify_binary_primitive0;
  m_with (make_prim R Hm (P.Binary prim a1 a2) dbg) as term Hterm;
  cbv beta in Hterm; subst term;
  unfold binary_binds_answer; cbv beta iota zeta.

Theorem binary_primitive_binds : binary_primitive_binds_statement.
Proof.
  intros R Q X name_of var_of kind_of subkind_of Hn Hs Hl Hm Hp Hc Hr Hrm
    Hac Hpe Hum Ht Hb Hd He Hf Hal good good' dacc original_prim prim a1 a2
    arg1 arg1_ty arg2 arg2_ty dbg x tenv arg1_m ty1_m arg2_m ty2_m x_m ->
    Ha1 Ha2 Hacc Harg1 Hty1 Harg2 Hty2 Hat1 Hat2 Hwf1 Hwf2 Hprem.
  destruct prim as [ | | | | op | kind op | | kind behaviour | | | | | | ];
    try not_covered.
  - (* Physical equality. *)
    case_of_premises Hprem.
    destruct Hprem as (Hpoison & Hrec & Hbinds).
    to_the_function R Hm Hrec (P.Phys_equal op) a1 a2 dbg.
    refine
      (simplify_phys_equal_binds R X name_of var_of kind_of subkind_of Hm
         Hac Hpe Hum Ht Hb Hd He Hf good good' op dacc _ dbg arg1 arg1_ty
         arg2 arg2_ty x tenv arg1_m ty1_m arg2_m ty2_m x_m _ Hat1 Hat2 Hwf1
         Hwf2 Hpoison Hbinds).
    refine (conj Hacc (conj Harg1 (conj Hty1 (conj Harg2 (conj Hty2 _))))).
    exists a1, a2, dbg. exact (conj eq_refl (conj Ha1 Ha2)).
  - (* The arithmetic. *)
    destruct kind; try not_covered.
    case_of_premises Hprem.
    destruct Hprem as ((Hw & Hf1 & Hf2) & Hk1 & Hk2 & Hbinds).
    pose proof
      (recovers_nothing_by_text dacc
         (P.Int_arith_ K.Standard_int.Tagged_immediate op) arg1 arg2)
      as Hrec.
    cbv beta iota in Hrec.
    to_the_function R Hm Hrec
      (P.Int_arith_ K.Standard_int.Tagged_immediate op) a1 a2 dbg.
    refine
      (simplify_arith_tagged_binds R X name_of var_of kind_of subkind_of Hn
         Hs Hl Hm Hp Ht Hb Hd He Hf Hal good good' op dacc _ dbg arg1
         arg1_ty arg2 arg2_ty x tenv arg1_m ty1_m arg2_m ty2_m x_m _ Hw Hf1
         Hf2 Hat1 Hat2 Hk1 Hk2 Hwf1 Hwf2 Hbinds).
    refine (conj Hacc (conj Harg1 (conj Hty1 (conj Harg2 (conj Hty2 _))))).
    exists arg1_m, arg2_m. exact (conj Ha1 (conj Ha2 eq_refl)).
  - (* The comparison. *)
    destruct kind; try not_covered.
    case_of_premises Hprem.
    destruct Hprem as ((Hw & Hf1 & Hf2) & Hrec' & Hbinds).
    assert (Hrec :
      recovers_nothing dacc
        (P.Int_comp K.Standard_int.Tagged_immediate behaviour) arg1 arg2).
    { pose proof
        (recovers_nothing_by_text dacc
           (P.Int_comp K.Standard_int.Tagged_immediate behaviour) arg1 arg2)
        as H.
      destruct behaviour; cbv beta iota in H, Hrec';
        [exact Hrec' | exact H]. }
    to_the_function R Hm Hrec
      (P.Int_comp K.Standard_int.Tagged_immediate behaviour) a1 a2 dbg.
    refine
      (simplify_comp_tagged_binds R Q X name_of var_of kind_of subkind_of Hs
         Hl Hm Hp Hc Hr Hrm Ht Hb Hd He Hf good good' behaviour dacc _ dbg
         arg1 arg1_ty arg2 arg2_ty x tenv arg1_m ty1_m arg2_m ty2_m x_m _ Hw
         Hf1 Hf2 Hat1 Hat2 Hwf1 Hwf2 Hbinds).
    refine (conj Hacc (conj Harg1 (conj Hty1 (conj Harg2 (conj Hty2 _))))).
    exists a1, a2, dbg. exact (conj eq_refl (conj Ha1 Ha2)).
Qed.
