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


(* The proofs of the statements of SimplifyBinaryBindsFullySpec.v.
   Nothing here needs review but that each theorem has the statement
   of its name. Nothing is assumed in this file: the readings, the
   groups of contracts and the premises of each statement are premises
   of its theorem, as the statement has them. This file follows no
   file of the compiler: it steps through the Rocq text of Simplify by
   the names of that text, and writes out no function of it.

   The three theorems of the functions are the last lemmas of the
   three files of lemmas (SimplifyIntArithTaggedBindsFullyLemmas.v,
   SimplifyIntCompTaggedBindsFullyLemmas.v,
   SimplifyPhysEqualBindsFullyLemmas.v), with the premises on the
   binding taken apart. The theorem of the dispatcher is the proof of
   SimplifyBinaryPrimitiveBindsProofs.v, line for line, with the three
   theorems of this file in the place of the three landed ones. *)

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
  SimplifyTactics SimplifyBinaryPrimitiveProofs SimplifyBinaryBindsFullySpec.
From SimplifyPortAgainstModel Require SimplifyIntArithTaggedBindsFullyLemmas
  SimplifyIntCompTaggedBindsFullyLemmas SimplifyPhysEqualBindsFullyLemmas.

Module BF := SimplifyPort.Simplify_binary_primitive.

(* ======================================================================== *)
(* 1. The three functions                                                   *)
(* ======================================================================== *)

Theorem arith_tagged_binds_fully : arith_tagged_binds_fully_statement.
Proof.
  intros R X U name_of var_of kind_of subkind_of HN HS HL HM HP HT HB HD HE
    HF HA HNm kept good good' op dacc term dbg arg1 arg1_ty arg2 arg2_ty x
    tenv arg1_m ty1_m arg2_m ty2_m x_m Hkadd Hin Hwidth Hfits1 Hfits2 Hty1
    Hty2 Hk1 Hk2 Hwf1 Hwf2 Hbinds.
  destruct Hbinds
    as (Hx & Hfresh & Hwf & Hfitting & Hkeeps & Hvalid & Hgood).
  exact
    (SimplifyIntArithTaggedBindsFullyLemmas.simplify_binds R X name_of
       var_of kind_of subkind_of HN HS HL HM HP HT HB HD HE HF HA U HNm kept
       Hkadd good good' op dacc term dbg arg1 arg1_ty arg2 arg2_ty x tenv
       arg1_m ty1_m arg2_m ty2_m x_m Hin Hwidth Hfits1 Hfits2 Hx Hwf Hfresh
       Hfitting Hty1 Hty2 Hk1 Hk2 Hwf1 Hwf2 Hkeeps Hvalid Hgood).
Qed.

Theorem comp_tagged_binds_fully : comp_tagged_binds_fully_statement.
Proof.
  intros R Q X U name_of var_of kind_of subkind_of HS HL HM HP HC HR HK HT
    HB HD HE HF HNm kept good good' behaviour dacc term dbg arg1 arg1_ty
    arg2 arg2_ty x tenv arg1_m ty1_m arg2_m ty2_m x_m Hkadd Hin Hwidth
    Hfits1 Hfits2 Hty1 Hty2 Hwf1 Hwf2 Hbinds.
  destruct Hbinds
    as (Hx & Hfresh & Hwf & Hfitting & Hkeeps & Hvalid & Hgood).
  exact
    (SimplifyIntCompTaggedBindsFullyLemmas.simplify_binds R Q X name_of
       var_of kind_of subkind_of HS HL HM HP HC HR HK HT HB HD HE HF U HNm
       kept Hkadd good good' behaviour dacc term dbg arg1 arg1_ty arg2
       arg2_ty x tenv arg1_m ty1_m arg2_m ty2_m x_m Hin Hwidth Hfits1 Hfits2
       Hx Hwf Hfresh Hfitting Hty1 Hty2 Hwf1 Hwf2
       (fun ty l H => Hkeeps ty _ H (ex_intro _ l eq_refl)) Hvalid Hgood).
Qed.

Theorem phys_equal_binds_fully : phys_equal_binds_fully_statement.
Proof.
  intros R X U name_of var_of kind_of subkind_of HM HA HE HU HT HB HD HV HF
    HNm kept good good' op dacc term dbg arg1 arg1_ty arg2 arg2_ty x tenv
    arg1_m ty1_m arg2_m ty2_m x_m Hkadd Hin Hty1 Hty2 Hwf1 Hwf2 Hpoison
    Hbinds.
  destruct Hbinds
    as (Hx & Hfresh & Hwf & Hfitting & Hkeeps & Hvalid & Hgood).
  exact
    (SimplifyPhysEqualBindsFullyLemmas.simplify_binds R X name_of var_of
       kind_of subkind_of HM HA HE HU HT HB HD HV HF U HNm kept Hkadd good
       good' op dacc term dbg arg1 arg1_ty arg2 arg2_ty x tenv arg1_m ty1_m
       arg2_m ty2_m x_m Hin Hx Hwf Hfresh Hfitting Hty1 Hty2 Hwf1 Hwf2
       Hpoison
       (fun ty l H => Hkeeps ty _ H (ex_intro _ l eq_refl)) Hvalid Hgood).
Qed.

(* ======================================================================== *)
(* 2. The dispatcher                                                        *)
(* ======================================================================== *)

(* A case that is not covered: nothing to show. *)
Ltac not_covered_fully :=
  unfold binary_binds_fully_answer; cbv beta iota zeta; apply if_returns_any;
  intros _; exact I.

(* The premises of a case, with its primitive known. *)
Ltac case_of_premises_fully H :=
  unfold binary_binds_premises in H; cbv beta iota zeta in H.

(* The first steps of the dispatcher, where
   [recover_comparison_primitive] answers none: the term is made. *)
Ltac to_the_function_fully R Hm Hrec prim a1 a2 dbg :=
  let answer := fresh "answer" in
  let Hanswer := fresh "Hanswer" in
  let term := fresh "term" in
  let Hterm := fresh "Hterm" in
  unfold BF.simplify_binary_primitive;
  m_assoc; m_with Hrec as answer Hanswer; cbv beta in Hanswer;
  subst answer; m_pure;
  unfold BF.simplify_binary_primitive0;
  m_with (make_prim R Hm (P.Binary prim a1 a2) dbg) as term Hterm;
  cbv beta in Hterm; subst term;
  unfold binary_binds_fully_answer; cbv beta iota zeta.

Theorem binary_primitive_binds_fully : binary_primitive_binds_fully_statement.
Proof.
  intros R Q X U name_of var_of kind_of subkind_of Hn Hs Hl Hm Hp Hc Hr Hrm
    Hac Hpe Hum Ht Hb Hd He Hf Hal Hnm kept good good' dacc original_prim
    prim a1 a2 arg1 arg1_ty arg2 arg2_ty dbg x tenv arg1_m ty1_m arg2_m
    ty2_m x_m Hkadd -> Ha1 Ha2 Hacc Harg1 Hty1 Harg2 Hty2 Hat1 Hat2 Hwf1
    Hwf2 Hprem.
  destruct prim as [ | | | | op | kind op | | kind behaviour | | | | | | ];
    try not_covered_fully.
  - (* Physical equality. *)
    case_of_premises_fully Hprem.
    destruct Hprem as (Hpoison & Hrec & Hbinds).
    to_the_function_fully R Hm Hrec (P.Phys_equal op) a1 a2 dbg.
    refine
      (phys_equal_binds_fully R X U name_of var_of kind_of
         subkind_of Hm Hac Hpe Hum Ht Hb Hd He Hf Hnm kept good good' op dacc
         _ dbg arg1 arg1_ty arg2 arg2_ty x tenv arg1_m ty1_m arg2_m ty2_m
         x_m Hkadd _ Hat1 Hat2 Hwf1 Hwf2 Hpoison Hbinds).
    refine (conj Hacc (conj Harg1 (conj Hty1 (conj Harg2 (conj Hty2 _))))).
    exists a1, a2, dbg. exact (conj eq_refl (conj Ha1 Ha2)).
  - (* The arithmetic. *)
    destruct kind; try not_covered_fully.
    case_of_premises_fully Hprem.
    destruct Hprem as ((Hw & Hf1 & Hf2) & Hk1 & Hk2 & Hbinds).
    pose proof
      (recovers_nothing_by_text dacc
         (P.Int_arith_ K.Standard_int.Tagged_immediate op) arg1 arg2)
      as Hrec.
    cbv beta iota in Hrec.
    to_the_function_fully R Hm Hrec
      (P.Int_arith_ K.Standard_int.Tagged_immediate op) a1 a2 dbg.
    refine
      (arith_tagged_binds_fully R X U name_of var_of kind_of
         subkind_of Hn Hs Hl Hm Hp Ht Hb Hd He Hf Hal Hnm kept good good' op
         dacc _ dbg arg1 arg1_ty arg2 arg2_ty x tenv arg1_m ty1_m arg2_m
         ty2_m x_m Hkadd _ Hw Hf1 Hf2 Hat1 Hat2 Hk1 Hk2 Hwf1 Hwf2 Hbinds).
    refine (conj Hacc (conj Harg1 (conj Hty1 (conj Harg2 (conj Hty2 _))))).
    exists arg1_m, arg2_m. exact (conj Ha1 (conj Ha2 eq_refl)).
  - (* The comparison. *)
    destruct kind; try not_covered_fully.
    case_of_premises_fully Hprem.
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
    to_the_function_fully R Hm Hrec
      (P.Int_comp K.Standard_int.Tagged_immediate behaviour) a1 a2 dbg.
    refine
      (comp_tagged_binds_fully R Q X U name_of var_of kind_of
         subkind_of Hs Hl Hm Hp Hc Hr Hrm Ht Hb Hd He Hf Hnm kept good good'
         behaviour dacc _ dbg arg1 arg1_ty arg2 arg2_ty x tenv arg1_m ty1_m
         arg2_m ty2_m x_m Hkadd _ Hw Hf1 Hf2 Hat1 Hat2 Hwf1 Hwf2 Hbinds).
    refine (conj Hacc (conj Harg1 (conj Hty1 (conj Harg2 (conj Hty2 _))))).
    exists a1, a2, dbg. exact (conj eq_refl (conj Ha1 Ha2)).
Qed.
