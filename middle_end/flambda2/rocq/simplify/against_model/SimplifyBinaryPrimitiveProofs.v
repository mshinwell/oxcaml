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


(* The proof of the statement of SimplifyBinaryPrimitiveSpec.v. Nothing
   here needs review but that the theorem has the statement of its name.
   Nothing is assumed in this file: the readings, the groups of
   contracts and the premises of the statement are premises of the
   theorem, as the statement has them. This file follows no file of the
   compiler: it steps through the Rocq text of Simplify by the names of
   that text, and writes out no function of it.

   The way: [recover_comparison_primitive] answers none, by the premise
   or by its text; then the term is made; then, by the primitive, the
   theorem of the function that the dispatcher calls, or nothing to
   show. *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2 Require FlambdaModel.
From OxCamlFlambda2Types Require FlambdaTypeGrammar FlambdaTypingEnv
  FlambdaProversSpec FlambdaSimplifyPrimitivesSpec.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Simplify_binary_primitive.
From SimplifyPort.decl Require Bound_var Debuginfo Downwards_acc Flambda
  Flambda2_types Flambda_kind Flambda_primitive Simple
  Simplify_primitive_result.
From SimplifyPortAgainstModel Require Import FlambdaPortIntArithInvalidSpec
  FlambdaPortIntArithInvalidProofs FlambdaPortIntArithInvalidTermProofs
  SimplifyTactics SimplifyIntArithTaggedProofs SimplifyIntCompTaggedProofs
  SimplifyPhysEqualProofs SimplifyBinaryPrimitiveSpec.

Module B := SimplifyPort.Simplify_binary_primitive.

(* The text answers none for the primitive of the goal. *)
Ltac none_by_text :=
  unfold recovers_nothing, B.recover_comparison_primitive;
  cbv beta iota zeta; apply if_returns_ret; reflexivity.

(* For every primitive but physical equality and the comparison of
   tagged immediates that yields a boolean, the text of
   [recover_comparison_primitive] answers none. *)
Lemma recovers_nothing_by_text (dacc : DA.t) (prim : P.binary_primitive)
    (arg1 arg2 : Simple.t) :
  match prim with
  | P.Phys_equal _
  | P.Int_comp K.Standard_int.Tagged_immediate (P.Yielding_bool _) => True
  | _ => recovers_nothing dacc prim arg1 arg2
  end.
Proof.
  destruct prim as [ | | | | | | | kind behaviour | | | | | | ];
    try exact I; try none_by_text.
  destruct kind; destruct behaviour; try exact I; none_by_text.
Qed.

(* The premises of a case, with its primitive known. *)
Ltac case_premises H :=
  unfold binary_premises in H; cbv beta iota zeta in H.

(* A case that is not covered: nothing to show. *)
Ltac nothing_to_show := apply if_returns_any; intros _; exact I.

Theorem binary_primitive_correct : binary_primitive_correct_statement.
Proof.
  intros R Q Hn Hs Hl Hm Hp Hc Hr Hrm Ha Hpe dacc original_prim prim a1 a2
    arg1 arg1_ty arg2 arg2_ty dbg x tenv arg1_m ty1_m arg2_m ty2_m ->
    Ha1 Ha2 Hacc Harg1 Hty1 Harg2 Hty2 Hat1 Hat2 Hwf1 Hwf2 Hnb Hfresh Hprem.
  (* [recover_comparison_primitive] answers none. *)
  assert (Hrec : recovers_nothing dacc prim arg1 arg2).
  { pose proof (recovers_nothing_by_text dacc prim arg1 arg2) as H.
    destruct prim as [ | | | | | | | kind behaviour | | | | | | ];
      try exact H; try (case_premises Hprem; tauto).
    destruct kind; destruct behaviour; try exact H.
    case_premises Hprem. tauto. }
  unfold B.simplify_binary_primitive.
  m_assoc. m_with Hrec as answer Hanswer. cbv beta in Hanswer.
  subst answer. m_pure.
  (* The term is made. *)
  unfold B.simplify_binary_primitive0.
  m_with (make_prim R Hm (P.Binary prim a1 a2) dbg) as term Hterm.
  cbv beta in Hterm. subst term.
  unfold binary_answer, binary_correct.
  destruct prim as [ | | | | op | kind op | | kind behaviour | | | | | | ];
    cbv beta iota zeta; try nothing_to_show.
  - (* Physical equality. *)
    case_premises Hprem. destruct Hprem as [Hpoison _].
    refine
      (simplify_phys_equal_correct R Hm Ha Hpe op dacc _ dbg arg1 arg1_ty
         arg2 arg2_ty x tenv arg1_m ty1_m arg2_m ty2_m _ Hat1 Hat2 Hwf1
         Hwf2 Hpoison Hnb Hfresh).
    refine (conj Hacc (conj Harg1 (conj Hty1 (conj Harg2 (conj Hty2 _))))).
    exists a1, a2, dbg. exact (conj eq_refl (conj Ha1 Ha2)).
  - (* The arithmetic. *)
    destruct kind; cbv beta iota zeta; try nothing_to_show.
    case_premises Hprem. destruct Hprem as (Hw & Hf1 & Hf2).
    refine
      (simplify_arith_tagged_correct R Hn Hs Hl Hm Hp op dacc _ dbg arg1
         arg1_ty arg2 arg2_ty x tenv arg1_m ty1_m arg2_m ty2_m _ Hw Hf1 Hf2
         Hnb Hfresh Hat1 Hat2 Hwf1 Hwf2).
    refine (conj Hacc (conj Harg1 (conj Hty1 (conj Harg2 (conj Hty2 _))))).
    exists arg1_m, arg2_m. exact (conj Ha1 (conj Ha2 eq_refl)).
  - (* The comparison. *)
    destruct kind; cbv beta iota zeta; try nothing_to_show.
    assert (Hfit : width_is_64 dacc /\ answer_fits R dacc arg1_ty
                   /\ answer_fits R dacc arg2_ty).
    { destruct behaviour; case_premises Hprem; tauto. }
    destruct Hfit as (Hw & Hf1 & Hf2).
    refine
      (simplify_comp_tagged_correct R Q Hs Hl Hm Hp Hc Hr Hrm behaviour dacc _
         dbg arg1 arg1_ty arg2 arg2_ty x tenv arg1_m ty1_m arg2_m ty2_m _ Hw
         Hf1 Hf2 Hnb Hfresh Hat1 Hat2 Hwf1 Hwf2).
    refine (conj Hacc (conj Harg1 (conj Hty1 (conj Harg2 (conj Hty2 _))))).
    exists a1, a2, dbg. exact (conj eq_refl (conj Ha1 Ha2)).
Qed.
