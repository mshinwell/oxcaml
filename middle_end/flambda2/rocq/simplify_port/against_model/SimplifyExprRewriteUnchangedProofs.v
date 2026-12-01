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

(* The proofs of SimplifyExprRewriteUnchangedSpec.v. *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2 Require FlambdaModel.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Apply_cont_rewrite.
From SimplifyPortAgainstModel Require FlambdaModelExitsSpec.
From SimplifyPortAgainstModel Require Import FlambdaPortIntArithInvalidProofs
  SimplifyApplyContProofs SimplifyExprUpRelationSpec
  SimplifyExprUpRelationProofs SimplifySwitchKeptContractsSpec
  SimplifyExprRewriteUnchangedSpec.

Theorem does_nothing_of_unchanged : does_nothing_of_unchanged_statement.
Proof.
  intros W KP Hfor_all rw (Horiginal & Hextra).
  refine (rat_if_returns _ (fun b => b) _ (fun b => b = true)
            (text_acr_does_nothing W KP rw) _).
  unfold SimplifyPort.Apply_cont_rewrite.does_nothing.
  apply (if_returns_bind _ _ (fun b => b = true)).
  - apply Hfor_all. intros x Hx.
    rewrite Forall_forall in Horiginal. rewrite (Horiginal x Hx).
    apply if_returns_ret. reflexivity.
  - intros b1 Hb1. subst b1. unfold and_then.
    apply Hfor_all. intros x Hx.
    rewrite Forall_forall in Hextra. rewrite (Hextra x Hx).
    apply if_returns_ret. reflexivity.
Qed.

Theorem relates_kept_at_unchanged : relates_kept_at_unchanged_statement.
Proof.
  intros R X U W I handler_of uacc after k after' (_ & Hunchanged) Hstays
    vars w o Hk.
  unfold FlambdaModelExitsSpec.answers_kept_at.
  rewrite Hk, Pos.eqb_refl, world_kept_none.
  exact (Hunchanged k vars w o Hk Hstays).
Qed.
