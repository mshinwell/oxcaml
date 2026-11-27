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


(* The proofs of the two statements of FlambdaModelSwitchArmSpec.v.
   Nothing here needs review but that each theorem has the statement of
   its name. Nothing is assumed.

   This file follows no file of the compiler. *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaValueSpec FlambdaSemanticsSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaTypeMeaningProofs FlambdaBindingTime
  FlambdaTypingEnv FlambdaTypingEnvSpec FlambdaTypingEnvProofs
  FlambdaTypingEnvKindedSpec FlambdaTypingEnvKindedProofs
  FlambdaTypingEnvRefinementProofs FlambdaMeetSpec FlambdaMeetEnvProofs
  FlambdaSimplifySwitchProofs.
From SimplifyPortAgainstModel Require Import FlambdaModelExitsSpec
  FlambdaModelSwitchArmSpec.

Theorem switch_arm_meet_inputs : switch_arm_meet_inputs_statement.
Proof.
  intros tenv s c ty d Hfits Hmem Hkind Htype.
  destruct (type_simple_in_term_exn_answer tenv _ s c ty Htype)
    as [k [name_mode [min_mode [Hk [Hty _]]]]].
  pose proof (simple_of_kind_unique tenv s _ _ Hkind Hk) as Hkk.
  split; [ exact Hfits | ].
  split; [ exact (type_simple_in_term_fits tenv _ s c ty Hfits Htype) | ].
  split.
  - apply (type_fits_alias tenv (Naked_number Kind_naked_immediate)
             (Const (Naked_immediate d))); reflexivity.
  - rewrite Hty, FlambdaTypingEnvProofs.kind_alias_type_of, <- Hkk.
    reflexivity.
Qed.

Theorem switch_arm_value : switch_arm_value_statement.
Proof.
  intros good tenv s c ty statics vars valuation d Hmem Htype Hstart Heval.
  destruct Hstart as (_ & Hsatisfied & Hagrees & _).
  assert (Hvalue :
    eval_simple valuation s = Some (Value_const (Naked_immediate d))).
  { rewrite (agrees_eval_simple tenv valuation vars s Hagrees);
      [ exact Heval | ].
    intros x ->. exact Hmem. }
  split.
  - exact (proj2 (type_simple_in_term_satisfied (fun _ => False) statics
                    valuation tenv (Some Name_mode.normal) s c ty Hsatisfied
                    Htype) _ Hvalue).
  - apply this_const_satisfied. reflexivity.
Qed.
