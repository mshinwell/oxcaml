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


(* The proofs of SimplifyHeldLawsRecordSpec.v, each in a few lines by
   the laws of SimplifyHeldLawsProofs.v and the tactics of the list.

   This file follows no file of the compiler. *)

From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Simplify_binary_primitive.
From SimplifyPortAgainstModel Require Import FlambdaPortIntArithInvalidSpec
  SimplifyReadingsSpec SimplifyCodesSpec SimplifyCodesDecl
  SimplifyStatesSpec SimplifyReachedSpec SimplifyReachedProofs
  SimplifyDeclCallsSpec SimplifyTextValuesSpec SimplifyTextCallsSpec
  SimplifyListTactics SimplifyStateLawsSpec SimplifyHeldLawsSpec
  SimplifyHeldLawsProofs SimplifyHeldLawsRecordSpec.

Theorem contents_held : contents_held_statement.
Proof.
  intros starts Rs tc cr N tn nr s nums c Laws Hok Hn Hin.
  exact (held_parts_by_call list_of_record (simplify_start starts)
           (simplify_seed starts) (dcode_of Num.Set_.t) (dcode_of Num.t)
           Num.Set_.elements (fun s => contents_of (Rs s)) nums c s
           ltac:(in_list calls_Number_adjuncts) Hok Hn
           (contents_by_elements _ _ _ _ _ _ _ Laws s nums Hok Hn) Hin).
Qed.

Theorem pair_contents_held : pair_contents_held_statement.
Proof.
  intros starts Rs tc cr N tn nr s ps p Laws Hok Hn Hin.
  exact (held_parts_by_call list_of_record (simplify_start starts)
           (simplify_seed starts) (dcode_of Num.Pair.Set_.t)
           (dcode_of (Num.t * Num.t))
           Num.Pair.Set_.elements (fun s => pair_contents_of (Rs s)) ps p s
           ltac:(in_list calls_Number_adjuncts) Hok Hn
           (pair_contents_by_elements _ _ _ _ _ _ _ Laws s ps Hok Hn) Hin).
Qed.

Theorem known_set_held : known_set_held_statement.
Proof.
  intros starts a s nums Hok Hk.
  exact (held_of_inverse list_of_record (simplify_start starts)
           (simplify_seed starts) (dcode_of (T.meet_shortcut (dEl a))) a
           (fun r => match r with T.Known_result x1 => Some x1 | _ => None end)
           (T.Known_result nums) nums s
           ltac:(in_values values_Flambda2_types) Hok Hk eq_refl).
Qed.

Theorem naked_immediate_held : naked_immediate_held_statement.
Proof.
  intros starts s Hok.
  exact (held_of_constant list_of_record (simplify_start starts)
           (simplify_seed starts) (dcode_of SimplifyPort.decl.Flambda_kind.t)
           SimplifyPort.decl.Flambda_kind.naked_immediate s
           ltac:(in_values values_Flambda_kind) Hok).
Qed.

Theorem exactly_held : exactly_held_statement.
Proof.
  intros starts s e Hok He.
  exact (held_of_inverse list_of_record (simplify_start starts)
           (simplify_seed starts) (dcode_of CTR.t) (dcode_of CT.Result.t)
           (fun r =>
              match r with
              | CTR.Exactly x1 => Some x1
              | _ => None
              end)
           _ e s ltac:(in_tvalues tvalues_Simplify_binary_primitive) Hok He
           eq_refl).
Qed.

Theorem fuel_held : fuel_held_statement.
Proof.
  intros starts s f Hok. revert f. fix IH 1. intros [ | f].
  - exact (held_of_constant list_of_record (simplify_start starts)
             (simplify_seed starts) (dcode_of fuel) Port_monad.Out s
             ltac:(in_text Fuel_values.text_calls_fuel) Hok).
  - exact (held_of_ret_call list_of_record (simplify_start starts)
             (simplify_seed starts) (dcode_of fuel) (dcode_of fuel)
             Port_monad.More f s
             ltac:(in_text Fuel_values.text_calls_fuel) Hok (IH f)).
Qed.
