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

(* The proof of the statement of FlambdaModelJoinInRangeSpec.v.
   Nothing here needs review but that the theorem has the statement
   of its name. Nothing is assumed. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaContainerTypesSpec
  FlambdaValueSpec FlambdaSemanticsSpec FlambdaClosuresSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaBindingTime FlambdaTypingEnv
  FlambdaTypingEnvSpec FlambdaTypingEnvInvariantSpec FlambdaJoinEnv
  FlambdaJoinSpec FlambdaJoinInTermsSpec.
From SimplifyAgainstModel Require Import FlambdaModelExitsSpec
  FlambdaModelExitsProofs FlambdaModelJoinOnRunsSpec
  FlambdaModelJoinExitsSpec FlambdaModelJoinExitsProofs
  FlambdaModelJoinTargetRangeSpec FlambdaModelJoinTargetRangeProofs
  FlambdaModelJoinInRangeSpec.
Import ListNotations.

Theorem joined_in_range_exits_admit : joined_in_range_exits_admit_statement.
Proof.
  intros good good_use extra A avoid tenv k params metadata body applications
    inputs target analysis Hgu Hexits Hsource Hknown Huses Hjoin
    (Huse_knows & Htarget_knows & Hdescribes & Hkept) Hextra.
  apply
    (joined_exits_admit good good_use (valid_in_range_with extra)
       (fun (_ : Index.t) (use : Typing_env.t) => run_with_values use)
       typing_env_invariant A avoid tenv k params metadata body applications
       inputs target analysis Hexits Hsource Hknown Huses Hjoin).
  - (* The valuations in range have the property of the runs. *)
    exact (good_runs_in_range A good good_use params applications inputs Hgu).
  - (* What the contract gives of the valuation of the target. *)
    intros index application use statics valuation valuation' valuation_use
      valuation'' vs Happ Huse Hgood Hbind Hagree Hsat Hgood_use Hsat''
      Hagree_use Hagree_source Hdef1 Hdef2.
    destruct (Hgu use statics valuation_use Hgood_use) as [Hvalid Hrange].
    destruct (proj1 (known_in_range_parts use statics valuation_use) Hrange)
      as [Hstatics Hvars].
    destruct (Hkept index use Huse) as [Hk Hc].
    split; [exact Hvalid | split].
    + apply (proj2 (known_in_range_parts target statics valuation'')).
      split; [exact Hstatics | ].
      exact
        (target_valued_in_range A inputs target analysis index use
           valuation_use valuation'' Huse (Huse_knows index use Huse)
           Htarget_knows Hdescribes Hk Hc Hvars Hagree_source Hdef1).
    + exact
        (Hextra index application use statics valuation valuation'
           valuation_use valuation'' vs Happ Huse Hgood Hbind Hagree Hsat
           Hgood_use Hsat'' Hagree_use Hagree_source Hdef1 Hdef2).
Qed.
