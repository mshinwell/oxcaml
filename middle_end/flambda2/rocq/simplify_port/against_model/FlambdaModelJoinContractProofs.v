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

(* The proof of FlambdaModelJoinContractSpec.v. *)

From OxCamlStdlib Require Import OxCamlLogic.
From OxCamlFlambda2Types Require Import FlambdaJoinSpec.
From SimplifyPortAgainstModel Require Import FlambdaModelJoinOnRunsSpec
  FlambdaModelJoinContractSpec.

Theorem join_guarantees_on_is_contract_and_addendum : join_guarantees_on_is_contract_and_addendum_statement.
Proof.
  intros A run wf avoid inputs target analysis. split.
  - intros (Hwf & Hbottom & Hkeeps & Hintroduces & Hdescribes & Hadmits).
    split.
    + split; [ exact Hwf | ]. split; [ exact Hbottom | ].
      split; [ exact Hkeeps | ]. split; [ exact Hintroduces | ].
      intros index use Huse statics valuation Hsat_use Hsat_source Hrun.
      destruct (Hadmits index use Huse statics valuation Hsat_use Hsat_source
                  Hrun)
        as (valuation' & Hsat & Hfrom_use & Hfrom_source & _ & _).
      exists valuation'.
      exact (conj Hsat (conj Hfrom_use Hfrom_source)).
    + split; [ exact Hdescribes | exact Hadmits ].
  - intros [(Hwf & Hbottom & Hkeeps & Hintroduces & _) [Hdescribes Hadmits]].
    split; [ exact Hwf | ]. split; [ exact Hbottom | ].
    split; [ exact Hkeeps | ]. split; [ exact Hintroduces | ].
    split; [ exact Hdescribes | exact Hadmits ].
Qed.
