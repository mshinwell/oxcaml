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

(* The proofs of SimplifyTypesJoinContractSpec.v. *)

From Stdlib Require Import ZArith Bool List.
From SimplifyPort Require Import Port_monad.
From SimplifyPortAgainstModel Require Import FlambdaPortIntArithInvalidProofs
  SimplifyJoinPointsJoinSpec SimplifyJoinHandlerJoinSpec
  SimplifyTypesJoinAnalysisSoundSpec SimplifyTypesJoinGuaranteesOnSpec
  SimplifyTypesJoinGuaranteesOnProofs FlambdaModelJoinOnRunsSpec
  FlambdaModelJoinContractSpec FlambdaModelJoinContractProofs
  SimplifyTypesJoinContractSpec.

Theorem types_join_contract_sound : types_join_contract_sound_statement.
Proof.
  intros an_reads R X join_choices join_depth fuel mh denv use_envs params2
    cut consts Hkeeps Hsound Hsymbols Hknow Hagrees.
  pose proof
    (types_join_guarantees_on_sound an_reads R X join_choices join_depth fuel
       mh denv use_envs params2 cut consts Hkeeps Hsound Hsymbols Hknow
       Hagrees) as H.
  unfold join_call_answers_with_analysis in *.
  apply (if_returns_weaken _ _ _ H).
  intros answer (a & analysis_m & target & Hsome & Htarget & Hreads & Hshown).
  exists a, analysis_m, target.
  split; [ exact Hsome | ]. split; [ exact Htarget | ].
  split; [ exact Hreads | ].
  intros source_m use_ms Hsource_m Huse_ms.
  destruct (Hshown source_m use_ms Hsource_m Huse_ms)
    as (avoid & inputs & Hsource & Huses & Hguarantees).
  exists avoid, inputs.
  split; [ exact Hsource | ]. split; [ exact Huses | ].
  exact
    (proj1
       (proj1 (join_guarantees_on_is_contract_and_addendum _ _ _ _ _ _ _)
          Hguarantees)).
Qed.

Theorem types_join_contract_without_analysis_sound : types_join_contract_without_analysis_sound_statement.
Proof.
  intros an_reads R X join_choices join_depth fuel mh denv use_envs params2
    cut consts Hkeeps Hsound Hsymbols Hknow Hagrees.
  pose proof
    (types_join_contract_sound an_reads R X join_choices join_depth fuel mh
       denv use_envs params2 cut consts Hkeeps Hsound Hsymbols Hknow Hagrees)
    as H.
  unfold join_call_answers_with_analysis, join_call_answers_target in *.
  apply (if_returns_weaken _ _ _ H).
  intros answer (a & analysis_m & target & _ & Htarget & _ & Hshown).
  exists target. exact (conj Htarget Hshown).
Qed.
