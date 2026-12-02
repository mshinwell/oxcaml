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

(* The proofs of SimplifyTypesJoinGuaranteesOnSpec.v. *)

From Stdlib Require Import ZArith Bool List.
From SimplifyPort Require Import Port_monad.
From SimplifyPortAgainstModel Require Import FlambdaPortIntArithInvalidProofs
  SimplifyJoinPointsJoinSpec SimplifyJoinHandlerJoinSpec
  SimplifyTypesJoinAnalysisSoundSpec FlambdaModelJoinOnRunsSpec
  FlambdaModelJoinOnRunsProofs SimplifyTypesJoinGuaranteesOnSpec.
From OxCamlFlambda2Types Require Import FlambdaTypingEnv
  FlambdaTypingEnvInvariantSpec FlambdaJoinEnv FlambdaJoinSpec
  FlambdaJoinInTermsSpec.

(* A use of the inputs is a reading of a use. *)
Lemma use_at_in {A : Type} (inputs : join_inputs A) (ids : list A)
    (use_ms : list Typing_env.t) (index : Index.t) (use : Typing_env.t) :
  uses inputs = rev (combine ids use_ms) ->
  use_at inputs index use ->
  In use use_ms.
Proof.
  intros Huses (id & Hnth).
  apply nth_error_In in Hnth. rewrite Huses in Hnth.
  rewrite <- in_rev in Hnth.
  exact (in_combine_r _ _ _ _ Hnth).
Qed.

Theorem types_join_guarantees_on_sound : types_join_guarantees_on_sound_statement.
Proof.
  intros an_reads R X join_choices join_depth fuel mh denv use_envs params2
    cut consts Hkeeps Hsound Hsymbols Hknow Hagrees.
  unfold join_call_answers_with_analysis.
  apply (if_returns_weaken _ _ _ Hagrees).
  intros answer (a & analysis_m & target & Hsome & Htarget & Hreads & Hall).
  exists a, analysis_m, target.
  split; [ exact Hsome | ]. split; [ exact Htarget | ].
  split; [ exact Hreads | ].
  intros source_m use_ms Hsource_m Huse_ms.
  destruct (Hall source_m use_ms Hsource_m Huse_ms)
    as (avoid & inputs & Hsource & Huses & Hjoin & Hwf_envs & Hno_bottom &
        Hcuts & Havoids & Hkinded & Hagree & Hfits & Hother & Htest).
  assert (Hwf : join_inputs_well_formed typing_env_invariant avoid inputs).
  { split; [ exact Hwf_envs | ]. split; [ exact Hno_bottom | ].
    split; [ exact Hcuts | ]. split; [ | exact Havoids ].
    intros index use s Huse Hmem.
    rewrite Hsource.
    exact (Hsymbols source_m use_ms use s Hsource_m Huse_ms
             (use_at_in inputs _ _ index use Huses Huse) Hmem). }
  assert (Hshape : uses_know_the_source inputs).
  { intros index use x Huse. rewrite Hsource.
    exact (Hknow source_m use_ms use x Hsource_m Huse_ms
             (use_at_in inputs _ _ index use Huses Huse)). }
  exists avoid, inputs.
  split; [ exact Hsource | ]. split; [ exact Huses | ].
  rewrite <- Hsource in Hfits.
  exact (model_join_with_guarantees_on rewrite_id join_choices join_depth
           fuel mh avoid inputs target analysis_m Hkeeps Hsound Hwf Hkinded
           Hagree Hfits Hother Hshape Hjoin Htest).
Qed.
