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

(* The proofs of SimplifyTypesJoinAnalysisSoundSpec.v. *)

From Stdlib Require Import ZArith Bool List.
From SimplifyPort Require Import Port_monad.
From SimplifyPortAgainstModel Require Import FlambdaPortIntArithInvalidProofs
  SimplifyJoinPointsJoinSpec SimplifyJoinHandlerJoinSpec
  SimplifyTypesJoinAnalysisSoundSpec.
From OxCamlFlambda2Types Require Import FlambdaTypingEnv
  FlambdaTypingEnvInvariantSpec FlambdaJoinSpec
  FlambdaJoinMeetSpec FlambdaJoinMeetProofs.

Theorem types_join_analysis_sound : types_join_analysis_sound_statement.
Proof.
  intros an_reads R X join_choices join_depth fuel mh denv use_envs params2
    cut consts Hkeeps Hsound Hsymbols Hagrees.
  unfold join_call_answers_with_analysis.
  apply (if_returns_weaken _ _ _ Hagrees).
  intros answer (a & analysis_m & target & Hsome & Htarget & Hreads & Hall).
  exists a, analysis_m, target.
  split; [ exact Hsome | ]. split; [ exact Htarget | ].
  split; [ exact Hreads | ].
  intros source_m use_ms Hsource_m Huse_ms.
  destruct (Hall source_m use_ms Hsource_m Huse_ms)
    as (avoid & inputs & envs & s3 & relations3 & kept & equations &
        relation_equations & definitions & Hsource & Huses & Hjoin & Hrun &
        Hwf_envs & Hno_bottom & Hcuts & Havoids & Hkinded & Hagree & Hfits &
        Hother).
  assert (Hwf : join_inputs_well_formed typing_env_invariant avoid inputs).
  { split; [ exact Hwf_envs | ]. split; [ exact Hno_bottom | ].
    split; [ exact Hcuts | ]. split; [ | exact Havoids ].
    intros index use s (id & Hnth) Hmem.
    rewrite Hsource.
    apply (Hsymbols source_m use_ms use s Hsource_m Huse_ms); [ | exact Hmem ].
    apply nth_error_In in Hnth. rewrite Huses in Hnth.
    rewrite <- in_rev in Hnth.
    exact (in_combine_r _ _ _ _ Hnth). }
  exists avoid, inputs, envs, s3, relations3, kept, equations,
    relation_equations, definitions.
  split; [ exact Hsource | ]. split; [ exact Huses | ].
  split; [ exact Hjoin | ]. split; [ exact Hrun | ].
  intros index use statics valuation Huse Hnot_bottom Hstatics Hsat_use
    Hsat_source Htags Haliases Hrelations Hequations.
  subst source_m.
  destruct (model_join_with_admits_use rewrite_id join_choices join_depth
              fuel mh avoid inputs target analysis_m envs s3 relations3 kept
              equations relation_equations definitions index use statics
              valuation Hkeeps Hsound Hwf Hkinded Hagree Hfits Hjoin Hrun
              Hother Huse Hnot_bottom Hstatics Hsat_use Hsat_source Htags
              Haliases Hrelations Hequations)
    as (valuation' & H1 & H2 & H3 & H4 & H5).
  exists valuation'.
  exact (conj H1 (conj H2 (conj H3 (conj H4 H5)))).
Qed.
