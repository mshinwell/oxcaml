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

(* The proof of the statement of FlambdaModelJoinValuedRunsSpec.v. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec FlambdaContainerTypesProofs FlambdaSemanticsSpec FlambdaClosuresSpec
  FlambdaNameAbstractionSpec FlambdaNameAbstractionProofs.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeGrammarProofs FlambdaTypeWellFormedSpec
  FlambdaTypeMeaningSpec FlambdaTypeEqualSpec FlambdaTypeEqualProofs
  FlambdaBindingTime FlambdaTypingEnv FlambdaTypingEnvSpec
  FlambdaTypingEnvInvariantSpec FlambdaTypingEnvInvariantProofs
  FlambdaTypingEnvKindedSpec FlambdaTypingEnvKindedProofs FlambdaJoinEnv
  FlambdaJoinSpec FlambdaJoinEnvSpec FlambdaJoinEnvProofs
  FlambdaJoinStateSpec FlambdaJoinStateProofs FlambdaJoinDefineSpec
  FlambdaJoinDefineProofs FlambdaJoinFitsSpec FlambdaJoinFitsProofs
  FlambdaJoinAddsSpec FlambdaJoinAddsProofs FlambdaJoinKindsSpec
  FlambdaJoinKindsProofs FlambdaJoinNamesSpec FlambdaJoinNamesProofs
  FlambdaTypeAliasKindsSpec FlambdaTypeAliasKindsProofs FlambdaJoinTypes
  FlambdaJoinTypesSpec FlambdaJoinTypesWithEnvSpec
  FlambdaJoinTypesWithEnvProofs FlambdaMeetGrammar FlambdaExpandHead
  FlambdaExpandHeadSpec FlambdaExpandHeadProofs FlambdaMeetEnv FlambdaMeet
  FlambdaMeetSpec FlambdaMeetStepsSpec FlambdaMeetStepsProofs
  FlambdaMeetEnvSpec FlambdaMeetEnvProofs FlambdaJoinMeet
  FlambdaJoinMeetSpec FlambdaJoinMeetProofs FlambdaJoinWellFormedSpec
  FlambdaJoinWellFormedProofs FlambdaJoinEquationNamesSpec
  FlambdaJoinEquationNamesProofs FlambdaMeetKeepsSpec FlambdaMeetKeepsProofs
  FlambdaMeetTermsSpec FlambdaMeetTermsProofs FlambdaJoinMeetFitsSpec
  FlambdaJoinMeetFitsProofs FlambdaMeetExamplesSpec FlambdaJoinEnvSpec
  FlambdaJoinProofs FlambdaJoinRepairSpec FlambdaJoinRepairProofs
  FlambdaJoinInTermsSpec FlambdaJoinInTermsProofs.
From SimplifyAgainstModel Require Import FlambdaModelJoinOnRunsSpec
  FlambdaModelJoinValuedRunsSpec.
Import ListNotations.

Theorem model_join_with_guarantees_on_valued : model_join_with_guarantees_on_valued_statement.
Proof.
  intros A join_choices join_depth fuel mh avoid inputs target analysis Hmh
    Hsound Hinputs Hkinded Hagree Hfits Hfit_uses Hknow Hrelations_valued
    Hadds_valued Hjoin.
  destruct (model_join_with_guarantees_on_inputs A join_choices join_depth
              fuel mh avoid inputs target analysis Hmh Hinputs Hkinded Hagree
              Hfits Hfit_uses Hjoin)
    as [[Hinvariant [_ [_ [_ Hno_bottom]]]] [Hkeeps [Hintroduces Hanalysis]]].
  split; [ exact Hinvariant | ]. split; [ exact Hno_bottom | ].
  split; [ exact Hkeeps | ]. split; [ exact Hintroduces | ].
  split; [ exact Hanalysis | ].
  intros index use Hat.
  destruct (Typing_env.is_bottom use) eqn:Hbottom.
  { intros statics valuation [Hnot_bottom _].
    rewrite Hbottom in Hnot_bottom. discriminate Hnot_bottom. }
  intros statics valuation Hsat_use Hsat_source Hrun_values.
  pose proof Hrun_values as [Hstatics [Hvalues Htags]].
  assert (Hsource_values :
            ∀ x : variable,
              knows (source inputs) x ->
              ∃ v : value, lookup x valuation = Some v).
  { intros x Hx. apply Hvalues. exact (Hknow index use x Hat Hx). }
  destruct (join_with_run_found join_choices join_depth fuel mh avoid inputs
              target analysis Hjoin)
    as [envs [Hcut [Hempty | [s3 [relations3 [kept [equations
          [relation_equations [definitions Hrun]]]]]]]]].
  { (* The use is not bottom, so there is an environment to join. *)
    exfalso.
    destruct (cut_for_joins_has (cut_after inputs) (numbered_uses inputs) envs
                Hcut (numbered_uses_distinct inputs) index use
                (proj2 (numbered_uses_in inputs index use) Hat) Hbottom)
      as [level [_ Hlookup]].
    destruct envs; [ discriminate Hlookup | discriminate Hempty ]. }
  pose proof Hrun
    as [s1 [s2 [relations2 [Hcut' [Haliases [Hdelayed [Hloop Hadds]]]]]]].
  change (Join_env.cut_for_joins (cut_after inputs) (numbered_uses inputs)
          = Some envs) in Hcut'.
  destruct (inputs_first_phases join_choices join_depth fuel avoid inputs envs
              s1 s2 s3 relations2 relations3 Hinputs Hkinded Hagree Hcut'
              Haliases Hdelayed Hloop)
    as (Htrue3 & Hrelations3 & Hgrows3 & Hstate3 & Hnonempty3 & Hscoped3 & HX
        & HR & Hnames_kept & Hmade & Huse3 & Hinvariant3 & Hkinded3
        & Hsymbols3).
  assert (Huse : Join_env.joined_env s3 index = Some use).
  { apply Huse3. split; [ exact Hat | exact Hbottom ]. }
  pose proof (proj2 (proj2 Htrue3)) as Hsource3.
  apply (model_join_with_admits_use_outright A join_choices join_depth fuel
           mh avoid inputs target analysis envs s3 relations3 kept equations
           relation_equations definitions index use statics valuation Hmh
           Hsound Hinputs Hkinded Hagree Hfits Hfit_uses Hjoin Hrun Hat
           Hbottom Hstatics Hsat_use Hsat_source).
  - (* the blocks have tags *)
    intros simple v tag fields Hknown Heval Hblock.
    apply (Htags simple v tag fields); [ | exact Heval | exact Hblock ].
    intros x Hx. specialize (Hknown x Hx). unfold known_to in Hknown.
    apply orb_true_iff in Hknown. destruct Hknown as [H | H]; [ exact H | ].
    rewrite Hsource3 in H. exact (Hknow index use x Hat H).
  - (* the aliases have values *)
    apply (aliases_have_values_of_values (source inputs) s3 index use
             valuation Htrue3 Huse).
    + intros x _ Hx. exact (Hvalues x Hx).
    + intros x Hx _. rewrite Hsource3 in Hx. exact (Hsource_values x Hx).
  - (* the relations kept: the premise *)
    exact (Hrelations_valued envs s3 relations3 kept equations
             relation_equations definitions index use statics valuation Hrun
             Hat Hbottom Hsat_use Hsat_source Hrun_values).
  - (* the names of the equations: the premise *)
    exact (Hadds_valued envs s3 relations3 kept equations relation_equations
             definitions index use statics valuation Hrun Hat Hbottom
             Hsat_use Hsat_source Hrun_values).
Qed.
