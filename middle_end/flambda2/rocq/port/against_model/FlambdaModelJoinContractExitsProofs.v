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

(* The proofs of the statements of
   FlambdaModelJoinContractExitsSpec.v.

   THIS FILE NAMES THE MODEL ONLY, and no file of Simplify in Rocq. It
   continues against_model/FlambdaModelJoinExitsProofs.v.

   [join_result_admits_at_source], [contract_exits_admit] and
   [within_target_good_of_contract] are the proofs of
   [join_guarantees_on_at_source], [joined_exits_admit] and
   [within_target_good] of that file, by their steps, without the
   definitions of the analysis. The lemmas that those proofs apply
   are applied here by their names; no lemma is written again. *)

From Stdlib Require Import ZArith List Bool Lia.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec FlambdaValueSpec FlambdaSemanticsSpec FlambdaExitWorldSpec
  FlambdaBindersSpec FlambdaRunUnderSpec FlambdaInlineProofs
  FlambdaClosuresSpec FlambdaClosuresProofs FlambdaRangeSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaBindingTime FlambdaTypingEnv
  FlambdaTypingEnvSpec FlambdaTypingEnvProofs FlambdaTypingEnvInvariantSpec
  FlambdaTypingEnvRefinementSpec FlambdaTypingEnvRefinementProofs
  FlambdaTypingEnvRangeSpec FlambdaTypingEnvRangeProofs
  FlambdaJoinEnv FlambdaJoinSpec FlambdaJoinProofs FlambdaJoinInTermsSpec
  FlambdaSimplifyHandlersSpec FlambdaSimplifyPassSpec
  FlambdaSimplifyUsesSpec FlambdaSimplifyUsesProofs.
From SimplifyAgainstModel Require Import FlambdaModelJoinOnRunsSpec
  FlambdaModelJoinOnRunsProofs FlambdaModelExitsSpec
  FlambdaModelJoinExitsSpec FlambdaModelJoinExitsProofs
  FlambdaModelJoinContractSpec FlambdaModelJoinContractExitsSpec.
From SimplifyAgainstModel Require FlambdaModelExitsProofs.
Import ListNotations.

Local Open Scope Z_scope.

(* ======================================================================== *)
(* The contract in the machine, at the variables of the source              *)
(* ======================================================================== *)

Theorem join_result_admits_at_source : join_result_admits_at_source_statement.
Proof.
  intros run wf A avoid inputs target index use statics vars valuation
    [_ [_ [Hkeeps [Hintroduces Hadmits]]]] Huse Hsat Hsource Hrun Hbound
    Hagrees.
  pose proof
    (fun x =>
       target_terms_in_scope_in_source avoid inputs target x Hkeeps
         Hintroduces)
    as Hscope.
  destruct (Hadmits index use Huse statics valuation Hsat Hsource Hrun)
    as [valuation' [Htarget [Hfrom_use Hfrom_source]]].
  split.
  { intros x Hx. exact (Hbound x (Hscope x Hx)). }
  exists valuation'. split; [ exact Htarget | ]. split.
  { intros x Hx. specialize (Hscope x Hx).
    rewrite (Hfrom_source x (in_scope_in_terms_knows _ _ Hscope)).
    exact (Hagrees x Hscope). }
  split; [ exact Hfrom_use | exact Hfrom_source ].
Qed.

(* ======================================================================== *)
(* The exits of a body, and a join that has the contract                    *)
(* ======================================================================== *)

Theorem target_good_of_contract_gives : target_good_of_contract_gives_statement.
Proof.
  intros A good good_use good_h params applications inputs target analysis
    Htarget index application use statics valuation valuation' valuation_use
    valuation'' vs Hnth Hat Hgood Hbind Hat_use Hsat_use Hgood_use Hsat
    Hfrom_use Hfrom_source _ _.
  exact (Htarget index application use statics valuation valuation'
           valuation_use valuation'' vs Hnth Hat Hgood Hbind Hat_use Hsat_use
           Hgood_use Hsat Hfrom_use Hfrom_source).
Qed.

(* The proof of [joined_exits_admit] (FlambdaModelJoinExitsProofs.v),
   by its steps, with [join_result_admits_at_source] in the place of
   [join_guarantees_on_at_source]. *)
Theorem contract_exits_admit : contract_exits_admit_statement.
Proof.
  intros good good_use good_h run well_formed A avoid tenv k params metadata
    body applications inputs target Hshown Hsource Hknown Huses Hcontract
    Hruns Htarget vars statics hp rd w handler_vars valuation0
    [Hbound0 [Hsat0 [Hagrees0 Hgood0]]] Hclosed Hrange Hexit Hk Hkinds
    Hsubkinds
    Hbind.
  destruct (Hshown vars vars statics hp rd w valuation0
              (conj Hbound0
                 (conj Hsat0
                    (conj Hagrees0 (conj Hgood0 (conj Hsat0 Hagrees0)))))
              Hclosed Hrange Hexit Hk Hkinds Hsubkinds)
    as [[tenv_use args] [vars_use [valuation [Hin [Hstart_use [Hargs _]]]]]].
  cbn [fst snd] in *.
  pose proof Hstart_use
    as [Hbound_use [Hsat_use [Hagrees_use [Hgood [Hsat Hagrees]]]]].
  pose proof (Hknown (tenv_use, args)) as Hknown_here.
  cbn [fst] in Hknown_here.
  apply In_nth_error in Hin. destruct Hin as [index Hnth].
  destruct (Huses index (tenv_use, args) Hnth) as [use [Hat Huse]].
  unfold use_shown in Huse. cbn [fst snd] in Huse.
  destruct (bind_params_some params (exit_values w) valuation)
    as [valuation' Hbind'].
  { symmetry.
    exact (bind_params_length params (exit_values w) vars handler_vars Hbind).
  }
  destruct
    (Huse (exit_statics w) vars_use valuation (exit_values w) valuation'
       (conj Hbound_use (conj Hsat_use (conj Hagrees_use Hgood))) Hargs
       Hkinds Hsubkinds
       (proj1
          (FlambdaModelExitsProofs.exit_in_range body vars statics hp rd w
             Hrange Hexit))
       Hbind')
    as [valuation_use [Hat_use [Hsat' Hgood_use]]].
  destruct (Hsource (exit_statics w) vars valuation (exit_values w)
              handler_vars valuation' Hbound0 Hsat Hagrees Hkinds Hsubkinds
              Hbind Hbind')
    as [Hsat'' [Hbound_source Hagrees_source]].
  assert (Hsame :
            ∀ x : variable,
              typing_env_mentions (source inputs) x ->
              lookup x valuation' = lookup x valuation_use).
  { intros x Hx. symmetry. apply Hat_use.
    exact (Hknown_here x (nth_error_In _ _ Hnth) Hx). }
  pose proof
    (satisfied_but_coincide (fun _ : name => False) (exit_statics w)
       valuation' valuation_use (source inputs) Hsame Hsat'')
    as Hsat_source.
  assert (Hagrees_source' :
            agrees_in_terms (source inputs) valuation_use handler_vars).
  { intros x Hx.
    rewrite <- (Hsame x (in_scope_in_terms_mentions (source inputs) x Hx)).
    exact (Hagrees_source x Hx). }
  destruct (join_result_admits_at_source run well_formed A avoid inputs target
              index use (exit_statics w) handler_vars valuation_use Hcontract
              Hat Hsat' Hsat_source
              (Hruns index (tenv_use, args) use (exit_statics w) valuation
                 valuation' valuation_use (exit_values w) Hnth Hat Hgood
                 Hbind' Hat_use Hsat' Hgood_use Hsat_source)
              Hbound_source Hagrees_source')
    as [Hbound_target
          [valuation3 [Hsat3 [Hagrees3 [Hknown_use Hknown_source]]]]].
  exists valuation3. split; [ exact Hbound_target | ].
  split; [ exact Hsat3 | ]. split; [ exact Hagrees3 | ].
  exact (Htarget index (tenv_use, args) use (exit_statics w) valuation
           valuation' valuation_use valuation3 (exit_values w) Hnth Hat Hgood
           Hbind' Hat_use Hsat' Hgood_use Hsat3 Hknown_use Hknown_source).
Qed.

Theorem target_good_of_contract_always : target_good_of_contract_always_statement.
Proof.
  intros A good good_use params applications inputs target index application
    use statics valuation valuation' valuation_use valuation'' vs _ _ _ _ _ _
    _ _ _ _.
  exact I.
Qed.

(* The proof of [within_target_good] (FlambdaModelJoinExitsProofs.v),
   by its steps. *)
Theorem within_target_good_of_contract : within_target_good_of_contract_statement.
Proof.
  intros A good good_use good_h outer vars_outer params applications inputs
    target Hknown Hknown_use Hfresh Htarget index application use statics
    valuation valuation' valuation_use valuation'' vs Hnth Hat
    [Hgood [Hsat_outer Hagrees_outer]] Hbind Hat_use Hsat_use Hgood_use Hsat
    Hfrom_use Hfrom_source.
  assert (Hsame :
            ∀ x : variable,
              typing_env_mentions outer x ->
              lookup x valuation = lookup x valuation'').
  { intros x Hx. rewrite (Hfrom_source x (Hknown x Hx)).
    rewrite (Hat_use x
               (or_introl
                  (Hknown_use application x (nth_error_In _ _ Hnth) Hx))).
    symmetry.
    exact (bind_params_lookup_other x params vs valuation valuation'
             (Hfresh x Hx) Hbind). }
  split.
  { exact (Htarget index application use statics valuation valuation'
             valuation_use valuation'' vs Hnth Hat Hgood Hbind Hat_use
             Hsat_use Hgood_use Hsat Hfrom_use Hfrom_source). }
  split.
  - exact (satisfied_but_coincide (fun _ : name => False) statics valuation
             valuation'' outer Hsame Hsat_outer).
  - intros x Hx.
    rewrite <- (Hsame x (in_scope_in_terms_mentions outer x Hx)).
    exact (Hagrees_outer x Hx).
Qed.
