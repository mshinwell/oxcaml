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


(* Proofs of the statements of FlambdaModelJoinOnRunsSpec.v. Nothing
   here needs review but that each theorem has the statement of its
   name. This file names the model only, and it moves to the model
   with its Spec file. Nothing is assumed. *)

From Stdlib Require Import ZArith List Bool Lia.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec FlambdaValueSpec FlambdaSemanticsSpec
  FlambdaContextWhereSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaBindingTime FlambdaTypingEnv
  FlambdaTypingEnvSpec FlambdaTypingEnvInvariantSpec
  FlambdaTypingEnvRefinementSpec FlambdaJoinEnv FlambdaJoinSpec
  FlambdaJoinProofs FlambdaMeetGrammar FlambdaMeetEnv FlambdaMeet
  FlambdaMeetSpec FlambdaJoinMeet FlambdaJoinMeetSpec
  FlambdaJoinMeetFitsSpec FlambdaJoinInTermsSpec FlambdaJoinInTermsProofs
  FlambdaSimplifyHandlersSpec FlambdaSimplifyPassSpec
  FlambdaSimplifyUsesSpec FlambdaSimplifyUsesProofs.
From SimplifyAgainstModel Require Import FlambdaModelJoinOnRunsSpec.
Import ListNotations.

Local Open Scope Z_scope.

(* ======================================================================== *)
(* The contract of a join, for the runs that have a property                *)
(* ======================================================================== *)

Theorem join_guarantees_on_all_runs : join_guarantees_on_all_runs_statement.
Proof.
  intros wf A avoid inputs target analysis. split.
  - intros [H1 [H2 [H3 [H4 [H5 H6]]]]].
    split; [ exact H1 | ]. split; [ exact H2 | ]. split; [ exact H3 | ].
    split; [ exact H4 | ]. split; [ exact H5 | ].
    intros index use Huse statics valuation Hsat Hsource.
    exact (H6 index use Huse statics valuation Hsat Hsource I).
  - intros [H1 [H2 [H3 [H4 [H5 H6]]]]].
    split; [ exact H1 | ]. split; [ exact H2 | ]. split; [ exact H3 | ].
    split; [ exact H4 | ]. split; [ exact H5 | ].
    intros index use Huse statics valuation Hsat Hsource _.
    exact (H6 index use Huse statics valuation Hsat Hsource).
Qed.

Theorem join_guarantees_on_where_read : join_guarantees_on_where_read_statement.
Proof.
  intros wf A avoid inputs target analysis. split; intros H; exact H.
Qed.

Theorem join_guarantees_on_fewer_runs : join_guarantees_on_fewer_runs_statement.
Proof.
  intros run run' wf A avoid inputs target analysis Hruns
    [H1 [H2 [H3 [H4 [H5 H6]]]]].
  split; [ exact H1 | ]. split; [ exact H2 | ]. split; [ exact H3 | ].
  split; [ exact H4 | ]. split; [ exact H5 | ].
  intros index use Huse statics valuation Hsat Hsource Hrun.
  exact (H6 index use Huse statics valuation Hsat Hsource
           (Hruns index use statics valuation Huse Hrun)).
Qed.

(* ======================================================================== *)
(* In the machine                                                           *)
(* ======================================================================== *)

(* A variable that may occur in terms in the target may occur in terms
   at a use. *)
Lemma target_terms_in_scope_at_use {A : Type} (avoid : list variable)
    (inputs : join_inputs A) (target : Typing_env.t) (index : Index.t)
    (use : Typing_env.t) (x : variable) :
  join_keeps_source (source inputs) target ->
  join_introduces avoid inputs target ->
  terms_in_scope_at_uses inputs ->
  use_at inputs index use ->
  in_scope_in_terms target x ->
  in_scope_in_terms use x.
Proof.
  intros Hkeeps Hintroduces Hterms Huse Hscope.
  apply (Hterms index use x Huse).
  destruct (Typing_env.mem None (source inputs) (Name_var x)) eqn:Hknown.
  - exact (in_scope_in_terms_kept _ _ x Hkeeps Hknown Hscope).
  - destruct (Hintroduces x (in_scope_in_terms_knows _ _ Hscope))
      as [Hnot_in_scope _].
    + unfold knows. rewrite Hknown. discriminate.
    + contradiction.
Qed.

Theorem join_guarantees_on_in_machine : join_guarantees_on_in_machine_statement.
Proof.
  intros run wf A avoid inputs target analysis index use statics vars
    valuation [_ [_ [Hkeeps [Hintroduces [_ Hadmits]]]]] Hterms Huse Hbound
    Hsat Hsource Hagrees Hrun.
  pose proof
    (fun x =>
       target_terms_in_scope_at_use avoid inputs target index use x Hkeeps
         Hintroduces Hterms Huse)
    as Hscope.
  destruct (Hadmits index use Huse statics valuation Hsat Hsource Hrun)
    as [valuation' [Htarget [Hfrom_use [Hfrom_source [_ Hdefinitions]]]]].
  split.
  { intros x Hx. apply Hbound. apply Hscope. exact Hx. }
  exists valuation'. split; [ exact Htarget | ]. split.
  { intros x Hx. specialize (Hscope x Hx).
    rewrite (Hfrom_use x (in_scope_in_terms_knows _ _ Hscope)).
    exact (Hagrees x Hscope). }
  split; [ exact Hfrom_use | ]. split; [ exact Hfrom_source | ].
  intros x simples kind simple Hlookup Hfind Hnormal.
  destruct (eval_simple_in_terms use valuation vars simple Hbound Hagrees
              Hnormal)
    as [v [Hvars Hvaluation]].
  rewrite Hvars.
  exact (Hdefinitions x simples kind simple v Hlookup Hfind Hvaluation).
Qed.

(* ======================================================================== *)
(* The transcribed join, with a meet that is given, on runs with values     *)
(* ======================================================================== *)

Theorem model_join_with_guarantees_on : model_join_with_guarantees_on_statement.
Proof.
  intros A join_choices join_depth fuel mh avoid inputs target analysis Hmh
    Hsound Hinputs Hkinded Hagree Hfits Hfit_uses Hknow Hjoin Hdefined.
  destruct (model_join_with_guarantees_on_inputs A join_choices join_depth
              fuel mh avoid inputs target analysis Hmh Hinputs Hkinded Hagree
              Hfits Hfit_uses Hjoin)
    as [[Hinvariant [_ [_ [_ Hno_bottom]]]] [Hkeeps [Hintroduces Hanalysis]]].
  split; [ exact Hinvariant | ]. split; [ exact Hno_bottom | ].
  split; [ exact Hkeeps | ]. split; [ exact Hintroduces | ].
  split; [ exact Hanalysis | ].
  intros index use Hat.
  destruct (Typing_env.is_bottom use) eqn:Hbottom.
  - intros statics valuation [Hnot_bottom _].
    rewrite Hbottom in Hnot_bottom. discriminate Hnot_bottom.
  - exact (model_join_with_admits_use_on A join_choices join_depth fuel mh
             avoid inputs target analysis index use Hmh Hsound Hinputs
             Hkinded Hagree Hfits Hfit_uses Hknow Hjoin Hat Hbottom
             (kept_defined_at_uses_b_sound A inputs analysis index use
                Hdefined Hat Hbottom)).
Qed.

(* ======================================================================== *)
(* The handler of a continuation, under a join that has the contract        *)
(* ======================================================================== *)

Theorem let_cont_handler_joined_on : let_cont_handler_joined_on_statement.
Proof.
  intros inv run well_formed A avoid scope tenv k params metadata handler
    handler' body applications inputs target analysis Hkept Hleaf Hsource
    Huses Hguarantees Hruns Hhandler vars conts statics hp rd Hinv Hsat.
  apply (leaf_refines_from inv tenv k params metadata handler handler' body
           applications Hkept Hleaf);
    [ | exact Hinv | exact Hsat ].
  intros index tenv_use args statics' hp' rd' valuation vars' conts' vs
    handler_vars Hnth Hshows Hshows_use Hargs Hkinds Hbind Hinv_handler.
  apply Hhandler; [ exact Hinv_handler | ].
  destruct (forall2_nth_left _ _ _ index _ Huses Hnth)
    as [[id use] [Hnth' Huse]].
  cbn [fst snd] in Huse.
  assert (Hat : use_at inputs index use) by (exists id; exact Hnth').
  assert (Hterms : terms_in_scope_at_uses inputs).
  { intros index' use' x [id' Hnth_use] Hx.
    destruct (forall2_nth_right _ _ _ index' _ Huses Hnth_use)
      as [[tenv_use' args'] [Hnth_app Huse']].
    cbn [fst snd] in Huse'.
    apply (use_env_in_scope scope tenv_use' params metadata args' use' x
             Huse').
    destruct (handler_env_in_scope tenv params metadata (source inputs) x
                Hsource Hx)
      as [Hin | Hscope]; [ left; exact Hin | right ].
    apply (leaf_uses_in_scope tenv k body applications tenv_use' args' x
             Hleaf (nth_error_In _ _ Hnth_app)).
    exact Hscope. }
  destruct (use_env_shows scope tenv_use params metadata args use statics'
              valuation vars' vs handler_vars Huse Hshows_use Hargs Hkinds
              Hbind)
    as [valuation' [Hbind' [Hbound' [Hsat' Hagrees']]]].
  destruct (handler_env_shows tenv params metadata (source inputs) statics'
              valuation vars' vs handler_vars Hsource Hshows Hkinds Hbind)
    as [valuation'' [Hbind'' [_ [Hsat'' _]]]].
  assert (valuation'' = valuation') as -> by congruence.
  destruct (join_guarantees_on_in_machine run well_formed A avoid inputs
              target analysis index use statics' handler_vars valuation'
              Hguarantees Hterms Hat Hbound' Hsat' Hsat'' Hagrees'
              (Hruns index use handler_vars conts' statics' hp' rd'
                 valuation' Hat Hinv_handler Hbound' Hsat' Hsat'' Hagrees'))
    as [Hbound_target [valuation3 [Hsat3 [Hagrees3 _]]]].
  split; [ exact Hbound_target | ]. exists valuation3.
  split; [ exact Hsat3 | exact Hagrees3 ].
Qed.

Theorem let_cont_handler_joined_under : let_cont_handler_joined_under_statement.
Proof.
  intros run well_formed A avoid scope tenv k params metadata handler
    handler' body applications inputs target analysis Hleaf Hsource Huses
    Hguarantees Hruns Hhandler vars conts statics hp rd Hsat.
  apply (let_cont_handler_joined_on (fun _ : state => True) run well_formed
           A avoid scope tenv k params metadata handler handler' body
           applications inputs target analysis);
    try assumption.
  - intros s s' _ _. exact I.
  - intros vars' conts' statics' hp' rd' _ Hsat'.
    exact (Hhandler vars' conts' statics' hp' rd' Hsat').
  - exact I.
Qed.
