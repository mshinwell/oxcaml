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


(* Proofs of the statements of FlambdaModelJoinExitsSpec.v. Nothing
   here needs review but that each theorem has the statement of its
   name. This file names the model only, and it moves to the model
   with its Spec file. Nothing is assumed. *)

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
  FlambdaModelJoinExitsSpec.
From SimplifyAgainstModel Require FlambdaModelExitsProofs.
Import ListNotations.

Local Open Scope Z_scope.

(* ======================================================================== *)
(* The contract in the machine, at the variables of the source              *)
(* ======================================================================== *)

(* A variable that may occur in terms in the target may occur in terms
   in the source. *)
Lemma target_terms_in_scope_in_source {A : Type} (avoid : list variable)
    (inputs : join_inputs A) (target : Typing_env.t) (x : variable) :
  join_keeps_source (source inputs) target ->
  join_introduces avoid inputs target ->
  in_scope_in_terms target x ->
  in_scope_in_terms (source inputs) x.
Proof.
  intros Hkeeps Hintroduces Hscope.
  destruct (Typing_env.mem None (source inputs) (Name_var x)) eqn:Hknown.
  - exact (in_scope_in_terms_kept _ _ x Hkeeps Hknown Hscope).
  - destruct (Hintroduces x (in_scope_in_terms_knows _ _ Hscope))
      as [Hnot_in_scope _].
    + unfold knows. rewrite Hknown. discriminate.
    + contradiction.
Qed.

Theorem join_guarantees_on_at_source : join_guarantees_on_at_source_statement.
Proof.
  intros run wf A avoid inputs target analysis index use statics vars
    valuation [_ [_ [Hkeeps [Hintroduces [_ Hadmits]]]]] Huse Hsat Hsource
    Hrun Hbound Hagrees.
  pose proof
    (fun x =>
       target_terms_in_scope_in_source avoid inputs target x Hkeeps
         Hintroduces)
    as Hscope.
  destruct (Hadmits index use Huse statics valuation Hsat Hsource Hrun)
    as [valuation'
          [Htarget [Hfrom_use [Hfrom_source [Hdefinitions Hnormal]]]]].
  split.
  { intros x Hx. exact (Hbound x (Hscope x Hx)). }
  exists valuation'. split; [ exact Htarget | ]. split.
  { intros x Hx. specialize (Hscope x Hx).
    rewrite (Hfrom_source x (in_scope_in_terms_knows _ _ Hscope)).
    exact (Hagrees x Hscope). }
  split; [ exact Hfrom_use | ]. split; [ exact Hfrom_source | ].
  split; [ exact Hdefinitions | exact Hnormal ].
Qed.

(* ======================================================================== *)
(* The exits of a body, and a join                                          *)
(* ======================================================================== *)

(* A variable that may occur in terms is mentioned. *)
Lemma in_scope_in_terms_mentions (tenv : Typing_env.t) (x : variable) :
  in_scope_in_terms tenv x -> typing_env_mentions tenv x.
Proof.
  unfold in_scope_in_terms, Typing_env.mem.
  destruct
    (Keyed.lookup name_eqb (Name_var x) (Typing_env.names_to_types tenv))
    as [[ty binding_time_and_mode] | ] eqn:Hlookup; [ | discriminate ].
  intros _. left. exists ty, binding_time_and_mode. exact Hlookup.
Qed.

Theorem joined_exits_admit : joined_exits_admit_statement.
Proof.
  intros good good_use good_h run well_formed A avoid tenv k params metadata
    body applications inputs target analysis Hshown Hsource Hknown Huses
    Hguarantees Hruns Htarget vars statics hp rd w handler_vars valuation0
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
  destruct (join_guarantees_on_at_source run well_formed A avoid inputs target
              analysis index use (exit_statics w) handler_vars valuation_use
              Hguarantees Hat Hsat' Hsat_source
              (Hruns index (tenv_use, args) use (exit_statics w) valuation
                 valuation' valuation_use (exit_values w) Hnth Hat Hgood
                 Hbind' Hat_use Hsat' Hgood_use Hsat_source)
              Hbound_source Hagrees_source')
    as [Hbound_target
          [valuation3
             [Hsat3 [Hagrees3 [Hknown_use [Hknown_source [Hdefs Hnormal]]]]]]].
  exists valuation3. split; [ exact Hbound_target | ].
  split; [ exact Hsat3 | ]. split; [ exact Hagrees3 | ].
  exact (Htarget index (tenv_use, args) use (exit_statics w) valuation
           valuation' valuation_use valuation3 (exit_values w) Hnth Hat Hgood
           Hbind' Hat_use Hsat' Hgood_use Hsat3 Hknown_use Hknown_source Hdefs
           Hnormal).
Qed.

Theorem target_good_always : target_good_always_statement.
Proof.
  intros A good good_use params applications inputs target analysis index
    application use statics valuation valuation' valuation_use valuation'' vs
    _ _ _ _ _ _ _ _ _ _ _ _.
  exact I.
Qed.

Theorem within_target_good : within_target_good_statement.
Proof.
  intros A good good_use good_h outer vars_outer params applications inputs
    target analysis Hknown Hknown_use Hfresh Htarget index application use
    statics valuation valuation' valuation_use valuation'' vs Hnth Hat
    [Hgood [Hsat_outer Hagrees_outer]] Hbind Hat_use Hsat_use Hgood_use Hsat
    Hfrom_use Hfrom_source Hdefs Hnormal.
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
             Hsat_use Hgood_use Hsat Hfrom_use Hfrom_source Hdefs Hnormal). }
  split.
  - exact (satisfied_but_coincide (fun _ : name => False) statics valuation
             valuation'' outer Hsame Hsat_outer).
  - intros x Hx.
    rewrite <- (Hsame x (in_scope_in_terms_mentions outer x Hx)).
    exact (Hagrees_outer x Hx).
Qed.

(* ======================================================================== *)
(* The environments that the model makes are shown                          *)
(* ======================================================================== *)

Theorem handler_env_source_shown : handler_env_source_shown_statement.
Proof.
  intros tenv params metadata source Henv statics vars valuation vs
    handler_vars valuation' Hbound Hsat Hagrees Hkinds _ Hbind Hbind'.
  destruct (handler_env_shows tenv params metadata source statics valuation
              vars vs handler_vars Henv (conj Hbound (conj Hsat Hagrees))
              Hkinds Hbind)
    as [valuation'' [Hbind'' [Hbound' [Hsat' Hagrees']]]].
  assert (valuation'' = valuation') as -> by congruence.
  split; [ exact Hsat' | ]. split; [ exact Hbound' | exact Hagrees' ].
Qed.

Theorem use_env_uses_shown : use_env_uses_shown_statement.
Proof.
  intros A good params metadata applications inputs Huses index
    [tenv_use args] Hnth.
  destruct (forall2_nth_left _ _ _ index _ Huses Hnth)
    as [[id use] [Hnth' [scope Huse]]].
  cbn [fst snd] in *. exists use. split; [ exists id; exact Hnth' | ].
  intros statics vars_use valuation vs valuation'
    [Hbound [Hsat [Hagrees _]]] Hargs Hkinds _ _ Hbind'.
  destruct (bind_params_some params vs vars_use) as [handler_vars Hbind].
  { symmetry.
    exact (bind_params_length params vs valuation valuation' Hbind'). }
  destruct (use_env_shows scope tenv_use params metadata args use statics
              valuation vars_use vs handler_vars Huse
              (conj Hbound (conj Hsat Hagrees)) Hargs Hkinds Hbind)
    as [valuation'' [Hbind'' [_ [Hsat' _]]]].
  assert (valuation'' = valuation') as -> by congruence.
  exists valuation'. split; [ intros x _; reflexivity | ].
  split; [ exact Hsat' | exact I ].
Qed.

Theorem joined_exits_admit_of_use_env : joined_exits_admit_of_use_env_statement.
Proof.
  intros good good_h run well_formed A avoid tenv k params metadata body
    applications inputs target analysis Hshown Hsource Hknown Huses
    Hguarantees Hruns Htarget.
  exact (joined_exits_admit good good_always good_h run well_formed A avoid
           tenv k params metadata body applications inputs target analysis
           Hshown
           (handler_env_source_shown tenv params metadata (source inputs)
              Hsource)
           Hknown
           (use_env_uses_shown A good params metadata applications inputs
              Huses)
           Hguarantees Hruns Htarget).
Qed.

(* ======================================================================== *)
(* No join                                                                  *)
(* ======================================================================== *)

Theorem source_shown_target_shown : source_shown_target_shown_statement.
Proof.
  intros good_start tenv params metadata source Hsource statics vars valuation
    vs handler_vars valuation' Hbound Hsat Hagrees _ Hkinds Hsubkinds _ Hbind
    Hbind'.
  destruct (Hsource statics vars valuation vs handler_vars valuation' Hbound
              Hsat Hagrees Hkinds Hsubkinds Hbind Hbind')
    as [Hsat' [Hbound' Hagrees']].
  split; [ exact Hbound' | ]. exists valuation'.
  split; [ intros x _; reflexivity | ].
  split; [ exact Hsat' | ]. split; [ exact Hagrees' | exact I ].
Qed.

Theorem unjoined_exits_admit : unjoined_exits_admit_statement.
Proof.
  intros good good_h good_start good_target tenv k params metadata body
    applications target Hshown Htarget Hstart Hgood_h vars statics hp rd w
    handler_vars valuation0
    [Hbound0 [Hsat0 [Hagrees0 Hgood0]]] Hclosed Hrange Hexit Hk Hkinds
    Hsubkinds
    Hbind.
  destruct (Hshown vars vars statics hp rd w valuation0
              (conj Hbound0
                 (conj Hsat0
                    (conj Hagrees0 (conj Hgood0 (conj Hsat0 Hagrees0)))))
              Hclosed Hrange Hexit Hk Hkinds Hsubkinds)
    as [use [vars_use [valuation
          [Hin [[_ [_ [_ [Hgood [Hsat Hagrees]]]]] _]]]]].
  destruct (bind_params_some params (exit_values w) valuation)
    as [valuation' Hbind'].
  { symmetry.
    exact (bind_params_length params (exit_values w) vars handler_vars Hbind).
  }
  destruct (Htarget (exit_statics w) vars valuation (exit_values w)
              handler_vars valuation' Hbound0 Hsat Hagrees
              (Hstart use (exit_statics w) valuation Hin Hgood) Hkinds
              Hsubkinds
              (proj1
                 (FlambdaModelExitsProofs.exit_in_range body vars statics hp
                    rd w Hrange Hexit))
              Hbind Hbind')
    as [Hbound'
          [valuation_target [Hat_target [Hsat' [Hagrees' Hgood_target]]]]].
  exists valuation_target. split; [ exact Hbound' | ].
  split; [ exact Hsat' | ]. split; [ exact Hagrees' | ].
  exact (Hgood_h use (exit_statics w) valuation valuation' valuation_target
           (exit_values w) Hin Hgood Hbind' Hat_target Hsat' Hgood_target).
Qed.

Theorem application_admits_starts : application_admits_starts_statement.
Proof.
  intros good params metadata tenv_use args target Hadmits statics vars
    valuation vs handler_vars [Hbound [Hsat [Hagrees _]]] Hargs Hkinds _ _
    Hbind.
  destruct (Hadmits statics vars vs handler_vars) as [Hbound' Hexists];
    try assumption.
  { split; [ exact Hbound | ]. exists valuation.
    split; [ exact Hsat | exact Hagrees ]. }
  destruct Hexists as [valuation' [Hsat' Hagrees']].
  exists valuation'. split; [ exact Hbound' | ]. split; [ exact Hsat' | ].
  split; [ exact Hagrees' | exact I ].
Qed.

(* ======================================================================== *)
(* The valuations in range have the property of the runs                    *)
(* ======================================================================== *)

Theorem known_in_range_run : known_in_range_run_statement.
Proof.
  intros use statics valuation Hvalid [Hstatics Hknown].
  split; [ exact Hvalid | ]. split.
  - intros x Hx. destruct (Hknown x Hx) as [v [Hv _]]. exists v. exact Hv.
  - intros simple v tag fields Hfree Heval Hblock.
    destruct simple as [x | sym | c]; simpl in Heval.
    + destruct (Hknown x) as [v' [Hv' Hrange]].
      { apply Hfree. simpl. left. reflexivity. }
      rewrite Hv' in Heval. injection Heval as <-.
      assert (Hone : env_in_range [(x, v')]).
      { intros y w [H | []]. injection H as _ <-. exact Hrange. }
      refine
        (proj1
           (proj2
              (in_range_blocks_have_tags statics [(x, v')] (Var x) v' tag
                 fields Hstatics Hone _ Hblock))).
      simpl. rewrite Pos.eqb_refl. reflexivity.
    + refine
        (proj1
           (proj2
              (in_range_blocks_have_tags statics [] (Symbol sym) v tag fields
                 Hstatics _ Heval Hblock))).
      intros y w [].
    + refine
        (proj1
           (proj2
              (in_range_blocks_have_tags statics [] (Const c) v tag fields
                 Hstatics _ Heval Hblock))).
      intros y w [].
Qed.

Theorem good_runs_in_range : good_runs_in_range_statement.
Proof.
  intros A good good_use params applications inputs Hgood index application
    use statics valuation valuation' valuation_use vs _ _ _ _ _ _ Huse _.
  destruct (Hgood use statics valuation_use Huse) as [Hvalid Hrange].
  exact (known_in_range_run use statics valuation_use Hvalid Hrange).
Qed.
