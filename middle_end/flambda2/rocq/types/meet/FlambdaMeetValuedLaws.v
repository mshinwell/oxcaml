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

(* The laws of the two relations that stand, in the contracts of a meet,
   for what is said of the equations: [keeps_equations_valued]
   (FlambdaMeetSpec.v) and [keeps_precisely] (FlambdaMeetValuedSpec.v).

   Nothing here is to be reviewed. The proofs of the functions of the
   meet use nothing of the first relation but these laws, so they hold
   as they are for the second (FlambdaMeetValidity.v). *)

From Stdlib Require Import ZArith List Bool Lia.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaContainerTypesSpec
  FlambdaContainerTypesProofs FlambdaSemanticsSpec FlambdaClosuresSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeGrammarProofs FlambdaTypeMeaningSpec FlambdaBindingTime
  FlambdaEnvAliases FlambdaEnvAliasesSpec FlambdaEnvAliasesProofs
  FlambdaTypingEnv FlambdaTypingEnvSpec FlambdaTypingEnvProofs
  FlambdaTypingEnvInvariantSpec FlambdaTypingEnvInvariantProofs
  FlambdaTypingEnvOperationsSpec FlambdaTypingEnvOperationsProofs
  FlambdaTypingEnvKindedSpec FlambdaTypingEnvKindedProofs
  FlambdaMeetGrammar FlambdaExpandHead FlambdaMeetEnv FlambdaMeet
  FlambdaMeetSpec FlambdaMeetValuedSpec.
Import ListNotations.

(* ======================================================================== *)
(* Names that the environment knows                                         *)
(* ======================================================================== *)

(* A name that has an equation in a level is bound. *)
Lemma equation_name_known (tenv : Typing_env.t)
    (one_level : Typing_env.One_level.t) (n : name) (ty : flambda_type) :
  typing_env_invariant tenv ->
  one_level ∈ Typing_env.current_level tenv :: Typing_env.prev_levels tenv ->
  (n, ty)
  ∈ Typing_env_level.equations (Typing_env.One_level.level one_level) ->
  Typing_env.mem None tenv n = true.
Proof.
  intros Hinvariant Hin Hequation.
  assert (Hall : (n, ty) ∈ all_equations tenv).
  { unfold all_equations, all_levels. apply in_flat_map.
    exists (Typing_env.One_level.level one_level).
    split; [ apply in_map; exact Hin | exact Hequation ]. }
  assert (Hbound :
    ∃ (ty' : flambda_type)
      (binding_time_and_mode : Binding_time.With_name_mode.t),
      Keyed.lookup name_eqb n (Typing_env.names_to_types tenv)
      = Some (ty', binding_time_and_mode)).
  { destruct (Keyed.lookup name_eqb n (all_equations tenv)) as [ ty' | ]
      eqn:Hlookup.
    - destruct (proj2 Hinvariant n ty' Hlookup)
        as [binding_time_and_mode Hfound].
      exists ty', binding_time_and_mode. exact Hfound.
    - exfalso. clear Hin Hequation. revert Hlookup Hall.
      generalize (all_equations tenv) as equations.
      induction equations as [ | [m ty0] equations IH ]; intros Hlookup Hall;
        [ contradiction | ].
      cbn in Hlookup. destruct (name_eqb n m) eqn:Hsame;
        [ discriminate Hlookup | ].
      destruct Hall as [ Heq | Hall ]; [ | exact (IH Hlookup Hall) ].
      injection Heq as -> _.
      rewrite (proj2 (name_eqb_eq _ _) eq_refl) in Hsame.
      discriminate Hsame. }
  destruct Hbound as (ty' & binding_time_and_mode & Hlookup).
  destruct n as [ x | sym ].
  - apply mem_var_lookup. exists ty', binding_time_and_mode. exact Hlookup.
  - destruct Hinvariant as [Hwf _].
    apply typing_env_well_formed_iff in Hwf.
    destruct Hwf as [[_ [_ [_ [_ [Hsymbols _]]]]] _].
    exact (Hsymbols sym ty' binding_time_and_mode Hlookup).
Qed.

(* A name that the environment knows has the same value, or none, under
   a valuation extended from another. *)
Lemma value_of_name_extended (tenv : Typing_env.t) (valuation valuation' : env)
    (n : name) :
  extended_from tenv valuation valuation' ->
  Typing_env.mem None tenv n = true ->
  value_of_name valuation' n = value_of_name valuation n.
Proof.
  intros Hextended Hmem.
  destruct n as [ x | sym ]; [ exact (Hextended x Hmem) | reflexivity ].
Qed.

(* ======================================================================== *)
(* The relation of the contract                                             *)
(* ======================================================================== *)

Lemma valued_refl (tenv : Typing_env.t) (valuation : env) :
  keeps_equations_valued tenv tenv valuation valuation.
Proof. intros cut_after Hvalued. exact Hvalued. Qed.

Lemma valued_trans (tenv1 tenv2 tenv3 : Typing_env.t)
    (valuation1 valuation2 valuation3 : env) :
  keeps_equations_valued tenv1 tenv2 valuation1 valuation2 ->
  keeps_equations_valued tenv2 tenv3 valuation2 valuation3 ->
  keeps_equations_valued tenv1 tenv3 valuation1 valuation3.
Proof.
  intros H12 H23 cut_after Hvalued. exact (H23 _ (H12 _ Hvalued)).
Qed.

(* A name that has a value is given a type. *)
Lemma valued_replace_equation (tenv : Typing_env.t) (n : name)
    (ty : flambda_type) (valuation : env) (v : value) :
  value_of_name valuation n = Some v ->
  keeps_equations_valued tenv (Typing_env.replace_equation tenv n ty)
    valuation valuation.
Proof.
  intros Hv cut_after Hvalued one_level m ty0 Hin Hscope Hequation.
  assert (Hframe := replace_equation_frame tenv n ty). cbv zeta in Hframe.
  destruct Hframe as (_ & Hprev & Hcurrent_scope & _).
  destruct Hin as [ <- | Hin ].
  - destruct (replace_equation_equations tenv n m ty ty0 Hequation)
      as [ [-> _] | Hold ]; [ exists v; exact Hv | ].
    apply (Hvalued (Typing_env.current_level tenv) m ty0);
      [ left; reflexivity | | exact Hold ].
    exact (eq_ind _ (fun scope => (cut_after < scope)%Z) Hscope _
             Hcurrent_scope).
  - rewrite Hprev in Hin.
    exact (Hvalued one_level m ty0 (or_intror Hin) Hscope Hequation).
Qed.

(* Two canonical elements are made aliases. *)
Lemma valued_add_alias (tenv : Typing_env.t)
    (canonical_element1 canonical_element2 : simple)
    (result : Typing_env.add_alias_result) (valuation : env) :
  Typing_env.add_alias tenv canonical_element1 canonical_element2
  = Some (Ok result) ->
  keeps_equations_valued tenv (Typing_env.add_alias_result_t result)
    valuation valuation.
Proof.
  intros Hadd.
  assert (Hframe := add_alias_frame tenv _ _ result Hadd).
  cbv zeta in Hframe.
  destruct Hframe as (_ & _ & Hprev & Hcurrent & _).
  intros cut_after Hvalued one_level n ty Hin.
  rewrite Hprev, Hcurrent in Hin. exact (Hvalued one_level n ty Hin).
Qed.

(* The same environment, under a valuation extended from the first. *)
Lemma valued_same_env (tenv : Typing_env.t) (valuation valuation' : env) :
  typing_env_invariant tenv ->
  extended_from tenv valuation valuation' ->
  keeps_equations_valued tenv tenv valuation valuation'.
Proof.
  intros Hinvariant Hextended cut_after Hvalued one_level n ty Hin Hscope
    Hequation.
  destruct (Hvalued one_level n ty Hin Hscope Hequation) as [v Hv].
  exists v. rewrite <- Hv.
  apply (value_of_name_extended tenv valuation valuation' n Hextended).
  exact (equation_name_known tenv one_level n ty Hinvariant Hin Hequation).
Qed.

(* A variable is defined. *)
Lemma valued_add_variable_definition (tenv : Typing_env.t) (x : variable)
    (k : flambda_kind) (name_mode : Name_mode.t) (valuation : env) :
  keeps_equations_valued tenv
    (Typing_env.add_variable_definition tenv x k name_mode) valuation
    valuation.
Proof.
  intros cut_after Hvalued one_level n ty Hin Hscope Hequation.
  destruct Hin as [ <- | Hin ].
  - exact (Hvalued (Typing_env.current_level tenv) n ty (or_introl eq_refl)
             Hscope Hequation).
  - exact (Hvalued one_level n ty (or_intror Hin) Hscope Hequation).
Qed.

(* ======================================================================== *)
(* The precise relation                                                     *)
(* ======================================================================== *)

Theorem precisely_gives (tenv tenv' : Typing_env.t)
    (valuation valuation' : env) :
  keeps_precisely tenv tenv' valuation valuation' ->
  keeps_equations_valued tenv tenv' valuation valuation'.
Proof.
  intros [Hadded _] cut_after Hvalued one_level n ty Hin Hscope Hequation.
  destruct (Hadded cut_after one_level n ty Hin Hscope Hequation)
    as [ [(level0 & ty0 & Hin0 & Hscope0 & Hequation0) Hkept] | Hv ];
    [ | exact Hv ].
  exact (Hkept (Hvalued level0 n ty0 Hin0 Hscope0 Hequation0)).
Qed.

Lemma precisely_refl (tenv : Typing_env.t) (valuation : env) :
  keeps_precisely tenv tenv valuation valuation.
Proof.
  split.
  - intros cut_after one_level n ty Hin Hscope Hequation. left.
    split; [ | intros Hv; exact Hv ].
    exists one_level, ty. split; [ exact Hin | ].
    split; [ exact Hscope | exact Hequation ].
  - intros x k Huntouched Hnone. split; [ exact Huntouched | exact Hnone ].
Qed.

Lemma precisely_trans (tenv1 tenv2 tenv3 : Typing_env.t)
    (valuation1 valuation2 valuation3 : env) :
  keeps_precisely tenv1 tenv2 valuation1 valuation2 ->
  keeps_precisely tenv2 tenv3 valuation2 valuation3 ->
  keeps_precisely tenv1 tenv3 valuation1 valuation3.
Proof.
  intros [Hadded12 Hstay12] [Hadded23 Hstay23]. split.
  - intros cut_after one_level n ty Hin Hscope Hequation.
    destruct (Hadded23 cut_after one_level n ty Hin Hscope Hequation)
      as [ [(level2 & ty2 & Hin2 & Hscope2 & Hequation2) Hkept23] | Hv ];
      [ | right; exact Hv ].
    destruct (Hadded12 cut_after level2 n ty2 Hin2 Hscope2 Hequation2)
      as [ [Hequated Hkept12] | Hv ].
    + left. split; [ exact Hequated | ].
      intros Hv. exact (Hkept23 (Hkept12 Hv)).
    + right. exact (Hkept23 Hv).
  - intros x k Huntouched Hnone.
    destruct (Hstay12 x k Huntouched Hnone) as [Huntouched2 Hnone2].
    exact (Hstay23 x k Huntouched2 Hnone2).
Qed.

Lemma precisely_replace_equation (tenv : Typing_env.t) (n : name)
    (ty : flambda_type) (valuation : env) (v : value) :
  value_of_name valuation n = Some v ->
  keeps_precisely tenv (Typing_env.replace_equation tenv n ty) valuation
    valuation.
Proof.
  intros Hv. split.
  - intros cut_after one_level m ty0 Hin Hscope Hequation.
    assert (Hframe := replace_equation_frame tenv n ty). cbv zeta in Hframe.
    destruct Hframe as (_ & Hprev & Hcurrent_scope & _).
    destruct Hin as [ <- | Hin ].
    + destruct (replace_equation_equations tenv n m ty ty0 Hequation)
        as [ [-> _] | Hold ]; [ right; exists v; exact Hv | ].
      left. split; [ | intros Hm; exact Hm ].
      exists (Typing_env.current_level tenv), ty0.
      split; [ left; reflexivity | ]. split; [ | exact Hold ].
      exact (eq_ind _ (fun scope => (cut_after < scope)%Z) Hscope _
               Hcurrent_scope).
    + left. split; [ | intros Hm; exact Hm ].
      exists one_level, ty0. rewrite Hprev in Hin.
      split; [ right; exact Hin | ]. split; [ exact Hscope | exact Hequation ].
  - intros x k [Hcanonical [binding_time_and_mode Hlookup]] Hnone.
    split; [ | exact Hnone ].
    assert (Hne : Name_var x <> n).
    { intros <-. change (lookup x valuation = Some v) in Hv.
      rewrite Hnone in Hv. discriminate Hv. }
    split.
    + unfold is_canonical. rewrite replace_equation_aliases.
      exact Hcanonical.
    + exists binding_time_and_mode.
      rewrite (replace_equation_lookup_other tenv n (Name_var x) ty Hne).
      exact Hlookup.
Qed.

(* The name demoted has a value, so it is no variable that is untouched
   and has none. *)
Lemma precisely_add_alias (tenv : Typing_env.t)
    (canonical_element1 canonical_element2 : simple)
    (result : Typing_env.add_alias_result) (valuation : env) (v : value) :
  aliases_consistent (Typing_env.aliases tenv) ->
  is_canonical (Typing_env.aliases tenv) canonical_element1 ->
  is_canonical (Typing_env.aliases tenv) canonical_element2 ->
  canonical_element1 <> canonical_element2 ->
  Typing_env.add_alias tenv canonical_element1 canonical_element2
  = Some (Ok result) ->
  value_of_name valuation (Typing_env.demoted_name result) = Some v ->
  keeps_precisely tenv (Typing_env.add_alias_result_t result) valuation
    valuation.
Proof.
  intros Hconsistent Hcanonical1 Hcanonical2 Hdifferent Hadd Hv.
  assert (Hframe := add_alias_frame tenv _ _ result Hadd).
  cbv zeta in Hframe.
  destruct Hframe
    as ((added & Hadded & Haliases & _ & Hdemoted) & _ & Hprev & Hcurrent
        & Hnames & _).
  split.
  - intros cut_after one_level n ty Hin Hscope Hequation. left.
    split; [ | intros Hn; exact Hn ].
    rewrite Hprev, Hcurrent in Hin. exists one_level, ty.
    split; [ exact Hin | ]. split; [ exact Hscope | exact Hequation ].
  - intros x k [Hcanonical [binding_time_and_mode Hlookup]] Hnone.
    split; [ | exact Hnone ]. split.
    + unfold is_canonical. rewrite Haliases.
      apply (add_is_canonical _ _ _ _ canonical_element1 canonical_element2
               added (Var x) Hconsistent Hcanonical1 Hcanonical2 Hdifferent
               Hadded).
      split; [ exact Hcanonical | ].
      rewrite <- Hdemoted. intros Heq.
      destruct (Typing_env.demoted_name result) as [ y | sym ];
        [ | discriminate Heq ].
      injection Heq as <-. change (lookup x valuation = Some v) in Hv.
      rewrite Hnone in Hv. discriminate Hv.
    + exists binding_time_and_mode. rewrite Hnames. exact Hlookup.
Qed.

Lemma precisely_same_env (tenv : Typing_env.t) (valuation valuation' : env) :
  typing_env_invariant tenv ->
  extended_from tenv valuation valuation' ->
  keeps_precisely tenv tenv valuation valuation'.
Proof.
  intros Hinvariant Hextended. split.
  - intros cut_after one_level n ty Hin Hscope Hequation. left. split.
    + exists one_level, ty. split; [ exact Hin | ].
      split; [ exact Hscope | exact Hequation ].
    + intros [v Hv]. exists v. rewrite <- Hv.
      apply (value_of_name_extended tenv valuation valuation' n Hextended).
      exact (equation_name_known tenv one_level n ty Hinvariant Hin
               Hequation).
  - intros x k Huntouched Hnone. split; [ exact Huntouched | ].
    rewrite <- Hnone. apply Hextended.
    destruct Huntouched as [_ [binding_time_and_mode Hlookup]].
    apply mem_var_lookup. eexists. eexists. exact Hlookup.
Qed.

Lemma precisely_add_variable_definition (tenv : Typing_env.t) (x : variable)
    (k : flambda_kind) (name_mode : Name_mode.t) (valuation : env) :
  Typing_env.mem None tenv (Name_var x) = false ->
  keeps_precisely tenv
    (Typing_env.add_variable_definition tenv x k name_mode) valuation
    valuation.
Proof.
  intros Hfresh. split.
  - intros cut_after one_level n ty Hin Hscope Hequation. left.
    split; [ | intros Hn; exact Hn ].
    destruct Hin as [ <- | Hin ].
    + exists (Typing_env.current_level tenv), ty.
      split; [ left; reflexivity | ]. split; [ exact Hscope | exact Hequation ].
    + exists one_level, ty. split; [ right; exact Hin | ].
      split; [ exact Hscope | exact Hequation ].
  - intros y ky [Hcanonical [binding_time_and_mode Hlookup]] Hnone.
    split; [ | exact Hnone ]. split; [ exact Hcanonical | ].
    exists binding_time_and_mode.
    rewrite add_variable_definition_lookup.
    destruct (name_eqb (Name_var y) (Name_var x)) eqn:Hsame;
      [ | exact Hlookup ].
    apply name_eqb_eq in Hsame. injection Hsame as ->.
    assert (Hmem : Typing_env.mem None tenv (Name_var x) = true).
    { apply mem_var_lookup. eexists. eexists. exact Hlookup. }
    rewrite Hmem in Hfresh. discriminate Hfresh.
Qed.
