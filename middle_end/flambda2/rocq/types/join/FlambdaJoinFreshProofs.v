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

(* The proofs of the statements of FlambdaJoinFreshSpec.v. This file
   needs no review.

   Four proofs are proofs of FlambdaJoinOwnProofs.v, adapted:
   - [last_phase_satisfied_fresh] is [last_phase_satisfied_on_runs]:
     each of the two extensions is added by the lemma of this file
     for an extension whose equations may be on variables that have
     no value ([add_env_extension_fresh]), and what that lemma
     concludes of the equations of the target is not concluded;
   - [join_with_admits_use_fresh] is [join_with_admits_use_on_runs],
     with that lemma;
   - [join_on_runs_admits_fresh] is [join_on_runs_admits], with that
     lemma: a variable that the join has brought in is known to the
     use, or is one that the test is about; and a variable brought
     in may not occur in terms, so the run is admitted where the
     last phase starts;
   - [join_on_runs_admits_fresh_on] is [join_on_runs_admits_on], with
     that theorem.
   The others are new: the third law, of the model's meet and of the
   guarded meet; one equation on a variable that is fresh
   ([add_equation0_fresh], by the definitions of the functions of
   the meet's environment); one equation on a name that has a value
   ([add_equation0_valued], by [add_equation_on],
   FlambdaMeetRunsProofs.v); the induction over the equations of an
   extension ([add_equations0_fresh]); what the test on the
   relations says; that the test says true where the use knows the
   variables brought in ([brought_in_known_gives_fresh], with one
   part of the proof of [join_on_runs_admits]: a variable brought in
   is known to the target); and the model's own join. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec FlambdaContainerTypesProofs FlambdaSemanticsSpec
  FlambdaClosuresSpec
  FlambdaNameAbstractionSpec FlambdaNameAbstractionProofs.
From OxCamlFlambda2Types Require Import FlambdaMeetScopesProofs
  FlambdaMeetFuelSpec FlambdaMeetFuelProofs FlambdaMeetClosuresSpec
  FlambdaMeetClosuresProofs FlambdaMeetExamplesProofs FlambdaEnvAliases
  FlambdaEnvAliasesSpec FlambdaEnvAliasesProofs
  FlambdaTypingEnvOperationsSpec FlambdaTypingEnvOperationsProofs
  FlambdaTypingEnvProofs FlambdaTypeMeaningProofs.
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
  FlambdaJoinInTermsSpec FlambdaJoinInTermsProofs FlambdaJoinBroughtInSpec
  FlambdaJoinBroughtInProofs FlambdaMeetTerminationSpec
  FlambdaMeetTerminationProofs FlambdaMeetRunsSpec FlambdaMeetRunsProofs
  FlambdaJoinMeetChecked FlambdaJoinMeetCheckedSpec
  FlambdaJoinMeetCheckedProofs FlambdaJoinMeetOwnSpec FlambdaJoinMeetOwnProofs
  FlambdaJoinOwnSpec FlambdaJoinOwnProofs FlambdaJoinFreshSpec.
Import ListNotations.

(* ======================================================================== *)
(* The third law of a meet                                                  *)
(* ======================================================================== *)

Theorem meet_answers_left_of_unknown
  : meet_answers_left_of_unknown_statement.
Proof.
  intros join choices fuel menv expanded1 expanded2 result Hbottom Hunknown
    Hmeet.
  destruct fuel as [ | fuel ]; [ discriminate Hmeet | ].
  cbn [Meet.meet_expanded_head] in Hmeet.
  unfold meet_expanded_head_step in Hmeet.
  unfold Expanded_type.is_bottom in Hbottom.
  unfold Expanded_type.is_unknown in Hunknown.
  destruct (Expanded_type.descr expanded1);
    destruct (Expanded_type.descr expanded2);
    try discriminate Hbottom; try discriminate Hunknown;
    cbn in Hmeet; injection Hmeet as <-;
    [ right; reflexivity | left; reflexivity ].
Qed.

Theorem guarded_meet_answers_left_of_unknown
  : guarded_meet_answers_left_of_unknown_statement.
Proof.
  intros join_depth fuel menv expanded1 expanded2 result Hbottom Hunknown
    Hmeet.
  unfold guarded_meet, where_answers in Hmeet.
  destruct (checked_meet join_depth fuel menv expanded1 expanded2);
    [ | discriminate Hmeet ].
  exact (meet_answers_left_of_unknown _ _ _ menv expanded1 expanded2 result
           Hbottom Hunknown Hmeet).
Qed.

(* ======================================================================== *)
(* One equation                                                             *)
(* ======================================================================== *)

(* An equation on a variable that is fresh, of a type that is plain:
   the environment answered has the typing environment given, or that
   one with the type of the variable replaced. *)
Lemma add_equation0_fresh (mh : meet_expanded_head) (menv : Meet_env.t)
    (x : variable) (ty : flambda_type) (result : Or_bottom.t Meet_env.t) :
  answers_left_of_unknown mh ->
  fresh_and_plain menv x ty = true ->
  Meet_env.add_equation0 true menv (Name_var x) ty mh = Some result ->
  ∃ menv' : Meet_env.t,
    result = Or_bottom.Ok menv'
    ∧ (Meet_env.typing_env menv' = Meet_env.typing_env menv
       ∨ ∃ ty' : flambda_type,
           Meet_env.typing_env menv'
           = Typing_env.replace_equation (Meet_env.typing_env menv)
               (Name_var x) ty').
Proof.
  intros Hleft Hfresh Hadd.
  unfold fresh_and_plain in Hfresh.
  destruct (get_alias_opt ty) as [ alias | ] eqn:Halias;
    [ discriminate Hfresh | ].
  destruct (Expanded_type.of_non_alias_type ty) as [ expanded | ]
    eqn:Hexpanded; [ | discriminate Hfresh ].
  apply andb_true_iff in Hfresh. destruct Hfresh as [Hfresh Hsingleton].
  apply andb_true_iff in Hfresh. destruct Hfresh as [Hfresh Hfind].
  apply andb_true_iff in Hfresh. destruct Hfresh as [Hbottom Hcanonical].
  apply negb_true_iff in Hbottom.
  unfold Meet_env.add_equation0, Meet_env.add_equation_on_simple0 in Hadd.
  cbn [simple_of_name] in Hadd.
  rewrite Halias, Hexpanded in Hadd. cbv beta iota in Hadd.
  unfold Meet_env.add_concrete_equation_on_simple in Hadd.
  apply (proj1 (simple_equal_decides_equality _ _)) in Hcanonical.
  rewrite Hcanonical in Hadd.
  unfold Meet_env.add_or_delay_concrete_equation_on_canonical in Hadd.
  cbn [Meet_env.add_or_delay_concrete_equation_on_canonical_fuel] in Hadd.
  unfold Meet_env.add_or_delay_concrete_equation_on_canonical_name_with
    in Hadd.
  destruct (Keyed.among name_eqb (Name_var x)
              (Meet_env.adding_equations_for_names menv)).
  - injection Hadd as <-. exists menv.
    split; [ reflexivity | left; reflexivity ].
  - unfold Meet_env.adding_equation_for_name,
      Meet_env.add_concrete_equation_on_canonical_name_with in Hadd.
    cbn [Meet_env.typing_env] in Hadd.
    destruct (Typing_env.find (Meet_env.typing_env menv) (Name_var x)
                (Some (Expanded_type.kind expanded)))
      as [ existing | ]; [ | discriminate Hfind ].
    destruct (Expanded_type.of_non_alias_type existing)
      as [ existing' | ]; [ | discriminate Hfind ].
    cbv beta iota in Hadd.
    match type of Hadd with
    | context [ mh ?env expanded existing' ] =>
      destruct (mh env expanded existing') as [ answer | ] eqn:Hmeet;
        [ | discriminate Hadd ];
        destruct (Hleft env expanded existing' answer Hbottom Hfind Hmeet)
          as [-> | ->]
    end.
    + unfold Meet_env.record_result in Hadd. cbv zeta in Hadd.
      cbn [Meet_env.typing_env simple_of_name] in Hadd.
      rewrite Hcanonical in Hadd.
      cbn [simple_equal] in Hadd. rewrite Pos.eqb_refl in Hadd.
      cbv iota in Hadd.
      unfold Meet_env.replace_concrete_equation in Hadd.
      destruct (must_be_singleton (Expanded_type.to_type expanded))
        as [ [ const | ] | ]; try discriminate Hsingleton.
      destruct (get_alias_opt (Expanded_type.to_type expanded));
        [ discriminate Hsingleton | ].
      cbn in Hadd. injection Hadd as <-. eexists.
      split; [ reflexivity | right; eexists; reflexivity ].
    + injection Hadd as <-. eexists.
      split; [ reflexivity | left; reflexivity ].
Qed.

(* An equation on a name that has a value, of a type that the value
   has: by the theorem of the meet's environment on the runs of a
   predicate ([add_equation_on], FlambdaMeetRunsProofs.v). The answer
   is not bottom, since a valuation satisfies it. *)
Lemma add_equation0_valued (good : run_predicate) (mh : meet_expanded_head)
    (statics : static_env) (valuation : env) (menv : Meet_env.t) (n : name)
    (ty : flambda_type) (v : value) (result : Or_bottom.t Meet_env.t) :
  handed_on good ->
  meet_expanded_head_keeps mh ->
  meet_expanded_head_sound_on good mh ->
  typing_env_fits (Meet_env.typing_env menv) ->
  type_fits (Meet_env.typing_env menv) ty ->
  simple_of_kind (Meet_env.typing_env menv) (simple_of_name n) (kind ty) ->
  statics_valid statics ->
  satisfied_on good statics valuation (Meet_env.typing_env menv) ->
  value_of_name valuation n = Some v ->
  type_satisfied statics valuation v ty ->
  Meet_env.add_equation0 true menv n ty mh = Some result ->
  ∃ (menv' : Meet_env.t) (valuation' : env),
    result = Or_bottom.Ok menv'
    ∧ extended_from (Meet_env.typing_env menv) valuation valuation'
    ∧ satisfied_on good statics valuation' (Meet_env.typing_env menv').
Proof.
  intros Hhanded Hkeeps Hsound Hfits Hty Hkind Hstatics Hsatisfied Hvalue Hv
    Hadd.
  assert (Hadd' :
            Meet_env.add_equation menv n ty mh
            = Some
                match result with
                | Or_bottom.Ok menv' => menv'
                | Or_bottom.Bottom => Meet_env.make_bottom menv
                end).
  { unfold Meet_env.add_equation. rewrite Hadd.
    destruct result; reflexivity. }
  destruct (add_equation_on good mh statics valuation menv _ n ty v Hhanded
              Hkeeps Hsound Hfits Hty Hkind Hstatics Hsatisfied Hvalue Hv
              Hadd') as [valuation' [Hextended [Hsatisfied' _]]].
  destruct result as [ menv' | ].
  - exists menv', valuation'. split; [ reflexivity | ].
    split; [ exact Hextended | exact Hsatisfied' ].
  - exfalso.
    pose proof (satisfied_not_bottom statics valuation' _ (proj1 Hsatisfied'))
      as Hnot_bottom.
    discriminate Hnot_bottom.
Qed.

(* ======================================================================== *)
(* The equations of an extension                                            *)
(* ======================================================================== *)

(* The equations of a list, added one after the other: each is on a
   name that has a value, of a type that the value has; or on a
   variable that [unknown] names, which is then fresh, with a type
   that is plain. *)
Lemma add_equations0_fresh (good : run_predicate) (mh : meet_expanded_head)
    (unknown : variable -> bool) (statics : static_env) :
  handed_on good ->
  meet_expanded_head_keeps mh ->
  meet_expanded_head_sound_on good mh ->
  answers_left_of_unknown mh ->
  statics_valid statics ->
  ∀ (equations : list (name * flambda_type)) (menv : Meet_env.t)
    (valuation : env) (result : Or_bottom.t Meet_env.t),
    typing_env_fits (Meet_env.typing_env menv) ->
    (∀ (n : name) (ty : flambda_type),
       (n, ty) ∈ equations ->
       type_fits (Meet_env.typing_env menv) ty
       ∧ simple_of_kind (Meet_env.typing_env menv) (simple_of_name n)
           (kind ty)) ->
    satisfied_on good statics valuation (Meet_env.typing_env menv) ->
    equations_true_at statics valuation equations ->
    (∀ (n : name) (ty : flambda_type),
       (n, ty) ∈ equations ->
       value_of_name valuation n = None ->
       ∃ x : variable, n = Name_var x ∧ unknown x = true) ->
    added_fresh mh unknown menv equations = true ->
    Meet_env.add_equations0 true menv equations mh = Some result ->
    ∃ (menv' : Meet_env.t) (valuation' : env),
      result = Or_bottom.Ok menv'
      ∧ extended_from (Meet_env.typing_env menv) valuation valuation'
      ∧ satisfied_on good statics valuation' (Meet_env.typing_env menv').
Proof.
  intros Hhanded Hkeeps Hsound Hleft Hstatics equations.
  induction equations as [ | [n ty] equations IH ];
    intros menv valuation result Hfits Hall Hsatisfied Htrue Hunknown Hfresh
      Hadd.
  - cbn in Hadd. injection Hadd as <-. exists menv, valuation.
    split; [ reflexivity | ].
    split; [ apply extended_from_refl | exact Hsatisfied ].
  - cbn [Meet_env.add_equations0] in Hadd.
    destruct (Meet_env.add_equation0 true menv n ty mh) as [ result1 | ]
      eqn:Hstep; [ | discriminate Hadd ].
    cbn [added_fresh] in Hfresh. rewrite Hstep in Hfresh.
    apply andb_true_iff in Hfresh.
    destruct Hfresh as [Hfresh_here Hfresh_rest].
    destruct (Hall n ty (or_introl eq_refl)) as [Hty Hkind].
    assert (Hstep_ok :
              ∃ (menv1 : Meet_env.t) (valuation1 : env),
                result1 = Or_bottom.Ok menv1
                ∧ extended_from (Meet_env.typing_env menv) valuation
                    valuation1
                ∧ satisfied_on good statics valuation1
                    (Meet_env.typing_env menv1)).
    { destruct (value_of_name valuation n) as [ v | ] eqn:Hvalue.
      - exact (add_equation0_valued good mh statics valuation menv n ty v
                 result1 Hhanded Hkeeps Hsound Hfits Hty Hkind Hstatics
                 Hsatisfied Hvalue (Htrue n ty v (or_introl eq_refl) Hvalue)
                 Hstep).
      - destruct (Hunknown n ty (or_introl eq_refl) Hvalue) as [x [-> Hx]].
        rewrite Hx in Hfresh_here.
        destruct (add_equation0_fresh mh menv x ty result1 Hleft Hfresh_here
                    Hstep) as [menv1 [-> Htenv1]].
        exists menv1, valuation. split; [ reflexivity | ].
        split; [ apply extended_from_refl | ].
        destruct Htenv1 as [-> | [ty' ->]]; [ exact Hsatisfied | ].
        apply (on_replace_equation good Hhanded statics valuation _
                 (Name_var x) ty' Hsatisfied).
        intros v Hv. rewrite Hvalue in Hv. discriminate Hv. }
    destruct Hstep_ok as [menv1 [valuation1 [-> [Hextended1 Hsatisfied1]]]].
    assert (Hadd1 : Meet_env.add_equation menv n ty mh = Some menv1).
    { unfold Meet_env.add_equation. rewrite Hstep. reflexivity. }
    destruct (add_equation_keeps mh menv menv1 n ty Hkeeps Hfits Hty Hkind
                Hadd1) as [[Hextends1 Hfits1] _].
    pose proof (meet_env_extends_tenv _ _ Hextends1) as Htenv.
    assert (Hsame :
              ∀ (n' : name) (ty' : flambda_type),
                (n', ty') ∈ equations ->
                value_of_name valuation1 n' = value_of_name valuation n').
    { intros n' ty' Hin. destruct (Hall n' ty' (or_intror Hin)) as [_ Hkind'].
      apply (eval_simple_extended _ _ _ _ Hextended1).
      pose proof (simple_of_kind_mem _ n' _ (proj1 Hfits) Hkind') as Hmem.
      destruct n'; exact Hmem. }
    destruct (IH menv1 valuation1 result Hfits1)
      as [menv' [valuation' [-> [Hextended' Hsatisfied']]]].
    + intros n' ty' Hin.
      destruct (Hall n' ty' (or_intror Hin)) as [Hty' Hkind'].
      split; [ exact (tenv_extends_type_fits _ _ _ Htenv Hty') | ].
      exact (proj1 (proj2 (proj2 (proj2 (proj2 Htenv)))) _ _ Hkind').
    + exact Hsatisfied1.
    + intros n' ty' v' Hin Hvalue'. rewrite (Hsame n' ty' Hin) in Hvalue'.
      destruct (Hall n' ty' (or_intror Hin)) as [Hty' _].
      exact (type_satisfied_extended statics _ _ _ v' ty' Hty' Hextended1
               (Htrue n' ty' v' (or_intror Hin) Hvalue')).
    + intros n' ty' Hin Hvalue'. rewrite (Hsame n' ty' Hin) in Hvalue'.
      exact (Hunknown n' ty' (or_intror Hin) Hvalue').
    + exact Hfresh_rest.
    + exact Hadd.
    + exists menv', valuation'. split; [ reflexivity | ].
      split; [ | exact Hsatisfied' ].
      exact (extended_from_trans _ _ _ _ _
               (proj2 (proj2 (proj2 (proj2 (proj2 Htenv))))) Hextended1
               Hextended').
Qed.

(* The same of an extension, as [Meet_env.add_env_extension] adds
   it. *)
Lemma add_env_extension_fresh (good : run_predicate) (mh : meet_expanded_head)
    (unknown : variable -> bool) (statics : static_env) (valuation : env)
    (menv menv' : Meet_env.t) (equations : list (name * flambda_type)) :
  handed_on good ->
  meet_expanded_head_keeps mh ->
  meet_expanded_head_sound_on good mh ->
  answers_left_of_unknown mh ->
  statics_valid statics ->
  typing_env_fits (Meet_env.typing_env menv) ->
  (∀ (n : name) (ty : flambda_type),
     (n, ty) ∈ equations ->
     type_fits (Meet_env.typing_env menv) ty
     ∧ simple_of_kind (Meet_env.typing_env menv) (simple_of_name n)
         (kind ty)) ->
  satisfied_on good statics valuation (Meet_env.typing_env menv) ->
  equations_true_at statics valuation equations ->
  (∀ (n : name) (ty : flambda_type),
     (n, ty) ∈ equations ->
     value_of_name valuation n = None ->
     ∃ x : variable, n = Name_var x ∧ unknown x = true) ->
  added_fresh mh unknown menv (Keyed.compact name_eqb equations) = true ->
  Meet_env.add_env_extension menv (Env_extension equations) mh = Some menv' ->
  ∃ valuation' : env,
    extended_from (Meet_env.typing_env menv) valuation valuation'
    ∧ satisfied_on good statics valuation' (Meet_env.typing_env menv').
Proof.
  intros Hhanded Hkeeps Hsound Hleft Hstatics Hfits Hall Hsatisfied Htrue
    Hunknown Hfresh Hadd.
  unfold Meet_env.add_env_extension, Meet_env.add_env_extension0,
    Meet_env.bottom_on_exception in Hadd.
  destruct (Meet_env.add_equations0 true menv
              (Keyed.compact name_eqb equations) mh) as [ result | ]
    eqn:Hadd0; [ | discriminate Hadd ].
  assert (Hin :
            ∀ (n : name) (ty : flambda_type),
              (n, ty) ∈ Keyed.compact name_eqb equations ->
              (n, ty) ∈ equations).
  { intros n ty Hcompact. apply lookup_among.
    exact (proj1 (keyed_in_compact name_eqb name_eqb_eq n ty equations)
             Hcompact). }
  destruct (add_equations0_fresh good mh unknown statics Hhanded Hkeeps Hsound
              Hleft Hstatics (Keyed.compact name_eqb equations) menv valuation
              result Hfits
              (fun n ty Hcompact => Hall n ty (Hin n ty Hcompact))
              Hsatisfied
              (fun n ty v Hcompact => Htrue n ty v (Hin n ty Hcompact))
              (fun n ty Hcompact => Hunknown n ty (Hin n ty Hcompact))
              Hfresh Hadd0)
    as [menv1 [valuation' [-> [Hextended Hsatisfied']]]].
  cbn in Hadd. injection Hadd as <-. exists valuation'.
  split; [ exact Hextended | exact Hsatisfied' ].
Qed.

(* ======================================================================== *)
(* The relations                                                            *)
(* ======================================================================== *)

(* What the test on the relations says. *)
Lemma relations_on_known_sound (unknown : variable -> bool) (s : Join_env.t)
    (relations : Join_env.inverse_relations) :
  relations_on_known unknown s relations = true ->
  ∀ (r : variable) (relation : Relation.t) (x : variable),
    relation_recorded relations r relation (Name_var x) ->
    unknown x = false
    ∧ ∀ alias : variable,
        alias
        ∈ Aliases_of_existentials.aliases_of_existential_var
            (Join_env.aliases_of_existentials s) x ->
        unknown alias = false.
Proof.
  intros Htest r relation x [recorded [Hlookup Hin]].
  unfold relations_on_known in Htest.
  pose proof (proj1 (forallb_forall _ _) Htest (r, recorded)
                (proj2 (in_compact _ _ _) Hlookup)) as Hrecorded.
  cbn [snd] in Hrecorded.
  pose proof (proj1 (forallb_forall _ _) Hrecorded (relation, Name_var x) Hin)
    as Hx.
  cbn [snd] in Hx. apply andb_true_iff in Hx. destruct Hx as [Hx Haliases].
  split; [ apply negb_true_iff; exact Hx | ].
  intros alias Halias. apply negb_true_iff.
  exact (proj1 (forallb_forall _ _) Haliases alias Halias).
Qed.

(* The test on a list of equations says true where [unknown] names
   no variable of an equation. *)
Lemma added_fresh_none (mh : meet_expanded_head)
    (unknown : variable -> bool) :
  ∀ (equations : list (name * flambda_type)) (menv : Meet_env.t),
    (∀ (x : variable) (ty : flambda_type),
       (Name_var x, ty) ∈ equations -> unknown x = false) ->
    added_fresh mh unknown menv equations = true.
Proof.
  induction equations as [ | [n ty] equations IH ]; intros menv Hnone;
    [ reflexivity | ].
  cbn [added_fresh]. apply andb_true_iff. split.
  - destruct n as [ x | sym ]; [ | reflexivity ].
    rewrite (Hnone x ty (or_introl eq_refl)). reflexivity.
  - destruct (Meet_env.add_equation0 true menv n ty mh)
      as [ [ menv' | ] | ]; try reflexivity.
    apply IH. intros x ty' Hin. exact (Hnone x ty' (or_intror Hin)).
Qed.

(* ======================================================================== *)
(* The last phase                                                           *)
(* ======================================================================== *)

(* [last_phase_satisfied_on_runs] (FlambdaJoinOwnProofs.v) where a
   name of an equation may have no value: it is then a variable that
   [unknown] names, and the test on the two extensions says true.
   What that lemma concludes of the equations of the target
   ([keeps_equations_valued]) is not concluded here. *)
Lemma last_phase_satisfied_fresh :
  ∀ (tenv : Typing_env.t) (fuel : nat) (source : Typing_env.t)
    (s : Join_env.t) (relations : Join_env.inverse_relations)
    (mh : meet_expanded_head) (unknown : variable -> bool)
    (menv menv1 target : Meet_env.t)
    (kept : list (variable * flambda_kind))
    (equations relation_equations : list (name * flambda_type))
    (definitions : finite_map (Simples_in_joined_envs.t * flambda_kind))
    (index : Index.t) (use : Typing_env.t) (statics : static_env)
    (valuation : env),
    state_true source s ->
    relations_hold s relations ->
    relations_nonempty relations ->
    state_scoped s ->
    state_kinded s ->
    joined_envs_are typing_env_invariant s ->
    joined_envs_are typing_env_kinded s ->
    symbols_of_joined_envs_in_source source s ->
    equations_kinded s ->
    relations_kinded s relations ->
    Meet_env.typing_env menv = source ->
    typing_env_fits (Meet_env.typing_env menv) ->
    (∀ x : variable,
       x ∈ names_to_avoid s ->
       among x (Meet_env.names_to_avoid menv) = true) ->
    last_phase_adds tenv fuel s relations kept equations relation_equations
      definitions ->
    let menv0 :=
      variables_defined meet_env_functions menv
        (Bindings_in_target_env.imported_variables_in_order
           (Join_env.bindings s)
         ++ kept)
    in
    types_fit_otherwise (Meet_env.typing_env menv0)
      (equations ++ relation_equations) ->
    meet_expanded_head_keeps mh ->
    meet_expanded_head_sound_on run_admitted mh ->
    answers_left_of_unknown mh ->
    Meet_env.add_env_extension menv0 (Env_extension equations) mh
    = Some menv1 ->
    Meet_env.add_env_extension menv1 (Env_extension relation_equations) mh
    = Some target ->
    Join_env.joined_env s index = Some use ->
    statics_valid statics ->
    typing_env_satisfied_strictly statics valuation source ->
    typing_env_satisfied_strictly statics valuation use ->
    tags_at s use statics valuation ->
    aliases_have_values s index use valuation ->
    relation_scrutinees_have_values s relations index use valuation ->
    let tv := target_valuation s index use valuation in
    (∀ (n : name) (ty : flambda_type),
       (n, ty) ∈ equations ++ relation_equations ->
       value_of_name tv n = None ->
       ∃ x : variable, n = Name_var x ∧ unknown x = true) ->
    last_phase_added_fresh mh unknown menv0 equations relation_equations
    = true ->
    run_admitted statics tv (Meet_env.typing_env menv0) ->
    ∃ valuation' : env,
      extended_from use valuation valuation'
      ∧ typing_env_satisfied_strictly statics valuation'
          (Meet_env.typing_env target)
      ∧ extended_from source valuation valuation'
      ∧ definitions_hold definitions index valuation valuation'
      ∧ run_admitted statics valuation' (Meet_env.typing_env target).
Proof.
  intros tenv fuel source s relations mh unknown menv menv1 target kept
    equations relation_equations definitions index use statics valuation
    Htrue Hrelations Hnonempty Hscoped Hstate Hinvariant Henvs Hsymbols HX
    HR Hsource Hfits Hnames Hadds menv0 Hrest Hmh Hsound Hleft Hadd1 Hadd2
    Huse Hstatics Hsat_source Hsat_use Htags Haliases Hscrutinees tv
    Hno_value Hfresh Hgood0.
  unfold last_phase_added_fresh in Hfresh. rewrite Hadd1 in Hfresh.
  apply andb_true_iff in Hfresh. destruct Hfresh as [Hfresh1 Hfresh2].
  pose proof (proj1 Htrue) as Hvalid.
  (* The equations are true. *)
  destruct (last_phase_adds_true tenv fuel source s relations kept equations
              relation_equations definitions Htrue Hstate Henvs Hrelations
              Hnonempty Hadds index use statics valuation Huse Hsat_use Htags
              Haliases Hscrutinees) as [Htrue1 [Htrue2 Hdefs_tv]].
  fold tv in Htrue1, Htrue2, Hdefs_tv.
  (* The extensions fit. *)
  destruct (last_phase_kept tenv fuel source s relations mh menv menv1 target
              kept equations relation_equations definitions Htrue Hrelations
              Hnonempty Hscoped Hstate Hinvariant Henvs Hsymbols HX HR Hsource
              Hfits Hadds Hrest Hmh Hadd1 Hadd2) as [Hkept0 [Hstep1 Hstep2]].
  fold menv0 in Hkept0, Hstep1.
  destruct (last_phase_names_known tenv fuel source s relations menv kept
              equations relation_equations definitions Htrue Hrelations
              Hnonempty Hscoped Hsource Hfits Hadds) as [_ Hknown].
  fold menv0 in Hknown.
  pose proof (last_phase_kinds_known tenv fuel source s relations menv kept
                equations relation_equations definitions Htrue Hrelations
                Hnonempty Hscoped Hstate Hinvariant Henvs Hsymbols HX HR
                Hsource Hfits Hadds) as Hkinds.
  cbv zeta in Hkinds. fold menv0 in Hkinds.
  assert (Hall :
            ∀ (n : name) (ty : flambda_type),
              (n, ty) ∈ equations ++ relation_equations ->
              Typing_env.mem None (Meet_env.typing_env menv0) n = true
              ∧ type_fits (Meet_env.typing_env menv0) ty
              ∧ simple_of_kind (Meet_env.typing_env menv0) (simple_of_name n)
                  (kind ty)).
  { intros n ty Hin.
    destruct (Hknown n ty Hin) as [Hn Hvars].
    destruct (Hkinds n ty Hin) as [Hkind Hkinded].
    destruct (Hrest n ty Hin) as [Hwf Heqs].
    split; [ exact Hn | ]. split; [ | exact Hkind ].
    split; [ exact Hwf | ]. split; [ exact Hvars | ].
    split; [ exact Hkinded | exact Heqs ]. }
  pose proof (meet_env_extends_tenv _ _ (proj1 (proj1 Hstep1))) as Hextends1.
  (* The valuation of the target satisfies the source. *)
  destruct (target_valuation_extends_at s index use valuation Hvalid Huse)
    as [_ Hagrees].
  rewrite (proj2 (proj2 Htrue)) in Hagrees. fold tv in Hagrees.
  assert (Hsat_tv : typing_env_satisfied_strictly statics tv source).
  { apply (satisfied_but_coincide (fun _ => False) statics valuation tv source);
      [ | exact Hsat_source ].
    intros x Hx. symmetry. apply Hagrees.
    apply mentions_known; [ | exact Hx ].
    rewrite <- Hsource. exact (proj1 Hfits). }
  (* And the environment with the variables defined. *)
  destruct (last_phase_adds_kept tenv fuel s relations kept equations
              relation_equations definitions Hadds) as [Hdistinct Hkept].
  destruct Hvalid
    as [[_ [Hknown_avoided _]] [Hnew [[Hrecorded _] [_ Himports]]]].
  assert (Hsat0 :
            typing_env_satisfied_strictly statics tv
              (Meet_env.typing_env menv0)).
  { apply variables_defined_satisfied.
    - rewrite Hsource. exact Hsat_tv.
    - intros x k v Hin Hv. apply in_app_or in Hin.
      destruct Hin as [Hin | Hin].
      + (* A variable brought in. *)
        pose proof (in_order_lookup _ _ _ Hin) as Himported.
        assert (Hi : is_imported s x).
        { apply is_bound_lookup. exists k. exact Himported. }
        destruct (Himports x Hi) as [Hunknown _].
        unfold tv in Hv. rewrite lookup_target_valuation in Hv.
        destruct (value_of_definition s index valuation x) as [w | ]
          eqn:Hdefinition.
        { exfalso. unfold value_of_definition in Hdefinition.
          destruct (lookup x (Join_env.definitions_of_existentials s))
            as [[simples k'] | ] eqn:Hd; [ | discriminate ].
          pose proof (Hrecorded x simples k' Hd) as He.
          destruct (Hnew x (proj2 (is_bound_lookup _ _) (ex_intro _ k' He)))
            as [_ Huses].
          destruct (Himports x Hi) as [_ [index' [use' [Huse' Hknows']]]].
          exact (Huses index' use' Huse' Hknows'). }
        destruct (known_to s use x) eqn:Hknown_to; [ | discriminate ].
        unfold known_to in Hknown_to. apply orb_true_iff in Hknown_to.
        destruct Hknown_to as [Hk | Hk]; [ | exfalso; exact (Hunknown Hk) ].
        exact (simple_of_kind_value statics valuation use (Var x) k v
                 (Henvs index use Huse) Hsat_use
                 (proj1 (proj2 Hstate) x k index use Himported Huse Hk) Hv).
      + (* A variable made. *)
        exact (existential_value_kind s x k index use statics valuation v
                 (proj1 Htrue) Hstate Henvs
                 (in_order_lookup _ _ _ (Hkept _ Hin)) Huse Hsat_use Hv). }
  (* The first extension. *)
  destruct (add_env_extension_fresh run_admitted mh unknown statics tv menv0
              menv1 equations run_admitted_handed_on Hmh Hsound Hleft Hstatics
              (proj2 Hkept0)
              (fun n ty Hin =>
                 proj2 (Hall n ty (in_or_app _ _ _ (or_introl Hin))))
              (conj Hsat0 Hgood0) Htrue1
              (fun n ty Hin =>
                 Hno_value n ty (in_or_app _ _ _ (or_introl Hin)))
              Hfresh1 Hadd1)
    as [valuation1 [Hfrom1 [Hsat1 Hgood1]]].
  (* The second: under the valuation that the first answers, a name
     of its equations has what the first valuation gives it, and its
     equations are true. *)
  assert (Hsame2 :
            ∀ (n : name) (ty : flambda_type),
              (n, ty) ∈ relation_equations ->
              value_of_name valuation1 n = value_of_name tv n).
  { intros n ty Hin.
    destruct (Hall n ty (in_or_app _ _ _ (or_intror Hin))) as [Hn _].
    apply (eval_simple_extended _ _ _ _ Hfrom1). destruct n; exact Hn. }
  assert (Hsecond :
            ∃ valuation2 : env,
              extended_from (Meet_env.typing_env menv1) valuation1 valuation2
              ∧ satisfied_on run_admitted statics valuation2
                  (Meet_env.typing_env target)).
  { apply (add_env_extension_fresh run_admitted mh unknown statics valuation1
             menv1 target relation_equations run_admitted_handed_on Hmh Hsound
             Hleft Hstatics (proj2 (proj1 Hstep1))).
    - intros n ty Hin.
      destruct (Hall n ty (in_or_app _ _ _ (or_intror Hin)))
        as [_ [Hty Hk]].
      split; [ exact (tenv_extends_type_fits _ _ _ Hextends1 Hty) | ].
      exact (proj1 (proj2 (proj2 (proj2 (proj2 Hextends1)))) _ _ Hk).
    - exact (conj Hsat1 Hgood1).
    - intros n ty v Hin Hvalue. rewrite (Hsame2 n ty Hin) in Hvalue.
      destruct (Hall n ty (in_or_app _ _ _ (or_intror Hin)))
        as [_ [Hty _]].
      exact (type_satisfied_extended statics _ _ _ v ty Hty Hfrom1
               (Htrue2 n ty v Hin Hvalue)).
    - intros n ty Hin Hvalue. rewrite (Hsame2 n ty Hin) in Hvalue.
      exact (Hno_value n ty (in_or_app _ _ _ (or_intror Hin)) Hvalue).
    - exact Hfresh2.
    - exact Hadd2. }
  destruct Hsecond as [valuation2 [Hfrom2 [Hsat2 Hgood2]]].
  (* The valuation: that one on what the target knows, the one given
     elsewhere. *)
  set (tenv2 := Meet_env.typing_env target) in *.
  exists (patched tenv2 valuation2 valuation).
  split; [ | split; [ | split; [ | split ] ] ].
  - intros x Hx. rewrite lookup_patched.
    destruct (Typing_env.mem None tenv2 (Name_var x)) eqn:H2;
      [ | reflexivity ].
    assert (Hnames_x : among x (Meet_env.names_to_avoid menv0) = true).
    { destruct (target_variables_defined s menv kept (proj1 Htrue)
                  (eq_trans Hsource (eq_sym (proj2 (proj2 Htrue)))) Hfits
                  Hkept Hdistinct) as [_ [_ [_ Hnames0]]].
      fold menv0 in Hnames0. rewrite Hnames0. apply Hnames.
      exact (Hknown_avoided index use x Huse Hx). }
    destruct (Typing_env.mem None (Meet_env.typing_env menv0) (Name_var x))
      eqn:H0.
    + rewrite (Hfrom2 x (tenv_extends_mem _ _ _ Hextends1 H0)).
      rewrite (Hfrom1 x H0).
      apply (target_valuation_known s index use valuation x (proj1 Htrue)
               Huse).
      unfold known_to. rewrite Hx. reflexivity.
    + exfalso.
      destruct (Typing_env.mem None (Meet_env.typing_env menv1) (Name_var x))
        eqn:H1.
      * destruct (proj2 Hstep1 x H1 H0) as [Hnew1 _].
        rewrite Hnames_x in Hnew1. discriminate Hnew1.
      * destruct (proj2 Hstep2 x H2 H1) as [Hnew2 _].
        destruct (proj1 (proj1 Hstep1)) as (_ & _ & _ & _ & _ & _ & Hav & _).
        rewrite (Hav x Hnames_x) in Hnew2. discriminate Hnew2.
  - apply (satisfied_but_coincide (fun _ => False) statics valuation2
             (patched tenv2 valuation2 valuation) tenv2); [ | exact Hsat2 ].
    intros x Hx. rewrite lookup_patched.
    rewrite (mentions_known tenv2 x (proj1 (proj2 (proj1 Hstep2))) Hx).
    reflexivity.
  - (* What the source knows. *)
    intros x Hx. rewrite lookup_patched.
    assert (H0 : Typing_env.mem None (Meet_env.typing_env menv0) (Name_var x)
                 = true).
    { apply (tenv_extends_mem _ _ _
               (meet_env_extends_tenv _ _ (proj1 Hkept0))).
      rewrite Hsource. exact Hx. }
    pose proof (tenv_extends_mem _ _ _ Hextends1 H0) as H1.
    pose proof (tenv_extends_mem _ _ _
                  (meet_env_extends_tenv _ _ (proj1 (proj1 Hstep2))) H1)
      as H2.
    change (Typing_env.mem None tenv2 (Name_var x) = true) in H2.
    rewrite H2, (Hfrom2 x H1), (Hfrom1 x H0). exact (Hagrees x Hx).
  - (* The definitions: each is of a variable that the environment in
       which the variables are defined knows. *)
    intros x simples kind simple v Hx Hfind Hv. rewrite lookup_patched.
    pose proof (last_phase_adds_definitions tenv fuel source s relations kept
                  equations relation_equations definitions Htrue
                  (scoped_aliases_not_made s (proj1 Htrue) (proj2 Hscoped))
                  Hadds x _ Hx) as Hfinal.
    destruct (target_variables_defined s menv kept (proj1 Htrue)
                (eq_trans Hsource (eq_sym (proj2 (proj2 Htrue)))) Hfits Hkept
                Hdistinct) as [_ [Hmem0 _]].
    fold menv0 in Hmem0.
    pose proof (proj1 (Hmem0 x) Hfinal) as H0.
    pose proof (tenv_extends_mem _ _ _ Hextends1 H0) as H1.
    pose proof (tenv_extends_mem _ _ _
                  (meet_env_extends_tenv _ _ (proj1 (proj1 Hstep2))) H1)
      as H2.
    change (Typing_env.mem None tenv2 (Name_var x) = true) in H2.
    rewrite H2, (Hfrom2 x H1), (Hfrom1 x H0).
    exact (Hdefs_tv x simples kind simple v Hx Hfind Hv).
  - (* The run is admitted at the target. *)
    apply (admitted_extended statics tenv2 valuation2);
      [ exact (proj1 (proj1 (proj2 (proj1 Hstep2))))
      |
      | exact (conj Hsat2 Hgood2) ].
    intros x Hx. rewrite lookup_patched, Hx. reflexivity.
Qed.

(* [join_with_admits_use_on_runs] (FlambdaJoinOwnProofs.v) in the
   same way. *)
Lemma join_with_admits_use_fresh :
  ∀ (A : Type) (join_choices : Join_env.choices) (join_depth : nat)
    (fuel : fuels) (mh : meet_expanded_head) (unknown : variable -> bool)
    (avoid : list variable) (inputs : join_inputs A) (target : Typing_env.t)
    (analysis : Analysis.t A)
    (envs : Joined_envs.t) (s3 : Join_env.t)
    (relations3 : Join_env.inverse_relations)
    (kept : list (variable * flambda_kind))
    (equations relation_equations : list (name * flambda_type))
    (definitions : finite_map (Simples_in_joined_envs.t * flambda_kind))
    (index : Index.t) (use : Typing_env.t) (statics : static_env)
    (valuation : env),
    meet_expanded_head_keeps mh ->
    meet_expanded_head_sound_on run_admitted mh ->
    answers_left_of_unknown mh ->
    join_inputs_well_formed typing_env_invariant avoid inputs ->
    uses_kinded inputs ->
    uses_agree_with_source_on_kinds inputs ->
    typing_env_fits (source inputs) ->
    model_join_with join_choices join_depth fuel mh avoid inputs
    = Some (target, analysis) ->
    model_join_run join_choices join_depth fuel avoid inputs envs s3
      relations3 kept equations relation_equations definitions ->
    types_fit_otherwise
      (Meet_env.typing_env (model_join_defined inputs s3 kept))
      (equations ++ relation_equations) ->
    use_at inputs index use ->
    Typing_env.is_bottom use = false ->
    statics_valid statics ->
    typing_env_satisfied_strictly statics valuation use ->
    typing_env_satisfied_strictly statics valuation (source inputs) ->
    tags_at s3 use statics valuation ->
    aliases_have_values s3 index use valuation ->
    relation_scrutinees_have_values s3 relations3 index use valuation ->
    (∀ (n : name) (ty : flambda_type),
       (n, ty) ∈ equations ++ relation_equations ->
       value_of_name (target_valuation s3 index use valuation) n = None ->
       ∃ x : variable, n = Name_var x ∧ unknown x = true) ->
    last_phase_added_fresh mh unknown (model_join_defined inputs s3 kept)
      equations relation_equations
    = true ->
    run_admitted statics (target_valuation s3 index use valuation)
      (Meet_env.typing_env (model_join_defined inputs s3 kept)) ->
    ∃ valuation' : env,
      typing_env_satisfied_strictly statics valuation' target
      ∧ agrees_on_known use valuation valuation'
      ∧ agrees_on_known (source inputs) valuation valuation'
      ∧ definitions_hold (Analysis.definitions_in_joined_envs analysis) index
          valuation valuation'
      ∧ definitions_hold
          (Analysis.canonical_definitions_at_normal_mode analysis) index
          valuation valuation'
      ∧ run_admitted statics valuation' target.
Proof.
  intros A join_choices join_depth fuel mh unknown avoid inputs target
    analysis envs s3 relations3 kept equations relation_equations definitions
    index use statics valuation Hmh Hsound Hleft Hinputs Hkinded Hagree Hfits
    Hjoin Hrun Hrest Hat Hbottom Hstatics Hsat_use Hsat_source Htags
    Haliases_v Hscrutinees Hno_value Hfresh Hgood0.
  pose proof Hrun
    as [s1 [s2 [relations2 [Hcut [Haliases [Hdelayed [Hloop Hadds]]]]]]].
  change (Join_env.cut_for_joins (cut_after inputs) (numbered_uses inputs)
          = Some envs) in Hcut.
  destruct (inputs_first_phases join_choices join_depth fuel avoid inputs envs
              s1 s2 s3 relations2 relations3 Hinputs Hkinded Hagree Hcut
              Haliases Hdelayed Hloop)
    as (Htrue3 & Hrelations3 & Hgrows3 & Hstate3 & Hnonempty3 & Hscoped3 & HX
        & HR & Hnames_kept & Hmade & Huse3 & Hinvariant3 & Hkinded3
        & Hsymbols3).
  assert (Huse : Join_env.joined_env s3 index = Some use).
  { apply Huse3. split; [ exact Hat | exact Hbottom ]. }
  assert (Hempty : Keyed.is_empty envs = false).
  { pose proof Huse as Huse0. rewrite (proj1 Hgrows3) in Huse0.
    destruct envs; [ discriminate Huse0 | reflexivity ]. }
  destruct (join_with_replayed join_choices join_depth fuel mh
              avoid inputs target analysis envs s3 relations3 kept equations
              relation_equations definitions Hjoin Hrun Hempty)
    as [menv1 [target_env [Hadd1 [Hadd2 [-> [at_normal_mode [Hnormal
          [Hdefinitions Hat_normal]]]]]]]].
  unfold model_join_defined in Hrest, Hadd1, Hgood0, Hfresh.
  set (menv_a :=
         Meet_env.with_names_to_avoid (Meet_env.create (source inputs))
           (Bindings_in_target_env.names_to_avoid (Join_env.bindings s3)))
    in *.
  destruct (last_phase_satisfied_fresh _ (fuel_of_env fuel) (source inputs) s3
              relations3 mh unknown menv_a menv1 target_env kept equations
              relation_equations definitions index use statics valuation
              Htrue3 Hrelations3 Hnonempty3 Hscoped3 Hstate3 Hinvariant3
              Hkinded3 Hsymbols3 HX HR eq_refl Hfits
              (fun x Hx => proj2 (among_In _ _) Hx) Hadds Hrest Hmh Hsound
              Hleft Hadd1 Hadd2 Huse Hstatics Hsat_source Hsat_use Htags
              Haliases_v Hscrutinees Hno_value Hfresh Hgood0)
    as [valuation' [Hfrom [Hsat [Hfrom_source [Hdefs Hgood]]]]].
  exists valuation'. split; [ exact Hsat | ].
  split; [ exact Hfrom | ]. split; [ exact Hfrom_source | ].
  rewrite Hdefinitions, Hat_normal. split; [ exact Hdefs | ].
  split; [ | exact Hgood ].
  apply (definitions_at_normal_mode_hold envs definitions at_normal_mode index
           use statics valuation valuation' Hnormal); [ | exact Hsat_use
                                                        | exact Hdefs ].
  rewrite (proj1 Hgrows3) in Huse. exact Huse.
Qed.

(* ======================================================================== *)
(* The join with a meet that is given                                       *)
(* ======================================================================== *)

(* [join_on_runs_admits] (FlambdaJoinOwnProofs.v), with the test on
   the run in the place of the premise that the use knows the
   variables brought in. *)
Theorem join_on_runs_admits_fresh : join_on_runs_admits_fresh_statement.
Proof.
  intros A join_choices join_depth fuel mh avoid inputs target analysis index
    use statics valuation Hmh Hsound Hleft Hinputs Hkinded Hagree Hfits
    Hfit_uses Hjoin Hat Hbottom Hknow Hfresh_run Hdefined Hsat_use Hsat_source
    [Hstatics [Hvalues Htags]].
  assert (Hsource_values :
            ∀ x : variable,
              knows (source inputs) x ->
              ∃ v : value, lookup x valuation = Some v).
  { intros x Hx. apply Hvalues. exact (Hknow x Hx). }
  destruct (model_join_with_guarantees_on_inputs A join_choices join_depth
              fuel mh avoid inputs target analysis Hmh Hinputs Hkinded Hagree
              Hfits Hfit_uses Hjoin) as [_ [_ [_ [_ [Hdescribes _]]]]].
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
  assert (Hempty : Keyed.is_empty envs = false).
  { pose proof Huse as Huse0. rewrite (proj1 Hgrows3) in Huse0.
    destruct envs; [ discriminate Huse0 | reflexivity ]. }
  pose proof (proj2 (proj2 Htrue3)) as Hsource3.
  destruct (join_with_replayed join_choices join_depth fuel mh avoid inputs
              target analysis envs s3 relations3 kept equations
              relation_equations definitions Hjoin Hrun Hempty)
    as [menv1 [target_env [Hadd1 [Hadd2 [Htarget [at_normal_mode
          [_ [Hdefinitions _]]]]]]]].
  (* The test on the run. *)
  pose proof (Hfresh_run envs s3 relations3 kept equations relation_equations
                definitions Hrun) as Hfresh.
  unfold run_adds_fresh in Hfresh. apply andb_true_iff in Hfresh.
  destruct Hfresh as [Hfresh Hrelations_known].
  set (unknown := brought_in_unknown inputs use) in *.
  (* A variable that the join has brought in, and that [unknown] does
     not name, is known to the use. *)
  assert (Himp_use :
            ∀ x : variable,
              is_imported s3 x -> unknown x = false -> knows use x).
  { intros x Himp Hx. destruct (proj1 Htrue3) as [_ [_ [_ [_ Himports]]]].
    destruct (Himports x Himp) as [Hnot [index0 [use0 [Huse0 Hknows0]]]].
    destruct (proj1 (Huse3 index0 use0) Huse0) as [[id0 Hnth0] Hbottom0].
    unfold knows.
    destruct (Typing_env.mem None use (Name_var x)) eqn:Hmem;
      [ reflexivity | exfalso ].
    unfold unknown, brought_in_unknown in Hx. rewrite Hmem in Hx.
    destruct (Typing_env.mem None (source inputs) (Name_var x)) eqn:Hsrc.
    { apply Hnot. rewrite (proj2 (proj2 Htrue3)). exact Hsrc. }
    cbn [negb andb] in Hx.
    rewrite (proj2 (existsb_exists _ _)) in Hx; [ discriminate Hx | ].
    exists (id0, use0). split; [ exact (nth_error_In _ _ Hnth0) | ].
    cbn [snd]. rewrite Hbottom0. exact Hknows0. }
  destruct (target_valuation_extends s3 index use valuation (proj1 Htrue3)
              Huse) as [[use' [Huse' [Hagree_use Hdefs_tv]]] Hagree_source].
  rewrite Huse in Huse'. injection Huse' as <-.
  pose proof (scoped_aliases_not_made s3 (proj1 Htrue3) (proj2 Hscoped3))
    as Hnot_made.
  set (tv := target_valuation s3 index use valuation) in *.
  (* What the valuation of the target gives: to a variable of the
     source, to one brought in (the use knows it), and to one that the
     last phase defines. *)
  assert (Hsource_tv :
            ∀ x : variable,
              knows (Join_env.source_env s3) x ->
              ∃ v : value, lookup x tv = Some v).
  { intros x Hx. rewrite (Hagree_source x Hx). rewrite Hsource3 in Hx.
    exact (Hsource_values x Hx). }
  assert (Himp_tv :
            ∀ x : variable,
              is_imported s3 x ->
              unknown x = false -> ∃ v : value, lookup x tv = Some v).
  { intros x Himp Hknown. pose proof (Himp_use x Himp Hknown) as Hx.
    rewrite (Hagree_use x Hx). exact (Hvalues x Hx). }
  assert (Hkept_tv :
            ∀ x : variable,
              x ∈ map fst kept -> ∃ v : value, lookup x tv = Some v).
  { intros x Hkept. apply in_map_iff in Hkept.
    destruct Hkept as [[y k] [Heq Hin_kept]]. cbn [fst] in Heq. subst y.
    pose proof (kept_definitions _ (fuel_of_env fuel) s3 relations3 kept
                  equations relation_equations definitions x k Hnot_made Hadds
                  Hin_kept) as Hdef.
    destruct (last_phase_adds_kept _ (fuel_of_env fuel) s3 relations3 kept
                equations relation_equations definitions Hadds)
      as [_ Hkept_in].
    assert (Hex : is_existential s3 x).
    { apply is_bound_lookup. exists k.
      exact (in_order_lookup _ _ _ (Hkept_in _ Hin_kept)). }
    destruct (proj1 Htrue3) as [_ [Hnew [[_ [_ Hrecorded]] _]]].
    pose proof (Hrecorded x Hex) as Hbound_def.
    apply is_bound_lookup in Hbound_def.
    destruct Hbound_def as [[simples kind] Hlookup_def].
    destruct (Hdefined x simples kind) as [simple Hfind].
    { rewrite Hdefinitions, Hdef. exact Hlookup_def. }
    { rewrite <- Hsource3. exact (proj1 (Hnew x Hex)). }
    pose proof (proj2 (proj2 (proj2 (proj1 (proj2 Htrue3))))) as Hin_envs.
    destruct (Hin_envs x simples kind Hlookup_def index simple Hfind)
      as [use0 [Huse0 Hscope]].
    rewrite Huse in Huse0. injection Huse0 as <-.
    assert (Hvalue : ∃ v : value, eval_simple valuation simple = Some v).
    { destruct simple as [y | sym | c]; cbn [eval_simple].
      - apply Hvalues. apply Hscope. left. reflexivity.
      - eexists. reflexivity.
      - eexists. reflexivity. }
    destruct Hvalue as [v Hv]. exists v.
    exact (Hdefs_tv x simples kind simple v Hlookup_def Hfind Hv). }
  destruct (join_with_admits_use_fresh A join_choices join_depth fuel mh
              unknown avoid inputs target analysis envs s3 relations3 kept
              equations relation_equations definitions index use statics
              valuation Hmh Hsound Hleft Hinputs Hkinded Hagree Hfits Hjoin
              Hrun
              (model_join_run_adds_types_that_fit_otherwise A join_choices
                 join_depth fuel avoid inputs envs s3 relations3 kept
                 equations relation_equations definitions Hinputs Hkinded
                 Hagree Hfits Hfit_uses Hrun)
              Hat Hbottom Hstatics Hsat_use Hsat_source)
    as [valuation' [Hsat [Hfrom_use [Hfrom_source [Hdefs [Hdefs_normal
          Hgood]]]]]].
  - (* the blocks have tags *)
    intros simple v tag fields Hknown Heval Hblock.
    apply (Htags simple v tag fields); [ | exact Heval | exact Hblock ].
    intros x Hx. specialize (Hknown x Hx). unfold known_to in Hknown.
    apply orb_true_iff in Hknown. destruct Hknown as [H | H]; [ exact H | ].
    rewrite Hsource3 in H. exact (Hknow x H).
  - (* the aliases have values *)
    apply (aliases_have_values_of_values (source inputs) s3 index use
             valuation Htrue3 Huse).
    + intros x _ Hx. exact (Hvalues x Hx).
    + intros x Hx _. rewrite Hsource3 in Hx. exact (Hsource_values x Hx).
  - (* the variables that the relations are on have values *)
    intros r relation x v Hrecorded _.
    destruct (Hrelations3 r relation (Name_var x) Hrecorded)
      as [x' [Heq [Hx_target _]]].
    injection Heq as <-.
    destruct (relations_on_known_sound unknown s3 relations3 Hrelations_known
                r relation x Hrecorded) as [Hx_known Haliases_known].
    destruct (in_target_cases s3 x Hx_target) as [Hsrc | [Hex | Himp]];
      [ exact (Hsource_tv x Hsrc) | | exact (Himp_tv x Himp Hx_known) ].
    destruct (Aliases_of_existentials.aliases_of_existential_var
                (Join_env.aliases_of_existentials s3) x)
      as [ | alias aliases] eqn:Haliases_of.
    + (* no alias: the last phase defines the variable *)
      apply Hkept_tv.
      apply (related_kept _ (fuel_of_env fuel) s3 relations3 kept equations
               relation_equations definitions x Hnot_made Hadds Hex
               Haliases_of).
      unfold Join_env.in_inverse_relations. apply orb_true_iff. right.
      destruct Hrecorded as [recorded [Hlookup Hin]].
      apply existsb_exists. exists (r, recorded).
      split; [ apply (proj2 (in_compact _ _ _)); exact Hlookup | ].
      cbn [snd]. apply existsb_exists. exists (relation, Name_var x).
      split; [ exact Hin | ]. cbn [snd name_eqb]. apply Pos.eqb_refl.
    + (* an alias, which is a variable of the source or one brought
         in *)
      assert (Hin_alias :
                alias
                ∈ Aliases_of_existentials.aliases_of_existential_var
                    (Join_env.aliases_of_existentials s3) x).
      { rewrite Haliases_of. left. reflexivity. }
      destruct (proj1 (proj2 (proj2 (proj1 (proj2 Htrue3)))) x alias
                  Hin_alias) as [Halias_target [_ [Hsame _]]].
      assert (Halias_tv : ∃ w : value, lookup alias tv = Some w).
      { destruct (in_target_cases s3 alias Halias_target)
          as [Hsrc | [Hex' | Himp]];
          [ exact (Hsource_tv alias Hsrc)
          | exfalso; exact (Hnot_made x alias Hin_alias Hex')
          | exact (Himp_tv alias Himp
                     (Haliases_known alias (or_introl eq_refl))) ]. }
      destruct Halias_tv as [w Hw]. exists w.
      exact (Hsame index use statics valuation w Huse Hsat_use Hw).
  - (* a name of an equation that has no value is a variable that
       [unknown] names *)
    intros n ty Hin Hnone.
    destruct (last_phase_adds_on_variables _ (fuel_of_env fuel) s3 relations3
                kept equations relation_equations definitions Hadds n ty Hin)
      as [x ->].
    destruct (last_phase_adds_in_scope _ (fuel_of_env fuel) (source inputs) s3
                relations3 kept equations relation_equations definitions
                Htrue3 Hrelations3 Hnonempty3 (proj1 Hscoped3) Hnot_made
                Hadds) as [Hscope1 Hscope2].
    assert (Hfinal : in_final_target s3 kept x).
    { apply in_app_or in Hin. destruct Hin as [Hin | Hin].
      - apply (proj1 (Hscope1 _ _ Hin)). left. reflexivity.
      - apply (proj1 (Hscope2 _ _ Hin)). left. reflexivity. }
    change (lookup x tv = None) in Hnone.
    exists x. split; [ reflexivity | ].
    destruct (unknown x) eqn:Hx; [ reflexivity | exfalso ].
    assert (Hvalue : ∃ v : value, lookup x tv = Some v).
    { destruct Hfinal as [Hsrc | [Himp | Hkept]];
        [ exact (Hsource_tv x Hsrc) | exact (Himp_tv x Himp Hx)
          | exact (Hkept_tv x Hkept) ]. }
    destruct Hvalue as [v Hv]. rewrite Hv in Hnone. discriminate Hnone.
  - (* the test on the two extensions *)
    exact Hfresh.
  - (* the run is admitted where the last phase starts: every
       variable that may occur in terms there has a value (a variable
       brought in may not occur in terms), and every value is one
       that the use has *)
    destruct (last_phase_adds_kept _ (fuel_of_env fuel) s3 relations3 kept
                equations relation_equations definitions Hadds)
      as [Hdistinct Hkept_in].
    unfold model_join_defined.
    set (menv_a :=
           Meet_env.with_names_to_avoid (Meet_env.create (source inputs))
             (Bindings_in_target_env.names_to_avoid (Join_env.bindings s3))).
    assert (Hsource_a : Meet_env.typing_env menv_a = Join_env.source_env s3).
    { rewrite Hsource3. reflexivity. }
    destruct (target_variables_defined s3 menv_a kept (proj1 Htrue3)
                Hsource_a Hfits Hkept_in Hdistinct) as [_ [Hmem0 _]].
    split.
    + intros simple v tag fields _ Heval Hblock.
      destruct simple as [x | sym | c].
      * cbn [eval_simple] in Heval. unfold tv in Heval.
        rewrite lookup_target_valuation in Heval.
        destruct (value_of_definition s3 index valuation x) as [w | ]
          eqn:Hdefinition.
        -- injection Heval as ->. unfold value_of_definition in Hdefinition.
           destruct (lookup x (Join_env.definitions_of_existentials s3))
             as [[simples kind] | ] eqn:Hd; [ | discriminate ].
           destruct (Simples_in_joined_envs.find index simples)
             as [simple | ] eqn:Hfind; [ | discriminate ].
           pose proof (proj2 (proj2 (proj2 (proj1 (proj2 Htrue3)))))
             as Hin_envs.
           destruct (Hin_envs x simples kind Hd index simple Hfind)
             as [use0 [Huse0 Hscope]].
           rewrite Huse in Huse0. injection Huse0 as <-.
           apply (Htags simple v tag fields);
             [ | exact Hdefinition | exact Hblock ].
           intros y Hy. exact (Hscope y Hy).
        -- destruct (known_to s3 use x) eqn:Hknown_to; [ | discriminate ].
           apply (Htags (Var x) v tag fields); [ | exact Heval | exact Hblock ].
           intros y [<- | []]. unfold known_to in Hknown_to.
           apply orb_true_iff in Hknown_to.
           destruct Hknown_to as [H | H]; [ exact H | ].
           rewrite Hsource3 in H. exact (Hknow x H).
      * apply (Htags (Symbol sym) v tag fields);
          [ intros y [] | exact Heval | exact Hblock ].
      * apply (Htags (Const c) v tag fields);
          [ intros y [] | exact Heval | exact Hblock ].
    + intros x Hx. pose proof Hx as Hterms.
      apply in_scope_in_terms_knows in Hx.
      apply (proj2 (Hmem0 x)) in Hx.
      destruct Hx as [Hsrc | [Himp | Hkept]];
        [ exact (Hsource_tv x Hsrc) | exfalso | exact (Hkept_tv x Hkept) ].
      destruct (target_variables_fresh s3 menv_a kept (proj1 Htrue3)
                  Hsource_a Hkept_in Hdistinct) as [Hnodup Hfresh_vars].
      unfold in_scope_in_terms in Hterms.
      rewrite (variables_defined_not_in_terms _ menv_a x Hfits Hnodup
                 Hfresh_vars) in Hterms; [ discriminate Hterms | ].
      rewrite map_app. apply in_or_app. left.
      apply (proj2 (in_order_keys _ x)). exact Himp.
  - (* the witness *)
    exists valuation'. split; [ exact Hsat | ].
    split; [ exact Hfrom_use | ]. split; [ exact Hfrom_source | ].
    split; [ exact Hdefs | ]. split; [ exact Hdefs_normal | ].
    split; [ exact Hgood | ].
    intros x Hx.
    destruct (Typing_env.mem None (source inputs) (Name_var x)) eqn:Hmem.
    + destruct (Hsource_values x Hmem) as [v Hv]. exists v.
      rewrite (Hfrom_source x Hmem). exact Hv.
    + destruct Hx as [Hx | [Hx | Hx]].
      { unfold knows in Hx. rewrite Hmem in Hx. discriminate Hx. }
      { destruct (Hvalues x Hx) as [v Hv]. exists v.
        rewrite (Hfrom_use x Hx). exact Hv. }
      apply is_bound_lookup in Hx. destruct Hx as [[simples kind] Hlookup].
      destruct (Hdefined x simples kind Hlookup) as [simple Hfind].
      { unfold knows. rewrite Hmem. discriminate. }
      destruct (Hdescribes x simples kind index simple Hlookup Hfind)
        as [_ [id0 [use0 [Hnth0 [_ Hkind0]]]]].
      destruct Hat as [id Hnth]. rewrite Hnth in Hnth0.
      injection Hnth0 as _ <-.
      assert (Hvalue : ∃ v : value, eval_simple valuation simple = Some v).
      { destruct simple as [y | sym | c]; cbn [eval_simple].
        - apply Hvalues. exact (simple_of_kind_var_known use y kind Hkind0).
        - eexists. reflexivity.
        - eexists. reflexivity. }
      destruct Hvalue as [v Hv]. exists v.
      exact (Hdefs x simples kind simple v Hlookup Hfind Hv).
Qed.

(* [join_on_runs_admits_on] (FlambdaJoinOwnProofs.v) in the same
   way. *)
Theorem join_on_runs_admits_fresh_on
  : join_on_runs_admits_fresh_on_statement.
Proof.
  intros A join_choices join_depth fuel mh avoid inputs target analysis index
    use Hmh Hsound Hleft Hinputs Hkinded Hagree Hfits Hfit_uses Hjoin Hat
    Hbottom Hknow Hfresh Hdefined statics valuation Hsat_use Hsat_source
    Hrun.
  destruct (join_on_runs_admits_fresh A join_choices join_depth fuel mh avoid
              inputs target analysis index use statics valuation Hmh Hsound
              Hleft Hinputs Hkinded Hagree Hfits Hfit_uses Hjoin Hat Hbottom
              Hknow Hfresh Hdefined Hsat_use Hsat_source Hrun)
    as [valuation' [H1 [H2 [H3 [H4 [H5 _]]]]]].
  exists valuation'. split; [ exact H1 | ]. split; [ exact H2 | ].
  split; [ exact H3 | ]. split; [ exact H4 | exact H5 ].
Qed.

(* ======================================================================== *)
(* Where the use knows the variables brought in                             *)
(* ======================================================================== *)

Theorem brought_in_known_gives_fresh
  : brought_in_known_gives_fresh_statement.
Proof.
  intros A join_choices join_depth fuel mh avoid inputs target analysis use
    Hmh Hinputs Hkinded Hagree Hfits Hfit_uses Hjoin Hbrought envs s3
    relations3 kept equations relation_equations definitions Hrun.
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
  pose proof (proj2 (proj2 Htrue3)) as Hsource3.
  pose proof (scoped_aliases_not_made s3 (proj1 Htrue3) (proj2 Hscoped3))
    as Hnot_made.
  destruct (last_phase_adds_kept _ (fuel_of_env fuel) s3 relations3 kept
              equations relation_equations definitions Hadds)
    as [Hdistinct Hkept_in].
  set (unknown := brought_in_unknown inputs use).
  (* A variable that [unknown] names is known to an environment
     joined, and neither to the source nor to the use. *)
  assert (Hlive :
            ∀ x : variable,
              unknown x = true ->
              ∃ (index0 : Index.t) (use0 : Typing_env.t),
                Join_env.joined_env s3 index0 = Some use0
                ∧ knows use0 x
                ∧ ~ knows (source inputs) x
                ∧ ~ knows use x).
  { intros x Hx. unfold unknown, brought_in_unknown in Hx.
    apply andb_true_iff in Hx. destruct Hx as [Hx Hsome].
    apply andb_true_iff in Hx. destruct Hx as [Hsrc Hnot_use].
    apply negb_true_iff in Hsrc. apply negb_true_iff in Hnot_use.
    apply existsb_exists in Hsome.
    destruct Hsome as [[id0 use0] [Hin Hboth]].
    cbn [snd] in Hboth. apply andb_true_iff in Hboth.
    destruct Hboth as [Hbottom0 Hknows0]. apply negb_true_iff in Hbottom0.
    destruct (In_nth_error _ _ Hin) as [index0 Hnth0].
    exists index0, use0.
    split; [ apply Huse3; split; [ exists id0; exact Hnth0 | exact Hbottom0 ]
           | ].
    split; [ exact Hknows0 | ].
    unfold knows. rewrite Hsrc, Hnot_use. split; discriminate. }
  (* No variable that the state has for the target is such a one. *)
  assert (Hnone :
            ∀ x : variable,
              knows (Join_env.source_env s3) x
              ∨ is_existential s3 x
              ∨ is_imported s3 x ->
              unknown x = false).
  { intros x Hx. destruct (unknown x) eqn:Hunknown; [ exfalso | reflexivity ].
    destruct (Hlive x Hunknown)
      as [index0 [use0 [Huse0 [Hknows0 [Hnot_source Hnot_use]]]]].
    destruct Hx as [Hsrc | [Hex | Himp]].
    - apply Hnot_source. rewrite <- Hsource3. exact Hsrc.
    - destruct (proj1 Htrue3) as [_ [Hnew _]].
      exact (proj2 (Hnew x Hex) index0 use0 Huse0 Hknows0).
    - (* A variable brought in: the target knows it, and so, by the
         premise, the use. An environment is joined, so the join
         answers after its last phase. *)
      apply Hnot_use.
      assert (Hempty : Keyed.is_empty envs = false).
      { pose proof Huse0 as Huse0'. rewrite (proj1 Hgrows3) in Huse0'.
        destruct envs; [ discriminate Huse0' | reflexivity ]. }
      destruct (join_with_replayed join_choices join_depth fuel mh avoid
                  inputs target analysis envs s3 relations3 kept equations
                  relation_equations definitions Hjoin Hrun Hempty)
        as [menv1 [target_env [Hadd1 [Hadd2 [Htarget _]]]]].
      pose proof (model_join_run_adds_types_that_fit_otherwise A join_choices
                    join_depth fuel avoid inputs envs s3 relations3 kept
                    equations relation_equations definitions Hinputs Hkinded
                    Hagree Hfits Hfit_uses Hrun) as Hrest.
      unfold model_join_defined in Hrest, Hadd1.
      set (menv_a :=
             Meet_env.with_names_to_avoid (Meet_env.create (source inputs))
               (Bindings_in_target_env.names_to_avoid (Join_env.bindings s3)))
        in *.
      set (menv0 :=
             variables_defined meet_env_functions menv_a
               (Bindings_in_target_env.imported_variables_in_order
                  (Join_env.bindings s3)
                ++ kept)) in *.
      destruct (last_phase_kept _ (fuel_of_env fuel) (source inputs) s3
                  relations3 mh menv_a menv1 target_env kept equations
                  relation_equations definitions Htrue3 Hrelations3 Hnonempty3
                  Hscoped3 Hstate3 Hinvariant3 Hkinded3 Hsymbols3 HX HR
                  eq_refl Hfits Hadds Hrest Hmh Hadd1 Hadd2)
        as [_ [Hstep1 Hstep2]].
      fold menv0 in Hstep1.
      assert (Hsource_a : Meet_env.typing_env menv_a = Join_env.source_env s3).
      { rewrite Hsource3. reflexivity. }
      destruct (target_variables_defined s3 menv_a kept (proj1 Htrue3)
                  Hsource_a Hfits Hkept_in Hdistinct) as [_ [Hmem0 _]].
      fold menv0 in Hmem0.
      apply (Hbrought x).
      + unfold knows. rewrite Htarget.
        apply (extends_knows menv1 target_env x (proj1 (proj1 Hstep2))).
        apply (extends_knows menv0 menv1 x (proj1 (proj1 Hstep1))).
        apply (proj1 (Hmem0 x)). right. left. exact Himp.
      + exact Hnot_source.
      + exists index0, use0.
        destruct (proj1 (Huse3 index0 use0) Huse0) as [Hat0 Hbottom0].
        split; [ exact Hat0 | ]. split; [ exact Hbottom0 | exact Hknows0 ]. }
  unfold run_adds_fresh. fold unknown. apply andb_true_iff. split.
  - (* The two extensions: their equations are on variables that the
       target is to have. *)
    destruct (last_phase_adds_in_scope _ (fuel_of_env fuel) (source inputs) s3
                relations3 kept equations relation_equations definitions
                Htrue3 Hrelations3 Hnonempty3 (proj1 Hscoped3) Hnot_made
                Hadds) as [Hscope1 Hscope2].
    assert (Hfinal :
              ∀ x : variable, in_final_target s3 kept x -> unknown x = false).
    { intros x [Hsrc | [Himp | Hkept]]; apply Hnone;
        [ left; exact Hsrc | right; right; exact Himp | right; left ].
      apply in_map_iff in Hkept. destruct Hkept as [[y k] [Heq Hin_kept]].
      cbn [fst] in Heq. subst y. apply is_bound_lookup. exists k.
      exact (in_order_lookup _ _ _ (Hkept_in _ Hin_kept)). }
    assert (Hin :
              ∀ (l : list (name * flambda_type)) (n : name)
                (ty : flambda_type),
                (n, ty) ∈ Keyed.compact name_eqb l -> (n, ty) ∈ l).
    { intros l n ty Hcompact. apply lookup_among.
      exact (proj1 (keyed_in_compact name_eqb name_eqb_eq n ty l) Hcompact). }
    unfold last_phase_added_fresh. apply andb_true_iff. split.
    + apply added_fresh_none. intros x ty Hcompact. apply Hfinal.
      apply (proj1 (Hscope1 _ _ (Hin _ _ _ Hcompact))). left. reflexivity.
    + destruct (Meet_env.add_env_extension _ _ mh) as [ menv1 | ];
        [ | reflexivity ].
      apply added_fresh_none. intros x ty Hcompact. apply Hfinal.
      apply (proj1 (Hscope2 _ _ (Hin _ _ _ Hcompact))). left. reflexivity.
  - (* The relations: each is on a variable that the state has for the
       target, and so are the aliases of that variable. *)
    unfold relations_on_known. apply forallb_forall.
    intros [r recorded] Hbinding. cbn [snd]. apply forallb_forall.
    intros [relation n] Hrecorded. cbn [snd].
    destruct n as [ x | sym ]; [ | reflexivity ].
    assert (Hrel : relation_recorded relations3 r relation (Name_var x)).
    { exists recorded.
      split; [ exact (proj1 (in_compact _ _ _) Hbinding) | exact Hrecorded ]. }
    destruct (Hrelations3 r relation (Name_var x) Hrel)
      as [x' [Heq [Hx_target _]]].
    injection Heq as <-. apply andb_true_iff. split.
    + apply negb_true_iff. apply Hnone. exact (in_target_cases s3 x Hx_target).
    + apply forallb_forall. intros alias Hin_alias. apply negb_true_iff.
      apply Hnone.
      destruct (proj1 (proj2 (proj2 (proj1 (proj2 Htrue3)))) x alias
                  Hin_alias) as [Halias_target _].
      exact (in_target_cases s3 alias Halias_target).
Qed.

(* ======================================================================== *)
(* The model's own join                                                     *)
(* ======================================================================== *)

Theorem own_join_admits_fresh : own_join_admits_fresh_statement.
Proof.
  intros A join_depth fuel avoid inputs target analysis index use statics
    valuation Hinputs Hkinded Hagree Hfits Hfit_uses Hjoin Hat Hbottom Hknow
    Hfresh Hdefined Hsat_use Hsat_source Hrun.
  split.
  - exact (own_join_answers A join_depth fuel avoid inputs target analysis
             Hjoin).
  - destruct (guarded_meet_has_contracts join_depth fuel) as [Hmh Hsound].
    exact (join_on_runs_admits_fresh A Join_env.repaired_choices join_depth
             fuel (guarded_meet join_depth fuel) avoid inputs target analysis
             index use statics valuation Hmh Hsound
             (guarded_meet_answers_left_of_unknown join_depth fuel) Hinputs
             Hkinded Hagree Hfits Hfit_uses Hjoin Hat Hbottom Hknow Hfresh
             Hdefined Hsat_use Hsat_source Hrun).
Qed.

Theorem own_join_admits_fresh_on : own_join_admits_fresh_on_statement.
Proof.
  intros A join_depth fuel avoid inputs target analysis index use Hinputs
    Hkinded Hagree Hfits Hfit_uses Hjoin Hat Hbottom Hknow Hfresh Hdefined.
  split.
  - exact (own_join_answers A join_depth fuel avoid inputs target analysis
             Hjoin).
  - destruct (guarded_meet_has_contracts join_depth fuel) as [Hmh Hsound].
    exact (join_on_runs_admits_fresh_on A Join_env.repaired_choices
             join_depth fuel (guarded_meet join_depth fuel) avoid inputs
             target analysis index use Hmh Hsound
             (guarded_meet_answers_left_of_unknown join_depth fuel) Hinputs
             Hkinded Hagree Hfits Hfit_uses Hjoin Hat Hbottom Hknow Hfresh
             Hdefined).
Qed.
