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

(* Proofs of the statements of FlambdaMeetRunsSpec.v. Nothing here
   needs review. The proofs of the files of the contract are read at
   strict satisfaction together with a predicate that is handed on
   ([runs_validity]; FlambdaMeetValidity.v, the third parameter). *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaContainerTypesSpec
  FlambdaSemanticsSpec FlambdaClosuresSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaBindingTime FlambdaTypingEnv
  FlambdaTypingEnvSpec FlambdaTypingEnvInvariantSpec FlambdaMeetGrammar
  FlambdaExpandHead FlambdaMeetEnv FlambdaMeet FlambdaMeetSpec
  FlambdaMeetStepsSpec FlambdaMeetEnvSpec FlambdaMeetEnvProofs
  FlambdaMeetFuelSpec FlambdaMeetFuelProofs FlambdaMeetClosuresSpec
  FlambdaMeetClosuresProofs FlambdaMeetExamplesSpec FlambdaMeetValuedLaws
  FlambdaMeetSatisfiedLaws FlambdaMeetValidity FlambdaMeetRunsSpec.
Import ListNotations.

(* ======================================================================== *)
(* The contracts, with what "satisfied" is as a parameter                   *)
(* ======================================================================== *)

Theorem sound_under_strictly_is_sound
  : sound_under_strictly_is_sound_statement.
Proof. intros meet_head. reflexivity. Qed.

Theorem join_under_strictly_is_sound : join_under_strictly_is_sound_statement.
Proof. intros join. reflexivity. Qed.

Theorem added_under_strictly_is_added
  : added_under_strictly_is_added_statement.
Proof. intros statics valuation menv menv'. reflexivity. Qed.

Theorem sound_on_every_run : sound_on_every_run_statement.
Proof.
  intros meet_head. split.
  - intros Hon statics valuation menv expanded1 expanded2 v result tenv
      Hinputs Hstatics Hsatisfied Hv1 Hv2 Hmeet.
    destruct (Hon statics valuation menv expanded1 expanded2 v result Hinputs
                Hstatics (conj Hsatisfied I) Hv1 Hv2 Hmeet)
      as (r & menv' & valuation' & Hresult & Hextended & [Hsatisfied' _]
          & Hanswer & Hkeeps).
    exists r, menv', valuation'. split; [ exact Hresult | ].
    split; [ exact Hextended | ]. split; [ exact Hsatisfied' | ].
    split; [ exact Hanswer | exact Hkeeps ].
  - intros Hsound statics valuation menv expanded1 expanded2 v result tenv
      Hinputs Hstatics [Hsatisfied _] Hv1 Hv2 Hmeet.
    destruct (Hsound statics valuation menv expanded1 expanded2 v result
                Hinputs Hstatics Hsatisfied Hv1 Hv2 Hmeet)
      as (r & menv' & valuation' & Hresult & Hextended & Hsatisfied'
          & Hanswer & Hkeeps).
    exists r, menv', valuation'. split; [ exact Hresult | ].
    split; [ exact Hextended | ]. split; [ exact (conj Hsatisfied' I) | ].
    split; [ exact Hanswer | exact Hkeeps ].
Qed.

(* ======================================================================== *)
(* A predicate that is handed on, as the third parameter                    *)
(* ======================================================================== *)

Section Runs.

Variable good : run_predicate.
Hypothesis Hhanded : handed_on good.

Lemma on_extended (statics : static_env) (tenv : Typing_env.t)
    (valuation valuation' : env) :
  typing_env_well_formed tenv = true ->
  extended_from tenv valuation valuation' ->
  satisfied_on good statics valuation tenv ->
  satisfied_on good statics valuation' tenv.
Proof.
  intros Hwf Hextended Hsatisfied. split.
  - exact (strictly_extended statics tenv valuation valuation' Hwf Hextended
             (proj1 Hsatisfied)).
  - exact (proj1 Hhanded statics tenv valuation valuation' Hwf Hextended
             Hsatisfied).
Qed.

Lemma on_replace_equation (statics : static_env) (valuation : env)
    (tenv : Typing_env.t) (n : name) (ty : flambda_type) :
  satisfied_on good statics valuation tenv ->
  (∀ v : value,
     value_of_name valuation n = Some v ->
     type_satisfied statics valuation v ty) ->
  satisfied_on good statics valuation (Typing_env.replace_equation tenv n ty).
Proof.
  intros Hsatisfied Hty. split.
  - exact (strictly_replace_equation statics valuation tenv n ty
             (proj1 Hsatisfied) Hty).
  - exact (proj1 (proj2 Hhanded) statics valuation tenv n ty Hsatisfied Hty).
Qed.

Lemma on_add_alias (statics : static_env) (valuation : env)
    (tenv : Typing_env.t) (canonical_element1 canonical_element2 : simple)
    (result : Typing_env.add_alias_result) :
  satisfied_on good statics valuation tenv ->
  Typing_env.add_alias tenv canonical_element1 canonical_element2
  = Some (Ok result) ->
  eval_simple valuation canonical_element1
  = eval_simple valuation canonical_element2 ->
  satisfied_on good statics valuation (Typing_env.add_alias_result_t result).
Proof.
  intros Hsatisfied Hadd Hsame. split.
  - exact (strictly_add_alias statics valuation tenv canonical_element1
             canonical_element2 result (proj1 Hsatisfied) Hadd Hsame).
  - exact (proj1 (proj2 (proj2 Hhanded)) statics valuation tenv
             canonical_element1 canonical_element2 result Hsatisfied Hadd
             Hsame).
Qed.

Lemma on_increment_scope (statics : static_env) (valuation : env)
    (tenv : Typing_env.t) :
  satisfied_on good statics valuation tenv ->
  satisfied_on good statics valuation (Typing_env.increment_scope tenv).
Proof.
  intros Hsatisfied. split.
  - exact (strictly_increment_scope statics valuation tenv (proj1 Hsatisfied)).
  - exact (proj1 (proj2 (proj2 (proj2 Hhanded))) statics valuation tenv
             Hsatisfied).
Qed.

Lemma on_add_variable_definition (statics : static_env) (valuation : env)
    (tenv : Typing_env.t) (x : variable) (k : flambda_kind) :
  satisfied_on good statics valuation tenv ->
  (∀ v : value,
     lookup x valuation = Some v ->
     kind_of_value v = k
     ∧ ∃ tenv0 : Typing_env.t,
         satisfied_on good statics valuation tenv0
         ∧ Typing_env.mem None tenv0 (Name_var x) = true) ->
  satisfied_on good statics valuation
    (Typing_env.add_variable_definition tenv x k Name_mode.in_types).
Proof.
  intros Hsatisfied Hvalue. split.
  - apply (strictly_add_variable_definition statics valuation tenv x k
             (proj1 Hsatisfied)).
    intros v Hv. destruct (Hvalue v Hv) as (Hkind & tenv0 & Hsatisfied0 & Hx).
    split; [ exact Hkind | ]. exists tenv0.
    split; [ exact (proj1 Hsatisfied0) | exact Hx ].
  - exact (proj2 (proj2 (proj2 (proj2 Hhanded))) statics valuation tenv x k
             Hsatisfied Hvalue).
Qed.

(* Validity itself, what the contract says of the equations, and
   strict satisfaction with the predicate. *)
Definition runs_validity : validity :=
  {| valid := statics_valid;
     valid_statics := fun _ H => H;
     keeps_valued := keeps_equations_valued;
     keeps_valued_gives := fun _ _ _ _ H => H;
     keeps_valued_refl := valued_refl;
     keeps_valued_trans := valued_trans;
     keeps_valued_replace_equation := valued_replace_equation;
     keeps_valued_add_alias :=
       fun tenv canonical_element1 canonical_element2 result valuation _ _ _
           _ _ Hadd _ =>
         valued_add_alias tenv canonical_element1 canonical_element2 result
           valuation Hadd;
     keeps_valued_same_env := valued_same_env;
     keeps_valued_add_variable_definition :=
       fun tenv x k name_mode valuation _ =>
         valued_add_variable_definition tenv x k name_mode valuation;
     satisfies := satisfied_on good;
     satisfies_gives := fun _ _ _ H => proj1 H;
     satisfies_extended := on_extended;
     satisfies_replace_equation := on_replace_equation;
     satisfies_add_alias := on_add_alias;
     satisfies_increment_scope := on_increment_scope;
     satisfies_add_variable_definition := on_add_variable_definition |}.

(* At that validity, the definitions that FlambdaMeetValidity.v makes
   are the contracts on the runs of the predicate. *)
Lemma meet_expanded_head_sound_at_runs (meet_head : meet_expanded_head) :
  meet_expanded_head_sound_for (V := runs_validity) meet_head
  = meet_expanded_head_sound_on good meet_head.
Proof. reflexivity. Qed.

Lemma join_scoped_envs_sound_at_runs (join : join_scoped_envs) :
  join_scoped_envs_sound_for (V := runs_validity) join
  = join_scoped_envs_sound_on good join.
Proof. reflexivity. Qed.

Lemma meet_env_added_at_runs (statics : static_env) (valuation : env)
    (menv menv' : Meet_env.t) :
  meet_env_added_for (V := runs_validity) statics valuation menv menv'
  = meet_env_added_on good statics valuation menv menv'.
Proof. reflexivity. Qed.

End Runs.

(* ======================================================================== *)
(* The meet, on the runs of a predicate                                     *)
(* ======================================================================== *)

Theorem meet_to_prove_sound_on : meet_to_prove_sound_on_statement.
Proof.
  intros good join fuel Hhanded Hjoin.
  exact (@meet_expanded_head_fuel_ok_for (runs_validity good Hhanded) join
           repaired_choices eq_refl
           (fun mh Hkeeps Hsound _ =>
              @value_heads_of_join_for (runs_validity good Hhanded) join mh
                Hjoin Hkeeps Hsound)
           fuel).
Qed.

Theorem add_equation_on : add_equation_on_statement.
Proof.
  intros good mh statics valuation menv menv' n ty v Hhanded.
  exact (@meet_env_add_equation_sound_for (runs_validity good Hhanded) mh
           statics valuation menv menv' n ty v).
Qed.

Theorem add_env_extension_on : add_env_extension_on_statement.
Proof.
  intros good mh statics valuation menv menv' extension Hhanded.
  exact (@meet_env_add_env_extension_sound_for (runs_validity good Hhanded)
           mh statics valuation menv menv' extension).
Qed.
