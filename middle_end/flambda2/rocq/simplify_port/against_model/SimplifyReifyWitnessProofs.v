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


(* A WITNESS, NOT A RESULT ABOUT SIMPLIFY: the proofs of the
   statements of SimplifyReifyWitnessSpec.v. Nothing here needs review
   but that each theorem has the statement of its name. Nothing is
   assumed in this file, and no statement of it is under a claim
   about the compiler. This file follows no file of the compiler.

   The way. The sum runs to 7 from every state, by computation, and 7
   has the type by the model's theorems on the type of a tagged
   immediate. The environment after follows the [Let] by the model's
   rule for a variable defined with a type ([let_starts_typed]), and
   the property follows by [tags_defined] and [tags_typed]. It fits
   by the model's theorems on the definition of a variable and on a
   new type for a name. What the environment finds, and what the
   model's text of reification answers, are computed. A start exists
   under the environment that knows nothing by the model's
   [starts_always]. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaValueSpec FlambdaHeapSpec FlambdaSemanticsSpec FlambdaClosuresSpec
  FlambdaRangeSpec.
From OxCamlFlambda2Types Require Import FlambdaBindingTime
  FlambdaTypeGrammar FlambdaTypeWellFormedSpec FlambdaTypeMeaningSpec
  FlambdaTypeMeaningProofs FlambdaTypingEnv FlambdaTypingEnvSpec
  FlambdaTypingEnvProofs FlambdaTypingEnvInvariantSpec
  FlambdaTypingEnvInvariantProofs FlambdaTypingEnvKindedSpec
  FlambdaTypingEnvKindedProofs FlambdaProversSpec FlambdaMeetSpec
  FlambdaReify.
From SimplifyPortAgainstModel Require Import FlambdaModelTagsSpec
  FlambdaModelExitsProofs FlambdaModelReifyRunsProofs
  SimplifyReifyWitnessSpec.
Import ListNotations.

Local Open Scope Z_scope.

(* The name modes of the model. *)
Module Model_mode := FlambdaBindingTime.Name_mode.

(* The environment in which the variable is defined and has the
   unknown type. *)
Definition env_defined : Typing_env.t :=
  Typing_env.add_variable_definition Typing_env.create sum_variable Value
    Model_mode.normal.

(* ======================================================================== *)
(* The sum and the type                                                     *)
(* ======================================================================== *)

(* The sum runs to 7, whatever the state. *)
Lemma the_sum_gives_seven (statics : static_env) (hp hp' : heap)
    (rd rd' : read_record) (vars : env) (v : value) :
  exec_named statics hp rd vars the_sum = Some (v, hp', rd') ->
  v = Value_const (Tagged_immediate 7).
Proof.
  intro H. vm_compute in H. injection H as <- _ _. reflexivity.
Qed.

(* 7 has the type. *)
Lemma seven_has_the_type (statics : static_env) (vars : env) :
  type_satisfied statics vars (Value_const (Tagged_immediate 7)) type_of_seven.
Proof.
  apply (proj2 (tag_immediate_satisfied statics vars _ _)).
  exists 7. split; [reflexivity | ].
  exact
    (proj2
       (this_const_satisfied statics vars _ (Naked_immediate 7)) eq_refl).
Qed.

(* It is the only value of the type. *)
Lemma only_seven : only_value_of env_after_the_sum type_of_seven seven.
Proof.
  intros statics valuation v _ Hty.
  destruct (proj1 (tag_immediate_satisfied statics valuation v _) Hty)
    as (i & -> & Hi).
  pose proof
    (proj1 (this_const_satisfied statics valuation _ (Naked_immediate 7)) Hi)
    as Heq.
  injection Heq as ->. reflexivity.
Qed.

(* ======================================================================== *)
(* The environment after the binding                                        *)
(* ======================================================================== *)

Lemma defined_types_well_formed : types_well_formed env_defined.
Proof.
  exact
    (add_variable_definition_types_well_formed Typing_env.create sum_variable
       Value Model_mode.normal create_types_well_formed).
Qed.

Lemma after_types_well_formed : types_well_formed env_after_the_sum.
Proof.
  exact
    (replace_equation_types_well_formed env_defined (Name_var sum_variable)
       type_of_seven eq_refl defined_types_well_formed).
Qed.

(* The variable is of the kind of the values, once defined. *)
Lemma variable_of_kind_value :
  simple_of_kind env_defined (Var sum_variable) Value.
Proof. eexists. vm_compute. reflexivity. Qed.

Lemma after_fits : typing_env_fits env_after_the_sum.
Proof.
  split.
  { apply
      (replace_equation_invariant env_defined (Name_var sum_variable)
         type_of_seven
         (add_variable_definition_invariant Typing_env.create sum_variable
            Value Model_mode.normal create_invariant eq_refl)
         eq_refl).
    - intros y Hy. destruct Hy.
    - intros ty' mode Hlookup. vm_compute in Hlookup.
      injection Hlookup as <- _. reflexivity.
    - intros alias Halias. discriminate Halias.
    - left. reflexivity. }
  split; [exact after_types_well_formed | ].
  split.
  { apply
      (replace_equation_kinded env_defined (Name_var sum_variable)
         type_of_seven variable_of_kind_value).
    - intros s kind Hin. vm_compute in Hin.
      destruct Hin as [Heq | []]. injection Heq as <- <-. reflexivity.
    - exact
        (add_variable_definition_kinded Typing_env.create sum_variable Value
           Model_mode.normal eq_refl eq_refl create_kinded). }
  split.
  { apply
      (replace_equation_equations_kinded env_defined (Name_var sum_variable)
         type_of_seven variable_of_kind_value).
    - intros n kind Hin. destruct Hin.
    - exact
        (add_variable_definition_equations_kinded Typing_env.create
           sum_variable Value Model_mode.normal eq_refl
           create_equations_kinded). }
  intros _ n ty mode Hlookup. cbv in Hlookup.
  destruct n as [y | s]; [ | discriminate Hlookup].
  destruct y; try discriminate Hlookup.
  injection Hlookup as <- _. reflexivity.
Qed.

(* It follows the [Let]. *)
Lemma after_follows :
  let_starts valid_with_tags_of_blocks valid_with_tags_of_blocks
    Typing_env.create sum_variable Value the_sum env_after_the_sum.
Proof.
  apply
    (let_starts_typed valid_with_tags_of_blocks valid_with_tags_of_blocks
       Typing_env.create sum_variable Value the_sum type_of_seven eq_refl
       eq_refl).
  - intros y Hy. destruct Hy.
  - intros statics hp hp' rd rd' vars valuation v _ _ Hexec _.
    rewrite (the_sum_gives_seven statics hp hp' rd rd' vars v Hexec).
    exact (seven_has_the_type statics vars).
  - intros statics hp hp' rd rd' vars valuation v Hstart _ _ _.
    destruct
      (proj1
         (starts_parts valid_with_tags_of_blocks Typing_env.create statics
            vars valuation)
         Hstart)
      as (_ & _ & _ & Hvalid & Htags).
    split; [exact Hvalid | ].
    apply tags_typed.
    + exact
        (tags_defined valuation Typing_env.create sum_variable Value
           Model_mode.normal v eq_refl eq_refl Htags).
    + intros n w Hin. destruct Hin.
Qed.

(* ======================================================================== *)
(* The three statements                                                     *)
(* ======================================================================== *)

Theorem reify_conditions_hold : reify_conditions_hold_statement.
Proof.
  split; [exact after_follows | ].
  split; [reflexivity | ].
  split; [exact after_fits | ].
  split; [reflexivity | ].
  split; [intros tenv statics valuation H; exact H | ].
  intros tenv2 statics valuation1 valuation2 (Hvalid & _) _ _ Htags.
  exact (conj Hvalid Htags).
Qed.

Theorem reify_answer_in_the_instance : reify_answer_in_the_instance_statement.
Proof.
  split; [vm_compute; reflexivity | ].
  split; [exact (conj after_types_well_formed eq_refl) | ].
  split; [vm_compute; reflexivity | ].
  split; [reflexivity | ].
  split; [reflexivity | ].
  split; [exact only_seven | ].
  intro H. discriminate H.
Qed.

Lemma no_statics_valid : statics_valid empty_static_env.
Proof. cbv. constructor. Qed.

Theorem sum_runs_from_a_start : sum_runs_from_a_start_statement.
Proof.
  cbv zeta.
  split.
  { destruct
      (proj2 (starts_always Typing_env.create empty_static_env [])
         (create_satisfied _ _))
      as [valuation Hstart].
    unfold starts in Hstart. destruct Hstart as (Hbound & Hsat & Hagrees & _).
    exists valuation. split; [exact Hbound | ]. split; [exact Hsat | ].
    split; [exact Hagrees | ].
    exact (conj no_statics_valid (tags_create valuation)). }
  split; [vm_compute; reflexivity | ].
  split; [ | reflexivity].
  split; [intros x w [] | ].
  split; [split; intros a b [] | ].
  split; [intros l c [] | ].
  split; [reflexivity | intros l c []].
Qed.
