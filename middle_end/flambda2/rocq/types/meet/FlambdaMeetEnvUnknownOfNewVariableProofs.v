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



(* Proofs of the statements of FlambdaMeetEnvUnknownOfNewVariableSpec.v.
   Nothing here needs review.

   The function is unfolded along its path: the canonical element of
   the variable is the variable, its type after the definition is the
   unknown type, or the bottom type if the environment is bottom, and
   a step of the meet answers both inputs, or bottom, without calling
   the join. Either way the answer is the environment given: a bottom
   environment made bottom is itself. So the statement has no premise
   on the bottom flag. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaBindingTime FlambdaTypingEnv FlambdaMeetGrammar
  FlambdaExpandHead FlambdaMeetEnv FlambdaMeet FlambdaMeetSpec
  FlambdaMeetEnvAliasStepProofs FlambdaMeetEnvEquationOfNewVariableProofs
  FlambdaMeetEnvUnknownOfNewVariableSpec.
Import ListNotations.

(* In a bottom environment, after the definition of [x] at [k], [x] has
   the bottom type of [k]. *)
Lemma find_defined_variable_bottom (tenv : Typing_env.t) (x : variable)
    (k : flambda_kind) (name_mode : Name_mode.t) :
  Typing_env.is_bottom tenv = true ->
  Typing_env.find (Typing_env.add_variable_definition tenv x k name_mode)
    (Name_var x) (Some k)
  = Some (bottom k).
Proof.
  intros Hbottom.
  unfold Typing_env.find, Typing_env.find_with_binding_time_and_mode'.
  cbn. rewrite Pos.eqb_refl.
  unfold Typing_env.check_optional_kind_matches.
  rewrite alias_step_kind_unknown, alias_step_kind_eqb_refl.
  cbn. rewrite Hbottom. rewrite ?alias_step_kind_unknown.
  destruct k as [ | nk | | ]; [ | destruct nk | | ]; reflexivity.
Qed.

(* The bottom type expands to the bottom head of its kind. *)
Lemma of_non_alias_type_bottom (k : flambda_kind) :
  Expanded_type.of_non_alias_type (bottom k)
  = Some (Expanded_type.create_bottom k).
Proof.
  destruct k as [ | nk | | ]; [ | destruct nk | | ]; reflexivity.
Qed.

(* The equation that gives a variable just defined the unknown type of
   its kind answers the environment of the meet as it is. *)
Lemma add_equation_unknown_of_new_variable (join : join_scoped_envs)
    (choices : meet_choices) (fuel : nat) (tenv : Typing_env.t)
    (x : variable) (k : flambda_kind) (name_mode : Name_mode.t) :
  let defined := Typing_env.add_variable_definition tenv x k name_mode in
  fuel <> 0%nat ->
  Typing_env.get_canonical_simple_ignoring_name_mode tenv (Var x) = Var x ->
  Meet_env.add_equation (Meet_env.create defined) (Name_var x) (unknown k)
    (Meet.meet_expanded_head join choices fuel)
  = Some (Meet_env.create defined).
Proof.
  intros defined Hfuel Hcanonical. unfold defined. clear defined.
  destruct fuel as [ | fuel ]; [ contradiction | ].
  unfold Meet_env.add_equation, Meet_env.add_equation0,
    Meet_env.add_equation_on_simple0.
  cbn [simple_of_name].
  rewrite alias_step_get_alias_opt_unknown,
    alias_step_of_non_alias_type_unknown.
  cbv iota.
  unfold Meet_env.add_concrete_equation_on_simple.
  cbn [Meet_env.typing_env Meet_env.create].
  rewrite add_variable_definition_canonical, Hcanonical.
  unfold Meet_env.add_or_delay_concrete_equation_on_canonical.
  cbn [Meet_env.add_or_delay_concrete_equation_on_canonical_fuel].
  unfold Meet_env.add_or_delay_concrete_equation_on_canonical_name_with,
    Meet_env.adding_equation_for_name,
    Meet_env.add_concrete_equation_on_canonical_name_with.
  cbn [Meet_env.adding_equations_for_names Meet_env.create Keyed.among
    existsb Meet_env.typing_env Expanded_type.kind
    Expanded_type.create_unknown].
  cbn [Meet.meet_expanded_head].
  unfold meet_expanded_head_step, meet_or_unknown_or_bottom.
  destruct (Typing_env.is_bottom tenv) eqn:Hbottom.
  - (* A bottom environment: the meet answers bottom, and the
       environment made bottom is the one given. *)
    rewrite (find_defined_variable_bottom tenv x k name_mode Hbottom).
    cbv iota. rewrite of_non_alias_type_bottom. cbn.
    destruct tenv. cbn in Hbottom. subst. reflexivity.
  - rewrite (find_defined_variable tenv x k name_mode Hbottom).
    cbv iota. rewrite alias_step_of_non_alias_type_unknown. cbn.
    reflexivity.
Qed.

Theorem types_add_equation_unknown_of_new_variable :
  types_add_equation_unknown_of_new_variable_statement.
Proof.
  intros join choices fuel tenv x k name_mode defined Hfuel Hcanonical.
  unfold defined in *. clear defined.
  unfold Flambda2_types.add_equation, Meet_env.use_meet_env. cbv beta.
  rewrite (add_equation_unknown_of_new_variable join choices fuel tenv x k
             name_mode Hfuel Hcanonical).
  reflexivity.
Qed.
