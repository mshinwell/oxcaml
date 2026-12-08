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


(* Proofs of the statements of FlambdaMeetEnvEquationOfNewVariableSpec.v.
   Nothing here needs review.

   The function is unfolded along the path that the premises fix: the
   type is not an alias, the canonical element of the variable is the
   variable, its type after the definition is the unknown one of its
   kind, and a step of the meet of a head with the unknown head answers
   the left input with the environment that it is given. The type is
   then the expanded type made a type again, which is the type given,
   and it shows no constant, so its equation replaces that of the
   variable. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaBindingTime FlambdaEnvAliases FlambdaTypingEnv FlambdaMeetGrammar
  FlambdaExpandHead FlambdaMeetEnv FlambdaMeet FlambdaMeetSpec
  FlambdaMeetEnvAliasStepProofs FlambdaMeetEnvEquationOfNewVariableSpec.
Import ListNotations.

(* ======================================================================== *)
(* A type that has a head                                                   *)
(* ======================================================================== *)

(* A type that has a head is not an alias, its expanded type has its
   kind, and that expanded type made a type again is the type. *)
Lemma type_has_head_facts (ty : flambda_type) (e : Expanded_type.t)
    (head : Expanded_type.head) :
  Expanded_type.of_non_alias_type ty = Some e ->
  Expanded_type.descr e = Ok head ->
  get_alias_opt ty = None
  ∧ Expanded_type.kind e = kind ty
  ∧ Expanded_type.to_type e = ty.
Proof.
  destruct ty as [d | d | nk d | d | d];
    destruct d as [ | [s | h] | ]; cbn; try discriminate;
    intros [= <-]; cbn; try discriminate; intros _; auto.
Qed.

(* After the definition of [x] at [k], [x] has the unknown type of [k],
   if the environment is not bottom. *)
Lemma find_defined_variable (tenv : Typing_env.t) (x : variable)
    (k : flambda_kind) (name_mode : Name_mode.t) :
  Typing_env.is_bottom tenv = false ->
  Typing_env.find (Typing_env.add_variable_definition tenv x k name_mode)
    (Name_var x) (Some k)
  = Some (unknown k).
Proof.
  intros Hbottom.
  unfold Typing_env.find, Typing_env.find_with_binding_time_and_mode'.
  cbn. rewrite Pos.eqb_refl.
  unfold Typing_env.check_optional_kind_matches.
  rewrite alias_step_kind_unknown, alias_step_kind_eqb_refl.
  cbn. rewrite Hbottom. reflexivity.
Qed.

(* ======================================================================== *)
(* The statements                                                           *)
(* ======================================================================== *)

Theorem add_equation_head_of_new_variable :
  add_equation_head_of_new_variable_statement.
Proof.
  intros join choices fuel tenv x k name_mode ty defined Hfuel Hbottom
    Hcanonical Hkind (e & head & Hexpand & Hhead) Hsingleton.
  unfold defined in *. clear defined.
  destruct (type_has_head_facts ty e head Hexpand Hhead)
    as (Hnot_alias & Hkind_e & Hto_type).
  destruct fuel as [ | fuel ]; [ contradiction | ].
  unfold Meet_env.add_equation, Meet_env.add_equation0,
    Meet_env.add_equation_on_simple0.
  cbn [simple_of_name].
  rewrite Hnot_alias, Hexpand. cbv iota.
  unfold Meet_env.add_concrete_equation_on_simple.
  cbn [Meet_env.typing_env Meet_env.create].
  rewrite add_variable_definition_canonical, Hcanonical.
  unfold Meet_env.add_or_delay_concrete_equation_on_canonical.
  cbn [Meet_env.add_or_delay_concrete_equation_on_canonical_fuel].
  unfold Meet_env.add_or_delay_concrete_equation_on_canonical_name_with,
    Meet_env.adding_equation_for_name,
    Meet_env.add_concrete_equation_on_canonical_name_with.
  cbn [Meet_env.adding_equations_for_names Meet_env.create Keyed.among
    existsb Meet_env.typing_env].
  rewrite Hkind_e, Hkind, (find_defined_variable tenv x k name_mode Hbottom).
  cbv iota.
  rewrite alias_step_of_non_alias_type_unknown. cbv iota.
  cbn [Meet.meet_expanded_head].
  unfold meet_expanded_head_step, meet_or_unknown_or_bottom.
  rewrite Hhead. cbn [Expanded_type.descr Expanded_type.create_unknown].
  cbv iota.
  unfold Meet_env.record_result. cbv zeta.
  cbn [Meet_env.typing_env simple_of_name].
  rewrite add_variable_definition_canonical, Hcanonical.
  cbn [simple_equal]. rewrite Pos.eqb_refl. cbv iota.
  rewrite Hto_type.
  unfold Meet_env.replace_concrete_equation.
  cbn [Meet_env.typing_env].
  rewrite Hsingleton. cbv iota. rewrite Hnot_alias.
  reflexivity.
Qed.

Theorem types_add_equation_head_of_new_variable :
  types_add_equation_head_of_new_variable_statement.
Proof.
  intros join choices fuel tenv x k name_mode ty defined Hfuel Hbottom
    Hcanonical Hkind Hhead Hsingleton.
  unfold defined in *. clear defined.
  unfold Flambda2_types.add_equation, Meet_env.use_meet_env.
  cbv beta.
  rewrite (add_equation_head_of_new_variable join choices fuel tenv x k
             name_mode ty Hfuel Hbottom Hcanonical Hkind Hhead Hsingleton).
  reflexivity.
Qed.

Theorem add_equation_immutable_block_of_new_variable :
  add_equation_immutable_block_of_new_variable_statement.
Proof.
  intros join choices fuel tenv x is_unique tag shape alloc_mode fields
    defined ty Hfuel Hbottom Hcanonical.
  unfold defined, ty in *. clear defined ty.
  apply types_add_equation_head_of_new_variable;
    [ exact Hfuel | exact Hbottom | exact Hcanonical | reflexivity
    | | reflexivity ].
  eexists. eexists. split; reflexivity.
Qed.
