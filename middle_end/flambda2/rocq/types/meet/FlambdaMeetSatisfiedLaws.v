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

(* The laws that the proofs of the functions of the meet use where
   they make an environment that a valuation satisfies strictly
   ([typing_env_satisfied_strictly], FlambdaTypingEnvSpec.v), proved
   of strict satisfaction itself.

   Nothing here is to be reviewed. The proofs of the functions of the
   meet make a satisfied environment in five ways only, so they hold
   as they are for any predicate that implies strict satisfaction and
   has these five laws (FlambdaMeetValidity.v, the third parameter). *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaContainerTypesSpec
  FlambdaSemanticsSpec FlambdaClosuresSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaBindingTime FlambdaEnvAliases
  FlambdaEnvAliasesSpec FlambdaTypingEnv FlambdaTypingEnvSpec
  FlambdaTypingEnvProofs FlambdaTypingEnvInvariantSpec
  FlambdaTypingEnvOperationsSpec FlambdaTypingEnvOperationsProofs
  FlambdaMeetGrammar FlambdaExpandHead FlambdaMeetEnv FlambdaMeet
  FlambdaMeetSpec.
Import ListNotations.

(* A valuation that agrees with one that satisfies an environment, on
   the variables that the environment knows, satisfies it. *)
Lemma strictly_extended (statics : static_env) (tenv : Typing_env.t)
    (valuation valuation' : env) :
  typing_env_well_formed tenv = true ->
  extended_from tenv valuation valuation' ->
  typing_env_satisfied_strictly statics valuation tenv ->
  typing_env_satisfied_strictly statics valuation' tenv.
Proof.
  intros Hwf Hextended.
  apply (satisfied_but_coincide (fun _ => False) statics valuation valuation'
           tenv).
  intros x Hmentions. symmetry. apply Hextended.
  destruct (Typing_env.mem None tenv (Name_var x)) eqn:Hmem; [ reflexivity | ].
  exfalso. exact (well_formed_not_mentioned tenv x Hwf Hmem Hmentions).
Qed.

(* A name is given a type that its value, if it has one, has. *)
Lemma strictly_replace_equation (statics : static_env) (valuation : env)
    (tenv : Typing_env.t) (n : name) (ty : flambda_type) :
  typing_env_satisfied_strictly statics valuation tenv ->
  (∀ v : value,
     value_of_name valuation n = Some v ->
     type_satisfied statics valuation v ty) ->
  typing_env_satisfied_strictly statics valuation
    (Typing_env.replace_equation tenv n ty).
Proof.
  intros Hsatisfied Hty.
  apply replace_equation_satisfied; [ exact Hsatisfied | ].
  intros v Hv. right. exact (Hty v Hv).
Qed.

(* Two [Simple]s that have the same value, or none, are made aliases. *)
Lemma strictly_add_alias (statics : static_env) (valuation : env)
    (tenv : Typing_env.t) (canonical_element1 canonical_element2 : simple)
    (result : Typing_env.add_alias_result) :
  typing_env_satisfied_strictly statics valuation tenv ->
  Typing_env.add_alias tenv canonical_element1 canonical_element2
  = Some (Ok result) ->
  eval_simple valuation canonical_element1
  = eval_simple valuation canonical_element2 ->
  typing_env_satisfied_strictly statics valuation
    (Typing_env.add_alias_result_t result).
Proof.
  exact (add_alias_satisfied (fun _ => False) statics valuation tenv
           canonical_element1 canonical_element2 result).
Qed.

(* A scope is entered. *)
Lemma strictly_increment_scope (statics : static_env) (valuation : env)
    (tenv : Typing_env.t) :
  typing_env_satisfied_strictly statics valuation tenv ->
  typing_env_satisfied_strictly statics valuation
    (Typing_env.increment_scope tenv).
Proof.
  exact (proj2 (increment_scope_satisfied (fun _ => False) statics valuation
                  tenv)).
Qed.

(* A variable is defined for types only. Its value, if it has one, is
   of the kind, and some environment that the valuation satisfies
   knows the variable. (The second part is not used here: it is what a
   predicate on runs may need to say of the value.) *)
Lemma strictly_add_variable_definition (statics : static_env)
    (valuation : env) (tenv : Typing_env.t) (x : variable)
    (k : flambda_kind) :
  typing_env_satisfied_strictly statics valuation tenv ->
  (∀ v : value,
     lookup x valuation = Some v ->
     kind_of_value v = k
     ∧ ∃ tenv0 : Typing_env.t,
         typing_env_satisfied_strictly statics valuation tenv0
         ∧ Typing_env.mem None tenv0 (Name_var x) = true) ->
  typing_env_satisfied_strictly statics valuation
    (Typing_env.add_variable_definition tenv x k Name_mode.in_types).
Proof.
  intros Hsatisfied Hvalue.
  apply (add_variable_definition_satisfied (fun _ => False) statics valuation
           tenv x k Name_mode.in_types Hsatisfied).
  intros v Hv. exact (proj1 (Hvalue v Hv)).
Qed.
