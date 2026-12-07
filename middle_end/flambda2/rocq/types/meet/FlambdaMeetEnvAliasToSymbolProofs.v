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


(* Proofs of the statements of FlambdaMeetEnvAliasToSymbolSpec.v.
   Nothing here needs review.

   [Typing_env.add_alias] of a variable and a symbol is unfolded: the
   symbol is earlier, so the variable is demoted, and the only test on
   the path is that the variable is not listed already. The statement
   on the equation follows from those of
   FlambdaMeetEnvAliasStepProofs.v. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaBindingTime FlambdaEnvAliases FlambdaEnvAliasesSpec
  FlambdaEnvAliasesProofs FlambdaTypingEnv FlambdaMeetGrammar
  FlambdaExpandHead FlambdaMeetEnv FlambdaMeet FlambdaMeetSpec
  FlambdaMeetEnvAliasStepSpec FlambdaMeetEnvAliasStepProofs
  FlambdaMeetEnvAliasToSymbolSpec.
Import ListNotations.

(* ======================================================================== *)
(* The environment after the step                                           *)
(* ======================================================================== *)

Theorem env_after_alias_of_new_variable_functional :
  env_after_alias_of_new_variable_functional_statement.
Proof.
  intros tenv x k s tenv1 tenv2 (result1 & Hadd1 & _ & _ & Htenv1)
    (result2 & Hadd2 & _ & _ & Htenv2).
  rewrite Hadd1 in Hadd2. injection Hadd2 as Hresult. subst.
  reflexivity.
Qed.

(* ======================================================================== *)
(* The answer of [Typing_env.add_alias] for a variable and a symbol         *)
(* ======================================================================== *)

Theorem add_variable_definition_aliases :
  add_variable_definition_aliases_statement.
Proof. intros tenv x k name_mode. reflexivity. Qed.

Theorem add_alias_of_variable_and_symbol :
  add_alias_of_variable_and_symbol_statement.
Proof.
  intros tenv x m Hlisted_x Hlisted_m.
  unfold listed_alias in Hlisted_x, Hlisted_m.
  unfold Typing_env.add_alias, Typing_env.aliases_add.
  rewrite add_eq.
  cbn [Aliases.defined_earlier name_of_simple Aliases.name_defined_earlier
    name_eqb name_is_symbol orb andb negb].
  cbv beta iota zeta.
  unfold Aliases.add_alias_between_canonical_elements.
  cbn [simple_equal name_of_simple].
  cbv beta iota zeta.
  unfold Aliases.Aliases_of_canonical_element.add.
  rewrite mem_union.
  destruct (Aliases.Aliases_of_canonical_element.mem _ (Name_var x));
    [ contradiction Hlisted_x; reflexivity | ].
  destruct (Aliases.Aliases_of_canonical_element.mem _ (Name_var x));
    [ contradiction Hlisted_m; reflexivity | ].
  cbn. eexists. split; [ reflexivity | split; reflexivity ].
Qed.

Theorem add_alias_of_unmentioned_variable_and_symbol :
  add_alias_of_unmentioned_variable_and_symbol_statement.
Proof.
  intros tenv x k name_mode m Hunmentioned. split.
  - exact (canonical_element_unmentioned _ (Name_var x) Hunmentioned).
  - apply add_alias_of_variable_and_symbol;
      rewrite add_variable_definition_aliases; intros Hlisted;
      apply Hunmentioned.
    + right. right. right. exists (Name_var x). exact Hlisted.
    + right. right. left. exists (Symbol m). exact Hlisted.
Qed.

(* ======================================================================== *)
(* The equation that makes a new variable an alias of a symbol              *)
(* ======================================================================== *)

Theorem add_equation_alias_of_new_variable_to_symbol :
  add_equation_alias_of_new_variable_to_symbol_statement.
Proof.
  intros join choices fuel tenv x k m defined Hfuel Hbottom Hunbound
    Hunmentioned Hcanonical_m Hfound.
  destruct (add_alias_of_unmentioned_variable_and_symbol tenv x k
              Name_mode.normal m Hunmentioned)
    as [Hcanonical_x (result & Hadd & Hdemoted & Hcanonical_element)].
  exists
    (Typing_env.replace_equation (Typing_env.add_alias_result_t result)
       (Name_var x) (alias_type_of k (Symbol m))).
  split; [ exists result; auto | split ].
  - exact (add_equation_alias_of_new_variable join choices fuel tenv x k
             (Symbol m) result Hfuel Hbottom Hunbound Hcanonical_x
             Hcanonical_m Hadd Hdemoted Hcanonical_element Hfound).
  - exact (types_add_equation_alias_of_new_variable join choices fuel tenv x
             k (Symbol m) result Hfuel Hbottom Hunbound Hcanonical_x
             Hcanonical_m Hadd Hdemoted Hcanonical_element Hfound).
Qed.
