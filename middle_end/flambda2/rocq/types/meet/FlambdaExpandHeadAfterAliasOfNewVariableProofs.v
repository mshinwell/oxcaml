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



(* Proofs of the statements of
   FlambdaExpandHeadAfterAliasOfNewVariableSpec.v. Nothing here needs
   review.

   Each statement is one of FlambdaTypingEnvAfterAliasSpec.v or
   FlambdaExpandHeadAfterAliasSpec.v at the environment after the
   definition of [x], which has an entry for [x] and the aliases of
   [tenv], and finds for every other name what [tenv] finds. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec FlambdaContainerTypesProofs.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeGrammarProofs FlambdaBindingTime FlambdaEnvAliases
  FlambdaEnvAliasesSpec FlambdaTypingEnv FlambdaExpandHead
  FlambdaMeetEnvAliasStepSpec FlambdaMeetEnvAliasToSymbolSpec
  FlambdaTypingEnvAfterAliasSpec FlambdaTypingEnvAfterAliasProofs
  FlambdaExpandHeadAfterAliasSpec FlambdaExpandHeadAfterAliasProofs
  FlambdaExpandHeadAfterAliasOfNewVariableSpec.
Import ListNotations.

(* ======================================================================== *)
(* The definition of the variable                                           *)
(* ======================================================================== *)

(* The definition of [x] changes no lookup at another name. *)
Lemma add_variable_definition_find_other (tenv : Typing_env.t)
    (x : variable) (k : flambda_kind) (n : name)
    (kind_opt : option flambda_kind) :
  n <> Name_var x ->
  Typing_env.find_with_binding_time_and_mode'
    (Typing_env.add_variable_definition tenv x k Name_mode.normal) n
    kind_opt
  = Typing_env.find_with_binding_time_and_mode' tenv n kind_opt.
Proof.
  intros Hother.
  unfold Typing_env.find_with_binding_time_and_mode'.
  change (Typing_env.names_to_types
            (Typing_env.add_variable_definition tenv x k Name_mode.normal))
    with ((Name_var x,
           (unknown k,
            Binding_time.With_name_mode.create
              (Typing_env.next_binding_time tenv) Name_mode.normal))
          :: Typing_env.names_to_types tenv).
  rewrite (keyed_lookup_other name_eqb name_eqb_eq _ _ _ _ Hother).
  reflexivity.
Qed.

(* After the definition of [x], the map from names to types has an entry
   for [x]. *)
Lemma add_variable_definition_entry (tenv : Typing_env.t) (x : variable)
    (k : flambda_kind) :
  Keyed.lookup name_eqb (Name_var x)
    (Typing_env.names_to_types
       (Typing_env.add_variable_definition tenv x k Name_mode.normal))
  <> None.
Proof.
  change (Typing_env.names_to_types
            (Typing_env.add_variable_definition tenv x k Name_mode.normal))
    with ((Name_var x,
           (unknown k,
            Binding_time.With_name_mode.create
              (Typing_env.next_binding_time tenv) Name_mode.normal))
          :: Typing_env.names_to_types tenv).
  rewrite (keyed_lookup_head name_eqb name_eqb_eq). discriminate.
Qed.

(* ======================================================================== *)
(* The statements                                                           *)
(* ======================================================================== *)

Theorem after_alias_of_new_variable_other_name
    : after_alias_of_new_variable_other_name_statement.
Proof.
  intros tenv x k m tenv' n (result & Hadd & _ & _ & ->) Hother.
  assert (Hfind :
    ∀ kind : option flambda_kind,
      Typing_env.find
        (Typing_env.replace_equation (Typing_env.add_alias_result_t result)
           (Name_var x) (alias_type_of k (Symbol m)))
        n kind
      = Typing_env.find tenv n kind).
  { intros kind.
    change (Typing_env.replace_equation (Typing_env.add_alias_result_t result)
              (Name_var x) (alias_type_of k (Symbol m)))
      with (env_after_alias_to_symbol result x k m).
    rewrite (after_find_other _ x k m result Hadd n kind Hother).
    unfold Typing_env.find.
    rewrite (add_variable_definition_find_other tenv x k n kind Hother).
    reflexivity. }
  split; [ exact Hfind | ].
  intros kind. unfold name_type_found. rewrite (Hfind (Some kind)).
  reflexivity.
Qed.

Theorem after_alias_of_new_variable_expand_head
    : after_alias_of_new_variable_expand_head_statement.
Proof.
  intros tenv x k m tenv' (result & Hadd & _ & _ & ->) Hcanonical_m.
  destruct (after_alias_expand_head _ x k m result Hadd
              (add_variable_definition_entry tenv x k) Hcanonical_m)
    as [Hvariable Hsymbol].
  change (Typing_env.replace_equation (Typing_env.add_alias_result_t result)
            (Name_var x) (alias_type_of k (Symbol m)))
    with (env_after_alias_to_symbol result x k m).
  rewrite Hvariable, Hsymbol.
  unfold expand_head_of_alias_type. cbv beta zeta.
  unfold Typing_env.find.
  rewrite (add_variable_definition_find_other tenv x k (Name_symbol m)
             (Some k)) by discriminate.
  reflexivity.
Qed.

Theorem after_alias_of_new_variable_expand_head_other
    : after_alias_of_new_variable_expand_head_other_statement.
Proof.
  intros tenv x k m tenv' ty (result & Hadd & _ & _ & ->) Hunmentioned
    Halias.
  change (Typing_env.replace_equation (Typing_env.add_alias_result_t result)
            (Name_var x) (alias_type_of k (Symbol m)))
    with (env_after_alias_to_symbol result x k m).
  rewrite (after_alias_expand_head_other _ x k m result ty Hadd Hunmentioned
             Halias).
  apply (expand_head_agree _ tenv x ty);
    [ | reflexivity | reflexivity | | exact Halias ].
  - intros n kind_opt Hother.
    exact (add_variable_definition_find_other tenv x k n kind_opt Hother).
  - intros s Hs.
    exact (unmentioned_canonical_not_variable _ x s Hunmentioned Hs).
Qed.
