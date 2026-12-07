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


(* Proofs of the statements of FlambdaEnvRelabelFunctionsSpec.v. Nothing
   here needs review.

   Each proof has the shape of its companion in FlambdaEnvRenameProofs.v.
   A function that builds an environment changes some of its fields, and
   the action acts on each field alone, so most of the laws hold by
   computation; a lookup or an unbinding at a name relabelled, in a map
   whose keys are relabelled, is the one at the name. The action keeps
   every variable, and the variables of a type relabelled are those of
   the type. The converse of a law that holds one way for every renaming
   is that law at the inverse renaming, which cancels the action. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlOption OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec FlambdaContainerTypesProofs FlambdaSemanticsSpec
  FlambdaNominalSpec
  FlambdaStaticNamesSpec FlambdaStaticNamesProofs.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeGrammarProofs FlambdaBindingTime FlambdaCodeAgeRelation
  FlambdaEnvAliases FlambdaEnvAliasesSpec FlambdaEnvAliasesProofs
  FlambdaEnvAliasesRenamingSpec FlambdaEnvAliasesRenamingProofs
  FlambdaTypingEnv FlambdaTypingEnvSpec FlambdaTypeRenameSpec
  FlambdaEnvRenameSpec FlambdaEnvRenameProofs FlambdaTypeRelabelSpec
  FlambdaTypeRelabelMeaningProofs FlambdaTypeRelabelProofs
  FlambdaEnvAliasesRelabelSpec FlambdaEnvAliasesRelabelProofs
  FlambdaEnvRelabelSpec FlambdaEnvRelabelProofs
  FlambdaEnvRelabelFunctionsSpec.
Import ListNotations.

(* ======================================================================== *)
(* The variables that an environment mentions                               *)
(* ======================================================================== *)

(* A variable that the environment mentions is mentioned by the
   environment relabelled: the action does not move it. *)
Lemma mentions_relabelled (r : static_renaming) (tenv : Typing_env.t)
    (x : variable) :
  typing_env_mentions tenv x ->
  typing_env_mentions (relabel_typing_env r tenv) x.
Proof.
  intros [(ty & binding_time_and_mode & Hlookup)
         | [(n & ty & binding_time_and_mode & Hlookup & Hin) | Haliases]].
  - left. exists (relabel_type r ty), binding_time_and_mode.
    exact (lookup_of_relabelled r tenv (Name_var x) _ _ Hlookup).
  - right. left.
    exists (relabel_name r n), (relabel_type r ty), binding_time_and_mode.
    split; [ exact (lookup_of_relabelled r tenv n _ _ Hlookup) | ].
    rewrite (proj1 free_variables_relabel_type). exact Hin.
  - right. right.
    change (Typing_env.aliases (relabel_typing_env r tenv))
      with (relabel_aliases r (Typing_env.aliases tenv)).
    change (Name_var x) with (relabel_name r (Name_var x)).
    apply mentioned_relabelled. exact Haliases.
Qed.

Theorem typing_env_mentions_relabel : typing_env_mentions_relabel_statement.
Proof.
  intros r tenv x. split; [ | apply mentions_relabelled ].
  intros Hmentions.
  apply (mentions_relabelled (inverse_static_renaming r)) in Hmentions.
  rewrite (proj1 (relabel_typing_env_inverse r tenv)) in Hmentions.
  exact Hmentions.
Qed.

(* ======================================================================== *)
(* Symbols                                                                  *)
(* ======================================================================== *)

Theorem add_symbol_definition_relabelled :
  add_symbol_definition_relabelled_statement.
Proof. intros r tenv sym. reflexivity. Qed.

Theorem add_symbol_definitions_relabelled :
  add_symbol_definitions_relabelled_statement.
Proof.
  intros r tenv syms. apply typing_env_ext; try reflexivity.
  exact
    (eq_sym
       (map_app (relabel_symbol r) syms (Typing_env.defined_symbols tenv))).
Qed.

(* ======================================================================== *)
(* An equation                                                              *)
(* ======================================================================== *)

(* The unbinding of a name relabelled, in a map whose keys are
   relabelled, is the unbinding of the name, relabelled. *)
Lemma unbind_named_relabelled {B C : Type} (r : static_renaming)
    (g : B -> C) (n : name) (bindings : Keyed.finite_map name B) :
  Keyed.unbind name_eqb (relabel_name r n)
    (Keyed.map_bindings (relabel_name r) g bindings)
  = Keyed.map_bindings (relabel_name r) g (Keyed.unbind name_eqb n bindings).
Proof.
  exact (unbind_renamed name_eqb (relabel_name r) (name_eqb_relabelled r) g n
           bindings).
Qed.

Lemma level_add_or_replace_equation_relabelled (r : static_renaming)
    (level : Typing_env_level.t) (n : name) (ty : flambda_type) :
  Typing_env_level.add_or_replace_equation (relabel_level r level)
    (relabel_name r n) (relabel_type r ty)
  = relabel_level r (Typing_env_level.add_or_replace_equation level n ty).
Proof.
  destruct level as [defined_vars binding_times equations].
  unfold Typing_env_level.add_or_replace_equation.
  rewrite (proj1 (proj2 (is_obviously_relabel_type r)) ty).
  destruct (is_obviously_unknown ty); unfold relabel_level;
    cbn [Typing_env_level.defined_vars Typing_env_level.binding_times
         Typing_env_level.equations];
    [ | reflexivity ].
  rewrite unbind_named_relabelled. reflexivity.
Qed.

(* The type of a variable is replaced in the cached level relabelled as
   in the cached level, relabelled. *)
Lemma replace_variable_binding_relabelled (r : static_renaming)
    (cached : Cached_level.t) (var : variable) (ty : flambda_type) :
  Cached_level.replace_variable_binding (relabel_cached_level r cached) var
    (relabel_type r ty)
  = relabel_cached_level r
      (Cached_level.replace_variable_binding cached var ty).
Proof.
  destruct cached as [names_to_types aliases].
  unfold Cached_level.replace_variable_binding, relabel_cached_level.
  cbn [Cached_level.names_to_types Cached_level.aliases].
  pose proof
    (lookup_named_relabelled r (relabel_binding r) (Name_var var)
       names_to_types)
    as Hlookup.
  cbn [relabel_name] in Hlookup. rewrite Hlookup.
  destruct (Keyed.lookup name_eqb (Name_var var) names_to_types)
    as [[ty' binding_time_and_mode] | ];
    reflexivity.
Qed.

Lemma with_current_level_relabelled (r : static_renaming)
    (tenv : Typing_env.t) (current_level : Typing_env.One_level.t)
    (just_after_level : Cached_level.t) :
  Typing_env.with_current_level (relabel_typing_env r tenv)
    (relabel_one_level r current_level)
    (relabel_cached_level r just_after_level)
  = relabel_typing_env r
      (Typing_env.with_current_level tenv current_level just_after_level).
Proof. reflexivity. Qed.

Theorem replace_equation_relabelled : replace_equation_relabelled_statement.
Proof.
  intros r tenv n ty. unfold Typing_env.replace_equation. cbv zeta.
  rewrite <- with_current_level_relabelled.
  apply (f_equal2 (Typing_env.with_current_level (relabel_typing_env r tenv))).
  - exact
      (f_equal (Typing_env.One_level.create (Typing_env.current_scope tenv))
         (level_add_or_replace_equation_relabelled r _ n ty)).
  - destruct n as [var | sym]; [ | reflexivity ].
    exact
      (replace_variable_binding_relabelled r
         (Typing_env.just_after_level tenv) var ty).
Qed.

(* ======================================================================== *)
(* Variables                                                                *)
(* ======================================================================== *)

(* The unknown type of a kind holds no symbol and no code id. So the
   binding of a variable at its unknown type, in the cached level
   relabelled, is that in the cached level, relabelled. *)
Lemma add_variable_binding_relabelled (r : static_renaming)
    (cached : Cached_level.t) (var : variable) (kind : flambda_kind)
    (binding_time : Binding_time.t) (name_mode : Name_mode.t) :
  Cached_level.add_or_replace_binding (relabel_cached_level r cached)
    (Name_var var) (unknown kind) binding_time name_mode
  = relabel_cached_level r
      (Cached_level.add_or_replace_binding cached (Name_var var)
         (unknown kind) binding_time name_mode).
Proof. destruct kind as [ | nk | | ]; try destruct nk; reflexivity. Qed.

Theorem add_variable_definition_relabelled :
  add_variable_definition_relabelled_statement.
Proof.
  intros r tenv var kind name_mode.
  unfold Typing_env.add_variable_definition. cbv zeta.
  unfold Typing_env.cached.
  change (Typing_env.just_after_level (relabel_typing_env r tenv))
    with (relabel_cached_level r (Typing_env.just_after_level tenv)).
  rewrite add_variable_binding_relabelled.
  reflexivity.
Qed.

Theorem create_relabelled : create_relabelled_statement.
Proof. intros r. reflexivity. Qed.

Theorem add_definitions_of_params_relabelled :
  add_definitions_of_params_relabelled_statement.
Proof.
  intros r tenv params. revert tenv.
  induction params as [ | [var kind] params IH]; intros tenv;
    [ reflexivity | ].
  pose proof (IH (Typing_env.add_variable_definition tenv var kind
                    Name_mode.normal))
    as Hstep.
  rewrite <- (add_variable_definition_relabelled r tenv var kind
                Name_mode.normal)
    in Hstep.
  exact Hstep.
Qed.

(* ======================================================================== *)
(* The variables written in an environment                                  *)
(* ======================================================================== *)

(* Where [f' (h a)] is [f a] for every [a], the lists that [f'] gives
   for the elements of a list mapped by [h], appended, are the lists
   that [f] gives for the elements of the list, appended. *)
Lemma flat_map_after_map {A B C : Type} (h : A -> B) (f : A -> list C)
    (f' : B -> list C) (l : list A) :
  (∀ a : A, f' (h a) = f a) -> flat_map f' (map h l) = flat_map f l.
Proof.
  intros Hsame. induction l as [ | a l IH]; cbn [map flat_map];
    [ reflexivity | ].
  rewrite Hsame, IH. reflexivity.
Qed.

Lemma free_variables_of_simple_relabelled (r : static_renaming)
    (s : simple) :
  free_variables_of_simple (relabel_simple r s) = free_variables_of_simple s.
Proof. destruct s; reflexivity. Qed.

Lemma free_variables_of_aliases_of_canonical_element_relabelled
    (r : static_renaming) (aliases : Aliases.Aliases_of_canonical_element.t) :
  free_variables_of_aliases_of_canonical_element
    (relabel_aliases_of_canonical_element r aliases)
  = free_variables_of_aliases_of_canonical_element aliases.
Proof.
  unfold free_variables_of_aliases_of_canonical_element,
    relabel_aliases_of_canonical_element, Keyed.map_bindings.
  apply flat_map_after_map. intros [n name_mode]. cbn [fst snd].
  apply free_variables_of_name_relabelled.
Qed.

Theorem free_variables_relabel_aliases :
  free_variables_relabel_aliases_statement.
Proof.
  intros r [canonical_elements of_names of_consts].
  unfold aliases_free_variables, relabel_aliases.
  cbn [Aliases.canonical_elements Aliases.aliases_of_canonical_names
       Aliases.aliases_of_consts].
  unfold Keyed.map_bindings, Keyed.map_values.
  f_equal; [ | f_equal ].
  - apply flat_map_after_map. intros [n canonical_element]. cbn [fst snd].
    rewrite free_variables_of_name_relabelled,
      free_variables_of_simple_relabelled.
    reflexivity.
  - apply flat_map_after_map. intros [n aliases]. cbn [fst snd].
    rewrite free_variables_of_name_relabelled,
      free_variables_of_aliases_of_canonical_element_relabelled.
    reflexivity.
  - apply flat_map_after_map. intros [c aliases]. cbn [fst snd].
    apply free_variables_of_aliases_of_canonical_element_relabelled.
Qed.

Lemma level_free_variables_relabelled (r : static_renaming)
    (level : Typing_env_level.t) :
  level_free_variables (relabel_level r level) = level_free_variables level.
Proof.
  destruct level as [defined_vars binding_times equations].
  unfold level_free_variables, relabel_level.
  cbn [Typing_env_level.defined_vars Typing_env_level.binding_times
       Typing_env_level.equations].
  f_equal. f_equal. unfold Keyed.map_bindings.
  apply flat_map_after_map. intros [n ty]. cbn [fst snd].
  rewrite free_variables_of_name_relabelled,
    (proj1 free_variables_relabel_type).
  reflexivity.
Qed.

Lemma cached_level_free_variables_relabelled (r : static_renaming)
    (cached : Cached_level.t) :
  cached_level_free_variables (relabel_cached_level r cached)
  = cached_level_free_variables cached.
Proof.
  destruct cached as [names_to_types aliases].
  unfold cached_level_free_variables, relabel_cached_level.
  cbn [Cached_level.names_to_types Cached_level.aliases].
  rewrite free_variables_relabel_aliases. f_equal.
  unfold Keyed.map_bindings.
  apply flat_map_after_map. intros [n [ty binding_time_and_mode]].
  unfold relabel_binding. cbn [fst snd].
  rewrite free_variables_of_name_relabelled,
    (proj1 free_variables_relabel_type).
  reflexivity.
Qed.

Theorem free_variables_relabel_typing_env :
  free_variables_relabel_typing_env_statement.
Proof.
  intros r tenv. unfold typing_env_free_variables, relabel_typing_env.
  cbn [Typing_env.prev_levels Typing_env.current_level
       Typing_env.just_after_level].
  rewrite cached_level_free_variables_relabelled. f_equal; [ | f_equal ].
  - apply flat_map_after_map. intros one_level.
    exact (level_free_variables_relabelled r _).
  - exact (level_free_variables_relabelled r _).
Qed.

(* ======================================================================== *)
(* The aliases, a definition and the code age relation                      *)
(* ======================================================================== *)

Theorem with_aliases_relabelled : with_aliases_relabelled_statement.
Proof. intros r tenv aliases. reflexivity. Qed.

Theorem add_definition_relabelled : add_definition_relabelled_statement.
Proof.
  intros r tenv [var | sym] name_mode kind;
    cbn [relabel_name Typing_env.add_definition option_map].
  - rewrite add_variable_definition_relabelled. reflexivity.
  - destruct (Name_mode.equal name_mode Name_mode.normal); reflexivity.
Qed.

Theorem add_to_code_age_relation_relabelled :
  add_to_code_age_relation_relabelled_statement.
Proof.
  intros r tenv new_code_id [old_code_id | ]; reflexivity.
Qed.
