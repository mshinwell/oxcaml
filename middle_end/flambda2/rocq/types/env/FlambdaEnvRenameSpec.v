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


(* Renaming the variables of typing environments and of their levels.

   This file is to be reviewed: the action ([rename_level],
   [rename_cached_level], [rename_one_level], [rename_typing_env]), the
   free variables ([level_free_variables], [typing_env_free_variables]),
   the two instances of the interface for things that contain names, and
   the statements. The compiler has no [apply_renaming] for
   [Typing_env.t] or for a level; [rename_cached_level] renames the map of
   names as [Typing_env.Serializable.apply_renaming] does. The model has
   [Typing_env.Serializable.t] (FlambdaTypingEnv.v) without its
   [apply_renaming], and has
   [Typing_env_extension.With_extra_variables.apply_renaming] in
   FlambdaTypingEnvExtension.v. The README.md of middle_end/flambda2/rocq/
   explains the terms renaming and commutes with renaming.

   The action renames the variables that each level defines, the
   equations of each level, the names and types of
   [Cached_level.names_to_types], and the aliases. It renames no symbol,
   constant, kind, scope, binding time, name mode or code id. The free
   variables are all the variables written in the environment, including
   those of shadowed bindings, of the name modes [In_types] and [Phantom],
   and those bound before [min_binding_time]. The action binds none of
   them, so the two instances use the equality of Rocq.

   The statements say that levels and environments obey the laws of the
   interface ([nominal], FlambdaNameAbstractionSpec.v), and that the
   operations of [Typing_env_level], [Cached_level] and [Typing_env] stated
   below commute with renaming; for the fold, it assumes that the two
   functions folded agree on renamed arguments. A renamed valuation
   satisfies the renamed environment exactly when the valuation satisfies
   the environment, and the invariant, the well-formedness of types and
   the conditions on kinds hold of the renamed environment exactly when
   they hold of the original.

   Nothing is trusted here. The proofs are in FlambdaEnvRenameProofs.v,
   which needs no review. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec FlambdaSemanticsSpec FlambdaNominalSpec
  FlambdaAlphaSpec
  FlambdaNameAbstractionSpec FlambdaNominalInstancesSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaBindingTime FlambdaEnvAliases
  FlambdaEnvAliasesSpec FlambdaEnvAliasesRenamingSpec FlambdaTypingEnv
  FlambdaTypingEnvSpec FlambdaTypingEnvInvariantSpec
  FlambdaTypingEnvKindedSpec FlambdaTypeRenameSpec FlambdaTypeNominalSpec.
Import ListNotations.
Import Nominal.

(* ======================================================================== *)
(* The action                                                               *)
(* ======================================================================== *)

(* Renames the variables that a level defines, in the map of their kinds
   and in the lists by binding time, and the names and types of its
   equations. *)
Definition rename_level (r : renaming) (level : Typing_env_level.t)
    : Typing_env_level.t :=
  Typing_env_level.create
    (Keyed.map_keys (rename_variable r) (Typing_env_level.defined_vars level))
    (Keyed.map_values (map (rename_variable r))
       (Typing_env_level.binding_times level))
    (Keyed.map_bindings (rename_name r) (rename_type r)
       (Typing_env_level.equations level)).

(* The type of a name is renamed; its binding time and name mode are
   kept. *)
Definition rename_binding (r : renaming)
    (binding : flambda_type * Binding_time.With_name_mode.t)
    : flambda_type * Binding_time.With_name_mode.t :=
  (rename_type r (fst binding), snd binding).

Definition rename_cached_level (r : renaming) (cached : Cached_level.t)
    : Cached_level.t :=
  {| Cached_level.names_to_types :=
       Keyed.map_bindings (rename_name r) (rename_binding r)
         (Cached_level.names_to_types cached);
     Cached_level.aliases := rename_aliases r (Cached_level.aliases cached) |}.

Definition rename_one_level (r : renaming)
    (one_level : Typing_env.One_level.t) : Typing_env.One_level.t :=
  Typing_env.One_level.create (Typing_env.One_level.scope one_level)
    (rename_level r (Typing_env.One_level.level one_level)).

Definition rename_typing_env (r : renaming) (tenv : Typing_env.t)
    : Typing_env.t :=
  {| Typing_env.defined_symbols := Typing_env.defined_symbols tenv;
     Typing_env.code_age_relation := Typing_env.code_age_relation tenv;
     Typing_env.prev_levels :=
       map (rename_one_level r) (Typing_env.prev_levels tenv);
     Typing_env.current_level :=
       rename_one_level r (Typing_env.current_level tenv);
     Typing_env.just_after_level :=
       rename_cached_level r (Typing_env.just_after_level tenv);
     Typing_env.next_binding_time := Typing_env.next_binding_time tenv;
     Typing_env.min_binding_time := Typing_env.min_binding_time tenv;
     Typing_env.is_bottom := Typing_env.is_bottom tenv |}.

(* ======================================================================== *)
(* Free variables                                                           *)
(* ======================================================================== *)

(* The variables written in a level. A variable may be listed more than
   once, as for a type (FlambdaTypeGrammar.free_variables). *)
Definition level_free_variables (level : Typing_env_level.t)
    : list variable :=
  map fst (Typing_env_level.defined_vars level)
  ++ flat_map snd (Typing_env_level.binding_times level)
  ++ flat_map
       (fun equation =>
          free_variables_of_name (fst equation)
          ++ free_variables (snd equation))
       (Typing_env_level.equations level).

Definition cached_level_free_variables (cached : Cached_level.t)
    : list variable :=
  flat_map
    (fun binding =>
       free_variables_of_name (fst binding)
       ++ free_variables (fst (snd binding)))
    (Cached_level.names_to_types cached)
  ++ aliases_free_variables (Cached_level.aliases cached).

Definition typing_env_free_variables (tenv : Typing_env.t) : list variable :=
  flat_map
    (fun one_level =>
       level_free_variables (Typing_env.One_level.level one_level))
    (Typing_env.prev_levels tenv)
  ++ level_free_variables
       (Typing_env.One_level.level (Typing_env.current_level tenv))
  ++ cached_level_free_variables (Typing_env.just_after_level tenv).

(* ======================================================================== *)
(* The renamings act on levels and on environments                          *)
(* ======================================================================== *)

Definition rename_level_identity_statement : Prop :=
  ∀ level : Typing_env_level.t, rename_level identity_renaming level = level.

Definition rename_level_compose_statement : Prop :=
  ∀ (second first : renaming) (level : Typing_env_level.t),
    rename_level (compose_renaming second first) level
    = rename_level second (rename_level first level).

(* Two renamings that rename the free variables of a level alike rename
   the level alike. *)
Definition rename_level_extensional_statement : Prop :=
  ∀ (r r' : renaming) (level : Typing_env_level.t),
    (∀ x : variable,
      x ∈ level_free_variables level ->
      rename_variable r x = rename_variable r' x) ->
    rename_level r level = rename_level r' level.

(* A renaming that fixes the free variables of a level leaves it as it
   is. *)
Definition rename_level_fixes_statement : Prop :=
  ∀ (r : renaming) (level : Typing_env_level.t),
    (∀ x : variable, x ∈ level_free_variables level -> rename_variable r x = x)
    ->
    rename_level r level = level.

Definition rename_level_inverse_statement : Prop :=
  ∀ (r : renaming) (level : Typing_env_level.t),
    rename_level (inverse_renaming r) (rename_level r level) = level.

Definition free_variables_rename_level_statement : Prop :=
  ∀ (r : renaming) (level : Typing_env_level.t),
    level_free_variables (rename_level r level)
    = map (rename_variable r) (level_free_variables level).

(* The same of an environment. *)
Definition rename_typing_env_identity_statement : Prop :=
  ∀ tenv : Typing_env.t, rename_typing_env identity_renaming tenv = tenv.

Definition rename_typing_env_compose_statement : Prop :=
  ∀ (second first : renaming) (tenv : Typing_env.t),
    rename_typing_env (compose_renaming second first) tenv
    = rename_typing_env second (rename_typing_env first tenv).

Definition rename_typing_env_extensional_statement : Prop :=
  ∀ (r r' : renaming) (tenv : Typing_env.t),
    (∀ x : variable,
      x ∈ typing_env_free_variables tenv ->
      rename_variable r x = rename_variable r' x) ->
    rename_typing_env r tenv = rename_typing_env r' tenv.

Definition rename_typing_env_fixes_statement : Prop :=
  ∀ (r : renaming) (tenv : Typing_env.t),
    (∀ x : variable,
      x ∈ typing_env_free_variables tenv -> rename_variable r x = x) ->
    rename_typing_env r tenv = tenv.

Definition rename_typing_env_inverse_statement : Prop :=
  ∀ (r : renaming) (tenv : Typing_env.t),
    rename_typing_env (inverse_renaming r) (rename_typing_env r tenv) = tenv.

Definition free_variables_rename_typing_env_statement : Prop :=
  ∀ (r : renaming) (tenv : Typing_env.t),
    typing_env_free_variables (rename_typing_env r tenv)
    = map (rename_variable r) (typing_env_free_variables tenv).

(* ======================================================================== *)
(* Levels and environments are things that contain names                    *)
(* ======================================================================== *)

(* The instance of [Contains_names.S] whose names are variables: a
   permutation acts as the renaming [variables_renaming], which permutes no
   continuation; the free names are the free variables, and the equality
   is that of Rocq. *)
(* CR-someday mshinwell: A level cut out of an environment has no name
   abstraction here that binds its defined variables over the level and its
   scope. *)
Definition level_names : contains_names Typing_env_level.t :=
  Contains_names (fun p level => rename_level (variables_renaming p) level)
    level_free_variables eq.

Definition typing_env_names : contains_names Typing_env.t :=
  Contains_names (fun p tenv => rename_typing_env (variables_renaming p) tenv)
    typing_env_free_variables eq.

Definition level_names_nominal_statement : Prop := nominal level_names.

Definition typing_env_names_nominal_statement : Prop :=
  nominal typing_env_names.

(* ======================================================================== *)
(* The functions of a level                                                 *)
(* ======================================================================== *)

Definition level_empty_equivariant_statement : Prop :=
  ∀ r : renaming,
    rename_level r Typing_env_level.empty = Typing_env_level.empty.

Definition level_defined_variables_equivariant_statement : Prop :=
  ∀ (r : renaming) (level : Typing_env_level.t),
    Typing_env_level.defined_variables (rename_level r level)
    = map (rename_variable r) (Typing_env_level.defined_variables level).

Definition level_defined_names_equivariant_statement : Prop :=
  ∀ (r : renaming) (level : Typing_env_level.t),
    Typing_env_level.defined_names (rename_level r level)
    = map (rename_name r) (Typing_env_level.defined_names level).

Definition level_find_kind_equivariant_statement : Prop :=
  ∀ (r : renaming) (level : Typing_env_level.t) (var : variable),
    Typing_env_level.find_kind (rename_level r level) (rename_variable r var)
    = Typing_env_level.find_kind level var.

Definition level_variable_is_defined_equivariant_statement : Prop :=
  ∀ (r : renaming) (level : Typing_env_level.t) (var : variable),
    Typing_env_level.variable_is_defined (rename_level r level)
      (rename_variable r var)
    = Typing_env_level.variable_is_defined level var.

Definition level_is_empty_equivariant_statement : Prop :=
  ∀ (r : renaming) (level : Typing_env_level.t),
    Typing_env_level.is_empty (rename_level r level)
    = Typing_env_level.is_empty level.

Definition level_add_definition_equivariant_statement : Prop :=
  ∀ (r : renaming) (level : Typing_env_level.t) (var : variable)
    (kind : flambda_kind) (binding_time : Binding_time.t),
    Typing_env_level.add_definition (rename_level r level)
      (rename_variable r var) kind binding_time
    = rename_level r
        (Typing_env_level.add_definition level var kind binding_time).

Definition level_add_or_replace_equation_equivariant_statement : Prop :=
  ∀ (r : renaming) (level : Typing_env_level.t) (name : name)
    (ty : flambda_type),
    Typing_env_level.add_or_replace_equation (rename_level r level)
      (rename_name r name) (rename_type r ty)
    = rename_level r (Typing_env_level.add_or_replace_equation level name ty).

(* Where the two levels cannot be concatenated, the renamed levels cannot
   either. *)
Definition level_concat_equivariant_statement : Prop :=
  ∀ (r : renaming) (earlier later : Typing_env_level.t),
    Typing_env_level.concat (rename_level r earlier) (rename_level r later)
    = option_map (rename_level r) (Typing_env_level.concat earlier later).

Definition level_as_extension_equivariant_statement : Prop :=
  ∀ (r : renaming) (level : Typing_env_level.t),
    Typing_env_level.as_extension_without_bindings (rename_level r level)
    = rename_env_extension r
        (Typing_env_level.as_extension_without_bindings level).

(* The variables of a level, ordered by binding time and, within one
   binding time, by the model's list; a renaming keeps both orders. The
   compiler breaks the tie by an order on names (FlambdaTypingEnv.v). *)
Definition level_variables_in_order_equivariant_statement : Prop :=
  ∀ (r : renaming) (level : Typing_env_level.t),
    Typing_env_level.variables_in_order (rename_level r level)
    = map (rename_variable r) (Typing_env_level.variables_in_order level).

(* The fold over the variables that a level defines, assuming that the
   second function, given the renamed variable and accumulator, gives the
   renamed result of the first. *)
Definition level_fold_on_defined_vars_equivariant_statement : Prop :=
  ∀ (A : Type) (r : renaming) (rename_acc : A -> A)
    (f f' : variable -> flambda_kind -> A -> A) (level : Typing_env_level.t)
    (init : A),
    (∀ (var : variable) (kind : flambda_kind) (acc : A),
      f' (rename_variable r var) kind (rename_acc acc)
      = rename_acc (f var kind acc)) ->
    Typing_env_level.fold_on_defined_vars f' (rename_level r level)
      (rename_acc init)
    = option_map rename_acc
        (Typing_env_level.fold_on_defined_vars f level init).

(* ======================================================================== *)
(* What the environment knows of its names                                  *)
(* ======================================================================== *)

Definition cached_level_empty_equivariant_statement : Prop :=
  ∀ r : renaming, rename_cached_level r Cached_level.empty = Cached_level.empty.

Definition cached_level_add_or_replace_binding_equivariant_statement : Prop :=
  ∀ (r : renaming) (cached : Cached_level.t) (name : name)
    (ty : flambda_type) (binding_time : Binding_time.t)
    (name_mode : Name_mode.t),
    Cached_level.add_or_replace_binding (rename_cached_level r cached)
      (rename_name r name) (rename_type r ty) binding_time name_mode
    = rename_cached_level r
        (Cached_level.add_or_replace_binding cached name ty binding_time
           name_mode).

Definition cached_level_replace_variable_binding_equivariant_statement : Prop :=
  ∀ (r : renaming) (cached : Cached_level.t) (var : variable)
    (ty : flambda_type),
    Cached_level.replace_variable_binding (rename_cached_level r cached)
      (rename_variable r var) (rename_type r ty)
    = rename_cached_level r
        (Cached_level.replace_variable_binding cached var ty).

Definition cached_level_with_aliases_equivariant_statement : Prop :=
  ∀ (r : renaming) (cached : Cached_level.t) (aliases : Aliases.t),
    Cached_level.with_aliases (rename_cached_level r cached)
      (rename_aliases r aliases)
    = rename_cached_level r (Cached_level.with_aliases cached aliases).

(* ======================================================================== *)
(* What an environment is asked                                             *)
(* ======================================================================== *)

Definition create_equivariant_statement : Prop :=
  ∀ r : renaming, rename_typing_env r Typing_env.create = Typing_env.create.

Definition aliases_equivariant_statement : Prop :=
  ∀ (r : renaming) (tenv : Typing_env.t),
    Typing_env.aliases (rename_typing_env r tenv)
    = rename_aliases r (Typing_env.aliases tenv).

Definition names_to_types_equivariant_statement : Prop :=
  ∀ (r : renaming) (tenv : Typing_env.t),
    Typing_env.names_to_types (rename_typing_env r tenv)
    = Keyed.map_bindings (rename_name r) (rename_binding r)
        (Typing_env.names_to_types tenv).

Definition current_scope_equivariant_statement : Prop :=
  ∀ (r : renaming) (tenv : Typing_env.t),
    Typing_env.current_scope (rename_typing_env r tenv)
    = Typing_env.current_scope tenv.

Definition name_domain_equivariant_statement : Prop :=
  ∀ (r : renaming) (tenv : Typing_env.t),
    Typing_env.name_domain (rename_typing_env r tenv)
    = map (rename_name r) (Typing_env.name_domain tenv).

(* [Typing_env.find_with_binding_time_and_mode'] does not scope the name
   mode. It finds the renamed type with the same binding time and name
   mode, and is a fatal error on both environments or on neither. *)
Definition find_unscoped_equivariant_statement : Prop :=
  ∀ (r : renaming) (tenv : Typing_env.t) (name : name)
    (kind : option flambda_kind),
    Typing_env.find_with_binding_time_and_mode' (rename_typing_env r tenv)
      (rename_name r name) kind
    = option_map (rename_binding r)
        (Typing_env.find_with_binding_time_and_mode' tenv name kind).

Definition find_equivariant_statement : Prop :=
  ∀ (r : renaming) (tenv : Typing_env.t) (name : name)
    (kind : option flambda_kind),
    Typing_env.find (rename_typing_env r tenv) (rename_name r name) kind
    = option_map (rename_type r) (Typing_env.find tenv name kind).

Definition find_with_binding_time_and_mode_equivariant_statement : Prop :=
  ∀ (r : renaming) (tenv : Typing_env.t) (name : name)
    (kind : option flambda_kind),
    Typing_env.find_with_binding_time_and_mode (rename_typing_env r tenv)
      (rename_name r name) kind
    = option_map (rename_binding r)
        (Typing_env.find_with_binding_time_and_mode tenv name kind).

(* A name keeps its binding time and its name mode. *)
Definition binding_time_and_mode_equivariant_statement : Prop :=
  ∀ (r : renaming) (tenv : Typing_env.t) (name : name),
    Typing_env.binding_time_and_mode (rename_typing_env r tenv)
      (rename_name r name)
    = Typing_env.binding_time_and_mode tenv name.

Definition binding_time_and_mode_of_simple_equivariant_statement : Prop :=
  ∀ (r : renaming) (tenv : Typing_env.t) (simple : simple),
    Typing_env.binding_time_and_mode_of_simple (rename_typing_env r tenv)
      (rename_simple r simple)
    = Typing_env.binding_time_and_mode_of_simple tenv simple.

Definition binding_time_resolver_equivariant_statement : Prop :=
  ∀ (r : renaming) (tenv : Typing_env.t) (name : name),
    Typing_env.binding_time_resolver (rename_typing_env r tenv)
      (rename_name r name)
    = Typing_env.binding_time_resolver tenv name.

Definition mem_equivariant_statement : Prop :=
  ∀ (r : renaming) (min_name_mode : option Name_mode.t) (tenv : Typing_env.t)
    (name : name),
    Typing_env.mem min_name_mode (rename_typing_env r tenv)
      (rename_name r name)
    = Typing_env.mem min_name_mode tenv name.

Definition mem_simple_equivariant_statement : Prop :=
  ∀ (r : renaming) (min_name_mode : option Name_mode.t) (tenv : Typing_env.t)
    (simple : simple),
    Typing_env.mem_simple min_name_mode (rename_typing_env r tenv)
      (rename_simple r simple)
    = Typing_env.mem_simple min_name_mode tenv simple.

Definition alias_is_bound_strictly_earlier_equivariant_statement : Prop :=
  ∀ (r : renaming) (tenv : Typing_env.t) (bound_name : name) (alias : simple),
    Typing_env.alias_is_bound_strictly_earlier (rename_typing_env r tenv)
      (rename_name r bound_name) (rename_simple r alias)
    = Typing_env.alias_is_bound_strictly_earlier tenv bound_name alias.

(* The canonical element of a renamed [Simple], whatever its name mode, is
   the renamed canonical element. *)
Definition get_canonical_ignoring_name_mode_equivariant_statement : Prop :=
  ∀ (r : renaming) (tenv : Typing_env.t) (simple : simple),
    Typing_env.get_canonical_simple_ignoring_name_mode
      (rename_typing_env r tenv) (rename_simple r simple)
    = rename_simple r
        (Typing_env.get_canonical_simple_ignoring_name_mode tenv simple).

(* If the canonical element's name mode is insufficient, the lookup seeks
   an eligible alias. Among equally early candidates the model takes the
   first in its list; the compiler uses name order (FlambdaEnvAliasesSpec.v). *)
Definition get_canonical_simple_exn_equivariant_statement : Prop :=
  ∀ (r : renaming) (tenv : Typing_env.t)
    (min_name_mode name_mode_of_existing_simple : option Name_mode.t)
    (simple : simple),
    Typing_env.get_canonical_simple_exn (rename_typing_env r tenv)
      min_name_mode name_mode_of_existing_simple (rename_simple r simple)
    = option_map (option_map (rename_simple r))
        (Typing_env.get_canonical_simple_exn tenv min_name_mode
           name_mode_of_existing_simple simple).

Definition get_alias_then_canonical_simple_exn_equivariant_statement : Prop :=
  ∀ (r : renaming) (tenv : Typing_env.t)
    (min_name_mode name_mode_of_existing_simple : option Name_mode.t)
    (typ : flambda_type),
    Typing_env.get_alias_then_canonical_simple_exn (rename_typing_env r tenv)
      min_name_mode name_mode_of_existing_simple (rename_type r typ)
    = option_map (option_map (rename_simple r))
        (Typing_env.get_alias_then_canonical_simple_exn tenv min_name_mode
           name_mode_of_existing_simple typ).

(* The type of a [Simple] in a term, with the canonical element that the
   type is an alias to. *)
Definition type_simple_in_term_exn_equivariant_statement : Prop :=
  ∀ (r : renaming) (tenv : Typing_env.t) (min_name_mode : option Name_mode.t)
    (simple : simple),
    Typing_env.type_simple_in_term_exn (rename_typing_env r tenv)
      min_name_mode (rename_simple r simple)
    = option_map
        (option_map
           (fun typed =>
              (rename_type r (fst typed), rename_simple r (snd typed))))
        (Typing_env.type_simple_in_term_exn tenv min_name_mode simple).

(* ======================================================================== *)
(* What is done to an environment                                           *)
(* ======================================================================== *)

Definition make_bottom_equivariant_statement : Prop :=
  ∀ (r : renaming) (tenv : Typing_env.t),
    Typing_env.make_bottom (rename_typing_env r tenv)
    = rename_typing_env r (Typing_env.make_bottom tenv).

Definition increment_scope_equivariant_statement : Prop :=
  ∀ (r : renaming) (tenv : Typing_env.t),
    Typing_env.increment_scope (rename_typing_env r tenv)
    = rename_typing_env r (Typing_env.increment_scope tenv).

Definition bump_current_level_scope_equivariant_statement : Prop :=
  ∀ (r : renaming) (tenv : Typing_env.t),
    Typing_env.bump_current_level_scope (rename_typing_env r tenv)
    = rename_typing_env r (Typing_env.bump_current_level_scope tenv).

Definition closure_env_equivariant_statement : Prop :=
  ∀ (r : renaming) (tenv : Typing_env.t),
    Typing_env.closure_env (rename_typing_env r tenv)
    = rename_typing_env r (Typing_env.closure_env tenv).

Definition with_aliases_equivariant_statement : Prop :=
  ∀ (r : renaming) (tenv : Typing_env.t) (aliases : Aliases.t),
    Typing_env.with_aliases (rename_typing_env r tenv)
      (rename_aliases r aliases)
    = rename_typing_env r (Typing_env.with_aliases tenv aliases).

(* The definition of the renamed variable. The environment makes no name
   of its own. *)
Definition add_variable_definition_equivariant_statement : Prop :=
  ∀ (r : renaming) (tenv : Typing_env.t) (var : variable)
    (kind : flambda_kind) (name_mode : Name_mode.t),
    Typing_env.add_variable_definition (rename_typing_env r tenv)
      (rename_variable r var) kind name_mode
    = rename_typing_env r
        (Typing_env.add_variable_definition tenv var kind name_mode).

Definition add_symbol_definition_equivariant_statement : Prop :=
  ∀ (r : renaming) (tenv : Typing_env.t) (sym : symbol),
    Typing_env.add_symbol_definition (rename_typing_env r tenv) sym
    = rename_typing_env r (Typing_env.add_symbol_definition tenv sym).

Definition add_symbol_definitions_equivariant_statement : Prop :=
  ∀ (r : renaming) (tenv : Typing_env.t) (syms : list symbol),
    Typing_env.add_symbol_definitions (rename_typing_env r tenv) syms
    = rename_typing_env r (Typing_env.add_symbol_definitions tenv syms).

Definition add_definition_equivariant_statement : Prop :=
  ∀ (r : renaming) (tenv : Typing_env.t) (name : name)
    (name_mode : Name_mode.t) (kind : flambda_kind),
    Typing_env.add_definition (rename_typing_env r tenv) (rename_name r name)
      name_mode kind
    = option_map (rename_typing_env r)
        (Typing_env.add_definition tenv name name_mode kind).

Definition add_definitions_of_params_equivariant_statement : Prop :=
  ∀ (r : renaming) (tenv : Typing_env.t)
    (params : list (variable * flambda_kind)),
    Typing_env.add_definitions_of_params (rename_typing_env r tenv)
      (map (fun param => (rename_variable r (fst param), snd param)) params)
    = rename_typing_env r (Typing_env.add_definitions_of_params tenv params).

Definition replace_equation_equivariant_statement : Prop :=
  ∀ (r : renaming) (tenv : Typing_env.t) (name : name) (ty : flambda_type),
    Typing_env.replace_equation (rename_typing_env r tenv)
      (rename_name r name) (rename_type r ty)
    = rename_typing_env r (Typing_env.replace_equation tenv name ty).

(* Two canonical elements are made aliases. Which one is demoted depends
   on their binding times, which a renaming keeps. *)
Definition aliases_add_equivariant_statement : Prop :=
  ∀ (r : renaming) (tenv : Typing_env.t)
    (canonical_element1 canonical_element2 : simple),
    Typing_env.aliases_add (rename_typing_env r tenv)
      (rename_simple r canonical_element1)
      (rename_simple r canonical_element2)
    = option_map (or_bottom_map (rename_add_result r))
        (Typing_env.aliases_add tenv canonical_element1 canonical_element2).

Definition rename_add_alias_result (r : renaming)
    (result : Typing_env.add_alias_result) : Typing_env.add_alias_result :=
  {| Typing_env.canonical_element :=
       rename_simple r (Typing_env.canonical_element result);
     Typing_env.demoted_name := rename_name r (Typing_env.demoted_name result);
     Typing_env.add_alias_result_t :=
       rename_typing_env r (Typing_env.add_alias_result_t result) |}.

Definition add_alias_equivariant_statement : Prop :=
  ∀ (r : renaming) (tenv : Typing_env.t)
    (canonical_element1 canonical_element2 : simple),
    Typing_env.add_alias (rename_typing_env r tenv)
      (rename_simple r canonical_element1)
      (rename_simple r canonical_element2)
    = option_map (or_unknown_or_bottom_map (rename_add_alias_result r))
        (Typing_env.add_alias tenv canonical_element1 canonical_element2).

(* [Typing_env.cut] of the renamed environment is the renamed cut of the
   environment, and fails exactly when that cut fails. *)
Definition cut_equivariant_statement : Prop :=
  ∀ (r : renaming) (tenv : Typing_env.t) (cut_after : Scope.t),
    Typing_env.cut (rename_typing_env r tenv) cut_after
    = option_map (rename_level r) (Typing_env.cut tenv cut_after).

Definition cut_as_extension_equivariant_statement : Prop :=
  ∀ (r : renaming) (tenv : Typing_env.t) (cut_after : Scope.t),
    Typing_env.cut_as_extension (rename_typing_env r tenv) cut_after
    = option_map (rename_env_extension r)
        (Typing_env.cut_as_extension tenv cut_after).

(* ======================================================================== *)
(* What satisfies a renamed environment                                     *)
(* ======================================================================== *)

(* A valuation is renamed by [rename_env], as the variables of the machine
   are: each variable is renamed and keeps its value. Values are not
   renamed: a value holds no variable. *)

(* The renamed set of exempt names: a name is in it when its image under
   the inverse renaming is exempt. *)
Definition rename_exempt (r : renaming) (exempt : name -> Prop) (n : name)
    : Prop :=
  exempt (rename_name (inverse_renaming r) n).

(* [exempt_by_poison] of the renamed valuation, environment and name holds
   exactly when it holds of the valuation, environment and name. *)
Definition exempt_by_poison_rename_statement : Prop :=
  ∀ (r : renaming) (valuation : env) (tenv : Typing_env.t) (n : name),
    exempt_by_poison (rename_env r valuation) (rename_typing_env r tenv)
      (rename_name r n)
    <-> exempt_by_poison valuation tenv n.

(* [typing_env_satisfied_but] at the renamed exempt names holds of the
   renamed valuation and environment exactly when it holds at the exempt
   names of the valuation and environment. *)
Definition typing_env_satisfied_but_rename_statement : Prop :=
  ∀ (r : renaming) (exempt : name -> Prop) (statics : static_env)
    (valuation : env) (tenv : Typing_env.t),
    typing_env_satisfied_but (rename_exempt r exempt) statics
      (rename_env r valuation) (rename_typing_env r tenv)
    <-> typing_env_satisfied_but exempt statics valuation tenv.

(* The same for [typing_env_satisfied_strictly] and for
   [typing_env_satisfied]. *)
Definition typing_env_satisfied_strictly_rename_statement : Prop :=
  ∀ (r : renaming) (statics : static_env) (valuation : env)
    (tenv : Typing_env.t),
    typing_env_satisfied_strictly statics (rename_env r valuation)
      (rename_typing_env r tenv)
    <-> typing_env_satisfied_strictly statics valuation tenv.

Definition typing_env_satisfied_rename_statement : Prop :=
  ∀ (r : renaming) (statics : static_env) (valuation : env)
    (tenv : Typing_env.t),
    typing_env_satisfied statics (rename_env r valuation)
      (rename_typing_env r tenv)
    <-> typing_env_satisfied statics valuation tenv.

(* The renamed variable may occur in a term under the renamed environment
   exactly when the variable may under the environment. *)
Definition in_scope_in_terms_rename_statement : Prop :=
  ∀ (r : renaming) (tenv : Typing_env.t) (x : variable),
    in_scope_in_terms (rename_typing_env r tenv) (rename_variable r x)
    <-> in_scope_in_terms tenv x.

(* The renamed variables of the machine satisfy the renamed environment
   exactly when the variables satisfy the environment. *)
Definition env_satisfies_rename_statement : Prop :=
  ∀ (r : renaming) (tenv : Typing_env.t) (statics : static_env) (vars : env),
    env_satisfies (rename_typing_env r tenv) statics (rename_env r vars)
    <-> env_satisfies tenv statics vars.

Definition env_satisfies_strictly_rename_statement : Prop :=
  ∀ (r : renaming) (tenv : Typing_env.t) (statics : static_env) (vars : env),
    env_satisfies_strictly (rename_typing_env r tenv) statics
      (rename_env r vars)
    <-> env_satisfies_strictly tenv statics vars.

(* ======================================================================== *)
(* The invariant of a renamed environment                                   *)
(* ======================================================================== *)

(* The test [typing_env_well_formed] answers the same of the renamed
   environment; [levels_agree], which has no test, and the invariant, the
   two together, hold of it exactly when they hold of the original. *)
Definition typing_env_well_formed_rename_statement : Prop :=
  ∀ (r : renaming) (tenv : Typing_env.t),
    typing_env_well_formed (rename_typing_env r tenv)
    = typing_env_well_formed tenv.

Definition levels_agree_rename_statement : Prop :=
  ∀ (r : renaming) (tenv : Typing_env.t),
    levels_agree (rename_typing_env r tenv) <-> levels_agree tenv.

Definition typing_env_invariant_rename_statement : Prop :=
  ∀ (r : renaming) (tenv : Typing_env.t),
    typing_env_invariant (rename_typing_env r tenv)
    <-> typing_env_invariant tenv.

(* The types of the renamed environment are well formed exactly when
   those of the environment are. *)
Definition types_well_formed_rename_statement : Prop :=
  ∀ (r : renaming) (tenv : Typing_env.t),
    types_well_formed (rename_typing_env r tenv) <-> types_well_formed tenv.

(* The test of that condition answers the same of the two. *)
Definition types_well_formed_b_rename_statement : Prop :=
  ∀ (r : renaming) (tenv : Typing_env.t),
    types_well_formed_b (rename_typing_env r tenv) = types_well_formed_b tenv.

(* ======================================================================== *)
(* The kinds of a renamed environment                                       *)
(* ======================================================================== *)

(* A renamed [Simple] is of a kind in the renamed environment exactly when
   the [Simple] is of that kind in the environment; and the renamed
   environment is kinded exactly when the environment is. *)
Definition simple_of_kind_rename_statement : Prop :=
  ∀ (r : renaming) (tenv : Typing_env.t) (s : simple) (kind : flambda_kind),
    simple_of_kind (rename_typing_env r tenv) (rename_simple r s) kind
    <-> simple_of_kind tenv s kind.

Definition typing_env_kinded_rename_statement : Prop :=
  ∀ (r : renaming) (tenv : Typing_env.t),
    typing_env_kinded (rename_typing_env r tenv) <-> typing_env_kinded tenv.

(* [type_equations_kinded], on the names that have an equation in an
   extension inside a type, holds of the renamed type in the renamed
   environment exactly when it holds of the type in the environment. *)
Definition type_equations_kinded_rename_statement : Prop :=
  ∀ (r : renaming) (tenv : Typing_env.t) (ty : flambda_type),
    type_equations_kinded (rename_typing_env r tenv) (rename_type r ty)
    <-> type_equations_kinded tenv ty.

Definition types_equations_kinded_rename_statement : Prop :=
  ∀ (r : renaming) (tenv : Typing_env.t),
    types_equations_kinded (rename_typing_env r tenv)
    <-> types_equations_kinded tenv.
