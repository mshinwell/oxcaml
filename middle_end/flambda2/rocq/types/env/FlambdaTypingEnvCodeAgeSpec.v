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


(* How the functions of a typing environment treat its code age relation.

   This file is to be reviewed: [same_but_code_age_relation],
   [code_ages_well_formed] and the statements. The functions are those
   of FlambdaTypingEnv.v ([Typing_env] of
   middle_end/flambda2/types/env/typing_env.ml). The relation is defined
   in FlambdaCodeAgeRelation.v. The order that it stands for,
   [same_or_newer], and the condition [well_formed] are in
   FlambdaCodeAgeRelationSpec.v; [same_or_newer] says that a code is
   another one or a newer version of it.

   - [create] has the empty relation. [with_code_age_relation] sets the
     relation that it is given, and [add_to_code_age_relation] makes a
     code id a newer version of another, or does nothing when given no
     older code id. Neither changes the seven other fields of the
     environment, and every other function of [Typing_env] that returns
     an environment keeps the relation.
   - Of two environments that differ only in their relations, eight
     functions, among them the lookups and [cut], return the same, and
     [typing_env_invariant], [types_well_formed] and [typing_env_kinded]
     hold of both or of neither.
   - After [add_to_code_age_relation] the new code is a newer version of
     the old one. The relation gives each code id at most one older
     version, and the old code id replaces the one that the new code had.
     If the new code had none, the order of the environment still holds.
     The compiler calls the function in [Downwards_env.define_code], with
     the older version that the code states, if any.
   - [code_ages_well_formed]: following the relation from a code id never
     comes back to it. It holds of [create], and [add_to_code_age_relation]
     keeps it unless the old code is the new one or a newer version of it,
     which the function does not check. It is not part of
     [typing_env_invariant]: from [create], making code 1 its own older
     version keeps the invariant and breaks [code_ages_well_formed].

   The proofs are in FlambdaTypingEnvCodeAgeProofs.v. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage
  FlambdaContainerTypesSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar FlambdaBindingTime
  FlambdaEnvAliases FlambdaCodeAgeRelation FlambdaCodeAgeRelationSpec
  FlambdaTypingEnv FlambdaTypingEnvInvariantSpec FlambdaTypingEnvKindedSpec.
Import ListNotations.

(* ======================================================================== *)
(* Which functions change the relation                                      *)
(* ======================================================================== *)

Definition create_code_age_relation_statement : Prop :=
  Typing_env.code_age_relation Typing_env.create = Code_age_relation.empty.

(* [tenv'] is [tenv] except perhaps for its code age relation. *)
Definition same_but_code_age_relation (tenv tenv' : Typing_env.t) : Prop :=
  Typing_env.defined_symbols tenv' = Typing_env.defined_symbols tenv
  ∧ Typing_env.prev_levels tenv' = Typing_env.prev_levels tenv
  ∧ Typing_env.current_level tenv' = Typing_env.current_level tenv
  ∧ Typing_env.just_after_level tenv' = Typing_env.just_after_level tenv
  ∧ Typing_env.next_binding_time tenv' = Typing_env.next_binding_time tenv
  ∧ Typing_env.min_binding_time tenv' = Typing_env.min_binding_time tenv
  ∧ Typing_env.is_bottom tenv' = Typing_env.is_bottom tenv.

(* [with_code_age_relation] sets the relation and changes nothing
   else. *)
Definition with_code_age_relation_statement : Prop :=
  ∀ (tenv : Typing_env.t) (rel : Code_age_relation.t),
    Typing_env.code_age_relation (Typing_env.with_code_age_relation tenv rel)
    = rel
    ∧ same_but_code_age_relation tenv
        (Typing_env.with_code_age_relation tenv rel).

(* Setting the relation that the environment already has changes
   nothing. *)
Definition with_code_age_relation_same_statement : Prop :=
  ∀ tenv : Typing_env.t,
    Typing_env.with_code_age_relation tenv (Typing_env.code_age_relation tenv)
    = tenv.

(* [add_to_code_age_relation] changes the relation only. *)
Definition add_to_code_age_relation_same_but_statement : Prop :=
  ∀ (tenv : Typing_env.t) (new_code_id : code_id)
    (old_code_id : option code_id),
    same_but_code_age_relation tenv
      (Typing_env.add_to_code_age_relation tenv new_code_id old_code_id).

(* With no older code id it changes nothing. *)
Definition add_to_code_age_relation_none_statement : Prop :=
  ∀ (tenv : Typing_env.t) (new_code_id : code_id),
    Typing_env.add_to_code_age_relation tenv new_code_id None = tenv.

(* Given an older code id, the older version of the new code id becomes
   that one, and every other code id keeps its older version. *)
Definition add_to_code_age_relation_older_version_statement : Prop :=
  ∀ (tenv : Typing_env.t) (new_code_id old_code_id id : code_id),
    Code_age_relation.get_older_version_of
      (Typing_env.code_age_relation
         (Typing_env.add_to_code_age_relation tenv new_code_id
            (Some old_code_id)))
      id
    = if Pos.eqb id new_code_id
      then Some old_code_id
      else
        Code_age_relation.get_older_version_of
          (Typing_env.code_age_relation tenv) id.

(* Every other function of [Typing_env] that returns an environment
   returns one with the relation of its argument. *)
Definition code_age_relation_kept_statement : Prop :=
  ∀ tenv : Typing_env.t,
    let rel := Typing_env.code_age_relation tenv in
    Typing_env.code_age_relation (Typing_env.make_bottom tenv) = rel
    ∧ (∀ (current_level : Typing_env.One_level.t)
         (just_after_level : Cached_level.t),
        Typing_env.code_age_relation
          (Typing_env.with_current_level tenv current_level just_after_level)
        = rel)
    ∧ (∀ (current_level : Typing_env.One_level.t)
         (just_after_level : Cached_level.t)
         (next_binding_time : Binding_time.t),
        Typing_env.code_age_relation
          (Typing_env.with_current_level_and_next_binding_time tenv
             current_level just_after_level next_binding_time)
        = rel)
    ∧ (∀ aliases : Aliases.t,
        Typing_env.code_age_relation (Typing_env.with_aliases tenv aliases)
        = rel)
    ∧ Typing_env.code_age_relation (Typing_env.increment_scope tenv) = rel
    ∧ Typing_env.code_age_relation (Typing_env.bump_current_level_scope tenv)
      = rel
    ∧ (∀ (var : variable) (kind : flambda_kind) (name_mode : Name_mode.t),
        Typing_env.code_age_relation
          (Typing_env.add_variable_definition tenv var kind name_mode)
        = rel)
    ∧ (∀ sym : symbol,
        Typing_env.code_age_relation
          (Typing_env.add_symbol_definition tenv sym)
        = rel)
    ∧ (∀ syms : list symbol,
        Typing_env.code_age_relation
          (Typing_env.add_symbol_definitions tenv syms)
        = rel)
    ∧ (∀ (n : name) (name_mode : Name_mode.t) (kind : flambda_kind)
         (tenv' : Typing_env.t),
        Typing_env.add_definition tenv n name_mode kind = Some tenv' ->
        Typing_env.code_age_relation tenv' = rel)
    ∧ (∀ params : list (variable * flambda_kind),
        Typing_env.code_age_relation
          (Typing_env.add_definitions_of_params tenv params)
        = rel)
    ∧ (∀ (n : name) (ty : flambda_type),
        Typing_env.code_age_relation (Typing_env.replace_equation tenv n ty)
        = rel)
    ∧ (∀ (canonical_element1 canonical_element2 : simple)
         (result : Typing_env.add_alias_result),
        Typing_env.add_alias tenv canonical_element1 canonical_element2
        = Some (Ok result) ->
        Typing_env.code_age_relation (Typing_env.add_alias_result_t result)
        = rel)
    ∧ Typing_env.code_age_relation (Typing_env.closure_env tenv) = rel.

(* ======================================================================== *)
(* The lookups, the aliases and [cut] do not look at the relation          *)
(* ======================================================================== *)

(* Of two environments that differ only in their relations, these eight
   functions return the same. *)
Definition same_but_code_age_relation_reads_statement : Prop :=
  ∀ tenv tenv' : Typing_env.t,
    same_but_code_age_relation tenv tenv' ->
    Typing_env.names_to_types tenv' = Typing_env.names_to_types tenv
    ∧ Typing_env.aliases tenv' = Typing_env.aliases tenv
    ∧ (∀ (n : name) (kind : option flambda_kind),
        Typing_env.find tenv' n kind = Typing_env.find tenv n kind)
    ∧ (∀ (n : name) (kind : option flambda_kind),
        Typing_env.find_with_binding_time_and_mode tenv' n kind
        = Typing_env.find_with_binding_time_and_mode tenv n kind)
    ∧ (∀ (min_name_mode : option Name_mode.t) (n : name),
        Typing_env.mem min_name_mode tenv' n
        = Typing_env.mem min_name_mode tenv n)
    ∧ (∀ cut_after : Scope.t,
        Typing_env.cut tenv' cut_after = Typing_env.cut tenv cut_after)
    ∧ (∀ (min_name_mode : option Name_mode.t) (s : simple),
        Typing_env.type_simple_in_term_exn tenv' min_name_mode s
        = Typing_env.type_simple_in_term_exn tenv min_name_mode s)
    ∧ (∀ (min_name_mode name_mode_of_existing_simple : option Name_mode.t)
         (s : simple),
        Typing_env.get_canonical_simple_exn tenv' min_name_mode
          name_mode_of_existing_simple s
        = Typing_env.get_canonical_simple_exn tenv min_name_mode
            name_mode_of_existing_simple s).

(* [typing_env_invariant], [types_well_formed] and [typing_env_kinded]
   hold of both environments or of neither, so [with_code_age_relation]
   and [add_to_code_age_relation] keep all three. *)
Definition same_but_code_age_relation_invariant_statement : Prop :=
  ∀ tenv tenv' : Typing_env.t,
    same_but_code_age_relation tenv tenv' ->
    (typing_env_invariant tenv' <-> typing_env_invariant tenv)
    ∧ (types_well_formed tenv' <-> types_well_formed tenv)
    ∧ (typing_env_kinded tenv' <-> typing_env_kinded tenv).

(* ======================================================================== *)
(* The order                                                                *)
(* ======================================================================== *)

(* After [add_to_code_age_relation], the new code is a newer version of
   the old one. *)
Definition add_to_code_age_relation_newer_statement : Prop :=
  ∀ (tenv : Typing_env.t) (new_code_id old_code_id : code_id),
    same_or_newer
      (Typing_env.code_age_relation
         (Typing_env.add_to_code_age_relation tenv new_code_id
            (Some old_code_id)))
      new_code_id old_code_id.

(* If the new code had no older version, the order that the environment
   had still holds. *)
Definition add_to_code_age_relation_order_grows_statement : Prop :=
  ∀ (tenv : Typing_env.t) (new_code_id : code_id)
    (old_code_id : option code_id) (id id' : code_id),
    Code_age_relation.get_older_version_of
      (Typing_env.code_age_relation tenv) new_code_id
    = None ->
    same_or_newer (Typing_env.code_age_relation tenv) id id' ->
    same_or_newer
      (Typing_env.code_age_relation
         (Typing_env.add_to_code_age_relation tenv new_code_id old_code_id))
      id id'.

(* Replacing the older version of a code id can lose an ordering: code 1
   is made a newer version of code 2 and then of code 3, after which it
   is not a newer version of code 2. *)
Definition add_to_code_age_relation_forgets_statement : Prop :=
  let tenv :=
    Typing_env.add_to_code_age_relation Typing_env.create 1%positive
      (Some 2%positive)
  in
  let tenv' :=
    Typing_env.add_to_code_age_relation tenv 1%positive (Some 3%positive)
  in
  same_or_newer (Typing_env.code_age_relation tenv) 1%positive 2%positive
  ∧ ~ same_or_newer (Typing_env.code_age_relation tenv') 1%positive
        2%positive.

(* ======================================================================== *)
(* A well-formed relation                                                   *)
(* ======================================================================== *)

(* The code age relation of the environment is well formed. *)
Definition code_ages_well_formed (tenv : Typing_env.t) : Prop :=
  well_formed (Typing_env.code_age_relation tenv).

Definition create_code_ages_well_formed_statement : Prop :=
  code_ages_well_formed Typing_env.create.

Definition with_code_age_relation_well_formed_statement : Prop :=
  ∀ (tenv : Typing_env.t) (rel : Code_age_relation.t),
    code_ages_well_formed (Typing_env.with_code_age_relation tenv rel)
    <-> well_formed rel.

(* [add_to_code_age_relation] keeps the relation well formed exactly
   when it is not the case that the old code is the new one or a newer
   version of it. *)
Definition add_to_code_age_relation_well_formed_statement : Prop :=
  ∀ (tenv : Typing_env.t) (new_code_id old_code_id : code_id),
    code_ages_well_formed tenv ->
    (code_ages_well_formed
       (Typing_env.add_to_code_age_relation tenv new_code_id
          (Some old_code_id))
     <-> ~ same_or_newer (Typing_env.code_age_relation tenv) old_code_id
           new_code_id).

(* The function does not check this: from [create], making code 1 its
   own older version keeps the invariant of the environment and breaks
   [code_ages_well_formed]. *)
Definition add_to_code_age_relation_not_well_formed_statement : Prop :=
  let tenv :=
    Typing_env.add_to_code_age_relation Typing_env.create 1%positive
      (Some 1%positive)
  in
  typing_env_invariant tenv ∧ ~ code_ages_well_formed tenv.
