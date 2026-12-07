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


(* Changing the code age relation commutes with adding a variable or alias.

   The code age relation of a typing environment gives, for a code id, the
   code id of its older version, if it has one (FlambdaCodeAgeRelation.v).
   [Typing_env.with_code_age_relation] sets the relation.
   [Typing_env.add_to_code_age_relation] records the older version of a
   code id if one is supplied; otherwise it leaves the environment
   unchanged (FlambdaTypingEnvCodeAgeSpec.v).

   The statements:
   - An environment that is another one except perhaps for its code age
     relation ([same_but_code_age_relation]) mentions the same variables,
     and so does the environment that [add_to_code_age_relation] answers.
     An environment mentions a variable ([typing_env_mentions],
     FlambdaTypingEnvSpec.v) when the environment has a type for the
     variable, a type that it gives a name has the variable free, or its
     aliases mention the variable.
   - [Typing_env.add_variable_definition] gives the same environment
     whether the relation is changed before it or after it.
   - [Typing_env.add_alias] after a change of the relation gives the same
     result as before it, except that the change is applied to the
     environment in the record of the result, if any.

   The proofs are in FlambdaTypingEnvCodeAgeCommuteProofs.v. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar FlambdaBindingTime
  FlambdaTypeRenameSpec FlambdaEnvAliases FlambdaCodeAgeRelation
  FlambdaTypingEnv FlambdaTypingEnvSpec FlambdaTypingEnvCodeAgeSpec.
Import ListNotations.

(* ======================================================================== *)
(* The variables that an environment mentions                               *)
(* ======================================================================== *)

(* If [tenv'] is [tenv] except perhaps for its code age relation, the two
   mention the same variables. *)
Definition same_but_code_age_relation_mentions_statement : Prop :=
  ∀ (tenv tenv' : Typing_env.t) (x : variable),
    same_but_code_age_relation tenv tenv' ->
    (typing_env_mentions tenv' x <-> typing_env_mentions tenv x).

(* The environment that [add_to_code_age_relation] answers mentions the
   same variables as the environment given. *)
Definition add_to_code_age_relation_mentions_statement : Prop :=
  ∀ (tenv : Typing_env.t) (new_code_id : code_id)
    (old_code_id : option code_id) (x : variable),
    typing_env_mentions
      (Typing_env.add_to_code_age_relation tenv new_code_id old_code_id) x
    <-> typing_env_mentions tenv x.

(* ======================================================================== *)
(* A variable defined                                                       *)
(* ======================================================================== *)

(* Setting a code age relation and then defining a variable gives the same
   environment as defining the variable and then setting the relation. *)
Definition add_variable_definition_with_code_age_relation_statement : Prop :=
  ∀ (tenv : Typing_env.t) (rel : Code_age_relation.t) (var : variable)
    (kind : flambda_kind) (name_mode : Name_mode.t),
    Typing_env.add_variable_definition
      (Typing_env.with_code_age_relation tenv rel) var kind name_mode
    = Typing_env.with_code_age_relation
        (Typing_env.add_variable_definition tenv var kind name_mode) rel.

(* [add_to_code_age_relation] and then a variable definition give the same
   environment as the definition and then [add_to_code_age_relation] of the
   same code ids. *)
Definition add_variable_definition_add_to_code_age_relation_statement : Prop :=
  ∀ (tenv : Typing_env.t) (new_code_id : code_id)
    (old_code_id : option code_id) (var : variable) (kind : flambda_kind)
    (name_mode : Name_mode.t),
    Typing_env.add_variable_definition
      (Typing_env.add_to_code_age_relation tenv new_code_id old_code_id) var
      kind name_mode
    = Typing_env.add_to_code_age_relation
        (Typing_env.add_variable_definition tenv var kind name_mode)
        new_code_id old_code_id.

(* ======================================================================== *)
(* An alias added                                                           *)
(* ======================================================================== *)

(* This applies [f] to the environment of a record that
   [Typing_env.add_alias] answers inside [Some (Ok _)], and keeps its
   canonical element and its demoted name. *)
Definition map_add_alias_result (f : Typing_env.t -> Typing_env.t)
    (result : Typing_env.add_alias_result) : Typing_env.add_alias_result :=
  {| Typing_env.canonical_element := Typing_env.canonical_element result;
     Typing_env.demoted_name := Typing_env.demoted_name result;
     Typing_env.add_alias_result_t :=
       f (Typing_env.add_alias_result_t result) |}.

(* Setting a code age relation before [Typing_env.add_alias] gives what
   [add_alias] gives without it: the same none, bottom or unknown, or the
   same record with the relation set in its environment. *)
Definition add_alias_with_code_age_relation_statement : Prop :=
  ∀ (tenv : Typing_env.t) (rel : Code_age_relation.t)
    (canonical_element1 canonical_element2 : simple),
    Typing_env.add_alias (Typing_env.with_code_age_relation tenv rel)
      canonical_element1 canonical_element2
    = option_map
        (or_unknown_or_bottom_map
           (map_add_alias_result
              (fun tenv' => Typing_env.with_code_age_relation tenv' rel)))
        (Typing_env.add_alias tenv canonical_element1 canonical_element2).

(* [add_alias] after [add_to_code_age_relation] of a new code id and an
   optional older one gives the same result as before it, with
   [add_to_code_age_relation] of the same code ids applied to the
   environment of the record, if any. *)
Definition add_alias_add_to_code_age_relation_statement : Prop :=
  ∀ (tenv : Typing_env.t) (new_code_id : code_id)
    (old_code_id : option code_id)
    (canonical_element1 canonical_element2 : simple),
    Typing_env.add_alias
      (Typing_env.add_to_code_age_relation tenv new_code_id old_code_id)
      canonical_element1 canonical_element2
    = option_map
        (or_unknown_or_bottom_map
           (map_add_alias_result
              (fun tenv' =>
                 Typing_env.add_to_code_age_relation tenv' new_code_id
                   old_code_id)))
        (Typing_env.add_alias tenv canonical_element1 canonical_element2).
