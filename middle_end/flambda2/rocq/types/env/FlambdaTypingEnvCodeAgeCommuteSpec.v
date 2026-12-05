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


(* A variable defined and an alias added commute with a change of the
   code age relation of a typing environment.

   The code age relation of an environment records, for a code id, the
   code id of its older version, if it has one
   (FlambdaCodeAgeRelation.v). FlambdaTypingEnvCodeAgeSpec.v states
   that [Typing_env.with_code_age_relation] and
   [Typing_env.add_to_code_age_relation] answer an environment that is
   the one given except perhaps for its code age relation
   ([with_code_age_relation_statement],
   [add_to_code_age_relation_same_but_statement]), and that each
   function listed in [code_age_relation_kept_statement] answers an
   environment with the relation of the environment that it is given.
   This file states that two of those functions,
   [Typing_env.add_variable_definition] and [Typing_env.add_alias],
   give the same answer whether the relation is changed before them or
   after them, and that a change of the relation keeps the variables
   that an environment mentions.

   What is stated, in this order.
   - Two environments of which the second is the first except perhaps
     for its code age relation
     (FlambdaTypingEnvCodeAgeSpec.same_but_code_age_relation) mention
     exactly the same variables. An environment mentions a variable
     (FlambdaTypingEnvSpec.typing_env_mentions) where it has a type
     for the variable, a type that it has for a name has the variable
     among its free variables, or its aliases mention the variable. So
     the environment that [add_to_code_age_relation] answers mentions
     exactly the variables that the environment given mentions.
   - A variable defined, at a kind and a name mode, in the environment
     in which a given code age relation is set gives the same
     environment as that relation set in the environment in which the
     variable is defined at that kind and name mode.
     [add_to_code_age_relation] of a new code id and an optional older
     one, applied before the definition, gives the same environment as
     [add_to_code_age_relation] of the same two applied after it.
   - [Typing_env.add_alias] of two simples in the environment in which
     a given code age relation is set answers what [add_alias] of the
     two simples in the environment answers; where that answer has a
     record, the relation is set in the environment of the record
     ([map_add_alias_result]). [add_alias] of two simples in the
     environment that [add_to_code_age_relation] answers, for a new
     code id and an optional older one, answers what [add_alias] of
     the two simples in the environment given answers; where that
     answer has a record, [add_to_code_age_relation] of the same two
     is applied to the environment of the record.
   The proofs are in FlambdaTypingEnvCodeAgeCommuteProofs.v. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaMapSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar FlambdaBindingTime
  FlambdaTypeRenameSpec FlambdaEnvAliases FlambdaCodeAgeRelation
  FlambdaTypingEnv FlambdaTypingEnvSpec FlambdaTypingEnvCodeAgeSpec.
Import ListNotations.

(* ======================================================================== *)
(* The variables that an environment mentions                               *)
(* ======================================================================== *)

(* Where the second environment is the first except perhaps for its
   code age relation, it mentions a variable exactly when the first
   mentions it. *)
Definition same_but_code_age_relation_mentions_statement : Prop :=
  ∀ (tenv tenv' : Typing_env.t) (x : variable),
    same_but_code_age_relation tenv tenv' ->
    (typing_env_mentions tenv' x <-> typing_env_mentions tenv x).

(* The environment that [add_to_code_age_relation] answers mentions a
   variable exactly when the environment given mentions it. *)
Definition add_to_code_age_relation_mentions_statement : Prop :=
  ∀ (tenv : Typing_env.t) (new_code_id : code_id)
    (old_code_id : option code_id) (x : variable),
    typing_env_mentions
      (Typing_env.add_to_code_age_relation tenv new_code_id old_code_id) x
    <-> typing_env_mentions tenv x.

(* ======================================================================== *)
(* A variable defined                                                       *)
(* ======================================================================== *)

(* A variable defined, at a kind and a name mode, in the environment
   in which a given code age relation is set gives the same
   environment as that relation set in the environment in which the
   variable is defined at that kind and name mode. *)
Definition add_variable_definition_with_code_age_relation_statement : Prop :=
  ∀ (tenv : Typing_env.t) (rel : Code_age_relation.t) (var : variable)
    (kind : flambda_kind) (name_mode : Name_mode.t),
    Typing_env.add_variable_definition
      (Typing_env.with_code_age_relation tenv rel) var kind name_mode
    = Typing_env.with_code_age_relation
        (Typing_env.add_variable_definition tenv var kind name_mode) rel.

(* A variable defined, at a kind and a name mode, in the environment
   that [add_to_code_age_relation] answers for a new code id and an
   optional older one gives the same environment as
   [add_to_code_age_relation], of the same new code id and the same
   optional older one, applied to the environment in which the
   variable is defined at that kind and name mode. *)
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

(* The record that [Typing_env.add_alias] answers inside
   [Some (Ok _)], with a function applied to the environment of the
   record: the canonical element and the name that is demoted are
   copied. *)
Definition map_add_alias_result (f : Typing_env.t -> Typing_env.t)
    (result : Typing_env.add_alias_result) : Typing_env.add_alias_result :=
  {| Typing_env.canonical_element := Typing_env.canonical_element result;
     Typing_env.demoted_name := Typing_env.demoted_name result;
     Typing_env.add_alias_result_t :=
       f (Typing_env.add_alias_result_t result) |}.

(* [Typing_env.add_alias] of two simples in the environment in which a
   given code age relation is set. Where [add_alias] of the two
   simples in the environment answers none, it answers none; where
   that answers bottom, it answers bottom; where that answers unknown,
   it answers unknown; and where that answers a record, it answers
   that record with the given relation set in the environment of the
   record. *)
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

(* [Typing_env.add_alias] of two simples in the environment that
   [add_to_code_age_relation] answers for a new code id and an
   optional older one. Where [add_alias] of the two simples in the
   environment given answers none, it answers none; where that answers
   bottom, it answers bottom; where that answers unknown, it answers
   unknown; and where that answers a record, it answers that record
   with [add_to_code_age_relation], of the same new code id and the
   same optional older one, applied to the environment of the
   record. *)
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
