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


(* The openings of a renaming of symbols and code ids that keep its
   action on a type, on an environment extension, on a typing
   environment and on a code age relation.

   FlambdaStaticNamesOpenedSpec.v defines [opened_all r steps], the
   renaming [r] opened at each opening of a list. An opening is apart,
   at [r], from a list of symbols and a list of code ids
   ([opening_apart]) where its first name is not in the list of its
   sort and its second name is not in that list relabelled by [r].
   The lists of a type, of an environment extension, of a typing
   environment and of a code age relation are those of
   FlambdaTypeStaticNamesSpec.v and FlambdaEnvStaticNamesSpec.v.

   What is stated, in this order.
   - Two renamings that move each code id of a code age relation alike
     relabel the relation alike
     ([FlambdaEnvStaticNamesSpec.code_ids_of_code_age_relation]).
   - For a type, for an environment extension and for a typing
     environment: where each opening of a list is apart, at [r], from
     the list of the symbols and the list of the code ids of the
     structure, [opened_all r steps] and [r] relabel the structure
     alike.
   - Where each opening of a list is apart, at [r], from the empty
     list of symbols and the list of the code ids of a code age
     relation, [opened_all r steps] and [r] relabel the relation
     alike.
   The proofs are in FlambdaEnvStaticNamesOpenedProofs.v. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaMapSpec
  FlambdaNominalSpec FlambdaStaticNamesSpec FlambdaStaticNamesOpenedSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaCodeAgeRelation FlambdaTypingEnv FlambdaTypeRelabelSpec
  FlambdaEnvRelabelSpec FlambdaTypeStaticNamesSpec FlambdaEnvStaticNamesSpec.
Import ListNotations.

(* ======================================================================== *)
(* A code age relation                                                      *)
(* ======================================================================== *)

(* Two renamings that move each code id of a code age relation alike
   relabel the relation alike. *)
Definition relabel_code_age_relation_extensional_statement : Prop :=
  ∀ (r r' : static_renaming) (relation : Code_age_relation.t),
    (∀ id : code_id,
      id ∈ code_ids_of_code_age_relation relation ->
      relabel_code_id r id = relabel_code_id r' id) ->
    relabel_code_age_relation r relation
    = relabel_code_age_relation r' relation.

(* ======================================================================== *)
(* A structure relabelled after a list of openings                          *)
(* ======================================================================== *)

(* Where each opening of a list is apart, at [r], from the list of the
   symbols and the list of the code ids of a type,
   [opened_all r steps] and [r] relabel the type alike. Where each
   opening is apart, at [r], from the list of the symbols and the list
   of the code ids of an environment extension, [opened_all r steps]
   and [r] relabel the extension alike. *)
Definition relabel_type_opened_all_statement : Prop :=
  (∀ (r : static_renaming) (steps : list static_opening) (t : flambda_type),
    (∀ step : static_opening,
      step ∈ steps ->
      opening_apart r (symbols_of_type t) (code_ids_of_type t) step) ->
    relabel_type (opened_all r steps) t = relabel_type r t)
  ∧ (∀ (r : static_renaming) (steps : list static_opening)
       (extension : env_extension),
      (∀ step : static_opening,
        step ∈ steps ->
        opening_apart r (symbols_of_env_extension extension)
          (code_ids_of_env_extension extension) step) ->
      relabel_env_extension (opened_all r steps) extension
      = relabel_env_extension r extension).

(* Where each opening of a list is apart, at [r], from the list of the
   symbols and the list of the code ids of a typing environment,
   [opened_all r steps] and [r] relabel the environment alike. *)
Definition relabel_typing_env_opened_all_statement : Prop :=
  ∀ (r : static_renaming) (steps : list static_opening) (tenv : Typing_env.t),
    (∀ step : static_opening,
      step ∈ steps ->
      opening_apart r (symbols_of_typing_env tenv)
        (code_ids_of_typing_env tenv) step) ->
    relabel_typing_env (opened_all r steps) tenv = relabel_typing_env r tenv.

(* Where each opening of a list is apart, at [r], from the empty list
   of symbols and the list of the code ids of a code age relation,
   [opened_all r steps] and [r] relabel the relation alike. *)
Definition relabel_code_age_relation_opened_all_statement : Prop :=
  ∀ (r : static_renaming) (steps : list static_opening)
    (relation : Code_age_relation.t),
    (∀ step : static_opening,
      step ∈ steps ->
      opening_apart r [] (code_ids_of_code_age_relation relation) step) ->
    relabel_code_age_relation (opened_all r steps) relation
    = relabel_code_age_relation r relation.
