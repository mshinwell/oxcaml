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



(* This file states two conditions under which a typing environment
   has no entry for a name in its map from names to types, given a
   typing environment that has the same observations.

   "[t0] and [t] have the same observations at [P]" means
   [same_observations_on P t0 t] (FlambdaTypingEnvObservationsSpec.v):
   eighteen comparisons, of which the first five are at the names
   that have the property [P] and the other thirteen do not depend
   on [P]. The first comparison is of what [Typing_env.find] answers,
   and it is made only at the names that have [P]. The two statements
   here use three comparisons that do not depend on [P]: the earlier
   levels are equal; the variables that the current level defines
   answer the same at every variable; and the two lists of defined
   symbols are the same up to the order. So the statements are for
   every [P], and the name that they speak of need not have [P].

   Both statements have the premise [typing_env_well_formed t = true]
   (FlambdaTypingEnvInvariantSpec.v), the part of the invariant of
   typing environments that has a test. It is asked of [t], the
   environment that the conclusion is about, and not of [t0].

   - [undefined_variable_not_bound_statement]: [t0] and [t] have the
     same observations at [P]; [t] is well formed; [t0] has no
     earlier level; and the current level of [t0] does not define
     the variable [x]. Then [x] has no entry in the map from names to
     types of [t], and [Typing_env.mem], with no name mode asked,
     answers [false] for it in [t]. The reason: a well-formed
     environment has an entry for a variable only if one of its
     levels defines the variable ([variables_defined]); [t] has the
     earlier levels of [t0], so it has none; and a variable that the
     current level of [t] defines is one that the current level of
     [t0] defines. The premise that [t0] has no earlier level is
     needed for this form: with an earlier level, a variable that the
     earlier level defines can have an entry.
   - [undefined_symbol_not_bound_statement]: [t0] and [t] have the
     same observations at [P]; [t] is well formed; and the symbol [m]
     is not among the defined symbols of [t0]. Then [m] has no entry
     in the map from names to types of [t]. The reason: a well-formed
     environment has an entry for a symbol only if the symbol is
     among its defined symbols ([symbols_defined]), and a symbol is
     among the defined symbols of [t] exactly when it is among those
     of [t0]. This statement has no premise on the levels of [t0].

   The second statement is for a symbol that [t0] does not define.
   A defined symbol can have an entry or have none, and the first
   comparison does not tell the two apart: in an environment whose
   bottom flag is false, [Typing_env.find], with no kind expected,
   answers [any_non_null_value] for a defined symbol with no entry,
   and it answers the same for a defined symbol whose entry holds
   that type.

   The proofs are in FlambdaTypingEnvObservationsBoundProofs.v. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaMapSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaBindingTime FlambdaTypingEnv FlambdaTypingEnvInvariantSpec
  FlambdaTypingEnvObservationsSpec.
Import ListNotations.

(* [t0] and [t] have the same observations at [P]; [t0] has no
   earlier level; [t] is well formed; and the current level of [t0]
   does not define [x]. Then [Typing_env.mem] with no name mode asked
   answers [false] for [x] in [t], and [x] has no entry in the map
   from names to types of [t]. *)
Definition undefined_variable_not_bound_statement : Prop :=
  ∀ (P : name -> Prop) (t0 t : Typing_env.t) (x : variable),
    same_observations_on P t0 t ->
    Typing_env.prev_levels t0 = [] ->
    typing_env_well_formed t = true ->
    is_bound x
      (Typing_env_level.defined_vars
         (Typing_env.One_level.level (Typing_env.current_level t0)))
    = false ->
    Typing_env.mem None t (Name_var x) = false
    ∧ Keyed.lookup name_eqb (Name_var x) (Typing_env.names_to_types t)
      = None.

(* [t0] and [t] have the same observations at [P]; [t] is well
   formed; and [m] is not among the defined symbols of [t0]. Then
   [m] has no entry in the map from names to types of [t]. *)
Definition undefined_symbol_not_bound_statement : Prop :=
  ∀ (P : name -> Prop) (t0 t : Typing_env.t) (m : symbol),
    same_observations_on P t0 t ->
    typing_env_well_formed t = true ->
    among m (Typing_env.defined_symbols t0) = false ->
    Keyed.lookup name_eqb (Name_symbol m) (Typing_env.names_to_types t)
    = None.
