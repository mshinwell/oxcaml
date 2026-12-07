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



(* This file states when a name has no entry in the map from names to types.

   The environment is [t], and the name is one that [t0] does not
   define, where [t0] and [t] have the same observations at [P]:
   [same_observations_on P t0 t] (FlambdaTypingEnvObservationsSpec.v).
   It makes eighteen comparisons, of which the first five are made only
   at the names that have the property [P]. The statements use three of
   the others: the earlier levels ([Typing_env.prev_levels]) are equal,
   each variable looks up the same in the defined variables of the two
   current levels, and the lists of defined symbols are the same up to
   order. So they hold for every [P], and the name need not have [P].

   Both statements assume [typing_env_well_formed t = true]
   (FlambdaTypingEnvInvariantSpec.v), the part of the invariant of typing
   environments that has a test. They follow from its conditions
   [variables_defined] and [symbols_defined].

   The proofs are in FlambdaTypingEnvObservationsBoundProofs.v. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaBindingTime FlambdaTypingEnv FlambdaTypingEnvInvariantSpec
  FlambdaTypingEnvObservationsSpec.
Import ListNotations.

(* If [t0] has no earlier level and its current level does not define
   [x], then [x] has no entry in the map from names to types of [t], and
   [Typing_env.mem] with no name mode asked answers [false] for it. *)
Definition undefined_variable_not_bound_statement : Prop :=
  ∀ (P : name -> Prop) (t0 t : Typing_env.t) (x : variable),
    same_observations_on P t0 t ->
    (* CR-someday mshinwell: [t0] with an earlier level is left out, even
       where no earlier level defines [x]: the statement looks only at the
       current level of [t0]. *)
    Typing_env.prev_levels t0 = [] ->
    typing_env_well_formed t = true ->
    is_bound x
      (Typing_env_level.defined_vars
         (Typing_env.One_level.level (Typing_env.current_level t0)))
    = false ->
    Typing_env.mem None t (Name_var x) = false
    ∧ Keyed.lookup name_eqb (Name_var x) (Typing_env.names_to_types t)
      = None.

(* If [m] is not among the defined symbols of [t0], then [m] has no entry
   in the map from names to types of [t]. *)
Definition undefined_symbol_not_bound_statement : Prop :=
  ∀ (P : name -> Prop) (t0 t : Typing_env.t) (m : symbol),
    same_observations_on P t0 t ->
    typing_env_well_formed t = true ->
    (* CR-someday mshinwell: Symbols that [t0] defines are left out. Such a
       symbol may have an entry or none, and where the bottom flag is false
       [Typing_env.find] with no kind expected answers [any_non_null_value]
       both for one with no entry and for one whose entry holds that type. *)
    among m (Typing_env.defined_symbols t0) = false ->
    Keyed.lookup name_eqb (Name_symbol m) (Typing_env.names_to_types t)
    = None.
