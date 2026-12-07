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



(* This file gives three pairs of environments with the same observations.

   [same_observations_on] (FlambdaTypingEnvObservationsSpec.v) compares
   the equations of the current level by what the lookup answers at
   each name, and the model keeps them as a list. The compiler keeps
   them in a map from names, with at most one equation for a name, and
   its join goes through the names in the order of the names
   (FlambdaJoinEnv.v, "Order"). The README.md of
   middle_end/flambda2/rocq/ explains the terms renaming and fuel.

   The file defines [no_hidden_equation] and the environments of the
   pairs, and states:
   - [hidden_equation_and_scope_statement]: one environment of the
     first pair has two equations for one name. After
     [Typing_env.increment_scope], and after [Typing_env.closure_env]
     (FlambdaTypingEnv.v), the two do not have the same observations.
   - [join_order_not_determined_statement]: the environments of the
     second pair have two equations in two orders. Each is joined with
     one third environment ([model_join_scoped_envs], FlambdaJoinMeet.v),
     and the two joins do not have the same observations.
   - [entry_of_defined_symbol_not_determined_statement]: one
     environment of the third pair has an entry for a defined symbol
     in the map from names to types, and the other has none.

   The proofs are in FlambdaTypingEnvObservationsNotDeterminedProofs.v. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec FlambdaNominalSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaBindingTime FlambdaCodeAgeRelation FlambdaEnvAliases
  FlambdaTypingEnv FlambdaTypingEnvInvariantSpec FlambdaEnvRenameSpec
  FlambdaMeetEnv FlambdaMeet FlambdaMeetSpec FlambdaJoinEnv FlambdaJoinMeet
  FlambdaJoinTypesExamplesSpec FlambdaJoinMeetExamplesSpec
  FlambdaTypingEnvObservationsSpec.
Import ListNotations.

(* No level of the environment has two equations for one name. *)
Definition no_hidden_equation (tenv : Typing_env.t) : bool :=
  forallb
    (fun level =>
       Keyed.distinct name_eqb (map fst (Typing_env_level.equations level)))
    (all_levels tenv).

(* ======================================================================== *)
(* An equation under another, and the scope                                 *)
(* ======================================================================== *)

(* The symbol 1 is defined and is given [any_non_null_value]
   (FlambdaTypeGrammar.v), twice in the first environment and once in
   the second. *)
Definition twice_non_null_env : Typing_env.t :=
  Typing_env.replace_equation
    (Typing_env.replace_equation
       (Typing_env.add_symbol_definition Typing_env.create 1%positive)
       (Name_symbol 1%positive) any_non_null_value)
    (Name_symbol 1%positive) any_non_null_value.

Definition once_non_null_env : Typing_env.t :=
  Typing_env.replace_equation
    (Typing_env.add_symbol_definition Typing_env.create 1%positive)
    (Name_symbol 1%positive) any_non_null_value.

(* Both environments have [typing_env_fits] (FlambdaMeetSpec.v) and the same
   observations. After [Typing_env.increment_scope] or [Typing_env.closure_env],
   they have the same observations at no property [P] of names. *)
Definition hidden_equation_and_scope_statement : Prop :=
  typing_env_fits twice_non_null_env
  ∧ typing_env_fits once_non_null_env
  ∧ no_hidden_equation once_non_null_env = true
  ∧ no_hidden_equation twice_non_null_env = false
  ∧ same_observations twice_non_null_env once_non_null_env
  ∧ (∀ P : name -> Prop,
       ~ same_observations_on P
           (Typing_env.increment_scope twice_non_null_env)
           (Typing_env.increment_scope once_non_null_env))
  ∧ (∀ P : name -> Prop,
       ~ same_observations_on P (Typing_env.closure_env twice_non_null_env)
           (Typing_env.closure_env once_non_null_env)).

(* ======================================================================== *)
(* The order of two equations, and the join                                 *)
(* ======================================================================== *)

(* The variables 1, 2, 3 and 4 are defined at the kind [Value]. *)
Definition order_pair_source_env : Typing_env.t :=
  Typing_env.add_variable_definition example_source_env 4%positive Value
    Name_mode.normal.

Definition block_of_variable_twice (x : variable) : flambda_type :=
  example_join_block 0%Z
    [alias_type_of Value (Var x); alias_type_of Value (Var x)].

(* In a new scope, the variable 3 is given [block_of_variable_twice a],
   and then the variable 4 is given [block_of_variable_twice b]. *)
Definition use_pq (a b : variable) : Typing_env.t :=
  Typing_env.replace_equation
    (Typing_env.replace_equation
       (Typing_env.increment_scope order_pair_source_env)
       (Name_var 3%positive) (block_of_variable_twice a))
    (Name_var 4%positive) (block_of_variable_twice b).

(* [use_qp a b] gives the two equations of [use_pq a b] in the other
   order. *)
Definition use_qp (a b : variable) : Typing_env.t :=
  Typing_env.replace_equation
    (Typing_env.replace_equation
       (Typing_env.increment_scope order_pair_source_env)
       (Name_var 4%positive) (block_of_variable_twice b))
    (Name_var 3%positive) (block_of_variable_twice a).

(* [join_of envs] joins [envs] into [order_pair_source_env], with the
   compiler's choices and [example_fuel] (FlambdaJoinMeetExamplesSpec.v). *)
Definition join_of (envs : list Typing_env.t) : option Meet_env.t :=
  model_join_scoped_envs Join_env.compiler_choices 5 example_fuel
    (model_meet_expanded_head Join_env.compiler_choices compiler_choices 5
       example_fuel)
    (Typing_env.current_scope order_pair_source_env)
    (Meet_env.create order_pair_source_env) order_pair_source_env envs.

(* [exchange_5_6] exchanges the variables 5 and 6. *)
Definition exchange_5_6 : renaming := Renaming [(5%positive, 6%positive)] [].

(* The joins of [use_pq 1 2] and [use_qp 1 2] with [use_pq 2 1] have the same
   observations at no property [P] of names, even after [exchange_5_6] renames
   the first join. Then [Typing_env.find] with [None] agrees at every name. *)
Definition join_order_not_determined_statement : Prop :=
  typing_env_fits order_pair_source_env
  ∧ typing_env_fits (use_pq 1%positive 2%positive)
  ∧ typing_env_fits (use_qp 1%positive 2%positive)
  ∧ typing_env_fits (use_pq 2%positive 1%positive)
  ∧ no_hidden_equation (use_pq 1%positive 2%positive) = true
  ∧ no_hidden_equation (use_qp 1%positive 2%positive) = true
  ∧ no_hidden_equation (use_pq 2%positive 1%positive) = true
  ∧ same_observations (use_pq 1%positive 2%positive)
      (use_qp 1%positive 2%positive)
  ∧ ∃ answer1 answer2 : Meet_env.t,
      join_of [use_pq 1%positive 2%positive; use_pq 2%positive 1%positive]
      = Some answer1
      ∧ join_of [use_qp 1%positive 2%positive; use_pq 2%positive 1%positive]
        = Some answer2
      ∧ (∀ P : name -> Prop,
           ~ same_observations_on P (Meet_env.current_typing_env answer1)
               (Meet_env.current_typing_env answer2))
      ∧ (∀ n : name,
           Typing_env.find
             (rename_typing_env exchange_5_6
                (Meet_env.current_typing_env answer1))
             n None
           = Typing_env.find (Meet_env.current_typing_env answer2) n None)
      ∧ (∀ P : name -> Prop,
           ~ same_observations_on P
               (rename_typing_env exchange_5_6
                  (Meet_env.current_typing_env answer1))
               (Meet_env.current_typing_env answer2)).

(* ======================================================================== *)
(* The entry of a defined symbol                                            *)
(* ======================================================================== *)

(* The symbol 1 is defined and has an entry that holds
   [any_non_null_value]. No level has an equation for it. *)
Definition symbol_with_entry : Typing_env.t :=
  {| Typing_env.defined_symbols := [1%positive];
     Typing_env.code_age_relation := Code_age_relation.empty;
     Typing_env.prev_levels := [];
     Typing_env.current_level :=
       Typing_env.One_level.create_empty (Scope.next Scope.initial);
     Typing_env.just_after_level :=
       {| Cached_level.names_to_types :=
            [(Name_symbol 1%positive,
              (any_non_null_value, Binding_time.With_name_mode.symbols))];
          Cached_level.aliases := Aliases.empty |};
     Typing_env.next_binding_time := Binding_time.earliest_var;
     Typing_env.min_binding_time := Binding_time.earliest_var;
     Typing_env.is_bottom := false |}.

(* Both environments have [typing_env_invariant]
   (FlambdaTypingEnvInvariantSpec.v) and the same observations. The first
   has no entry for the symbol 1, and the second has one. *)
Definition entry_of_defined_symbol_not_determined_statement : Prop :=
  typing_env_invariant
    (Typing_env.add_symbol_definition Typing_env.create 1%positive)
  ∧ typing_env_invariant symbol_with_entry
  ∧ same_observations
      (Typing_env.add_symbol_definition Typing_env.create 1%positive)
      symbol_with_entry
  ∧ Keyed.lookup name_eqb (Name_symbol 1%positive)
      (Typing_env.names_to_types
         (Typing_env.add_symbol_definition Typing_env.create 1%positive))
    = None
  ∧ Keyed.lookup name_eqb (Name_symbol 1%positive)
      (Typing_env.names_to_types symbol_with_entry)
    <> None.
