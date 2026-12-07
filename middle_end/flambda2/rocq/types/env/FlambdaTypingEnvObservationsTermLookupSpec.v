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



(* This file compares the lookup of a simple in terms in two environments.

   [Typing_env.type_simple_in_term_exn] (FlambdaTypingEnv.v) can choose an
   alias listed for the canonical element of the simple: the earliest at one
   name mode, the first in the list on a tie. Every name of a class of equal
   simples except its canonical element is demoted to that element.
   [same_observations_on] (FlambdaTypingEnvObservationsSpec.v) compares
   two such lists by the name mode, if any, that each gives a name.

   The file states one law, and three pairs of environments with the
   same observations in which the lookup answers differently.
   - [type_simple_in_term_exn_same_observations_statement]: the lookup answers
     the same in two environments with the same observations at the names, if
     any, of the simple, of its canonical element in the first, and of the
     aliases listed there for it. It assumes [canonical_elements_earliest] and
     [typing_env_invariant] of the first, and [symbols_recorded] of the second.
   - [tie_same_observations_statement] and
     [tie_type_simple_in_term_differs_statement]: two variables have one
     binding time.
   - [invariant_tie_refutes_statement]: two symbols are aliases, in
     environments that have [typing_env_invariant].
   - [symbol_entry_premise_needed_statement]: the entry of a symbol
     has the normal name mode in one environment and not in the other.

   The README.md of middle_end/flambda2/rocq/ explains the term statement. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaBindingTime FlambdaCodeAgeRelation FlambdaEnvAliases
  FlambdaEnvAliasesSpec FlambdaTypingEnv FlambdaTypingEnvInvariantSpec
  FlambdaTypingEnvObservationsSpec.
Import ListNotations.

(* ======================================================================== *)
(* The law                                                                  *)
(* ======================================================================== *)

(* Lookup agrees under the stated observations and [canonical_elements_earliest]
   of [t1] (FlambdaEnvAliasesSpec.v), assuming also [typing_env_invariant] of
   [t1] and [symbols_recorded] of [t2] (FlambdaTypingEnvInvariantSpec.v). *)
Definition type_simple_in_term_exn_same_observations_statement : Prop :=
  ∀ (P : name -> Prop) (t1 t2 : Typing_env.t)
    (min_name_mode : option Name_mode.t) (s : simple),
    same_observations_on P t1 t2 ->
    typing_env_invariant t1 ->
    canonical_elements_earliest (Typing_env.binding_time_resolver t1)
      (Typing_env.names_to_types t1) (Typing_env.aliases t1) ->
    symbols_recorded t2 ->
    (∀ n : name, name_of_simple s = Some n -> P n) ->
    (∀ n : name,
       name_of_simple (canonical_element_of (Typing_env.aliases t1) s)
       = Some n ->
       P n) ->
    (∀ n : name,
       listed_alias (Typing_env.aliases t1)
         (canonical_element_of (Typing_env.aliases t1) s) n ->
       P n) ->
    Typing_env.type_simple_in_term_exn t1 min_name_mode s
    = Typing_env.type_simple_in_term_exn t2 min_name_mode s.

(* ======================================================================== *)
(* Two aliases with one binding time                                        *)
(* ======================================================================== *)

(* The variables 2 and 3 have one binding time and are demoted to the
   variable 1, whose binding time is before [Typing_env.min_binding_time].
   [order] is the list of the aliases of the variable 1. *)
Definition tie_env (order : Aliases.Aliases_of_canonical_element.t)
    : Typing_env.t :=
  {| Typing_env.defined_symbols := [];
     Typing_env.code_age_relation := Code_age_relation.empty;
     Typing_env.prev_levels := [];
     Typing_env.current_level :=
       Typing_env.One_level.create 1%Z Typing_env_level.empty;
     Typing_env.just_after_level :=
       {| Cached_level.names_to_types :=
            [(Name_var 1%positive,
              (unknown Value,
               Binding_time.With_name_mode.create 3%Z Name_mode.Normal));
             (Name_var 2%positive,
              (alias_type_of Value (Var 1%positive),
               Binding_time.With_name_mode.create 5%Z Name_mode.Normal));
             (Name_var 3%positive,
              (alias_type_of Value (Var 1%positive),
               Binding_time.With_name_mode.create 5%Z Name_mode.Normal))];
          Cached_level.aliases :=
            Aliases.make
              [(Name_var 2%positive, Var 1%positive);
               (Name_var 3%positive, Var 1%positive)]
              [(Name_var 1%positive, order)] [] |};
     Typing_env.next_binding_time := 6%Z;
     Typing_env.min_binding_time := 4%Z;
     Typing_env.is_bottom := false |}.

Definition order_2_3 : Aliases.Aliases_of_canonical_element.t :=
  [(Name_var 2%positive, Name_mode.Normal);
   (Name_var 3%positive, Name_mode.Normal)].

Definition order_3_2 : Aliases.Aliases_of_canonical_element.t :=
  [(Name_var 3%positive, Name_mode.Normal);
   (Name_var 2%positive, Name_mode.Normal)].

(* The two environments differ only in the order of the aliases listed
   for the variable 1, and have the same observations. *)
Definition tie_same_observations_statement : Prop :=
  same_observations (tie_env order_2_3) (tie_env order_3_2).

(* For the variable 2 at the normal name mode, the lookup chooses the
   alias that is first in the list. *)
Definition tie_type_simple_in_term_differs_statement : Prop :=
  Typing_env.type_simple_in_term_exn (tie_env order_2_3)
    (Some Name_mode.normal) (Var 2%positive)
  = Some (Some (alias_type_of Value (Var 2%positive), Var 2%positive))
  ∧ Typing_env.type_simple_in_term_exn (tie_env order_3_2)
      (Some Name_mode.normal) (Var 2%positive)
    = Some (Some (alias_type_of Value (Var 3%positive), Var 3%positive)).

(* ======================================================================== *)
(* The invariant alone                                                      *)
(* ======================================================================== *)

(* The symbols 1 and 2 are defined and demoted to the variable 1, whose
   binding time is before [Typing_env.min_binding_time]. [order] is the
   list of the aliases of the variable 1. *)
Definition inv_tie_env (order : Aliases.Aliases_of_canonical_element.t)
    : Typing_env.t :=
  {| Typing_env.defined_symbols := [1%positive; 2%positive];
     Typing_env.code_age_relation := Code_age_relation.empty;
     Typing_env.prev_levels := [];
     Typing_env.current_level :=
       Typing_env.One_level.create 1%Z
         (Typing_env_level.create [(1%positive, Value)] [(3%Z, [1%positive])]
            []);
     Typing_env.just_after_level :=
       {| Cached_level.names_to_types :=
            [(Name_var 1%positive,
              (unknown Value,
               Binding_time.With_name_mode.create 3%Z Name_mode.Normal))];
          Cached_level.aliases :=
            Aliases.make
              [(Name_symbol 1%positive, Var 1%positive);
               (Name_symbol 2%positive, Var 1%positive)]
              [(Name_var 1%positive, order)] [] |};
     Typing_env.next_binding_time := 4%Z;
     Typing_env.min_binding_time := 4%Z;
     Typing_env.is_bottom := false |}.

Definition symbols_1_2 : Aliases.Aliases_of_canonical_element.t :=
  [(Name_symbol 1%positive, Name_mode.Normal);
   (Name_symbol 2%positive, Name_mode.Normal)].

Definition symbols_2_1 : Aliases.Aliases_of_canonical_element.t :=
  [(Name_symbol 2%positive, Name_mode.Normal);
   (Name_symbol 1%positive, Name_mode.Normal)].

(* Both environments have [typing_env_invariant] and the same
   observations. For the variable 1 at the normal name mode, the lookup
   chooses the symbol that is first in the list. *)
Definition invariant_tie_refutes_statement : Prop :=
  typing_env_invariant (inv_tie_env symbols_1_2)
  ∧ typing_env_invariant (inv_tie_env symbols_2_1)
  ∧ same_observations (inv_tie_env symbols_1_2) (inv_tie_env symbols_2_1)
  ∧ Typing_env.type_simple_in_term_exn (inv_tie_env symbols_1_2)
      (Some Name_mode.normal) (Var 1%positive)
    = Some (Some (alias_type_of Value (Symbol 1%positive), Symbol 1%positive))
  ∧ Typing_env.type_simple_in_term_exn (inv_tie_env symbols_2_1)
      (Some Name_mode.normal) (Var 1%positive)
    = Some (Some (alias_type_of Value (Symbol 2%positive), Symbol 2%positive)).

(* ======================================================================== *)
(* The entry of a symbol                                                    *)
(* ======================================================================== *)

(* The symbol 1 is defined, and its entry has the name mode
   [mode]. *)
Definition symbol_mode_env (mode : Name_mode.t) : Typing_env.t :=
  {| Typing_env.defined_symbols := [1%positive];
     Typing_env.code_age_relation := Code_age_relation.empty;
     Typing_env.prev_levels := [];
     Typing_env.current_level :=
       Typing_env.One_level.create_empty (Scope.next Scope.initial);
     Typing_env.just_after_level :=
       {| Cached_level.names_to_types :=
            [(Name_symbol 1%positive,
              (unknown Value,
               Binding_time.With_name_mode.create Binding_time.symbols mode))];
          Cached_level.aliases := Aliases.empty |};
     Typing_env.next_binding_time := Binding_time.earliest_var;
     Typing_env.min_binding_time := Binding_time.earliest_var;
     Typing_env.is_bottom := false |}.

(* The two environments have the same observations. For the symbol 1
   at the normal name mode, the lookup chooses the symbol in the first
   and answers [Some None] in the second. *)
Definition symbol_entry_premise_needed_statement : Prop :=
  same_observations (symbol_mode_env Name_mode.Normal)
    (symbol_mode_env Name_mode.Phantom)
  ∧ Typing_env.type_simple_in_term_exn (symbol_mode_env Name_mode.Normal)
      (Some Name_mode.normal) (Symbol 1%positive)
    = Some (Some (alias_type_of Value (Symbol 1%positive), Symbol 1%positive))
  ∧ Typing_env.type_simple_in_term_exn (symbol_mode_env Name_mode.Phantom)
      (Some Name_mode.normal) (Symbol 1%positive)
    = Some None.
