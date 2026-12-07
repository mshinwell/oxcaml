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


(* Proofs of the statements of FlambdaEnvAliasesEarliestWellFormedSpec.v.
   Nothing here needs review.

   A constant or a symbol has the name mode [Normal] in the typing
   environment, in every scope, so where it is the canonical element of
   the simple, the canonical element may be used at every name mode and
   is the answer. In a structure whose maps agree, a symbol among the
   aliases of a variable has been demoted to it, so the variable would
   be earlier than the symbol, which it is not. So where the canonical
   element may not be used, it is a variable with no symbol among its
   candidates, and different binding times of the variables among them
   give that no two are equally early. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaContainerTypesSpec
  FlambdaSemanticsSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar FlambdaBindingTime
  FlambdaEnvAliases FlambdaEnvAliasesSpec FlambdaEnvAliasesProofs
  FlambdaEnvAliasesEarliestUniqueSpec FlambdaEnvAliasesEarliestUniqueProofs
  FlambdaEnvAliasesEarliestWellFormedSpec.
Import ListNotations.

(* A name of mode [Normal] may be used at every name mode. *)
Lemma normal_at_least (min_name_mode : Name_mode.t) :
  name_mode_at_least Name_mode.Normal min_name_mode.
Proof.
  apply name_mode_at_least_b_iff. destruct min_name_mode; reflexivity.
Qed.

(* Where the canonical element of [element] is a constant or a symbol,
   and the name mode given for a canonical [element] is the one
   computed, the name mode that [Aliases.get_canonical_element_exn]
   takes the canonical element to have is [Normal]. *)
Lemma canonical_constant_or_symbol_normal {A : Type}
    (binding_times_and_modes
      : Keyed.finite_map name (A * Binding_time.With_name_mode.t))
    (t : Aliases.t) (element : simple) (elt_name_mode : Name_mode.t)
    (min_binding_time : Binding_time.t) :
  given_mode_computed_if_canonical binding_times_and_modes t element
    elt_name_mode min_binding_time ->
  (∃ c : const, canonical_element_of t element = Const c)
  ∨ (∃ s : symbol, canonical_element_of t element = Symbol s) ->
  canonical_name_mode binding_times_and_modes t element elt_name_mode
    min_binding_time
  = Name_mode.Normal.
Proof.
  unfold given_mode_computed_if_canonical, is_canonical, canonical_name_mode,
    canonical_element_of.
  destruct (Aliases.canonical t element) as [ | canonical_element ]
    eqn:Hcanonical_of;
    intros Henvironment Hcanonical.
  - rewrite (Henvironment eq_refl).
    destruct Hcanonical as [[c ->] | [s ->]]; reflexivity.
  - destruct Hcanonical as [[c ->] | [s ->]]; reflexivity.
Qed.

(* Where the canonical element of [element] is a constant or a symbol,
   and the name mode given for a canonical [element] is the one
   computed, the canonical element may be used at every name mode. *)
Lemma canonical_constant_or_symbol_at_least {A : Type}
    (binding_times_and_modes
      : Keyed.finite_map name (A * Binding_time.With_name_mode.t))
    (t : Aliases.t) (element : simple)
    (elt_name_mode min_name_mode : Name_mode.t)
    (min_binding_time : Binding_time.t) :
  given_mode_computed_if_canonical binding_times_and_modes t element
    elt_name_mode min_binding_time ->
  (∃ c : const, canonical_element_of t element = Const c)
  ∨ (∃ s : symbol, canonical_element_of t element = Symbol s) ->
  name_mode_at_least
    (canonical_name_mode binding_times_and_modes t element elt_name_mode
       min_binding_time)
    min_name_mode.
Proof.
  intros Henvironment Hcanonical.
  rewrite (canonical_constant_or_symbol_normal binding_times_and_modes t
             element elt_name_mode min_binding_time Henvironment
             Hcanonical).
  apply normal_at_least.
Qed.

Theorem canonical_constant_or_symbol_answered :
  canonical_constant_or_symbol_answered_statement.
Proof.
  intros A binding_time_resolver binding_times_and_modes t element
    elt_name_mode min_name_mode min_binding_time Henvironment Hcanonical.
  exact (canonical_at_mode A binding_time_resolver binding_times_and_modes
           t element elt_name_mode min_name_mode min_binding_time
           (canonical_constant_or_symbol_at_least binding_times_and_modes t
              element elt_name_mode min_name_mode min_binding_time
              Henvironment Hcanonical)).
Qed.

Theorem no_symbol_candidate_of_variable :
  no_symbol_candidate_of_variable_statement.
Proof.
  intros A binding_time_resolver binding_times_and_modes t x
    min_binding_time order s [_ Hlisted] Hearliest [Hlookup _].
  assert (Hlisted_symbol : listed_alias t (Var x) (Name_symbol s)).
  { unfold listed_alias. apply mem_lookup. exists order. exact Hlookup. }
  apply (proj2 (Hlisted (Name_symbol s) (Var x))) in Hlisted_symbol.
  specialize (Hearliest (Name_symbol s) (Var x) Hlisted_symbol).
  (* A variable is not earlier than a symbol. *)
  cbv [Aliases.defined_earlier Aliases.name_defined_earlier name_of_simple
    simple_of_name name_eqb name_is_symbol orb andb negb] in Hearliest.
  discriminate Hearliest.
Qed.

Theorem no_two_equally_early_distinct_times :
  no_two_equally_early_distinct_times_statement.
Proof.
  intros A binding_time_resolver binding_times_and_modes t element
    elt_name_mode min_name_mode min_binding_time order Hconsistent
    Hearliest Henvironment Hnot_at_least Hvariables.
  refine (no_two_equally_early_by_times A binding_time_resolver
            binding_times_and_modes t (canonical_element_of t element)
            min_binding_time order _ Hvariables).
  intros s s' Hcandidate _. exfalso. revert Hcandidate.
  destruct (canonical_element_of t element) as [x | s0 | c] eqn:Hcanonical;
    intros Hcandidate.
  - exact (no_symbol_candidate_of_variable A binding_time_resolver
             binding_times_and_modes t x min_binding_time order s
             Hconsistent Hearliest Hcandidate).
  - apply Hnot_at_least.
    apply (canonical_constant_or_symbol_at_least binding_times_and_modes t
             element elt_name_mode min_name_mode min_binding_time
             Henvironment).
    right. exists s0. exact Hcanonical.
  - apply Hnot_at_least.
    apply (canonical_constant_or_symbol_at_least binding_times_and_modes t
             element elt_name_mode min_name_mode min_binding_time
             Henvironment).
    left. exists c. exact Hcanonical.
Qed.
