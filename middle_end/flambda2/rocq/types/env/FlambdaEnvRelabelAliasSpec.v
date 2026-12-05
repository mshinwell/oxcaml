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


(* The type of a simple in a term, and an alias added to a typing
   environment, under a renaming of symbols and code ids.

   FlambdaEnvRelabelSpec.v has the action of a renaming of symbols and
   code ids (FlambdaStaticNamesSpec.static_renaming) on a typing
   environment ([relabel_typing_env]), and
   FlambdaEnvAliasesRelabelAddSpec.v states that
   [Aliases.get_canonical_element_exn] and [Aliases.add] commute with
   the action on the structure of aliases. This file states that the
   function of [Typing_env] that gives the type of a simple in a term,
   and the two functions that add an alias, commute with the action.
   FlambdaEnvRenameSpec.v states the same laws of a renaming of
   variables ([type_simple_in_term_exn_equivariant_statement],
   [aliases_add_equivariant_statement],
   [add_alias_equivariant_statement]).

   What is stated, in this order, each with no premise on the
   environment.
   - [Typing_env.type_simple_in_term_exn] of the environment
     relabelled and a simple relabelled, with the same optional least
     name mode, answers [None] where
     [Typing_env.type_simple_in_term_exn] of the environment and the
     simple answers [None], [Some None] where that answers
     [Some None], and the type and the simple that it answers, each
     relabelled, where that answers a type and a simple.
   - [Typing_env.aliases_add] of the environment relabelled and two
     simples relabelled answers none where [Typing_env.aliases_add] of
     the environment and the two simples answers none, bottom where
     that answers bottom, and the result relabelled
     (FlambdaEnvAliasesRelabelAddSpec.relabel_add_result) where that
     answers a result.
   - [Typing_env.add_alias] of the environment relabelled and two
     simples relabelled answers none where [Typing_env.add_alias] of
     the environment and the two simples answers none, bottom where
     that answers bottom, unknown where that answers unknown, and the
     result relabelled ([relabel_add_alias_result]) where that answers
     a result.
   The proofs are in FlambdaEnvRelabelAliasProofs.v. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaMapSpec FlambdaSemanticsSpec FlambdaNominalSpec
  FlambdaStaticNamesSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaBindingTime FlambdaEnvAliases FlambdaEnvAliasesSpec
  FlambdaTypingEnv FlambdaTypeRenameSpec FlambdaTypeRelabelSpec
  FlambdaEnvAliasesRelabelSpec FlambdaEnvRelabelSpec
  FlambdaEnvAliasesRelabelAddSpec.
Import ListNotations.

(* ======================================================================== *)
(* The type of a simple in a term                                           *)
(* ======================================================================== *)

(* [Typing_env.type_simple_in_term_exn] of the environment relabelled
   and a simple relabelled, with the same optional least name mode: it
   answers [None] where [Typing_env.type_simple_in_term_exn] of the
   environment and the simple answers [None], [Some None] where that
   answers [Some None], and the type and the simple that it answers,
   each relabelled, where that answers a type and a simple. *)
Definition type_simple_in_term_exn_relabel_statement : Prop :=
  ∀ (r : static_renaming) (tenv : Typing_env.t)
    (min_name_mode : option Name_mode.t) (simple : simple),
    Typing_env.type_simple_in_term_exn (relabel_typing_env r tenv)
      min_name_mode (relabel_simple r simple)
    = option_map
        (option_map
           (fun typed =>
              (relabel_type r (fst typed), relabel_simple r (snd typed))))
        (Typing_env.type_simple_in_term_exn tenv min_name_mode simple).

(* ======================================================================== *)
(* An alias                                                                 *)
(* ======================================================================== *)

(* [Typing_env.aliases_add] of the environment relabelled and two
   simples relabelled answers none where [Typing_env.aliases_add] of
   the environment and the two simples answers none, bottom where that
   answers bottom, and the result relabelled where that answers a
   result. *)
Definition aliases_add_relabelled_statement : Prop :=
  ∀ (r : static_renaming) (tenv : Typing_env.t)
    (canonical_element1 canonical_element2 : simple),
    Typing_env.aliases_add (relabel_typing_env r tenv)
      (relabel_simple r canonical_element1)
      (relabel_simple r canonical_element2)
    = option_map (or_bottom_map (relabel_add_result r))
        (Typing_env.aliases_add tenv canonical_element1 canonical_element2).

(* The result of [Typing_env.add_alias], relabelled: the canonical
   element, the name that is demoted and the environment are each
   relabelled. *)
Definition relabel_add_alias_result (r : static_renaming)
    (result : Typing_env.add_alias_result) : Typing_env.add_alias_result :=
  {| Typing_env.canonical_element :=
       relabel_simple r (Typing_env.canonical_element result);
     Typing_env.demoted_name :=
       relabel_name r (Typing_env.demoted_name result);
     Typing_env.add_alias_result_t :=
       relabel_typing_env r (Typing_env.add_alias_result_t result) |}.

(* [Typing_env.add_alias] of the environment relabelled and two
   simples relabelled answers none where [Typing_env.add_alias] of the
   environment and the two simples answers none, bottom where that
   answers bottom, unknown where that answers unknown, and the result
   relabelled where that answers a result. *)
Definition add_alias_relabelled_statement : Prop :=
  ∀ (r : static_renaming) (tenv : Typing_env.t)
    (canonical_element1 canonical_element2 : simple),
    Typing_env.add_alias (relabel_typing_env r tenv)
      (relabel_simple r canonical_element1)
      (relabel_simple r canonical_element2)
    = option_map (or_unknown_or_bottom_map (relabel_add_alias_result r))
        (Typing_env.add_alias tenv canonical_element1 canonical_element2).
