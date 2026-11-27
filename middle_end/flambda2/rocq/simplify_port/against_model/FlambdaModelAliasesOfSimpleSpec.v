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


(* CR mshinwell: the definitions alias_name_mode_at_least and
   aliases_of_simple write out, in the model's operations, the
   function aliases_of_simple of
   middle_end/flambda2/types/env/typing_env.ml (1034-1043; Git blob
   ce7f7761fa8979c61e38a23991a455cb51adfd87), a file under the
   compiler's licence (LGPL-2.1 with the special exception on linking,
   the file LICENSE at the root of this repository). The remainder is
   written for these proofs: the statements and the comments. The head
   above is the MIT head of this folder. For this mixed file, which
   notice should it carry: the donor's head, this one, or both with
   separately scoped notices? The place of the two definitions in the
   model is types/env/FlambdaTypingEnv.v, which has the donor's head. *)

(* [Typing_env.aliases_of_simple]: the aliases of a [Simple] that have
   a name mode at least a given one; and, at the normal name mode, for
   a [Simple] that may occur in terms where it is a variable, and in
   every state that satisfies the environment, that each of them has
   the value of the [Simple]. Two definitions and a lemma of the model.

   THIS FILE NAMES THE MODEL ONLY. It names no file of Simplify in
   Rocq. It is in this folder, with a question open at its head (the
   comment above). The two definitions are functions of the typing
   environment: their place in the model is the module [Typing_env]
   of types/env/FlambdaTypingEnv.v (whose head lists
   [aliases_of_simple] among the functions that are left out), and the
   place of the statements is beside types/env/FlambdaTypingEnvSpec.v.
   Their owner is the owner of those files.

   This file is to be reviewed: the two definitions and the three
   statements.

   What the compiler does. [Typing_env.aliases_of_simple]
   (middle_end/flambda2/types/env/typing_env.ml) takes the set that
   [Aliases.get_aliases] answers for the [Simple] and keeps the aliases
   whose name mode in the environment is at least [min_name_mode].
   Simplify asks it at the normal name mode
   (middle_end/flambda2/simplify/simplify_switch_expr.ml,
   [find_all_aliases]), for an argument of an arm of a [Switch] that is
   a symbol or a constant that is not poison: where the arms all go to
   one continuation, it looks for a [Simple] that the sets of all the
   arms have.

   The definitions.
   - [alias_name_mode_at_least]: the test of the compiler's function
     on one alias. [None] is the compiler's fatal error: the alias is a
     variable that the environment does not bind
     ([Typing_env.binding_time_and_mode_of_simple]). The model has one
     compilation unit: the compiler does not look up a variable of
     another unit, and gives it the name mode [In_types].
   - [aliases_of_simple]: the set of [Aliases.get_aliases], filtered by
     that test ([Aliases.Alias_set.filter]). It is [None] where the
     test has no answer for a name of the set. The name mode that is
     tested is the one that [Typing_env.binding_time_and_mode_of_simple]
     answers. For a constant and for a symbol it is the normal one. For
     a variable it is the name mode that the environment has for it
     where its binding time is before [Binding_time.earliest_var] or
     is the least binding time of the environment
     ([Typing_env.min_binding_time]) or later, and [In_types]
     otherwise: a variable bound before the least binding time is out
     of scope ([Binding_time.With_name_mode.scoped_name_mode]).

   What is here.
   - [aliases_of_simple_has_statement]: what the set has: the aliases
     of the [Simple] ([Aliases.get_aliases]) that pass the test.
   - [aliases_of_simple_in_scope_statement]: at the normal name mode, a
     variable of the set may occur in terms ([in_scope_in_terms]).
   - [aliases_of_simple_same_value_statement]: at the normal name mode,
     and where the [Simple] asked about is a symbol, a constant, or a
     variable that may occur in terms, every [Simple] of the set has
     the value of the [Simple] asked about, in every state that
     satisfies the environment ([env_satisfies]).

   Why the third has its first premise. It asks that the [Simple]
   asked about, where it is a variable, may occur in terms. It asks
   nothing of a symbol or of a constant. A state satisfies the
   environment through a valuation that agrees with the machine on the
   variables that may occur in terms only: the machine need not bind
   another variable, or may bind it to any value. So without the
   premise the statement would say that no state satisfies an
   environment in which a variable that may not occur in terms has an
   alias at the normal name mode.

   How it stands to the statements of the model.
   [FlambdaEnvAliasesSpec.respected_aliases_statement] says that every
   [Simple] of the set of [Aliases.get_aliases] has the value of the
   element, under variables that respect the aliases. This file takes
   that to the variables of the machine.
   [FlambdaTypingEnvSpec.type_simple_in_term_canonical_statement] says
   the same, of the same states, of the canonical element that the
   environment answers for a [Simple] of a term.
   [FlambdaEnvAliasesSetSpec.filter_has_statement] says what a filtered
   set has. The first premise of the third statement, and what the
   second says of a [Simple] of the set, are the model's
   [simple_in_terms] (simplify/FlambdaSimplifyProjectionsSpec.v),
   written out: the place of this file in the model is with the files
   of the environment, and that file imports some of them.
   [FlambdaSimplifyProjectionsSpec.canonical_simple_in_terms_statement]
   says of the canonical element at the normal name mode what the
   second says of every [Simple] of the set.

   Nothing is assumed beyond what the statements say. The states of
   the third satisfy the environment ([env_satisfies]), where nothing
   is asked of the type of a name that holds poison: aliases are exact,
   poison included (decision D26). So it holds of the states that
   satisfy the environment strictly
   ([FlambdaTypingEnvSpec.env_satisfies_strictly_env_satisfies_statement]).
   The aliases are not asked to be consistent, and the environment is
   not asked to be well formed.

   Not here: that the [Simple] asked about is in the set (the set of
   [Aliases.get_aliases] has it where the aliases are consistent:
   [FlambdaEnvAliasesSpec.get_aliases_statement]); that a symbol of the
   set is defined; what Simplify does with an argument that is a
   constant that is poison, for which [find_all_aliases] does not call
   the function (the definitions and the statements make no exception
   of such a constant: aliases are exact, poison included); which
   [Simple] of the set Simplify takes; the intersection of the sets of
   several environments ([Aliases.Alias_set.inter],
   FlambdaEnvAliasesSetSpec.v); the compiler's
   [compute_joined_aliases].

   The proofs are in FlambdaModelAliasesOfSimpleProofs.v, which needs
   no review. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaMapSpec
  FlambdaSemanticsSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar FlambdaBindingTime
  FlambdaEnvAliases FlambdaEnvAliasesSpec FlambdaTypingEnv
  FlambdaTypingEnvSpec.
Import ListNotations.

Local Open Scope Z_scope.

(* The test of [Typing_env.aliases_of_simple] on one alias: its name
   mode in the environment is at least [min_name_mode]. [None] is the
   compiler's fatal error, on a variable that is not bound. *)
Definition alias_name_mode_at_least (tenv : Typing_env.t)
    (min_name_mode : Name_mode.t) (alias : simple) : option bool :=
  match Typing_env.binding_time_and_mode_of_simple tenv alias with
  | None => None
  | Some binding_time_and_mode =>
    Some
      match
        Name_mode.compare_partial_order
          (Binding_time.With_name_mode.name_mode binding_time_and_mode)
          min_name_mode
      with
      | None => false
      | Some c => 0 <=? c
      end
  end.

(* [Typing_env.aliases_of_simple]: the aliases of a [Simple] whose name
   mode is at least [min_name_mode]. *)
Definition aliases_of_simple (tenv : Typing_env.t)
    (min_name_mode : Name_mode.t) (simple : simple)
    : option Aliases.Alias_set.t :=
  let aliases := Aliases.get_aliases (Typing_env.aliases tenv) simple in
  let test (alias : FlambdaModel.simple) : option bool :=
    alias_name_mode_at_least tenv min_name_mode alias
  in
  if
    forallb
      (fun name =>
         match test (simple_of_name name) with
         | Some _ => true
         | None => false
         end)
      (Aliases.Alias_set.set_names aliases)
  then
    Some
      (Aliases.Alias_set.filter aliases
         (fun alias =>
            match test alias with
            | Some passes => passes
            | None => false
            end))
  else None.

(* What the set has: the aliases of the [Simple] that pass the test. *)
Definition aliases_of_simple_has_statement : Prop :=
  ∀ (tenv : Typing_env.t) (min_name_mode : Name_mode.t) (s a : simple)
    (set : Aliases.Alias_set.t),
    aliases_of_simple tenv min_name_mode s = Some set ->
    (alias_set_has set a
     <-> alias_set_has (Aliases.get_aliases (Typing_env.aliases tenv) s) a
         ∧ alias_name_mode_at_least tenv min_name_mode a = Some true).

(* At the normal name mode, a variable of the set may occur in terms. *)
Definition aliases_of_simple_in_scope_statement : Prop :=
  ∀ (tenv : Typing_env.t) (s : simple) (set : Aliases.Alias_set.t)
    (x : variable),
    aliases_of_simple tenv Name_mode.normal s = Some set ->
    alias_set_has set (Var x) ->
    in_scope_in_terms tenv x.

(* At the normal name mode, and of a [Simple] that may occur in terms
   where it is a variable: every [Simple] of the set has its value, in
   every state that satisfies the environment. *)
Definition aliases_of_simple_same_value_statement : Prop :=
  ∀ (tenv : Typing_env.t) (s a : simple) (set : Aliases.Alias_set.t),
    (∀ x : variable, s = Var x -> in_scope_in_terms tenv x) ->
    aliases_of_simple tenv Name_mode.normal s = Some set ->
    alias_set_has set a ->
    ∀ (statics : static_env) (vars : env),
      env_satisfies tenv statics vars ->
      eval_simple vars a = eval_simple vars s.
