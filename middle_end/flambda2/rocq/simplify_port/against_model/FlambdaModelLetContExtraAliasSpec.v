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

(* THE ORIGIN OF THIS FILE. [starts_before_definition_statement] is a
   statement of the model, said of a start of the judgements:
   [add_variable_definition_satisfied_inv_statement] of
   FlambdaTypingEnvOperationsSpec.v (its lines 164 to 171, in
   types/env/, a file of this project that has the same notice).
   [starts_before_alias_statement] is in the same way after
   FlambdaEnvAliasesSpec.add_respected_before_statement (its lines 962
   to 975, in types/aliases/) and
   FlambdaTypingEnvOperationsSpec.add_alias_frame_statement (its lines
   308 to 329). [rebuilt_under_from_starts_statement] is of the kind
   of [rebuilt_under_stronger_statement] in FlambdaModelExitsSpec.v, a
   file of the same writer; the other statements are written after
   none. No file of the compiler was read for this file. *)

(* A JUDGEMENT OF THE WAY UP UNDER AN ENVIRONMENT IS ONE UNDER AN
   ENVIRONMENT THAT SAYS MORE: a variable defined that was not bound,
   or two canonical elements made aliases. Lemmas of the model, stated
   with the conditions of FlambdaModelExitsSpec.v, which this file
   requires; nothing of that file changes.

   This file names the model only. It is to be reviewed: the
   statements. It defines nothing.

   WHAT IT IS FOR. The rule of a [Let] added around a rebuilt handler
   (FlambdaModelLetAddedSpec.let_added_rebuilt_statement) asks that
   the [Simple] of the [Let] is evaluated as its variable from every
   start under the environment of the handler. An environment pays
   that where it answers one of the two as the canonical element of
   the other for a term
   (FlambdaTypingEnvRefinementSpec.canonical_in_terms: the [Simple]
   may occur in terms, and the environment answers its canonical
   element; then [simple_as_canonical_statement] of
   FlambdaModelExitsSpec.v, with [simple_as_turned_statement] where
   the variable of the [Let], and not its [Simple], is the canonical
   element, and with [simple_as_both_statement] where a third is the
   canonical element of the two). That the aliases of the environment
   hold the two in one class is less than that, and is not what the
   rule is paid with. BUT, BY A READING OF SIMPLIFY'S TEXT THAT THIS
   FILE DOES NOT CHECK (the writer of this file read no line of the
   compiler and no Rocq text of Simplify), Simplify has simplified
   the handler under an environment that does not know the alias: the
   parameter is there with the type that the join gave it; the alias
   is found afterwards, and the [Let] is put around the handler as it
   was simplified. So who uses the rule has the handler rebuilt under
   one environment and needs it rebuilt under another, which defines
   the extra parameters and says the alias.
   [rebuilt_under_defined_statement] and
   [rebuilt_under_alias_statement] give that: the second environment
   has fewer starts.

   WHAT THE STATEMENTS SAY. A start under the environment with a
   variable defined, or with two canonical elements made aliases, is
   a start under the environment before, with the same variables of
   the machine and the same valuation
   ([starts_before_definition_statement],
   [starts_before_alias_statement]). A judgement of the way up under
   an environment is one under any environment each start of which is
   a start of the first, from the same variables of the machine
   ([rebuilt_under_from_starts_statement]). So it is one under the
   environment with the variable defined, and one under the
   environment with the alias. The answers are the same: they are
   said at the variables of the machine, which are the same.

   WHAT IS ASKED. Of the definition: the environment before is well
   formed and the variable was not bound in it, as the rule that
   defines a variable asks ([starts_defined_statement] of
   FlambdaModelExitsSpec.v). An extra parameter under a variable that
   the environment binds already has no definition to make, and this
   is not asked of it. Of the alias: the environment before is well
   formed, the two are canonical in it, and [Typing_env.add_alias]
   answers an environment. (The model's
   FlambdaEnvAliasesSpec.add_respected_before_statement asks that the
   aliases are consistent and that the two are canonical; the model's
   FlambdaTypingEnvRefinementSpec.v says, at
   [add_alias_env_satisfies_strictly_statement], that the compiler
   gives [Typing_env.add_alias] two canonical elements.) Of the
   properties of the valuations: the one of the environment that says
   more gives the one of the environment before, at the same
   valuation.

   WHICH OF THE TWO IS THE OLDER IS NOT ASKED. The statements ask the
   same of the two elements; which of them stays canonical is what
   [Typing_env.add_alias] answers. (In the two instances it is the
   one that the environment defined first. By the same reading of
   Simplify's text, the [Simple] of the added [Let] is bound before
   its variable.) WHERE ONE OF THE TWO IS NOT CANONICAL in the
   environment before (by that reading, the join may have given the
   parameter a type that is an alias of an older name), the statements
   are for the canonical elements of the two, whatever they are;
   where the environment answered then answers one canonical element
   for both, for a term, [simple_as_both_statement] gives the premise
   of the [Let]. (That it answers so for both is owed by who uses
   the statements: nothing here gives the two lookups.) Where the two
   have one canonical element already, there is no alias to make. NO
   INSTANCE HERE IS OF EITHER: in the two instances both are
   canonical before.

   WHAT IS NOT HERE. That an entry into the handler starts a run under
   the environment that says the alias: that is owed where the entries
   are shown ([exits_admit_masked] of
   FlambdaModelLetContExtraMaskedSpec.v), and it is there that every
   application of the continuation has to give the two one value
   (FlambdaModelExitsProofs.starts_aliased makes the start from that).
   The way down. An environment that says the alias by a type (the
   model's [Typing_env.replace_equation] with the type of an alias):
   [Typing_env.add_alias] changes the aliases only, and the name keeps
   the type that it had. WHETHER SIMPLIFY SAYS THE ALIAS, at that
   place, by [Typing_env.add_alias], by a type, or not at all, IS NOT
   CHECKED HERE: who uses these statements of Simplify has to show
   the environment. A statement about Simplify.

   The proofs are in FlambdaModelLetContExtraAliasProofs.v, which
   needs no review. FlambdaModelLetContExtraAliasInstances.v has two
   instances, in which all the premises of the rule of a
   [Let_cont] hold together with the alias said by the environment of
   the handler.

   WHICH JOIN AND WHICH MEET are meant in this file: README.md of this
   folder, at those words. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaMapSpec FlambdaValueSpec FlambdaHeapSpec FlambdaSemanticsSpec
  FlambdaExitWorldSpec FlambdaRunUnderSpec FlambdaWellFormedSpec
  FlambdaRangeSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaBindingTime FlambdaEnvAliasesSpec FlambdaTypingEnv
  FlambdaTypingEnvSpec FlambdaTypingEnvInvariantSpec.
From SimplifyPortAgainstModel Require Import FlambdaModelParamsDroppedSpec
  FlambdaModelTagsSpec FlambdaModelExitsSpec.
Import ListNotations.

(* ======================================================================== *)
(* Two [Simple]s that are evaluated alike                                   *)
(* ======================================================================== *)

(* [simple_as] says that two [Simple]s are evaluated alike from every
   start, to one value or neither to a value: it may be read either
   way round. *)
Definition simple_as_turned_statement : Prop :=
  ∀ (good : Typing_env.t -> static_env -> env -> Prop) (tenv : Typing_env.t)
    (s s' : simple),
    simple_as good tenv s s' -> simple_as good tenv s' s.

(* Two [Simple]s that are each evaluated as a third are evaluated
   alike: so are two for which the environment answers one canonical
   element. *)
Definition simple_as_both_statement : Prop :=
  ∀ (good : Typing_env.t -> static_env -> env -> Prop) (tenv : Typing_env.t)
    (s s' c : simple),
    simple_as good tenv s c ->
    simple_as good tenv s' c ->
    simple_as good tenv s s'.

(* ======================================================================== *)
(* A start under an environment that says more                              *)
(* ======================================================================== *)

(* A start under the environment with a variable defined, which was
   not bound, is a start under the environment before: the same
   variables of the machine, the same valuation. *)
Definition starts_before_definition_statement : Prop :=
  ∀ (good good' : Typing_env.t -> static_env -> env -> Prop)
    (tenv : Typing_env.t) (statics : static_env) (vars valuation : env)
    (x : variable) (kind : flambda_kind),
    typing_env_well_formed tenv = true ->
    Typing_env.mem None tenv (Name_var x) = false ->
    (good' (Typing_env.add_variable_definition tenv x kind Name_mode.normal)
       statics valuation ->
     good tenv statics valuation) ->
    starts good'
      (Typing_env.add_variable_definition tenv x kind Name_mode.normal)
      statics vars valuation ->
    starts good tenv statics vars valuation.

(* A start under the environment in which two canonical elements have
   been made aliases is a start under the environment before: the
   same variables of the machine, the same valuation. *)
Definition starts_before_alias_statement : Prop :=
  ∀ (good good' : Typing_env.t -> static_env -> env -> Prop)
    (tenv : Typing_env.t) (statics : static_env) (vars valuation : env)
    (c1 c2 : simple) (result : Typing_env.add_alias_result),
    typing_env_well_formed tenv = true ->
    is_canonical (Typing_env.aliases tenv) c1 ->
    is_canonical (Typing_env.aliases tenv) c2 ->
    Typing_env.add_alias tenv c1 c2 = Some (Ok result) ->
    (good' (Typing_env.add_alias_result_t result) statics valuation ->
     good tenv statics valuation) ->
    starts good' (Typing_env.add_alias_result_t result) statics vars valuation
    ->
    starts good tenv statics vars valuation.

(* ======================================================================== *)
(* The way up under an environment that says more                           *)
(* ======================================================================== *)

(* A JUDGEMENT UNDER AN ENVIRONMENT IS ONE UNDER EVERY ENVIRONMENT
   WHOSE STARTS ARE STARTS OF IT, from the same variables of the
   machine (the valuation may be another): it is about fewer starts.
   The answers are said at the variables of the machine and are the
   same. *)
Definition rebuilt_under_from_starts_statement : Prop :=
  ∀ (good good' : Typing_env.t -> static_env -> env -> Prop)
    (tenv tenv' : Typing_env.t) (after : answers) (e e' : expr),
    (∀ (statics : static_env) (vars valuation : env),
      starts good' tenv' statics vars valuation ->
      ∃ valuation0 : env, starts good tenv statics vars valuation0) ->
    rebuilt_under good tenv after e e' ->
    rebuilt_under good' tenv' after e e'.

(* So it is one under the environment with a variable defined that
   was not bound... *)
Definition rebuilt_under_defined_statement : Prop :=
  ∀ (good good' : Typing_env.t -> static_env -> env -> Prop)
    (tenv : Typing_env.t) (after : answers) (x : variable)
    (kind : flambda_kind) (e e' : expr),
    typing_env_well_formed tenv = true ->
    Typing_env.mem None tenv (Name_var x) = false ->
    (∀ (statics : static_env) (valuation : env),
      good' (Typing_env.add_variable_definition tenv x kind Name_mode.normal)
        statics valuation ->
      good tenv statics valuation) ->
    rebuilt_under good tenv after e e' ->
    rebuilt_under good'
      (Typing_env.add_variable_definition tenv x kind Name_mode.normal) after
      e e'.

(* ... and one under the environment in which two canonical elements
   have been made aliases: A TERM REBUILT UNDER AN ENVIRONMENT THAT
   DOES NOT KNOW AN ALIAS IS REBUILT UNDER THE ENVIRONMENT THAT SAYS
   IT. *)
Definition rebuilt_under_alias_statement : Prop :=
  ∀ (good good' : Typing_env.t -> static_env -> env -> Prop)
    (tenv : Typing_env.t) (after : answers) (c1 c2 : simple)
    (result : Typing_env.add_alias_result) (e e' : expr),
    typing_env_well_formed tenv = true ->
    is_canonical (Typing_env.aliases tenv) c1 ->
    is_canonical (Typing_env.aliases tenv) c2 ->
    Typing_env.add_alias tenv c1 c2 = Some (Ok result) ->
    (∀ (statics : static_env) (valuation : env),
      good' (Typing_env.add_alias_result_t result) statics valuation ->
      good tenv statics valuation) ->
    rebuilt_under good tenv after e e' ->
    rebuilt_under good' (Typing_env.add_alias_result_t result) after e e'.
