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



(* This file describes the equation that makes a block variable a symbol alias.

   When Simplify lifts an immutable block to a new symbol, it gives the
   symbol the block type of the variable bound to the block, then gives the
   variable the alias type of the symbol. [Flambda2_types.add_equation]
   (FlambdaMeet.v) adds an equation to a typing environment, with
   [Meet.meet_expanded_head join choices fuel] as the meet.

   To make the variable an alias, [Flambda2_types.add_equation] meets the
   type of the variable with that of the symbol, here both
   [block_of_symbols tag symbols]. With fuel that is not zero this meet
   calls the join once, for the one tag of the block. The environment for
   that tag is one scope further in and has no new bindings. If the join
   answers [None], so does [Flambda2_types.add_equation]. The statements
   assume [join_of_nothing join] (FlambdaMeetDepthSpec.v), so the join
   succeeds without changing the typing environment. The meet answers
   [Both_inputs]: its result equals either input. The symbol keeps its
   block type.

   The premise that the variable has the block type holds after the
   equation of [add_equation_immutable_block_of_new_variable_statement]
   (FlambdaMeetEnvEquationOfNewVariableSpec.v), by
   [find_after_equation_of_new_variable_statement]
   (FlambdaTypingEnvFindReplacedSpec.v). The proofs are in
   FlambdaMeetEnvAliasOfBlockProofs.v. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaBindingTime FlambdaEnvAliases FlambdaEnvAliasesSpec
  FlambdaTypingEnv FlambdaMeetGrammar FlambdaExpandHead FlambdaMeetEnv
  FlambdaMeet FlambdaMeetSpec FlambdaMeetDepthSpec.
Import ListNotations.

(* ======================================================================== *)
(* The type of a block of symbols                                           *)
(* ======================================================================== *)

(* The type of an immutable block of values on the heap, not unique, with
   the tag [tag], whose fields have the alias types of [symbols] in order. *)
Definition block_of_symbols (tag : Z) (symbols : list symbol)
    : flambda_type :=
  immutable_block false tag (Scannable Value_only) Alloc_mode.Heap
    (map (fun s : symbol => alias_type_of Value (Symbol s)) symbols).

(* ======================================================================== *)
(* The equation that makes the variable an alias of the symbol              *)
(* ======================================================================== *)

(* Suppose [Typing_env.add_alias] succeeds with [x] demoted and [m]
   canonical. The equation replaces the type of [x] in the resulting typing
   environment with the alias type of [m]. *)
(* CR-someday mshinwell: [Meet_env.add_equation]: the statements of this
   file do not give the environment of the meet that it answers. Its names
   to avoid are those of the environment that the join answers, and
   [join_of_nothing] does not fix them. *)
Definition add_equation_alias_of_block_statement : Prop :=
  ∀ (join : join_scoped_envs) (choices : meet_choices) (fuel : nat)
    (tenv : Typing_env.t) (x : variable) (m : symbol) (tag : Z)
    (symbols : list symbol) (result : Typing_env.add_alias_result),
    join_of_nothing join ->
    fuel <> 0%nat ->
    Typing_env.get_canonical_simple_ignoring_name_mode tenv (Var x) = Var x ->
    Typing_env.get_canonical_simple_ignoring_name_mode tenv (Symbol m)
    = Symbol m ->
    Typing_env.add_alias tenv (Var x) (Symbol m) = Some (Ok result) ->
    Typing_env.demoted_name result = Name_var x ->
    Typing_env.canonical_element result = Symbol m ->
    Typing_env.find tenv (Name_var x) (Some Value)
    = Some (block_of_symbols tag symbols) ->
    Typing_env.find tenv (Name_symbol m) (Some Value)
    = Some (block_of_symbols tag symbols) ->
    Flambda2_types.add_equation join choices fuel tenv (Name_var x)
      (alias_type_of Value (Symbol m))
    = Some
        (Typing_env.replace_equation (Typing_env.add_alias_result_t result)
           (Name_var x) (alias_type_of Value (Symbol m))).

(* For the same block types and canonical symbol, suppose the aliases do
   not mention [x]. Then [Typing_env.add_alias] succeeds with [x] demoted
   and [m] canonical, and the equation gives [x] the alias type of [m]. *)
Definition add_equation_alias_of_unmentioned_block_statement : Prop :=
  ∀ (join : join_scoped_envs) (choices : meet_choices) (fuel : nat)
    (tenv : Typing_env.t) (x : variable) (m : symbol) (tag : Z)
    (symbols : list symbol),
    join_of_nothing join ->
    fuel <> 0%nat ->
    ~ aliases_mention (Typing_env.aliases tenv) (Name_var x) ->
    Typing_env.get_canonical_simple_ignoring_name_mode tenv (Symbol m)
    = Symbol m ->
    Typing_env.find tenv (Name_var x) (Some Value)
    = Some (block_of_symbols tag symbols) ->
    Typing_env.find tenv (Name_symbol m) (Some Value)
    = Some (block_of_symbols tag symbols) ->
    ∃ result : Typing_env.add_alias_result,
      Typing_env.add_alias tenv (Var x) (Symbol m) = Some (Ok result)
      ∧ Typing_env.demoted_name result = Name_var x
      ∧ Typing_env.canonical_element result = Symbol m
      ∧ Flambda2_types.add_equation join choices fuel tenv (Name_var x)
          (alias_type_of Value (Symbol m))
        = Some
            (Typing_env.replace_equation
               (Typing_env.add_alias_result_t result) (Name_var x)
               (alias_type_of Value (Symbol m))).

(* ======================================================================== *)
(* The symbol defined, given the block type, and the variable its alias     *)
(* ======================================================================== *)

(* Suppose [m] is canonical and has no entry in the map from names to
   types, and the aliases do not mention [x]. After [m] is defined, the
   first equation gives it the block type of [x]; the second gives [x] the
   alias type of [m]. *)
Definition block_to_new_symbol_then_alias_statement : Prop :=
  ∀ (join : join_scoped_envs) (choices : meet_choices) (fuel : nat)
    (tenv : Typing_env.t) (x : variable) (m : symbol) (tag : Z)
    (symbols : list symbol),
    let defined := Typing_env.add_symbol_definition tenv m in
    let ty := block_of_symbols tag symbols in
    let typed := Typing_env.replace_equation defined (Name_symbol m) ty in
    join_of_nothing join ->
    fuel <> 0%nat ->
    Keyed.lookup name_eqb (Name_symbol m) (Typing_env.names_to_types tenv)
    = None ->
    Typing_env.get_canonical_simple_ignoring_name_mode tenv (Symbol m)
    = Symbol m ->
    ~ aliases_mention (Typing_env.aliases tenv) (Name_var x) ->
    Typing_env.find tenv (Name_var x) (Some Value) = Some ty ->
    Flambda2_types.add_equation join choices fuel defined (Name_symbol m) ty
    = Some typed
    ∧ (∃ result : Typing_env.add_alias_result,
        Typing_env.add_alias typed (Var x) (Symbol m) = Some (Ok result)
        ∧ Typing_env.demoted_name result = Name_var x
        ∧ Typing_env.canonical_element result = Symbol m
        ∧ Flambda2_types.add_equation join choices fuel typed (Name_var x)
            (alias_type_of Value (Symbol m))
          = Some
              (Typing_env.replace_equation
                 (Typing_env.add_alias_result_t result) (Name_var x)
                 (alias_type_of Value (Symbol m)))).
