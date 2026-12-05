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



(* This file describes the typing environment after an equation makes
   a variable an alias of a symbol, where the variable and the symbol
   have one type before the equation: a block type whose fields are
   alias types of symbols.

   When Simplify lifts an immutable block to a new symbol, it defines
   the symbol, gives it the block type of the variable that is bound
   to the block, and then gives the variable the alias type of the
   symbol. [Flambda2_types.add_equation] (FlambdaMeet.v) is the
   model's text of the function that adds an equation to a typing
   environment, with [Meet.meet_expanded_head join choices fuel] for
   the meet.

   [block_of_symbols tag symbols] is [immutable_block]
   (FlambdaTypeGrammar.v) of the uniqueness flag [false], the tag
   [tag], the shape [Scannable Value_only] and the allocation mode
   [Alloc_mode.Heap]; for each [s] of [symbols], in the order of the
   list, the type of the field is [alias_type_of Value (Symbol s)].

   To make the variable an alias, [Flambda2_types.add_equation] meets
   the type that the variable has before the equation with the type
   of the symbol. Here both are [block_of_symbols tag symbols]. The
   meet of this type with itself calls the join once, for the one tag
   of the row of blocks, on one typing environment to which nothing
   is added. If the join answers [None] on that call,
   [Flambda2_types.add_equation] answers [None]. So the statements
   have a premise on the join, which the statements of
   FlambdaMeetEnvAliasStepSpec.v do not have: [join_of_nothing join]
   (FlambdaMeetDepthSpec.v). A join with that property answers, on
   that call, an environment with the typing environment that it is
   given. The meet then answers that its result is both inputs, with
   the typing environment that the meet is given, and the symbol
   keeps its block type. The statements are for all choices of the
   meet and for every fuel that is not zero.

   The statements give the typing environment that
   [Flambda2_types.add_equation] answers. They do not give the
   environment of the meet that [Meet_env.add_equation] answers: its
   names to avoid are those of the environment that the join
   answers, and [join_of_nothing] does not fix them.

   - [add_equation_alias_of_block_statement]: the canonical elements
     of the variable and of the symbol in the environment, with the
     name mode ignored, are the variable and the symbol. In that
     environment [Typing_env.find] answers the block type for both,
     and [Typing_env.add_alias] answers [Some (Ok result)] with the
     variable as the name demoted and the symbol as the canonical
     element. Let [E] be [Typing_env.replace_equation] of the typing
     environment of [result], of the variable and of the alias type
     of the symbol. Then [Flambda2_types.add_equation] answers
     [Some E].
   - [add_equation_alias_of_unmentioned_block_statement] keeps the
     two premises on [Typing_env.find] and the premise on the
     canonical element of the symbol. In the place of the premise on
     the canonical element of the variable and of the premises on
     [Typing_env.add_alias], it has the premise that the aliases do
     not mention the variable ([aliases_mention],
     FlambdaEnvAliasesSpec.v). It concludes that such a [result]
     exists, with the same answer of [Flambda2_types.add_equation].
   - [block_to_new_symbol_then_alias_statement] is of the two
     equations one after the other. In the environment at the start,
     [Typing_env.find] answers the block type for the variable, the
     aliases do not mention the variable, the symbol has no entry in
     the map from names to types, and the canonical element of the
     symbol, with the name mode ignored, is the symbol. The symbol is
     defined; the first equation gives it the block type
     (FlambdaMeetEnvEquationOfNewSymbolSpec.v); in the environment
     that it answers, the second equation gives the variable the
     alias type of the symbol, with the answer described above.

   The premise on the type of the variable holds in the environment
   that the equation of FlambdaMeetEnvEquationOfNewVariableSpec.v
   answers: FlambdaTypingEnvFindReplacedSpec.v states that
   [Typing_env.find] answers a type for a variable that is defined
   and whose type is then replaced by that type.

   The proofs are in FlambdaMeetEnvAliasOfBlockProofs.v. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaMapSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaBindingTime FlambdaEnvAliases FlambdaEnvAliasesSpec
  FlambdaTypingEnv FlambdaMeetGrammar FlambdaExpandHead FlambdaMeetEnv
  FlambdaMeet FlambdaMeetSpec FlambdaMeetDepthSpec.
Import ListNotations.

(* ======================================================================== *)
(* The type of a block of symbols                                           *)
(* ======================================================================== *)

(* [block_of_symbols tag symbols] is [immutable_block] of the
   uniqueness flag [false], the tag [tag], the shape
   [Scannable Value_only] and the allocation mode [Alloc_mode.Heap];
   for each [s] of [symbols], in the order of the list, the type of
   the field is [alias_type_of Value (Symbol s)]. *)
Definition block_of_symbols (tag : Z) (symbols : list symbol)
    : flambda_type :=
  immutable_block false tag (Scannable Value_only) Alloc_mode.Heap
    (map (fun s : symbol => alias_type_of Value (Symbol s)) symbols).

(* ======================================================================== *)
(* The equation that makes the variable an alias of the symbol              *)
(* ======================================================================== *)

(* The join has [join_of_nothing], and the fuel is not zero. The
   canonical elements of [Var x] and of [Symbol m] in [tenv], with the
   name mode ignored, are [Var x] and [Symbol m].
   [Typing_env.add_alias tenv (Var x) (Symbol m)] answers
   [Some (Ok result)]; in [result], [Name_var x] is the name demoted
   and [Symbol m] is the canonical element. At the kind [Value],
   [Typing_env.find] answers [Some (block_of_symbols tag symbols)] in
   [tenv] for [Name_var x] and for [Name_symbol m]. Then
   [Flambda2_types.add_equation join choices fuel tenv (Name_var x)
   (alias_type_of Value (Symbol m))] answers [Some E], where [E] is
   [Typing_env.replace_equation] of the typing environment of
   [result], of [Name_var x] and of [alias_type_of Value (Symbol m)]. *)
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

(* The join has [join_of_nothing], and the fuel is not zero. The
   aliases of [tenv] do not mention the variable [x]. The canonical
   element of [Symbol m] in [tenv], with the name mode ignored, is
   [Symbol m]. At the kind [Value], [Typing_env.find] answers
   [Some (block_of_symbols tag symbols)] in [tenv] for [Name_var x]
   and for [Name_symbol m]. Then
   [Typing_env.add_alias tenv (Var x) (Symbol m)] answers
   [Some (Ok result)] for some [result] in which [Name_var x] is the
   name demoted and [Symbol m] is the canonical element, and
   [Flambda2_types.add_equation join choices fuel tenv (Name_var x)
   (alias_type_of Value (Symbol m))] answers [Some E], where [E] is
   [Typing_env.replace_equation] of the typing environment of
   [result], of [Name_var x] and of [alias_type_of Value (Symbol m)]. *)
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

(* The join has [join_of_nothing], and the fuel is not zero. The map
   from names to types of [tenv] has no entry for the symbol [m], and
   the canonical element of [Symbol m] in [tenv], with the name mode
   ignored, is [Symbol m]. The aliases of [tenv] do not mention the
   variable [x]. At the kind [Value], [Typing_env.find] answers
   [Some (block_of_symbols tag symbols)] in [tenv] for [Name_var x]. Let
   [defined] be [tenv] after the definition of [m], and let [typed] be
   [Typing_env.replace_equation defined (Name_symbol m)
   (block_of_symbols tag symbols)]. Then:
   - [Flambda2_types.add_equation join choices fuel defined
     (Name_symbol m) (block_of_symbols tag symbols)] answers
     [Some typed];
   - [Typing_env.add_alias typed (Var x) (Symbol m)] answers
     [Some (Ok result)] for some [result] in which [Name_var x] is the
     name demoted and [Symbol m] is the canonical element;
   - [Flambda2_types.add_equation join choices fuel typed (Name_var x)
     (alias_type_of Value (Symbol m))] answers [Some E], where [E] is
     [Typing_env.replace_equation] of the typing environment of
     [result], of [Name_var x] and of
     [alias_type_of Value (Symbol m)]. *)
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
