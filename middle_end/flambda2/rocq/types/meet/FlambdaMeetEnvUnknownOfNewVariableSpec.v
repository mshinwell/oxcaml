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



(* This file describes the typing environment after two operations.
   First [Typing_env.add_variable_definition] defines a variable [x]
   at a kind [k], and records for [x] the type [unknown k]
   (FlambdaTypeGrammar.v), the type of every value of the kind [k].
   Then an equation gives [x] that same type. For example, when
   Simplify enters the body of a function, it defines the variable
   for the depth of recursion of the function and gives it the
   unknown type of the kind [Rec_info]. It does the same, at the kind
   [Region], for the region variables of the function.

   [Flambda2_types.add_equation] (FlambdaMeet.v) adds an equation to a
   typing environment. Its meet is
   [Meet.meet_expanded_head join choices fuel]. [join] is the join of
   environments that the meet can call, [choices] are the choices of
   the meet, and [fuel] bounds the depth of the recursion of the
   meet. The statement is for every join, for all choices of the meet
   and for every fuel that is not zero.

   Let [tenv] be the environment before the definition of [x], and
   [defined] the environment after it. There are two premises. The
   canonical element of [Var x] in [tenv], with the name mode
   ignored, is [Var x]: [tenv] does not have [x] as an alias of
   another simple. The fuel is not zero. Under these premises
   [Flambda2_types.add_equation], on [defined], [Name_var x] and
   [unknown k], answers [Some defined]: the equation changes nothing.
   The premises are sufficient for that answer.

   The answer is the environment given, and not that environment
   after [Typing_env.replace_equation]. Under the premises, the
   equation meets [unknown k] with the type that [Typing_env.find]
   answers for [x] in [defined]. There are two cases, by the bottom
   flag of the environment ([Typing_env.is_bottom]). The definition
   of [x] keeps the flag.

   - The flag is false. [Typing_env.find] answers [unknown k] for
     [x] in [defined]. The meet of [unknown k] with [unknown k]
     answers that its result is both of its inputs, with the
     environment that the meet is given. For that answer the equation
     keeps the environment.
   - The flag is true. [Typing_env.find] answers the bottom type of
     [k] for [x], the type of no value. The meet of [unknown k] with
     that type answers bottom. The equation then sets the bottom flag
     of the environment that it is given and changes no other field.
     The flag is true already, so the answer is again [defined].

   So the statement has no premise on the bottom flag.

   FlambdaMeetEnvEquationOfNewVariableSpec.v has the case of a type
   [ty] of the kind [k] that has a head: [ty] is not an alias, and
   its description is neither unknown nor bottom. Under the premises
   of that file, the meet of [ty] with [unknown k] answers that its
   result is its left input, which is [ty]. One of those premises is
   that [must_be_singleton ty] answers [Some None]: the test finds no
   constant that is the only value of [ty]. The equation then
   replaces the type of [x] by [ty].

   The proof is in FlambdaMeetEnvUnknownOfNewVariableProofs.v. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaMapSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaBindingTime FlambdaTypingEnv FlambdaMeetGrammar FlambdaExpandHead
  FlambdaMeetEnv FlambdaMeet FlambdaMeetSpec.
Import ListNotations.

(* ======================================================================== *)
(* The environment after the equation                                       *)
(* ======================================================================== *)

(* The fuel is not zero. The canonical element of [Var x] in [tenv],
   with the name mode ignored, is [Var x]. [defined] is [tenv] after
   the definition of [x] at the kind [k] with the name mode
   [name_mode]. Then, for every join and for all choices of the meet,
   [Flambda2_types.add_equation join choices fuel defined (Name_var x)
   (unknown k)] answers [Some defined]. *)
Definition types_add_equation_unknown_of_new_variable_statement : Prop :=
  ∀ (join : join_scoped_envs) (choices : meet_choices) (fuel : nat)
    (tenv : Typing_env.t) (x : variable) (k : flambda_kind)
    (name_mode : Name_mode.t),
    let defined := Typing_env.add_variable_definition tenv x k name_mode in
    fuel <> 0%nat ->
    Typing_env.get_canonical_simple_ignoring_name_mode tenv (Var x) = Var x ->
    Flambda2_types.add_equation join choices fuel defined (Name_var x)
      (unknown k)
    = Some defined.
