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



(* This file describes an equation giving a new variable its unknown type.

   [Typing_env.add_variable_definition] defines a variable [x] at a kind
   [k] and records for it [unknown k] (FlambdaTypeGrammar.v), the type of
   every value of [k]. When Simplify enters the body of a function, it gives
   the variable for the depth of recursion and the region variables the
   unknown types of their kinds, [Rec_info] and [Region], by equations.
   [Flambda2_types.add_equation] (FlambdaMeet.v) adds such an equation, with
   the meet [Meet.meet_expanded_head join choices fuel], where [join] is the
   join of environments that the meet may call. The README.md of
   middle_end/flambda2/rocq/ explains the term fuel. The proof is in
   FlambdaMeetEnvUnknownOfNewVariableProofs.v. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaBindingTime FlambdaTypingEnv FlambdaMeetGrammar FlambdaExpandHead
  FlambdaMeetEnv FlambdaMeet FlambdaMeetSpec.
Import ListNotations.

(* ======================================================================== *)
(* The environment after the equation                                       *)
(* ======================================================================== *)

(* [defined] is [tenv] after the definition of [x]. The statement assumes
   that the fuel is not zero and that [tenv] does not record [x] as an alias
   of another simple; the equation then answers [Some defined]. *)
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
