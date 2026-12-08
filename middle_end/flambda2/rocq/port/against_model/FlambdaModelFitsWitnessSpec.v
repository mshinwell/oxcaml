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


(* The statement here, proved in FlambdaModelFitsWitnessProofs.v, is about
   the model alone: [typing_env_fits] (types/meet/FlambdaMeetSpec.v) and
   strict satisfaction by a machine hold together of an environment in
   which names are aliases of another name. README.md explains the terms
   model and strictly satisfies.

   The environment is [example_env], of the model's
   types/env/FlambdaTypingEnvExamplesSpec.v. It is built by the model's
   functions on typing environments, not by the compiler, for the last line
   of

     let x = p in
     let c = <closure of code f, whose value slot w holds x> in
     let y = <the value slot w of c> in
     apply_cont k y

   where [p] is a parameter known to be the tagged immediate 7 or 8. The
   machine is a valuation, [example_vars], with the empty static
   environment. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaSemanticsSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar FlambdaEnvAliases
  FlambdaEnvAliasesSpec FlambdaTypingEnv FlambdaTypingEnvSpec
  FlambdaTypingEnvExamplesSpec FlambdaMeetSpec.
Import ListNotations.

Local Open Scope Z_scope.

(* [example_env] is built and [typing_env_fits] holds of it; the valuation
   where [p] holds 7 strictly satisfies it; [p] has the type of 7 and 8, and
   [x] and [y] have the alias type of [p] and are aliased to it. *)
Definition example_env_fits_statement : Prop :=
  ∃ tenv : Typing_env.t,
    example_env = Some tenv
    ∧ typing_env_fits tenv
    ∧ Typing_env.is_bottom tenv = false
    ∧ env_satisfies_strictly tenv empty_static_env
        (example_vars (tagged 7) (tagged 7))
    ∧ Typing_env.find tenv (Name_var example_p) (Some Value)
      = Some (these_tagged_immediates [7; 8])
    ∧ Typing_env.find tenv (Name_var example_x) (Some Value)
      = Some (alias_type_of Value (Var example_p))
    ∧ Typing_env.find tenv (Name_var example_y) (Some Value)
      = Some (alias_type_of Value (Var example_p))
    ∧ aliased (Typing_env.aliases tenv) (Var example_x) (Var example_p)
    ∧ aliased (Typing_env.aliases tenv) (Var example_y) (Var example_p).
