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


(* An environment that has aliases between names, in which meets may be
   made, and which a machine satisfies.

   [typing_env_fits] (the model's types/meet/FlambdaMeetSpec.v) is a
   premise of the model's statements about meets and joins, and of the
   statements about Simplify that rest on them. It is five conditions:
   the invariant of typing environments, the well-formedness of the
   types, the kinds of the types and of the aliases, the kinds of the
   equations inside types, and that no name has an obviously bottom
   type unless the environment is bottom. The closed environments
   that the model names and proves it of ([example_params_env] in
   types/meet/FlambdaMeetParamsSpec.v, [Arms.source_env] in
   types/join/FlambdaJoinUsesSpec.v, [Brought_in.initial_tenv] in
   types/join/FlambdaJoinRepairSpec.v) have no alias between two
   names. So none of them shows that [typing_env_fits] and the
   satisfaction of the environment by a machine can hold together of
   an environment in which one name is an alias of another.

   The statement here is a witness of that, and of no more. TWO
   PREMISES ARE WITNESSED TOGETHER, of one environment with aliases:
   [typing_env_fits], and strict satisfaction by a machine
   ([env_satisfies_strictly], from which the model's
   [env_satisfies_strictly_env_satisfies_statement] of
   types/env/FlambdaTypingEnvSpec.v gives [env_satisfies]). A
   statement that has these two among its premises has others too.
   Nothing here says that the others hold with these two, or that
   such a statement has an instance.

   The environment is [example_env], the first example of the model's
   types/env/FlambdaTypingEnvExamplesSpec.v. IT IS AN EXAMPLE OF THE
   MODEL, PATTERNED ON A SITUATION OF SIMPLIFY. It is not an
   environment that the compiler has built. It is a term of Rocq,
   made by applying the functions of the model's typing environment,
   for the last line of

     let x = p in
     let c = <closure of code f, whose value slot w holds x> in
     let y = <the value slot w of c> in
     apply_cont k y

   where [p] is a parameter known to be the tagged immediate 7 or 8.
   The head of that file says that the functions are called as the
   compiler calls its own. That is the model's reading of the source
   of the compiler. It is not proved, and nothing here compares the
   example with an environment of a run of the compiler. The
   statement says of the example, at once:
   - meets may be made in it ([typing_env_fits]);
   - it is not bottom, so that the fifth condition is not met
     vacuously;
   - the machine where [p] holds 7 satisfies it, strictly (this part
     is the model's [example_env_satisfied_statement]);
   - [p] has the type of the tagged immediates 7 and 8;
   - [x] and [y] have the alias type [= p], and the aliases know each
     to be equal to [p].
   So the two premises hold together of an environment in which two
   names are aliases of a third and a type inside a closure names the
   third.

   The machine of the statement is a valuation, and nothing runs. It
   is [example_vars], the list of the values that the four variables
   hold, written out; no term is stepped to reach it. The static
   environment is [empty_static_env]: the code [f] of the closure is
   not bound in it. The model's comment at
   [example_env_satisfied_statement] says that nothing is asked of
   that code.

   How it is proved (FlambdaModelFitsWitnessProofs.v). The model's
   test [types_fit_b] (deprecated/simplify/FlambdaSimplifyPruningSpec.v) answers
   [true] of the environment, and with the two conditions that have no
   test it gives [typing_env_fits] ([types_fit_b_fits_statement]). Of
   the two, [levels_agree] is shown by going through the equations of
   the environment, and [aliases_kinded] by the model's statements that
   each function that builds the environment keeps it
   (types/env/FlambdaTypingEnvKindedSpec.v).

   Not here. Nothing is said of an environment that the compiler
   builds: [example_env] is built by the functions of the model. The
   model does not claim that every environment of Simplify has the
   five conditions; its notes at [aliases_kinded], [types_kinded]
   (types/env/FlambdaTypingEnvKindedSpec.v) and [no_bottom_types]
   (types/meet/FlambdaMeetSpec.v) say what is not known, and a run of
   the compiler is what can tell. The environment has no symbol, no
   constant among its aliases, one scope, and no name of a kind other
   than that of values.

   This file names the model only, and it moves to the model with its
   Proofs file. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaSemanticsSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar FlambdaEnvAliases
  FlambdaEnvAliasesSpec FlambdaTypingEnv FlambdaTypingEnvSpec
  FlambdaTypingEnvExamplesSpec FlambdaMeetSpec.
Import ListNotations.

Local Open Scope Z_scope.

(* The environment of the example is built; meets may be made in it;
   it is not bottom; the machine where [p] holds 7 satisfies it
   strictly; and it has the types and the aliases that the header
   says. *)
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
