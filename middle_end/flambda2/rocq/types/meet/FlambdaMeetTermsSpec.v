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

(* A meet adds no variable that may occur in terms.

   This file is to be reviewed: the definition and the statement. The
   proof is in FlambdaMeetTermsProofs.v, which needs no review. The
   README.md of middle_end/flambda2/rocq/ explains the terms contract,
   the transcribed meet and fuel.

   After a meet, Simplify goes on with the terms that it had before. A
   meet binds nothing in the machine, so a variable that could newly
   occur in terms would not be known to be bound ([bound_in_terms]).

   [meet_to_prove_keeps_terms_statement] gives [meet_keeps_terms] of
   [meet_to_prove] at every fuel, for every join that has the contract
   of a join. [meet_to_prove_keeps_terms_of_keeps_statement] gives it
   for every join that has the conclusions of that contract that are
   not about values, even when the meet of expanded types that it is
   given has only [meet_expanded_head_keeps] and need not preserve
   values ([join_scoped_envs_keeps], FlambdaMeetKeepsSpec.v). The
   model's join has this property (FlambdaJoinMeetFitsSpec.v).

   The compiler. The meet defines variables with the name mode of the
   variables that exist only in types ([Name_mode.in_types]), in
   [add_defined_vars] and after the join in [meet_row_like]
   (middle_end/flambda2/types/meet_and_n_way_join.ml). The n-way join
   defines the variables of its target with the same name mode
   ([define_or_eliminate_variables_and_add_equations],
   types/env/join_env.ml). *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaContainerTypesSpec
  FlambdaSemanticsSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar FlambdaTypingEnv
  FlambdaTypingEnvSpec FlambdaMeetEnv FlambdaMeet FlambdaMeetSpec
  FlambdaMeetKeepsSpec.
Import ListNotations.

(* When a meet of well-formed inputs returns a type and an environment,
   every variable that may occur in terms there may occur in terms in the
   input environment ([in_scope_in_terms], FlambdaTypingEnvSpec.v). *)
Definition meet_keeps_terms (meet : meet_function) : Prop :=
  ∀ (tenv tenv' : Typing_env.t) (t1 t2 t : flambda_type),
    meet_inputs_well_formed tenv t1 t2 ->
    meet tenv t1 t2 = Some (Or_bottom.Ok (t, tenv')) ->
    ∀ x : variable, in_scope_in_terms tenv' x -> in_scope_in_terms tenv x.

(* The transcribed meet has [meet_keeps_terms] at every fuel, with a
   join that has the contract of a join. *)
Definition meet_to_prove_keeps_terms_statement : Prop :=
  ∀ (join : join_scoped_envs) (fuel : nat),
    join_scoped_envs_sound join -> meet_keeps_terms (meet_to_prove join fuel).

(* The same conclusion, with a join that has [join_scoped_envs_keeps]:
   a hypothesis that neither implies [join_scoped_envs_sound] nor is
   implied by it. *)
Definition meet_to_prove_keeps_terms_of_keeps_statement : Prop :=
  ∀ (join : join_scoped_envs) (fuel : nat),
    join_scoped_envs_keeps join -> meet_keeps_terms (meet_to_prove join fuel).
