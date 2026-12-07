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

(* The statement here says that at both inputs of the model's counterexample to
   the meet, the valuation satisfies [meet_valued]
   (SimplifyTypingEnvContractsSpec.v). README.md explains the terms model,
   contract and reading. The proof is in FlambdaModelMeetCarriedValuedProofs.v.

   The model follows types/meet_and_n_way_join.ml. With the compiler's choices,
   join depth 5 and fuel 20 of each kind, [model_meet_expanded_head] does not
   have [meet_expanded_head_sound] ([model_meet_not_sound_in_range_statement],
   FlambdaJoinMeetCarriedSpec.v). On each of two inputs this meet succeeds, and
   [Carried.value] does not have the type extracted from its result under any
   valuation that keeps the values of the environment's variables.

   Two contracts, [meet_ok] (SimplifyTypingEnvContractsSpec.v) and
   [meet_witness_ok] (SimplifyEnvironmentsPortSpec.v), say that [T.meet] loses
   no value: where a call on inputs that satisfy [meet_asked] returns a type and
   an environment, a value of both input types under a valuation with
   [meet_valued] has the answer's type under an extension of that valuation.
   [meet_ok] says this of every reading of the answer. From a state with [ok]
   that holds the inputs, [meet_witness_ok] gives one reading for which this
   holds for every such valuation and value.

   [carried_inputs_statement] gives [statics_valid] and
   [typing_env_satisfied_strictly], two parts of [meet_valued]. The three parts
   about tags hold because [tag_names] is empty for each type: the environment
   gives its variables unknown types, no input type has a name under a [Get_tag]
   relation, and [type_tags_of_blocks] does not check the [get_tag] variable of
   a [Variant] (FlambdaModelTagsSpec.v). *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaContainerTypesSpec
  FlambdaValueSpec FlambdaSemanticsSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaBindingTime FlambdaTypingEnv
  FlambdaTypingEnvSpec FlambdaMeetGrammar FlambdaExpandHead FlambdaMeetEnv
  FlambdaMeet FlambdaMeetSpec FlambdaJoinMeet FlambdaJoinMeetCarriedSpec.
From SimplifyAgainstModel Require Import FlambdaModelTagsSpec
  SimplifyTypingEnvContractsSpec.
Import ListNotations.

Local Open Scope Z_scope.

(* At both inputs of the counterexample, the valuation satisfies
   [meet_valued]. *)
(* CR-someday mshinwell: The counterexample, of [model_meet_expanded_head]
   only, gives neither the answer of [model_meet] on these inputs nor a call
   of [T.meet] with these inputs and valuation. So it does not show that
   [meet_ok] or [meet_witness_ok] fails. *)
Definition carried_valued_statement : Prop :=
  meet_valued empty_static_env (Carried.valuation 7) Carried.tenv
    (Expanded_type.to_type Carried.left)
    (Expanded_type.to_type (Carried.right Carried.flagged))
  /\ meet_valued empty_static_env (Carried.valuation 2) Carried.tenv
       (Expanded_type.to_type Carried.left)
       (Expanded_type.to_type (Carried.right Carried.tagged)).
