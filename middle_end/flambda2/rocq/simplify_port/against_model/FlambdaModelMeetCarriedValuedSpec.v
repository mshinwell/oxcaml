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

(* THE VALUATION OF THE MODEL'S COUNTEREXAMPLE OF THE MEET IS ONE OF
   WHICH THE CLAIMS OF A MEET SPEAK ([meet_valued]), FOR BOTH INPUTS.
   A statement of the model, and its one guard of this folder.

   WHAT THE MODEL HAS. The model has the meet of
   types/meet_and_n_way_join.ml only (README.md of this folder, at
   the words WHICH JOIN AND WHICH MEET). The model's own text of the
   compiler's meet (the compiler's choices, join depth 5, fuel 20 of
   each kind) has not [meet_expanded_head_sound]
   ([model_meet_not_sound_in_range_statement],
   FlambdaJoinMeetCarriedSpec.v 373 to 375). That result is about
   [model_meet_expanded_head], not the whole wrapper: on each of the
   two input pairs, [carried_meet_statement] of that file says that
   it answers a type that the value has under no valuation that keeps
   the values of the variables of the environment (the type is the
   converted type extracted from the successful expanded-head result,
   as [carried_meet_fails] specifies).

   THE CLAIMS OF THIS FOLDER THAT SAY "THE MEET LOSES NO VALUE":
   [meet_ok] of [environments] (SimplifyTypingEnvContractsSpec.v) and
   [meet_witness_ok] of [meet_claims]
   (SimplifyEnvironmentsPortSpec.v). Each is of the declared [T.meet]
   of the port. Both require readings of the inputs, the input-fit
   guard, a successful call, [meet_valued], and a value of both input
   types. [meet_ok] is conditional on a given reading of the answer;
   [meet_witness_ok] must produce one suitable reading. (The
   input-fit guard is [meet_inputs_well_formed], the fourth part of
   [meet_asked]; the readings of the inputs are its three other
   parts.)

   WHAT IS HERE: ONE STATEMENT. [carried_valued_statement]: at each
   of the two inputs of the model's counterexample, the valuation has
   [meet_valued], with the empty static environment, the environment
   [Carried.tenv] and the two types met ([Carried.left] and
   [Carried.right] of the type, as types). The inputs: the type
   [Carried.flagged] with [Carried.valuation 7], and the type
   [Carried.tagged] with [Carried.valuation 2]. The proof is in
   FlambdaModelMeetCarriedValuedProofs.v.

   WHICH GUARDS ARE DISCHARGED, AND BY WHICH STATEMENT.
   - The two model input triples satisfy [meet_inputs_well_formed]
     ([carried_inputs_statement]); this discharges that input guard,
     not the state/readings or call-result premises of
     [meet_witness_ok].
   - The valuation of each has [meet_valued]
     ([carried_valued_statement], here): that guard, and no more. Two
     of its five parts, [statics_valid] and
     [typing_env_satisfied_strictly], are parts of
     [carried_inputs_statement]. THE THREE PARTS OF THE TAGS ARE WHAT
     THIS FILE ADDS: [tags_of_blocks] of the environment and
     [type_tags_of_blocks] of each type met. They hold with nothing
     to show of a value, because [tag_names] of each type is the
     empty list: the environment assigns its five variables unknown
     types of their declared kinds; the input types contain no
     inverse [Relation.Get_tag] names; and
     the [get_tag] variable of a [Variant], which [Carried.tagged]
     has, is not what [type_tags_of_blocks] checks (the head of
     FlambdaModelTagsSpec.v says why).
   - That the value has both types under the valuation is a part of
     [carried_inputs_statement] too.
   WHICH PREMISES ARE NOT DISCHARGED: the input/state readings (that
   an environment and two types of the compiler read, at a state, as
   these inputs) and the actual successful call (that a call of the
   compiler's meet on them returns a type and an environment).
   SEPARATELY: no connection between the compiler's answer and this
   model result is established.

   NOT SHOWN HERE: that the model's whole [model_meet] returns the
   offending result on these converted input types; that state
   readings identify a compiler call and its inputs and valuation
   with this instance; that that compiler call agrees with the
   model's text. So it is not shown here whether [meet_ok] or
   [meet_witness_ok] is false of a call.

   THIS FILE NAMES THE MODEL, and of this folder one definition,
   [meet_valued] (SimplifyTypingEnvContractsSpec.v), whose parts of
   the tags are definitions of FlambdaModelTagsSpec.v. It names no
   declared function of the port.

   This file is to be reviewed: the statement.

   This file follows no file of the compiler. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaMapSpec
  FlambdaValueSpec FlambdaSemanticsSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaBindingTime FlambdaTypingEnv
  FlambdaTypingEnvSpec FlambdaMeetGrammar FlambdaExpandHead FlambdaMeetEnv
  FlambdaMeet FlambdaMeetSpec FlambdaJoinMeet FlambdaJoinMeetCarriedSpec.
From SimplifyPortAgainstModel Require Import FlambdaModelTagsSpec
  SimplifyTypingEnvContractsSpec.
Import ListNotations.

Local Open Scope Z_scope.

(* THE VALUATION OF EACH OF THE TWO INPUTS IS ONE OF WHICH THE CLAIMS
   OF A MEET SPEAK. *)
Definition carried_valued_statement : Prop :=
  meet_valued empty_static_env (Carried.valuation 7) Carried.tenv
    (Expanded_type.to_type Carried.left)
    (Expanded_type.to_type (Carried.right Carried.flagged))
  /\ meet_valued empty_static_env (Carried.valuation 2) Carried.tenv
       (Expanded_type.to_type Carried.left)
       (Expanded_type.to_type (Carried.right Carried.tagged)).
