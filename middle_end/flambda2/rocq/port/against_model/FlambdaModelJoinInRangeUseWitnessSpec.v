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

(* This file gives a closed instance, about the model alone, at which every
   premise of [joined_in_range_use_admit_statement]
   (FlambdaModelJoinInRangeUseSpec.v) holds. There the target of the join
   knows a variable that the source does not know. An environment knows a
   variable when it binds it ([knows], FlambdaJoinSpec.v).

   The term, the handler metadata, the application and the property of the
   valuations are those of FlambdaModelJoinInRangeWitnessSpec.v. The
   property, [in_range_witness_good], says that the static environment is
   valid and in range and that each variable that the environment knows has
   a value in range. The source of the join is the empty environment
   [Typing_env.create], and its one use is that environment with one
   variable defined. The target is chosen to be that use and the analysis
   is [Analysis.empty]. They are not computed by a join; [join_guarantees_on]
   is proved of them directly.

   The four statements assume nothing. The first says that the eight
   premises of the rule hold here. The second says that the inputs are well
   formed and the use is kinded. The third says that [answer_in_range]
   (FlambdaModelJoinInRangeSpec.v) is false here, so [join_guarantees_on]
   does not give it. The fourth gives the conclusion of the rule here. The
   proofs are in FlambdaModelJoinInRangeUseWitnessProofs.v. README.md
   explains the term model and says which join and which meet the model
   has. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaContainerTypesSpec
  FlambdaValueSpec FlambdaSemanticsSpec FlambdaClosuresSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaBindingTime FlambdaTypingEnv
  FlambdaTypingEnvSpec FlambdaTypingEnvInvariantSpec
  FlambdaTypingEnvKindedSpec FlambdaJoinEnv FlambdaJoinSpec
  FlambdaJoinInTermsSpec.
From SimplifyAgainstModel Require Import FlambdaModelExitsSpec
  FlambdaModelJoinOnRunsSpec FlambdaModelJoinExitsSpec
  FlambdaModelJoinTargetRangeSpec FlambdaModelJoinInRangeSpec
  FlambdaModelJoinInRangeWitnessSpec FlambdaModelJoinInRangeUseSpec.
Import ListNotations.

(* ======================================================================== *)
(* The witness                                                              *)
(* ======================================================================== *)

(* [use_witness_x] is the variable that the use knows and the source does
   not. *)
Definition use_witness_x : variable := 1%positive.

(* The one use, which is also the chosen target, is the empty environment
   with that variable defined at the kind of values, at the name mode of
   variables that may occur only in types, with the unknown type. *)
Definition use_witness_use : Typing_env.t :=
  Typing_env.add_variable_definition Typing_env.create use_witness_x Value
    Name_mode.in_types.

(* In the inputs of the join, the source is the empty environment and the
   one use is the environment above. *)
Definition use_witness_inputs : join_inputs unit :=
  {| source := Typing_env.create;
     cut_after := Typing_env.current_scope Typing_env.create;
     uses := [(tt, use_witness_use)] |}.

(* ======================================================================== *)
(* The four statements                                                      *)
(* ======================================================================== *)

(* The eight premises of [joined_in_range_use_admit_statement] hold at the
   witness, in order, with [good_always] as [extra], the variable of the use
   to avoid, no parameter, and the use with [Analysis.empty] as the answer. *)
Definition in_range_use_witnessed_statement : Prop :=
  (∀ (use : Typing_env.t) (statics : static_env) (valuation : env),
     in_range_witness_good use statics valuation ->
     statics_valid statics ∧ known_in_range use statics valuation)
  ∧ (∀ vars : env,
       exits_shown (within in_range_witness_good Typing_env.create vars)
         Typing_env.create in_range_witness_body in_range_witness_k
         in_range_witness_metadata in_range_witness_applications)
  ∧ source_shown Typing_env.create [] in_range_witness_metadata
      (source use_witness_inputs)
  ∧ source_known [] in_range_witness_applications (source use_witness_inputs)
  ∧ uses_shown in_range_witness_good in_range_witness_good []
      in_range_witness_metadata in_range_witness_applications
      use_witness_inputs
  ∧ join_guarantees_on
      (fun (_ : Index.t) (use : Typing_env.t) => run_with_values use)
      typing_env_invariant [use_witness_x] use_witness_inputs use_witness_use
      Analysis.empty
  ∧ answer_in_range_at_uses use_witness_inputs use_witness_use Analysis.empty
  ∧ target_good in_range_witness_good in_range_witness_good good_always []
      in_range_witness_applications use_witness_inputs use_witness_use
      Analysis.empty.

(* The inputs are well formed and the use is kinded, as the contract of a
   join ([sound_join_of_environments], FlambdaJoinSpec.v) asks, with the
   invariant of an environment and the variable of the use to avoid. *)
Definition use_witness_inputs_fit_statement : Prop :=
  join_inputs_well_formed typing_env_invariant [use_witness_x]
    use_witness_inputs
  ∧ uses_kinded use_witness_inputs.

(* [answer_in_range] is false at the witness: the target knows the
   variable, the source does not, and the analysis has no definition. *)
Definition use_witness_not_in_range_statement : Prop :=
  ~ answer_in_range use_witness_inputs use_witness_use Analysis.empty.

(* At each exit of the term that [exits_admit] speaks of, a run starts under
   the target with a valuation that gives the variable a value in range.
   [joined_in_range_run_statement] gives such an exit. *)
Definition in_range_use_witness_admits_statement : Prop :=
  exits_admit in_range_witness_good (valid_in_range_with good_always)
    Typing_env.create in_range_witness_body in_range_witness_k []
    in_range_witness_metadata use_witness_use.
