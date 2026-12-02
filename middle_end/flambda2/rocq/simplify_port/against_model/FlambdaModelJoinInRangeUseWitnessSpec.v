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

(* A CLOSED WITNESS OF THE PREMISES OF THE RULE OF THE EXITS OF A BODY
   AT A JOIN, FOR VALUATIONS IN RANGE, WHERE THE JOIN BRINGS IN A
   VARIABLE THAT THE USE KNOWS
   ([joined_in_range_use_admit_statement],
   FlambdaModelJoinInRangeUseSpec.v): EVERY PREMISE OF THAT STATEMENT
   HOLDS of one term, one application, one use and a target that is
   chosen, AND THE TARGET KNOWS A VARIABLE THAT THE SOURCE DOES NOT
   KNOW, so that what the rule of FlambdaModelJoinInRangeSpec.v
   supposes of the answer ([answer_in_range]) is false of it. About
   the model alone.

   WHAT THE WITNESS IS. The term, the handler, the application and
   the property of the valuations are those of the witness of
   FlambdaModelJoinInRangeWitnessSpec.v, by their names there: the
   term that applies the continuation 1 to no argument; a handler
   with no parameter; one application, of the environment that knows
   nothing ([Typing_env.create]) and no argument; the property
   [valid_in_range_with good_always] (the static environment is valid
   and in range, and every variable that the environment knows has a
   value in range). WHAT IS NEW IS THE SIDE OF THE JOIN: the source is
   the environment that knows nothing; THE ONE USE IS THAT
   ENVIRONMENT WITH ONE VARIABLE DEFINED, at the kind of values and
   at the name mode of the variables that may occur in types only;
   its type there is the unknown type of the kind. THE TARGET IS
   CHOSEN TO BE THAT USE, and the analysis is the one that says
   nothing ([Analysis.empty]). The one variable to avoid is the
   variable of the use. THE CONTRACT OF A JOIN
   ([join_guarantees_on]) IS PROVED OF THEM DIRECTLY.

   WHAT IT SHOWS.
   - The eight premises of the statement hold together of an
     instance at which the target knows a variable that the source
     does not know, that the one use knows and that has no
     definition in the analysis ([in_range_use_witnessed_statement]):
     they are not contradictory there.
   - The inputs are inputs of which the contract of a join of
     environments speaks ([use_witness_inputs_fit_statement]): well
     formed, and the use is kinded.
   - [answer_in_range] is false of that target and that analysis
     ([use_witness_not_in_range_statement]), which have the contract
     of a join: so the contract does not give it, and the rule of
     FlambdaModelJoinInRangeSpec.v says nothing of this instance.
   - What the rule gives of the witness
     ([in_range_use_witness_admits_statement]). The conclusion is not
     empty at the instance: the term and the start are those of
     [joined_in_range_run_statement]
     (FlambdaModelJoinInRangeWitnessSpec.v), which names no join and
     says that a run of the term leaves by the continuation.

   WHAT IT DOES NOT SHOW, IN PLAIN WORDS.
   - NO FUNCTION OF THE MODEL THAT COMPUTES A JOIN IS CALLED, AND THE
     MODEL'S OWN JOIN DOES NOT ANSWER THIS TARGET ON THESE INPUTS.
     Computed and not proved, in no file of this tree (28 November
     2026): on these inputs the model's join answers a target that
     does not know the variable, with the compiler's choices and with
     the repaired ones, with the variable to avoid or with none. (The
     use says nothing of the variable but its kind.) So it is a
     witness that the premises are not contradictory where the
     target knows a variable of the use, and NO WITNESS THAT A JOIN
     BRINGS THIS VARIABLE IN.
   - THE USE IS NOT THE ENVIRONMENT OF THE APPLICATION: the
     environment of the application knows nothing, and NO TERM BINDS
     THE VARIABLE. What is shown of the use ([uses_shown]) is shown
     with a valuation that gives the variable the tagged immediate
     0, chosen in the proof.
   - THE TARGET SAYS NOTHING OF THE VARIABLE BUT ITS KIND: it has no
     equation, and IT LEARNS NOTHING, as the target of the witness of
     FlambdaModelJoinInRangeWitnessSpec.v. The contract of a join is
     still proved of no closed join that learns something. There is
     one use: nothing is shown of a variable that some uses know and
     others do not, of a definition in the analysis, of a parameter.
   - NO TERM OF THE COMPILER IS RUN, and nothing is said of the
     compiler's join.

   NOTHING IS COUNTED. It is one closed instance of the model alone,
   built by hand; its target is chosen, and the model's own join does
   not answer that target on these inputs (above). No term of the
   compiler and no join of the compiler is in it. It names no
   function of the compiler: NO PREMISE IS ASKED OF A STATE OF THE
   COMPILER OR OF WHAT A CALL RETURNS.

   This file is to be reviewed: the three definitions and the four
   statements. The proofs are in
   FlambdaModelJoinInRangeUseWitnessProofs.v, which needs no review.
   Nothing is assumed.

   WHICH JOIN AND WHICH MEET are meant in this file: README.md of this
   folder, at those words. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaMapSpec
  FlambdaValueSpec FlambdaSemanticsSpec FlambdaClosuresSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaBindingTime FlambdaTypingEnv
  FlambdaTypingEnvSpec FlambdaTypingEnvInvariantSpec
  FlambdaTypingEnvKindedSpec FlambdaJoinEnv FlambdaJoinSpec
  FlambdaJoinInTermsSpec.
From SimplifyPortAgainstModel Require Import FlambdaModelExitsSpec
  FlambdaModelJoinOnRunsSpec FlambdaModelJoinExitsSpec
  FlambdaModelJoinTargetRangeSpec FlambdaModelJoinInRangeSpec
  FlambdaModelJoinInRangeWitnessSpec FlambdaModelJoinInRangeUseSpec.
Import ListNotations.

(* ======================================================================== *)
(* The witness                                                              *)
(* ======================================================================== *)

(* The variable that the use knows and the source does not. *)
Definition use_witness_x : variable := 1%positive.

(* The one use, which is also the target chosen: the environment that
   knows nothing, with that variable defined at the kind of values
   and at the name mode of the variables that may occur in types
   only. Its type there is the unknown type of the kind. *)
Definition use_witness_use : Typing_env.t :=
  Typing_env.add_variable_definition Typing_env.create use_witness_x Value
    Name_mode.in_types.

(* The inputs of the join: the source is the environment that knows
   nothing; the one use is the environment above. *)
Definition use_witness_inputs : join_inputs unit :=
  {| source := Typing_env.create;
     cut_after := Typing_env.current_scope Typing_env.create;
     uses := [(tt, use_witness_use)] |}.

(* ======================================================================== *)
(* The four statements                                                      *)
(* ======================================================================== *)

(* THE EIGHT PREMISES of [joined_in_range_use_admit_statement], in
   their order, of the witness: with the property
   [in_range_witness_good] at the start and at the use, the property
   that every valuation has as [extra], the variable of the use as
   the one variable to avoid, no parameter, and, as the answer of a
   join, the use itself with the analysis that says nothing (chosen,
   not computed). *)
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

(* THE INPUTS ARE INPUTS OF WHICH THE CONTRACT OF A JOIN OF
   ENVIRONMENTS SPEAKS ([sound_join_of_environments],
   FlambdaJoinSpec.v): they are well formed, with the invariant of
   an environment as what is well formed and the variable of the use
   as the one variable to avoid, and the use is kinded. *)
Definition use_witness_inputs_fit_statement : Prop :=
  join_inputs_well_formed typing_env_invariant [use_witness_x]
    use_witness_inputs
  ∧ uses_kinded use_witness_inputs.

(* WHAT THE RULE OF FlambdaModelJoinInRangeSpec.v SUPPOSES OF THE
   ANSWER IS FALSE OF THE WITNESS: the target knows the variable, the
   source does not, and the analysis has no definition. *)
Definition use_witness_not_in_range_statement : Prop :=
  ~ answer_in_range use_witness_inputs use_witness_use Analysis.empty.

(* WHAT THE RULE GIVES OF THE WITNESS: of each exit of the term by
   the continuation that [exits_admit] speaks of, a run starts under
   the target with a valuation that has the property: so with a
   value in range for the variable. (The rule, at the eight premises
   above.) *)
Definition in_range_use_witness_admits_statement : Prop :=
  exits_admit in_range_witness_good (valid_in_range_with good_always)
    Typing_env.create in_range_witness_body in_range_witness_k []
    in_range_witness_metadata use_witness_use.
