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
   AT A JOIN, FOR VALUATIONS IN RANGE
   ([joined_in_range_exits_admit_statement],
   FlambdaModelJoinInRangeSpec.v): one term, one application, one
   join, written out, of which EVERY PREMISE OF THAT STATEMENT HOLDS,
   and a run of the term that leaves by the continuation. About the
   model alone.

   WHAT THE WITNESS IS. The environment that knows nothing
   ([Typing_env.create]); the term that applies the continuation 1 to
   no argument; a handler with no parameter; one application, of
   that environment and no argument; the inputs of a join whose
   source and whose one use are that environment, WITH A TARGET AND
   AN ANALYSIS THAT ARE CHOSEN: the target is the source, and the
   analysis is the one that says nothing ([Analysis.empty]). THE
   CONTRACT OF A JOIN ([join_guarantees_on]) IS PROVED OF THEM
   DIRECTLY. NO FUNCTION OF THE MODEL THAT COMPUTES A JOIN IS CALLED,
   and no statement here says that the model's join answers this
   target on these inputs. The property of the valuations, at
   the start and at the use, is [valid_in_range_with good_always]:
   the static environment is valid and in range.

   WHAT IT SHOWS. That the premises of the statement can hold
   together: they are not contradictory
   ([joined_in_range_witnessed_statement]). That the conclusion is
   not empty at this instance: a run of the term from a start that
   has the property leaves by the continuation
   ([joined_in_range_run_statement]). And what the rule then gives
   of the witness ([in_range_witness_admits_statement]).

   WHAT IT DOES NOT SHOW, IN PLAIN WORDS. THE TARGET OF THE WITNESS
   LEARNS NOTHING: it is the source, and the environment
   knows no variable, so the five things of [answer_in_range] and
   what is shown of the source and of the use hold of no variable at
   all. It is no witness with a join that defines a variable, with a
   parameter, or with an environment that knows a name: the contract
   of the join ([join_guarantees_on]) is proved of no closed join
   that learns something. NO TERM OF THE COMPILER IS RUN, and nothing
   is said of the compiler's join.

   This file is to be reviewed: the definitions and the three
   statements. The proofs are in
   FlambdaModelJoinInRangeWitnessProofs.v, which needs no review.
   Nothing is assumed.

   WHICH JOIN AND WHICH MEET are meant in this file: README.md of this
   folder, at those words. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaMapSpec
  FlambdaValueSpec FlambdaSemanticsSpec FlambdaClosuresSpec
  FlambdaExitWorldSpec FlambdaRunUnderSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaBindingTime FlambdaTypingEnv
  FlambdaTypingEnvSpec FlambdaTypingEnvInvariantSpec FlambdaJoinEnv
  FlambdaJoinSpec FlambdaJoinInTermsSpec.
From SimplifyPortAgainstModel Require Import FlambdaModelExitsSpec
  FlambdaModelJoinOnRunsSpec FlambdaModelJoinExitsSpec
  FlambdaModelJoinTargetRangeSpec FlambdaModelJoinInRangeSpec.
Import ListNotations.

(* ======================================================================== *)
(* The witness                                                              *)
(* ======================================================================== *)

(* The continuation; the metadata of a handler with no parameter; the
   term, which applies the continuation to no argument. *)
Definition in_range_witness_k : continuation := 1%positive.

Definition in_range_witness_metadata : handler_metadata :=
  make_handler_metadata [].

Definition in_range_witness_body : expr :=
  Apply_cont (Apply_cont_expr in_range_witness_k [] None).

(* The one application: the environment that knows nothing, and no
   argument. *)
Definition in_range_witness_applications : list (Typing_env.t * list simple)
    :=
  [(Typing_env.create, [])].

(* The inputs of the join: the source and the one use are the
   environment that knows nothing. *)
Definition in_range_witness_inputs : join_inputs unit :=
  {| source := Typing_env.create;
     cut_after := Typing_env.current_scope Typing_env.create;
     uses := [(tt, Typing_env.create)] |}.

(* The property of the valuations: the static environment is valid
   and in range, and every variable that the environment knows has a
   value in range. *)
Definition in_range_witness_good : Typing_env.t -> static_env -> env -> Prop
    :=
  valid_in_range_with good_always.

(* ======================================================================== *)
(* The three statements                                                     *)
(* ======================================================================== *)

(* THE EIGHT PREMISES of [joined_in_range_exits_admit_statement], in
   their order, of the witness: with the property above at the start
   and at the use, the property that every valuation has as
   [extra], no variable to avoid, no parameter, and, as the answer
   of a join, the source itself with the analysis that says nothing
   (chosen, not computed). *)
Definition joined_in_range_witnessed_statement : Prop :=
  (∀ (use : Typing_env.t) (statics : static_env) (valuation : env),
  in_range_witness_good use statics valuation -> statics_valid statics ∧
  known_in_range use statics valuation) ∧ (∀ vars : env, exits_shown (within
  in_range_witness_good Typing_env.create vars) Typing_env.create
  in_range_witness_body in_range_witness_k in_range_witness_metadata
  in_range_witness_applications) ∧ source_shown Typing_env.create []
  in_range_witness_metadata (source in_range_witness_inputs) ∧ source_known []
  in_range_witness_applications (source in_range_witness_inputs) ∧ uses_shown
  in_range_witness_good in_range_witness_good [] in_range_witness_metadata
  in_range_witness_applications in_range_witness_inputs ∧ join_guarantees_on
  (fun (_ : Index.t) (use : Typing_env.t) => run_with_values use)
  typing_env_invariant [] in_range_witness_inputs Typing_env.create
  Analysis.empty ∧ answer_in_range in_range_witness_inputs Typing_env.create
  Analysis.empty ∧ target_good in_range_witness_good in_range_witness_good
  good_always [] in_range_witness_applications in_range_witness_inputs
  Typing_env.create Analysis.empty.

(* A RUN OF THE TERM LEAVES BY THE CONTINUATION, from a start that has
   the property: with the empty static environment, no variable, the
   empty heap and no read, there are a valuation and a world such
   that every premise of [exits_admit] about the run holds. So the
   conclusion of the rule says something of this instance. *)
Definition joined_in_range_run_statement : Prop :=
  ∃ (valuation : env) (w : exit_world), starts in_range_witness_good
  Typing_env.create empty_static_env [] valuation ∧ static_code_closed
  empty_static_env ∧ start_in_range in_range_witness_body [] empty_static_env
  empty_heap ∧ exits_world (alone in_range_witness_body [] empty_static_env
  empty_heap no_reads) w ∧ exit_cont w = in_range_witness_k ∧ map
  kind_of_value (exit_values w) = hm_params_kinds in_range_witness_metadata ∧
  values_of_subkinds (exit_statics w) (exit_values w) (hm_params_subkinds
  in_range_witness_metadata) = true ∧ bind_params [] (exit_values w) [] = Some
  [].

(* WHAT THE RULE GIVES OF THE WITNESS: of each exit of the term by
   the continuation that [exits_admit] speaks of (from a start that
   has the property, in range, with values of the kinds and subkinds
   of the handler, the parameters bound), a run starts under the
   target with a valuation that has the property. (The rule, at the
   eight premises above.) *)
Definition in_range_witness_admits_statement : Prop :=
  exits_admit in_range_witness_good (valid_in_range_with good_always)
  Typing_env.create in_range_witness_body in_range_witness_k []
  in_range_witness_metadata Typing_env.create.
