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

(* A closed instance, or witness, of the premises of
   [joined_in_range_exits_admit_statement] (FlambdaModelJoinInRangeSpec.v),
   the rule of the exits of a body at a join for valuations in range. It is
   about the model alone and assumes nothing; the proofs are in
   FlambdaModelJoinInRangeWitnessProofs.v. README.md explains the term
   model, and which join and which meet are meant.

   The typing environment is [Typing_env.create], which knows no variable,
   and the term applies continuation 1 to no argument. The target and the
   analysis of the join are chosen, not computed: the target is the source
   and the analysis is [Analysis.empty], so the target knows no more than
   the source. [join_guarantees_on] is proved of them directly. The three
   statements show that the premises hold together, that a run of the term
   leaves by the continuation, and what the rule then gives. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaContainerTypesSpec
  FlambdaValueSpec FlambdaSemanticsSpec FlambdaClosuresSpec
  FlambdaExitWorldSpec FlambdaRunUnderSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaBindingTime FlambdaTypingEnv
  FlambdaTypingEnvSpec FlambdaTypingEnvInvariantSpec FlambdaJoinEnv
  FlambdaJoinSpec FlambdaJoinInTermsSpec.
From SimplifyAgainstModel Require Import FlambdaModelExitsSpec
  FlambdaModelJoinOnRunsSpec FlambdaModelJoinExitsSpec
  FlambdaModelJoinTargetRangeSpec FlambdaModelJoinInRangeSpec.
Import ListNotations.

(* ======================================================================== *)
(* The witness                                                              *)
(* ======================================================================== *)

(* The continuation, the metadata of a handler with no parameter, and the
   term, which applies the continuation to no argument. *)
Definition in_range_witness_k : continuation := 1%positive.

Definition in_range_witness_metadata : handler_metadata :=
  make_handler_metadata [].

Definition in_range_witness_body : expr :=
  Apply_cont (Apply_cont_expr in_range_witness_k [] None).

(* The one application: the initial environment and no argument. *)
Definition in_range_witness_applications : list (Typing_env.t * list simple)
    :=
  [(Typing_env.create, [])].

(* The inputs of the join: the source and the one use are the initial
   environment. *)
Definition in_range_witness_inputs : join_inputs unit :=
  {| source := Typing_env.create;
     cut_after := Typing_env.current_scope Typing_env.create;
     uses := [(tt, Typing_env.create)] |}.

(* The property of the valuations at the start and at the use: the static
   environment is valid and in range, and every variable that the typing
   environment knows has a value in range. *)
Definition in_range_witness_good : Typing_env.t -> static_env -> env -> Prop
    :=
  valid_in_range_with good_always.

(* ======================================================================== *)
(* The three statements                                                     *)
(* ======================================================================== *)

(* The eight premises of [joined_in_range_exits_admit_statement], in their
   order, at the witness. They take [in_range_witness_good] at the start
   and at the use, [good_always] as [extra], no variable to avoid, no
   parameter, and the source with [Analysis.empty] as the target and the
   analysis. *)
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

(* Some valuation and exit world satisfy every premise of [exits_admit]
   about the run, from the empty static environment, no variable, the empty
   heap and no read: the run starts with the property and leaves by the
   continuation. So the conclusion of the rule is not vacuous here. *)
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

(* The conclusion of the rule at the witness ([exits_admit]): if the term
   alone runs from a start in range with the property and closed static
   code, and leaves by the continuation with no value, a run starts under the
   target with the exit's static environment, the same variables and a
   valuation that has the property. *)
Definition in_range_witness_admits_statement : Prop :=
  exits_admit in_range_witness_good (valid_in_range_with good_always)
  Typing_env.create in_range_witness_body in_range_witness_k []
  in_range_witness_metadata Typing_env.create.
