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


(* PHYSICAL EQUALITY IS RIGHT: one statement of the whole function
   [simplify_phys_equal] of Simplify (Simplify_binary_primitive.v).

   REACH: SAYS NOTHING OF THE COMPILER AS STATED: it assumes
   [make_constant_of_number] and [make_zero] of [makers];
   [make_bool_constant] of [physical_equality], which cannot all hold of
   the compiler, with no condition on the reading (README.md, the
   section CLAIMS THAT DO NOT HOLD OF THE COMPILER).

   ON RUNS: reach not shown. On runs of Simplify on the tree's test
   units (a count outside this tree: the tester's table of reach,
   version 7, at the default flags, 975 units simplified), the premises
   that a run decides of the statement of the [Let] around it
   (SimplifyPhysEqualBindsSpec.v), which the count is of, not of this
   one, hold together on 153 of the 170 calls of [simplify_phys_equal];
   [argument_typed], [well_formed_input], that the environment does not
   know the variable bound, [typing_env_well_formed], [typing_env_fits]
   and [binding_keeps] are not decided on the calls whose environment
   does not read, and [binding_keeps] only in part on the others.

   Under the readings, the groups [makers] (SimplifyContractsSpec.v),
   [accumulator] (SimplifyAccumulatorContractsSpec.v) and
   [physical_equality] (SimplifyPhysEqualContractsSpec.v): if
   the inputs read as the model's, and [simplify_phys_equal] returns,
   its result reads as a decision that is right of the model's term of
   physical equality (SimplifyOutcomeSpec.v). For both answers of the
   prover: [Proved b], where the term becomes the constant of the
   answer; [Unknown], where it stays and its variable has the type of
   the two booleans.

   NOT COVERED: two arguments that are both the poison constant of one
   kind (the premise [~ two_poisons_of_one_kind]). The case is recorded
   in the head of the model's types/provers/FlambdaProvers.v (235 to
   240) and by the test (tests/semantics/types/provers_difftest.ml 1172
   to 1179; provers_difftest.expected 803 to 805), beside the recorded
   discrepancy P1-1 of the compiler against the model, which is of a
   poison against another constant.

   NOT COVERED: an accumulator whose typing environment is bottom (the
   premise [is_bottom tenv = false], which [make_variable] takes).

   THE VARIABLE OF THE RESULT IS FRESH: the accumulator has no type for
   it (the premise [type_of_variable R dacc x = None], which
   [make_variable] takes).

   WHERE A RUN OF THE MODEL'S TERM HAS NO VALUE, NOTHING IS ASKED OF THE
   DECISION; the result must still read as one. A run compares tagged
   immediates, imported exceptions and locations of the heap (objects
   with an identity), each with the others and with an immutable
   allocated value. On two immutable allocated values, and on null or
   poison against anything, it has no value (decision D19, open). So a
   poison against a constant that is no poison of its kind (the
   discrepancy P1-1 is of a poison against another constant) is
   covered, and nothing is asked of it.

   NOT SAID: that [simplify_phys_equal] returns; what the caller does
   with the result, and [recover_comparison_primitive], which runs
   before it. The limits of every theorem over the contracts are in the
   head of SimplifyContractsSpec.v. No premise is on the machine width:
   the constants and the type of this function are of 0 and 1.

   The proof is in SimplifyPhysEqualProofs.v. This file follows no file
   of the compiler. *)

From OxCamlFlambda2 Require FlambdaModel.
From OxCamlFlambda2Types Require FlambdaTypeGrammar FlambdaTypingEnv
  FlambdaProversSpec FlambdaSimplifyPrimitivesSpec.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Simplify_binary_primitive.
From SimplifyPort.decl Require Bound_var Debuginfo Downwards_acc Flambda
  Flambda2_types Flambda_primitive Simple Simplify_primitive_result.
From SimplifyPortAgainstModel Require Export
  SimplifyAccumulatorContractsSpec SimplifyPhysEqualContractsSpec.

(* [term] is the term that Simplify is given, [x] the variable of the
   result. The model's term is the physical equality [op] of what the
   two arguments of [term] read as. *)
Definition simplify_phys_equal_correct_statement : Prop :=
  forall R : readings,
    makers R -> accumulator R -> physical_equality R ->
    forall (op : P.equality_comparison) (dacc : DA.t) (term : Named.t)
      (dbg : Debuginfo.t) (arg1 : Simple.t) (arg1_ty : T.t)
      (arg2 : Simple.t) (arg2_ty : T.t) (x : Bound_var.t)
      (tenv : FlambdaTypingEnv.Typing_env.t)
      (arg1_m : FlambdaModel.simple)
      (ty1_m : FlambdaTypeGrammar.flambda_type)
      (arg2_m : FlambdaModel.simple)
      (ty2_m : FlambdaTypeGrammar.flambda_type),
      phys_equal_inputs_read R dacc term op arg1 arg1_ty arg2 arg2_ty tenv
        arg1_m ty1_m arg2_m ty2_m ->
      FlambdaSimplifyPrimitivesSpec.argument_type tenv arg1_m ty1_m ->
      FlambdaSimplifyPrimitivesSpec.argument_type tenv arg2_m ty2_m ->
      FlambdaProversSpec.well_formed_input tenv ty1_m ->
      FlambdaProversSpec.well_formed_input tenv ty2_m ->
      ~ two_poisons_of_one_kind ty1_m ty2_m ->
      FlambdaTypingEnv.Typing_env.is_bottom tenv = false ->
      type_of_variable R dacc x = None ->
      if_returns
        (SimplifyPort.Simplify_binary_primitive.simplify_phys_equal op dacc
           term dbg arg1 arg1_ty arg2 arg2_ty x)
        (fun r : SPR.t =>
           exists a : decision,
             result_reads R term x r a
             /\ decision_correct tenv (phys_equal op arg1_m arg2_m) a).
