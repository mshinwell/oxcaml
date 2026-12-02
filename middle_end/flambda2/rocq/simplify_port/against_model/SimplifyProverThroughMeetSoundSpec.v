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

(* A PROVER THROUGH THE MEET, OF A PROVER THAT ANSWERS AS THE MODEL'S.

   WHICH JOIN AND WHICH MEET. The statements of this file are of
   Simplify run with the n-way join and the meet of
   types/meet_and_n_way_join.ml, which run together where
   Flambda_features.join_algorithm () answers N_way (for example with
   -flambda2-join-algorithm n-way, or with -flambda2-match-in-match).
   The default flags, at every optimisation level, run instead the
   binary join (types/join_levels_old.ml) and the meet of
   types/meet_and_join.ml; the model has neither, and these statements
   are not about the compiler run that way.

   The claims of a prover that Simplify calls through the meet have one
   shape ([through_meet_claim], SimplifyBinaryIntArithKindsCorrectSpec.v):
   from every state with [ok] that holds the input, where the call
   returns, for every input of the model that the input reads as AT THE
   STATE BEFORE, the answer is COVERED, AT THE STATE AFTER, by what the
   model's prover answers. What is covered
   is the claim's own. Here:

   1. THE SHAPE IS MONOTONE in what is asked of the answer: a claim of
      that shape with a relation that implies [covered] gives the claim
      with [covered] ([through_meet_claim_monotone]). So each claim of
      that shape follows from one in which the answer of the compiler
      READS AS the model's answer, where that reading implies covered.

   2. FOR THE NUMBERS ([numbers_covered]): the answer of the compiler
      answers as the model's ([numbers_agree]): where the compiler
      answers a set, the model answers a set, and each number of the
      model's set in range is read from a number of the compiler's set;
      where the compiler answers [Invalid], the model answers
      [Invalid]. Of [Need_meet] nothing is asked. That implies
      [numbers_covered] ([numbers_agree_covers]), and so the claim of
      the prover of a kind of integers, tagged or naked (a
      [standard_int], [arith_kind_prover]), follows from the same claim
      with [numbers_agree] ([binary_int_arith_kind_prover_sound]).

   WHAT STAYS ASSUMED: that the compiler's prover answers as the
   model's, in that sense, from every state with [ok] that holds its
   input. That is what the tests compare (the comments of
   [arith_kind_prover]). No theorem of the model is needed: only the
   definition of [possible_of_answer] (FlambdaModelIntArithKindsSpec.v).
   The other provers through the meet (Is_null, Array_length,
   Untag_immediate, Unbox_number, an immutable Block_load, the two
   projections) take the same shape, each with its own [covered]; each
   is then a [numbers_agree_covers] of its own, by 1. *)

From Stdlib Require Import ZArith Bool List.
From SimplifyPort Require Import Port_monad.
From SimplifyPortAgainstModel Require Import SimplifyReadingsSpec
  SimplifyCodesDecl SimplifyStatesSpec SimplifyStateLawsMachineSpec
  FlambdaModelIntArithKindsSpec SimplifyBinaryIntArithKindsCorrectSpec.
From OxCamlFlambda2 Require Import FlambdaKindModel FlambdaPrimitiveSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar FlambdaTypingEnv
  FlambdaProvers.
Import ListNotations.

Definition through_meet_claim_monotone_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings) (X A Xm Am : Type)
    (CX : dcoded X) (call : X -> M A) (model : Xm -> Am)
    (input_reads : readings -> X -> Xm -> Prop)
    (same covered : readings -> Am -> A -> Prop),
    (forall (R : readings) (am : Am) (a : A), same R am a -> covered R am a) ->
    @through_meet_claim St Rs X A Xm Am CX call model input_reads same ->
    @through_meet_claim St Rs X A Xm Am CX call model input_reads covered.

(* THE ANSWER OF THE COMPILER ANSWERS AS THE MODEL'S, for the numbers. *)
Definition numbers_agree {cn cs cp : dcode}
    (Nk : gnum_readings (dEl cn) (dEl cs) (dEl cp)) (w : Z)
    (answer_m : option (Meet_shortcut.t (list Z)))
    (answer : T.meet_shortcut (dEl cs)) : Prop :=
  match answer with
  | T.Known_result nums =>
    exists imms : list Z,
      answer_m = Some (Meet_shortcut.Known_result imms)
      /\ forall i : Z,
           In i imms ->
           in_range w i = true ->
           exists c : dEl cn, In c (n_contents Nk nums) /\ n_value Nk c = i
  | T.Invalid => answer_m = Some Meet_shortcut.Invalid
  | T.Need_meet => True
  end.

Definition numbers_agree_covers_statement : Prop :=
  forall (cn cs cp : dcode) (Nk : gnum_readings (dEl cn) (dEl cs) (dEl cp))
    (w : Z) (answer_m : option (Meet_shortcut.t (list Z)))
    (answer : T.meet_shortcut (dEl cs)),
    numbers_agree Nk w answer_m answer ->
    numbers_covered Nk w answer_m answer.

Definition binary_int_arith_kind_prover_sound_statement : Prop :=
  forall (cn cs cp : dcode) (o : arith_kind_ops cn cs cp)
    (Nk : gnum_readings (dEl cn) (dEl cs) (dEl cp)) (St : states)
    (Rs : ocaml_state -> readings) (km : standard_int),
    through_meet_claim St Rs
      (fun x : T.Typing_env.t * T.t => ko_prover o (fst x) (snd x))
      (fun xm : Typing_env.t * flambda_type =>
         kind_prover km (fst xm) (snd xm))
      prover_input_reads
      (fun _ answer_m answer => numbers_agree Nk (int_width km) answer_m answer)
    -> arith_kind_prover o Nk St Rs km.
