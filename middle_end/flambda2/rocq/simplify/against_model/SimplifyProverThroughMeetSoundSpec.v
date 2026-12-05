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

(* The theorems here, proved in SimplifyProverThroughMeetSoundProofs.v, are
   about [through_meet_claim] (SimplifyBinaryIntArithKindsCorrectSpec.v), the
   form of the claims on a prover that Simplify calls through the meet. Such a
   claim says: from every state with [ok] that holds the input, if the call
   returns, then for every input of the model that [input_reads] relates to
   the input under the readings of the state before, [covered] relates the
   answer of the model's prover on it to the answer of the call, under the
   readings of the state after. Each claim gives its own [covered]. README.md
   explains the terms reading, contract, model and Rocq text of Simplify.

   - [through_meet_claim_monotone]: a claim with a relation that implies
     [covered] gives the claim with [covered].
   - [numbers_agree_covers]: [numbers_agree] implies [numbers_covered].
   - [binary_int_arith_kind_prover_sound]: [arith_kind_prover], the claim on
     the prover of a kind of integers, tagged or naked, follows from the same
     claim with [numbers_agree] in place of [numbers_covered].

   The statements are about Simplify run with the n-way join and the meet of
   types/meet_and_n_way_join.ml, which the compiler runs where
   Flambda_features.join_algorithm () answers N_way (for example with
   -flambda2-join-algorithm n-way or -flambda2-match-in-match). By default it
   runs the binary join of types/join_levels_old.ml and the meet of
   types/meet_and_join.ml, which the model does not have. *)

From Stdlib Require Import ZArith Bool List.
From Simplify Require Import Port_monad.
From SimplifyAgainstModel Require Import SimplifyReadingsSpec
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

(* The compiler's [answer] agrees with the model's [answer_m]: if the compiler
   answers a set, the model answers a set, and each of its numbers in range of
   the width [w] is the value by [Nk] of a number of the compiler's set; if the
   compiler answers [Invalid], so does the model. Nothing is asked of
   [Need_meet]. *)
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

(* No statement of this folder gives its premise, the claim with
   [numbers_agree], of a call of the compiler. *)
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
