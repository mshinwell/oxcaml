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


(* THE MEET OF AN ARM OF A [Switch] AT ONE CALL, WITH EACH PREMISE ON
   THE MEET ASKED OF THAT CALL ALONE.

   WHAT IT ANSWERS. [arm_meet_states_statement]
   (SimplifyArmMeetCallsPortSpec.v) takes the group [meet_claims],
   which is of each call of the meet (THE LIMITS, 5, of the head of
   that file): where a field of the group is false of one call, that
   statement says nothing. HERE THE TWO FIELDS OF THE GROUP ARE TAKEN
   AT THE CALL OF THE ARM ALONE, as premises on that call.

   WHAT IS HERE.
   - [arm_meet_at_call_statement]: the conclusion of
     [arm_meet_states_statement], word for word, from FOUR PREMISES ON
     THE CALL and the two properties of [good]. The four:
     [meet_witness_calls] and [meet_bottom_calls]
     (SimplifyMeetClaimsCallsPortSpec.v), [meet_kept_calls]
     (SimplifyArmMeetCallsPortSpec.v) and [meet_terms_calls]
     (SimplifyTermsCallsPortSpec.v).
   - [arm_meet_at_call_gives_states_statement]: this statement gives
     [arm_meet_states_statement]. So it asks no more of the meet than
     that one; and it asks nothing of another call of the meet.
   The statements are proved in SimplifyArmMeetAtCallProofs.v.

   WHAT THE STATEMENT TAKES AND SAYS. What it says is what
   [arm_meet_states_statement] says, and the head of
   SimplifyArmMeetCallsPortSpec.v says it in the words of its
   definition: one call [T.meet te ty sty], asked from a state [s0];
   the readings of what is given are at the state of the call, the
   reading of what is answered at the state after; nothing is said
   where the run raises or is out of fuel, nor where the environment
   read has a type with an extension that has an equation.
   What it takes of the meet is the four premises, EACH OF THIS CALL,
   each said in the words of its definition in the head of its file.
   EACH IS ASSUMED WHERE THE STATEMENT TAKES IT; NONE IS PROVED HERE.
   [good_meet_valued] and [good_kept_by_meets]
   (SimplifyApplyContSpec.v) are of the property [good] of the
   starts, as the landed lemma [arm_meet_w] takes them.

   WHAT MAY NOT HOLD OF THE COMPILER, as far as it is known: of each
   premise, the head of its file.
   - [meet_terms_calls] is the sentence, at a call, of a field that
     IS RECORDED AS NOT HOLDING OF THE COMPILER (README.md, the
     section CLAIMS THAT DO NOT HOLD OF THE COMPILER, the entry AN
     EQUATION OR A MEET AFTER THE CURRENT UNIT CHANGES).
   - THE MEET IS ASSUMED: the paragraph of that name in the head of
     SimplifyArmMeetCallsPortSpec.v. What it says of [meet_claims] is
     to be read here of the two premises [meet_witness_calls] and
     [meet_bottom_calls], OF THIS CALL.
   - WHAT A COUNT ON RUNS FOUND AT THIS CALL: the head of
     SimplifyArmMeetCallsPortSpec.v, at the words WHAT A COUNT ON
     RUNS FOUND AT THE MEET OF AN ARM. It is of [meet_terms_calls]
     only. NOTHING WAS COUNTED of the three other premises.

   THE LIMITS.
   1. A PREMISE IS NOT A FACT. Nothing here shows a premise of a call
      of the compiler.
   2. ONE CALL. The statement is of the meet of one arm. The fold
      over the arms, the action of an arm and the way down of the
      [Switch] in the form of the states are not here.
   3. THIS FILE STATES HELPERS, NOT A CASE OF THE INDUCTION OVER A
      TERM.
   4. WHAT IS GAINED OVER [arm_meet_states_statement] IS ONLY THIS:
      where a field of [meet_claims] is false of ANOTHER call of the
      meet, that statement says nothing, and this one still speaks
      of this call. Each premise is still of each fuel and of each
      state with [ok] that [s0] stays to and that holds the inputs,
      and not of the states of a run only.

   WHERE THE TEXT IS FROM. The premises on the readings and the
   conclusion of [arm_meet_at_call_statement] are those of
   [arm_meet_states_statement] (SimplifyArmMeetCallsPortSpec.v),
   which repeats the statement of the landed lemma [arm_meet_w]
   (SimplifySwitchWithinProofs.v), written for these proofs. The
   statement asks ONE call of the text, and no order of calls.
   No function of the compiler is transcribed in this file. *)

From Stdlib Require Import ZArith Bool List.
From SimplifyPort Require Import Port_monad Kit_laws.
From SimplifyPort.decl Require Flambda2_types Name Or_bottom.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaMapSpec FlambdaValueSpec FlambdaHeapSpec FlambdaSemanticsSpec
  FlambdaClosuresSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaBindingTime FlambdaTypingEnv
  FlambdaTypingEnvSpec FlambdaTypingEnvKindedSpec FlambdaProversSpec
  FlambdaMeetSpec FlambdaMeetKeepsSpec.
From SimplifyPortAgainstModel Require Import FlambdaModelTagsSpec
  FlambdaModelExitsSpec SimplifyTypingEnvContractsSpec
  SimplifyApplyContSpec.
From SimplifyPortAgainstModel Require Export SimplifyReadingsSpec
  SimplifyMachineSpec SimplifyCodesSpec SimplifyCodesDecl SimplifyStatesSpec
  SimplifyMachineReadingsSpec SimplifyEnvironmentsMachineSpec
  SimplifyEnvironmentsPortSpec SimplifyJoinEquationsStatesSpec
  SimplifyTermsCallsSpec SimplifyTermsCallsPortSpec
  SimplifyArmMeetCallsSpec SimplifyArmMeetCallsPortSpec
  SimplifyMeetClaimsCallsSpec SimplifyMeetClaimsCallsPortSpec.
Import ListNotations.

(* THE MEET OF ONE ARM AT ONE CALL, FROM FOUR PREMISES ON THAT CALL:
   the conclusion of [arm_meet_states_statement]
   (SimplifyArmMeetCallsPortSpec.v), from the states that [s0] stays
   to, with the reading of the state of the call for the environment
   and the two types given and the reading of the state after for
   the environment answered. *)
Definition arm_meet_at_call_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings)
    (good : Typing_env.t -> static_env -> env -> Prop),
    good_meet_valued good -> good_kept_by_meets good ->
    forall (te : T.Typing_env.t) (ty sty : T.t) (s0 : ocaml_state),
      meet_witness_calls St Rs te ty sty s0 ->
      meet_bottom_calls St Rs te ty sty s0 ->
      meet_kept_calls St Rs te ty sty s0 ->
      meet_terms_calls St Rs te ty sty s0 ->
      later_ok St s0 (te, ty, sty) (T.meet te ty sty)
        (fun s r s' =>
           forall (tenv : Typing_env.t) (s_m c_m : simple)
             (ty_m : flambda_type) (d : Z),
             env_reads (Rs s) te tenv ->
             typing_env_fits tenv ->
             no_extensions tenv ->
             Typing_env.mem_simple (Some Name_mode.normal) tenv s_m = true ->
             simple_of_kind tenv s_m (Naked_number Kind_naked_immediate) ->
             Typing_env.type_simple_in_term_exn tenv (Some Name_mode.normal)
               s_m
             = Some (Some (ty_m, c_m)) ->
             type_reads (Rs s) ty ty_m ->
             type_reads (Rs s) sty (this_naked_immediate d) ->
             match r with
             | SimplifyPort.decl.Or_bottom.Bottom =>
               arm_not_taken good tenv s_m d
             | SimplifyPort.decl.Or_bottom.Ok (_, env_d) =>
               exists tenv_d : Typing_env.t,
                 env_reads (Rs s') env_d tenv_d
                 /\ (forall outers : list (Typing_env.t * env),
                       outers_known tenv outers ->
                       arm_starts (within_all good outers)
                         (within_all good outers) tenv s_m d tenv_d)
                 /\ (forall x : simple,
                       Typing_env.mem_simple (Some Name_mode.normal) tenv_d x
                       = Typing_env.mem_simple (Some Name_mode.normal) tenv
                           x)
                 /\ typing_env_fits tenv_d
                 /\ typing_env_kept tenv tenv_d
             end).

(* THIS STATEMENT GIVES THE ONE THAT TAKES THE GROUP [meet_claims]. *)
Definition arm_meet_at_call_gives_states_statement : Prop :=
  arm_meet_at_call_statement -> arm_meet_states_statement.
