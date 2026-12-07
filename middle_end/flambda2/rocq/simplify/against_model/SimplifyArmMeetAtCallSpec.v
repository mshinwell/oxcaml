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


(* The theorems here are about the call of [T.meet] that Simplify makes for
   one arm on the way down of a [Switch]: the meet of the scrutinee's type
   with the type of the arm's discriminant. README.md explains the terms
   reading, the form of the states and anchored premises.

   [arm_meet_at_call_statement] concludes what [arm_meet_states_statement]
   (SimplifyArmMeetCallsPortSpec.v) concludes. Where the meet answers
   [Bottom], the arm is not taken ([arm_not_taken]). Where it answers an
   environment, that environment has a reading [tenv_d] such that a run
   starts under [tenv_d] from each start at which the scrutinee has the
   value of the discriminant ([arm_starts]), and [tenv_d] keeps the
   environment given ([typing_env_kept]). [arm_meet_states_statement]
   takes the group [meet_claims] (SimplifyEnvironmentsPortSpec.v) of every
   call of the meet; this theorem takes its two fields on this call alone, as
   [meet_witness_calls] and [meet_bottom_calls]
   (SimplifyMeetClaimsCallsPortSpec.v). It also assumes [meet_kept_calls]
   (SimplifyArmMeetCallsPortSpec.v) and [meet_terms_calls]
   (SimplifyTermsCallsPortSpec.v) of this call, and [good_meet_valued] and
   [good_kept_by_meets] (SimplifyApplyContSpec.v) of [good].

   Its premises on the readings and its conclusion are those of
   [arm_meet_states_statement], which repeats the lemma [arm_meet_w]
   (SimplifySwitchWithinProofs.v). No function of the compiler is
   transcribed here; the proofs are in SimplifyArmMeetAtCallProofs.v. *)

From Stdlib Require Import ZArith Bool List.
From Simplify Require Import Port_monad Kit_laws.
From Simplify.decl Require Flambda2_types Name Or_bottom.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec FlambdaValueSpec FlambdaHeapSpec FlambdaSemanticsSpec
  FlambdaClosuresSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaBindingTime FlambdaTypingEnv
  FlambdaTypingEnvSpec FlambdaTypingEnvKindedSpec FlambdaProversSpec
  FlambdaMeetSpec FlambdaMeetKeepsSpec.
From SimplifyAgainstModel Require Import FlambdaModelTagsSpec
  FlambdaModelExitsSpec SimplifyTypingEnvContractsSpec
  SimplifyApplyContSpec.
From SimplifyAgainstModel Require Export SimplifyReadingsSpec
  SimplifyMachineSpec SimplifyCodesSpec SimplifyCodesDecl SimplifyStatesSpec
  SimplifyMachineReadingsSpec SimplifyEnvironmentsMachineSpec
  SimplifyEnvironmentsPortSpec SimplifyJoinEquationsStatesSpec
  SimplifyTermsCallsSpec SimplifyTermsCallsPortSpec
  SimplifyArmMeetCallsSpec SimplifyArmMeetCallsPortSpec
  SimplifyMeetClaimsCallsSpec SimplifyMeetClaimsCallsPortSpec.
Import ListNotations.

(* At every fuel, wherever [T.meet te ty sty] returns from a state with [ok]
   that comes after [s0] and holds [te], [ty] and [sty], the conclusion holds
   for readings of the inputs at that state; in the [Ok] case the environment
   answered has a reading at the state after. *)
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
             (* CR-someday mshinwell: This premise leaves out a reading [tenv]
                that has a type with an extension that has an equation. The
                comment on [no_extensions] (SimplifyTypingEnvContractsSpec.v)
                says which environments have one. *)
             no_extensions tenv ->
             Typing_env.mem_simple (Some Name_mode.normal) tenv s_m = true ->
             simple_of_kind tenv s_m (Naked_number Kind_naked_immediate) ->
             Typing_env.type_simple_in_term_exn tenv (Some Name_mode.normal)
               s_m
             = Some (Some (ty_m, c_m)) ->
             type_reads (Rs s) ty ty_m ->
             type_reads (Rs s) sty (this_naked_immediate d) ->
             match r with
             | Simplify.decl.Or_bottom.Bottom =>
               arm_not_taken good tenv s_m d
             | Simplify.decl.Or_bottom.Ok (_, env_d) =>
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

(* [arm_meet_at_call_statement] gives [arm_meet_states_statement], so it
   asks no more of the meet than that statement. *)
Definition arm_meet_at_call_gives_states_statement : Prop :=
  arm_meet_at_call_statement -> arm_meet_states_statement.
