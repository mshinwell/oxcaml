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


(* This file states, in the form of the states, what the call of [T.meet]
   for one arm of a [Switch] answers. On the way down of a [Switch],
   [simplify_switch] (Simplify_switch_expr.v line 1681;
   simplify/simplify_switch_expr.ml line 1051) meets the type of the
   scrutinee with the type of the discriminant of each arm, in the typing
   environment of the accumulator. Where the meet answers [Bottom] the arm
   is left out; otherwise the environment answered is that of the arm.
   README.md explains the terms reading, contract, the form of the states,
   over a machine, [stays], [typing_env_fits] and [typing_env_kept]. The
   proofs are in SimplifyArmMeetCallsPortProofs.v.

   [arm_meet_states_statement] repeats the statement of the lemma
   [arm_meet_w] (SimplifySwitchWithinProofs.v) at one call of the meet,
   with a reading at each state. In place of the group [environments] that
   the lemma takes, it assumes the contracts [meet_claims] and two premises
   on the call, [meet_kept_calls] and [meet_terms_calls]
   (SimplifyTermsCallsPortSpec.v); like the lemma, it assumes
   [good_meet_valued] and [good_kept_by_meets] of [good].
   [meet_kept_calls] repeats the field [meet_kept] in the form of
   [meet_terms_calls]. The other statements relate these premises:
   [port_meet_kept_calls_iff_statement] to the form over a machine,
   [meet_keeps_gives_kept_calls_statement] to [meet_keeps_calls], and the
   two statements of section 3 to the group [environments], at a reading
   that is the same at every state. *)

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
  SimplifyArmMeetCallsSpec.
Import ListNotations.

(* ======================================================================== *)
(* 1. The premise on a call of the meet                                     *)
(* ======================================================================== *)

(* A premise on a call of [T.meet] after [s0]: under the conditions of
   [meet_kept] on readings of the inputs at the call, each reading of the
   type and environment answered, at the state after, has its conclusion. *)
Definition meet_kept_calls (St : states) (Rs : ocaml_state -> readings)
    (te : T.Typing_env.t) (ty1 ty2 : T.t) (s0 : ocaml_state) : Prop :=
  later_ok St s0 (te, ty1, ty2) (T.meet te ty1 ty2)
    (fun s answer s' =>
       forall (tenv : Typing_env.t) (t1 t2 : flambda_type),
         meet_asked (Rs s) te ty1 ty2 tenv t1 t2 ->
         forall (ty : T.t) (te' : T.Typing_env.t) (tenv' : Typing_env.t)
           (t : flambda_type),
           answer = Simplify.decl.Or_bottom.Ok (ty, te') ->
           env_reads (Rs s') te' tenv' ->
           type_reads (Rs s') ty t ->
           no_extensions tenv ->
           equation_names_with_kinds t1 = [] ->
           equation_names_with_kinds t2 = [] ->
           one_constant t1 \/ one_constant t2 ->
           typing_env_kept tenv tenv' /\ type_fits tenv' t
           /\ kind t = kind t1).

(* This is [gmeet_kept_calls] (SimplifyArmMeetCallsSpec.v) taken at the
   machine of the text and the declared [T.meet]. *)
Definition port_meet_kept_calls (St : states)
    (Rs : ocaml_state -> readings) (te : T.Typing_env.t) (ty1 ty2 : T.t)
    (s0 : ocaml_state) : Prop :=
  gmeet_kept_calls opaque0 El_o0 opaque1 El_o1 port_machine St
    (dcode_of T.Typing_env.t) (dcode_of T.t)
    (fun s => port_readings (Rs s)) T.meet te ty1 ty2 s0.

(* The instance is [meet_kept_calls]. *)
Definition port_meet_kept_calls_iff_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings) (te : T.Typing_env.t)
    (ty1 ty2 : T.t) (s0 : ocaml_state),
    port_meet_kept_calls St Rs te ty1 ty2 s0
    <-> meet_kept_calls St Rs te ty1 ty2 s0.

(* [meet_keeps_calls] (SimplifyJoinEquationsStatesSpec.v), which asks the
   same of the answer under fewer conditions, gives [meet_kept_calls]. *)
Definition meet_keeps_gives_kept_calls_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings) (te : T.Typing_env.t)
    (ty1 ty2 : T.t) (s0 : ocaml_state),
    meet_keeps_calls St Rs te ty1 ty2 s0 ->
    meet_kept_calls St Rs te ty1 ty2 s0.

(* ======================================================================== *)
(* 2. The meet of an arm, in the form of the states                         *)
(* ======================================================================== *)

(* If the meet answers [Bottom], no [good] start under [tenv] gives [s_m] the
   value [d]. Otherwise some reading [tenv_d] of the environment answered
   keeps [tenv], has the same simples as [tenv] at the normal name mode, and
   satisfies [arm_starts] for each list of outer environments [tenv] knows. *)
Definition arm_meet_states_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings)
    (good : Typing_env.t -> static_env -> env -> Prop),
    meet_claims St Rs ->
    good_meet_valued good -> good_kept_by_meets good ->
    forall (te : T.Typing_env.t) (ty sty : T.t) (s0 : ocaml_state),
      meet_kept_calls St Rs te ty sty s0 ->
      meet_terms_calls St Rs te ty sty s0 ->
      later_ok St s0 (te, ty, sty) (T.meet te ty sty)
        (fun s r s' =>
           forall (tenv : Typing_env.t) (s_m c_m : simple)
             (ty_m : flambda_type) (d : Z),
             env_reads (Rs s) te tenv ->
             typing_env_fits tenv ->
             (* CR-someday mshinwell: This premise leaves out the readings
                of the environment in which a type has an extension that
                has an equation ([no_extensions]). *)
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

(* ======================================================================== *)
(* 3. From the group [environments], at a reading that is the same at each  *)
(*    state                                                                 *)
(* ======================================================================== *)

(* Where the reading of every state is the reading [R] of [environments],
   its fields [meet_kept] and [meet_terms] give the two premises on every
   call of the meet, from every [s0]. *)
Definition environments_give_arm_meet_calls_statement : Prop :=
  forall (R : readings) (name_of : Simplify.decl.Name.t -> option name)
    (subkind_of :
       Simplify.decl.Flambda_kind.With_subkind.t ->
       option (flambda_kind * param_subkind)),
    environments R name_of subkind_of ->
    forall (St : states) (Rs : ocaml_state -> readings),
      (forall s : ocaml_state, Rs s = R) ->
      forall (te : T.Typing_env.t) (ty1 ty2 : T.t) (s0 : ocaml_state),
        meet_kept_calls St Rs te ty1 ty2 s0
        /\ meet_terms_calls St Rs te ty1 ty2 s0.

(* Where the reading of every state is [R], the fields [meet_answer_reads],
   [meet_ok] and [meet_bottom] of [environments] give the group
   [meet_claims]. *)
Definition environments_give_meet_claims_statement : Prop :=
  forall (R : readings) (name_of : Simplify.decl.Name.t -> option name)
    (subkind_of :
       Simplify.decl.Flambda_kind.With_subkind.t ->
       option (flambda_kind * param_subkind)),
    environments R name_of subkind_of ->
    forall (St : states) (Rs : ocaml_state -> readings),
      (forall s : ocaml_state, Rs s = R) -> meet_claims St Rs.
