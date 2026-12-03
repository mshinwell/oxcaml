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


(* THE MEET OF THE TYPE OF THE SCRUTINEE WITH THE TYPE OF THE
   DISCRIMINANT OF AN ARM OF A [Switch], AT ONE CALL OF A RUN, AT THE
   MACHINE OF SIMPLIFY'S ROCQ TEXT.

   WHAT IT IS OF. On the way down of a [Switch] the text calls
   [T.meet] once for each arm, on the typing environment of the
   accumulator, the type of the scrutinee and the type of the one
   naked immediate of the arm (in [simplify_switch]:
   Simplify_switch_expr.v 1681; simplify/simplify_switch_expr.ml
   1051). Where the meet answers [Bottom] the arm is left out; where
   it answers an environment, that is the environment of the arm.
   The landed lemmas [arm_meet] (SimplifySwitchProofs.v) and
   [arm_meet_w] (SimplifySwitchWithinProofs.v) say what that call
   answers in the form of all states and of one reading, from five
   fields of the group [environments]
   (SimplifyTypingEnvContractsSpec.v): [meet_answer_reads],
   [meet_ok], [meet_bottom], [meet_terms] and [meet_kept]. The field
   [meet_terms] IS RECORDED AS NOT HOLDING OF THE COMPILER (README.md,
   the section CLAIMS THAT DO NOT HOLD OF THE COMPILER, the entry AN
   EQUATION OR A MEET AFTER THE CURRENT UNIT CHANGES). HERE THE
   READING IS OF EACH STATE ([Rs], a function of the state) and what
   is taken of the meet is in the form of the states.

   WHAT IS HERE.
   - [meet_kept_calls], [port_meet_kept_calls]: the premise on a call
     of [T.meet] that says what the field [meet_kept] says, with its
     instance of the form over a machine (SimplifyArmMeetCallsSpec.v)
     and the statement that the two are one.
   - [arm_meet_states_statement]: the conclusion of [arm_meet_w] at
     one call of the meet, with the readings of the states.
   - [meet_keeps_gives_kept_calls_statement]: the stronger landed
     premise [meet_keeps_calls] (SimplifyJoinEquationsStatesSpec.v),
     without the additional model-side conditions of
     [meet_kept_calls], gives [meet_kept_calls].
   - [environments_give_arm_meet_calls_statement],
     [environments_give_meet_claims_statement]: at a reading that is
     the same at each state, the group [environments] gives the two
     premises on a call, and the group [meet_claims].
   The statements are proved in SimplifyArmMeetCallsPortProofs.v.

   WHAT [arm_meet_states_statement] TAKES, EACH AS ITS DEFINITION SAYS
   IT. EACH IS ASSUMED WHERE THE STATEMENT TAKES IT; NONE IS PROVED
   HERE.
   - [meet_claims] (SimplifyEnvironmentsPortSpec.v), of the record of
     states [St] and the readings [Rs]: OF EACH CALL OF THE MEET, at
     each state with [ok] that holds the inputs, and not of this call
     only. [meet_witness_ok]: on what is asked of a meet at the
     reading of the state of the call ([meet_asked]), where the meet
     answers a type and an environment, ONE reading of the two at the
     state after loses no value under a valuation of which the claims
     speak ([meet_valued]); and in the valuation that it gives, no
     name under a [Get_tag] relation of the answer holds an immediate
     (in full at the field; for that last part the field records no
     evidence). [meet_bottom_ok]: on what is asked of a meet, where
     it answers [Bottom], no value has both types under a valuation
     of which the claims speak.
   - [meet_kept_calls], of THIS call: the head of
     SimplifyArmMeetCallsSpec.v says it in the words of its
     definition.
   - [meet_terms_calls] (SimplifyTermsCallsPortSpec.v), of THIS call:
     where the meet answers a type and an environment, each reading
     of the two at the state after has the simples of the environment
     given at the normal name mode, and no other ([same_terms]).
   - [good_meet_valued] and [good_kept_by_meets]
     (SimplifyApplyContSpec.v) of the property [good] of the starts,
     as the landed lemma takes them.

   WHAT [arm_meet_states_statement] SAYS, IN THE WORDS OF ITS
   DEFINITION. Of one call [T.meet te ty sty] and a state [s0]. At
   each fuel and at each state [s] with [ok] that holds the three
   inputs and that [s0] stays to ([stays St s0 s]): WHERE THE RUN OF
   THE CALL FROM [s] RETURNS an answer at a state [s'], for each
   reading AT [s] of [te] as an environment [tenv] that fits and has
   no extension, of [ty] as a type [ty_m] and of [sty] as the type of
   one naked immediate [d], and for each simple [s_m] of the kind of
   naked immediates that [tenv] has at the normal name mode and whose
   type in terms is [ty_m] ([type_simple_in_term_exn]):
   - where the answer is [Bottom], no start under [tenv] gives [s_m]
     the value [d] ([arm_not_taken]);
   - where the answer is a type and an environment [env_d], THERE IS
     an environment [tenv_d] of the model that [env_d] reads as AT
     [s'], such that: from each start under [tenv] at which [s_m] has
     the value [d], a run starts under [tenv_d] with the same
     variables and some valuation, at each list of outer
     environments that [tenv] knows ([arm_starts] at [within_all]);
     [tenv_d] has the simples of [tenv] at the normal name mode, and
     no other; [tenv_d] fits; and [tenv_d] keeps [tenv]
     ([typing_env_kept]).
   NOTHING IS SAID where the run raises or is out of fuel, nor of a
   reading of the inputs that is not as above: NOTHING, so, where the
   environment read has a type with an extension that has an
   equation ([no_extensions]; the comment at that definition says
   which environments have one). The statement does not say that [s]
   is another state than [s0], nor that the text of Simplify makes
   the call.
   THE READINGS OF WHAT IS GIVEN ARE AT [s], THE STATE OF THE CALL,
   AND NOT AT [s0]; the reading of what is answered is at [s'], the
   state after. [s] is a state that [s0] stays to (at the states of
   record: that state or one after it).
   [s0] IS A STATE THAT THE USER OF THE STATEMENT GIVES: in a nest of
   calls it is the state at which the call before returned.

   THE MEET IS ASSUMED. The statement is of the declared [T.meet] of
   the port. Of the calls of that meet it takes as given the group
   [meet_claims] and the two premises on the call, as they are listed
   above; none is proved. The model has the meet of
   types/meet_and_n_way_join.ml only (README.md of this folder, at
   the words WHICH JOIN AND WHICH MEET). The model's own text of the
   compiler's meet (the compiler's choices, join depth 5, fuel 20 of
   each kind) has not [meet_expanded_head_sound]
   ([model_meet_not_sound_in_range_statement],
   FlambdaJoinMeetCarriedSpec.v 373 to 375). WHETHER THAT TOUCHES
   [meet_witness_ok] IS NOT SHOWN: no statement of this tree relates
   the two. The two model input triples satisfy
   [meet_inputs_well_formed] ([carried_inputs_statement]); this
   discharges that input guard, not the state/readings or
   call-result premises of [meet_witness_ok]. The valuation of each
   has [meet_valued] ([carried_valued_statement],
   FlambdaModelMeetCarriedValuedSpec.v): that guard, and no more.
   NOT SHOWN HERE: that the model's whole [model_meet] returns the
   offending result on these converted input types; that state
   readings identify a compiler call and its inputs and valuation
   with this instance; that that compiler call agrees with the
   model's text.
   [meet_claims] is of each call of the meet, at each fuel and at
   each state with [ok] that holds the inputs, where the call
   returns: where a field of it is false of one call, the premise is
   false and the statement here says nothing; that does not refute
   the statement. It is not shown that a compiler term can give the
   meet the counterexample's inputs and valuation.

   WHAT MAY NOT HOLD OF THE COMPILER, as far as it is known.
   - [meet_terms_calls]: the field [meet_terms] is recorded as not
     holding where the current unit changes before the meet (the
     entry named above). The premise is of the call and of each
     reading of the answer at the state after; the head of
     SimplifyTermsCallsPortSpec.v says what is known of it.
   - [meet_kept_calls]: the head of SimplifyArmMeetCallsSpec.v.
   - [meet_claims]: the paragraph THE MEET IS ASSUMED, and the
     comments at its two fields.
   - A reading [Rs] that does not follow the tables of a state: the
     statement asks nothing of the readings but what its premises
     ask.

   WHAT A COUNT ON RUNS FOUND AT THE MEET OF AN ARM, of the premise
   [meet_terms_calls] ONLY. A COUNT IS NOT THE PREMISE: what this one
   does not show is at the end of this paragraph. It was made by a
   test outside this tree (no file of this tree records it), on 1
   December 2026, on the compiler of this tree, with probes before
   and after the call that the text ports
   (simplify/simplify_switch_expr.ml, line 1051). IT IS A COUNT AT
   THE COMPILER'S MEET, and not at a run of Simplify's Rocq text.
   THE PROGRAMS, eight sets. The four sets OF THE N-WAY JOIN are run
   with the join algorithm set to the n-way one; the four DEFAULT
   SETS are run with no setting of it. A ROW HAS THE FOUR SETS OF
   THE N-WAY JOIN, THEN A DOUBLE BAR, THEN THE FOUR DEFAULT SETS. In
   each four: the tests; the tests at -O3; the standard library; the
   standard library at -O3. The tests are the 1021 .fl units of the
   tests of this tree (975 of them are simplified), one process a
   unit. The standard library is its 79 implementations, each
   compiled by the compiler's own driver with the tree's own rules.
   WHICH MEET RAN AT A CALL IS NOT RECORDED. What the count has is
   the join algorithm that the compiler answered at the end of each
   process: N_way in each process of the four sets of the n-way
   join, Binary in each process of the four default sets. README.md
   of this folder, at the words WHICH JOIN AND WHICH MEET, says
   which meet the compiler runs with each, and which one the model
   has. Where the compiler answers Binary, its meet is, by that
   paragraph, one that the model has not: A CALL THAT IS COUNTED IN
   A DEFAULT SET IS NOT EVIDENCE OF THE MODEL'S MEET.
   THE CALLS. The call was made, and returned, at
     2309 | 2832 | 35452 | 38563 || 2309 | 2832 | 35452 | 38563
   calls. It answered [Bottom], where the premise asks nothing, at
     176 | 239 | 703 | 755 || 176 | 239 | 703 | 755
   of them, and a type and an environment at
     2133 | 2593 | 34749 | 37808 || 2133 | 2593 | 34749 | 37808
   WHAT WAS COMPARED: the names that are members, at the normal name
   mode, of the environment given and of the environment answered,
   BY THE COMPILER'S OWN MEMBERSHIP (that of a simple is that of its
   name; THE COERCION OF A SIMPLE IS NOT READ). The names asked are
   those that the levels of one of the two environments define or
   give an equation, and the symbols that one of the two defines.
   The environment answered was the very value given, and no name
   was asked, at
     175 | 237 | 701 | 751 || 175 | 237 | 701 | 751
   calls; it was another value at
     1958 | 2356 | 34048 | 37057 || 1958 | 2356 | 34048 | 37057
   A NAME LOST OR ADDED: at no call, in each set.
   WHAT THE COUNT DOES NOT SHOW. It is of the states at which those
   runs made the call; the premise is of each state with [ok] that
   [s0] stays to and that holds the inputs. It asks the membership
   as the compiler answers it, of the names listed; the premise is
   of each reading and of each simple. NOTHING WAS COUNTED AT THIS
   CALL of [meet_kept_calls], of [meet_claims], nor of whether the
   environment given has a type with an extension.

   THE LIMITS.
   1. A PREMISE IS NOT A FACT. Nothing here shows a premise of a call
      of the compiler.
   2. ONE CALL. The statement is of the meet of one arm. The fold
      over the arms, the action of an arm and the way down of the
      [Switch] in the form of the states are not here.
   3. THIS FILE STATES HELPERS, NOT A CASE OF THE INDUCTION. The
      statement [simplify_switch_down_correct_statement] in
      SimplifySwitchCorrectSpec.v still takes the group
      [environments] at one reading.
   4. THE STATEMENTS FROM THE GROUP are of a reading that is the same
      at each state ([forall s, Rs s = R]): they say that, there, the
      form of the states asks no more of the meet than the landed
      lemma took.
   5. [meet_claims] IS TAKEN OF EACH CALL OF THE MEET, as the group
      is, and the two premises on the call are of this call. A form
      of the statement that takes the two fields of [meet_claims] at
      this call alone would ask less of the meet. IT IS NOT MADE.

   WHERE THE TEXT IS FROM. [arm_meet_states_statement] repeats the
   statement of the landed lemma [arm_meet_w]
   (SimplifySwitchWithinProofs.v), which is written for these proofs:
   its premises on the readings and its conclusion, with the reading
   at the state of the call for what is given and at the state after
   for what is answered, and with [meet_claims] and the two premises
   on the call in the place of the group [environments].
   [meet_kept_calls] repeats the field [meet_kept] of [environments]
   (SimplifyTypingEnvContractsSpec.v) in the form of
   [meet_terms_calls] (SimplifyTermsCallsPortSpec.v). The statements
   from the group are of a reading that is the same at each state,
   which is how the landed lemma takes the group. The statement asks
   ONE call of the text, and no order of calls.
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
  SimplifyArmMeetCallsSpec.
Import ListNotations.

(* ======================================================================== *)
(* 1. The premise on a call of the meet                                     *)
(* ======================================================================== *)

(* THE PREMISE "THIS MEET KEEPS THE ENVIRONMENT, WHERE NO TYPE HAS AN
   EXTENSION AND ONE OF THE TWO IS THE TYPE OF ONE CONSTANT": asked
   from the states that [s0] stays to. On what is asked of a meet at
   the state of the call ([meet_asked]), where it answers a type and
   an environment, each reading of the two at the state after has
   what the field [meet_kept] says, under the conditions of that
   field. *)
Definition meet_kept_calls (St : states) (Rs : ocaml_state -> readings)
    (te : T.Typing_env.t) (ty1 ty2 : T.t) (s0 : ocaml_state) : Prop :=
  later_ok St s0 (te, ty1, ty2) (T.meet te ty1 ty2)
    (fun s answer s' =>
       forall (tenv : Typing_env.t) (t1 t2 : flambda_type),
         meet_asked (Rs s) te ty1 ty2 tenv t1 t2 ->
         forall (ty : T.t) (te' : T.Typing_env.t) (tenv' : Typing_env.t)
           (t : flambda_type),
           answer = SimplifyPort.decl.Or_bottom.Ok (ty, te') ->
           env_reads (Rs s') te' tenv' ->
           type_reads (Rs s') ty t ->
           no_extensions tenv ->
           equation_names_with_kinds t1 = [] ->
           equation_names_with_kinds t2 = [] ->
           one_constant t1 \/ one_constant t2 ->
           typing_env_kept tenv tenv' /\ type_fits tenv' t
           /\ kind t = kind t1).

(* THE INSTANCE OF THE FORM OVER A MACHINE, at the declared call. *)
Definition port_meet_kept_calls (St : states)
    (Rs : ocaml_state -> readings) (te : T.Typing_env.t) (ty1 ty2 : T.t)
    (s0 : ocaml_state) : Prop :=
  gmeet_kept_calls opaque0 El_o0 opaque1 El_o1 port_machine St
    (dcode_of T.Typing_env.t) (dcode_of T.t)
    (fun s => port_readings (Rs s)) T.meet te ty1 ty2 s0.

(* THE INSTANCE IS THE PREMISE IN THE FORM OF THE STATES. *)
Definition port_meet_kept_calls_iff_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings) (te : T.Typing_env.t)
    (ty1 ty2 : T.t) (s0 : ocaml_state),
    port_meet_kept_calls St Rs te ty1 ty2 s0
    <-> meet_kept_calls St Rs te ty1 ty2 s0.

(* THE STRONGER LANDED PREMISE, WITHOUT THOSE ADDITIONAL MODEL-SIDE CONDITIONS,
   GIVES THE PREMISE; ITS STATE AND READING GUARDS REMAIN. *)
Definition meet_keeps_gives_kept_calls_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings) (te : T.Typing_env.t)
    (ty1 ty2 : T.t) (s0 : ocaml_state),
    meet_keeps_calls St Rs te ty1 ty2 s0 ->
    meet_kept_calls St Rs te ty1 ty2 s0.

(* ======================================================================== *)
(* 2. The meet of an arm, in the form of the states                         *)
(* ======================================================================== *)

(* THE MEET OF ONE ARM AT ONE CALL: the conclusion of [arm_meet_w]
   (SimplifySwitchWithinProofs.v), from the states that [s0] stays
   to, with the reading of the state of the call for the environment
   and the two types given and the reading of the state after for
   the environment answered. *)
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

(* ======================================================================== *)
(* 3. From the group [environments], at a reading that is the same at each  *)
(*    state                                                                 *)
(* ======================================================================== *)

(* THE FIELDS [meet_kept] AND [meet_terms] GIVE THE TWO PREMISES ON A
   CALL, at each [s0] and of each meet, where the reading of each
   state is the reading of the group. *)
Definition environments_give_arm_meet_calls_statement : Prop :=
  forall (R : readings) (name_of : SimplifyPort.decl.Name.t -> option name)
    (subkind_of :
       SimplifyPort.decl.Flambda_kind.With_subkind.t ->
       option (flambda_kind * param_subkind)),
    environments R name_of subkind_of ->
    forall (St : states) (Rs : ocaml_state -> readings),
      (forall s : ocaml_state, Rs s = R) ->
      forall (te : T.Typing_env.t) (ty1 ty2 : T.t) (s0 : ocaml_state),
        meet_kept_calls St Rs te ty1 ty2 s0
        /\ meet_terms_calls St Rs te ty1 ty2 s0.

(* THE FIELDS [meet_answer_reads], [meet_ok] AND [meet_bottom] GIVE THE
   GROUP [meet_claims], where the reading of each state is the reading
   of the group. *)
Definition environments_give_meet_claims_statement : Prop :=
  forall (R : readings) (name_of : SimplifyPort.decl.Name.t -> option name)
    (subkind_of :
       SimplifyPort.decl.Flambda_kind.With_subkind.t ->
       option (flambda_kind * param_subkind)),
    environments R name_of subkind_of ->
    forall (St : states) (Rs : ocaml_state -> readings),
      (forall s : ocaml_state, Rs s = R) -> meet_claims St Rs.
