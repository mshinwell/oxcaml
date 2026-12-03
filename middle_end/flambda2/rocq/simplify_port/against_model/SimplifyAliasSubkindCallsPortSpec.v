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


(* TWO MORE CLAIMS, EACH ASKED AT ONE CALL OF A RUN, AT THE MACHINE OF
   SIMPLIFY'S ROCQ TEXT.

   WHAT IS HERE. The two premises of SimplifyAliasSubkindCallsSpec.v
   at the declared [T.meet] and [T.unknown_with_subkind] of the port,
   in the form of the states.
   - [meet_alias_left_calls], its instance of the form over a machine
     [port_meet_alias_left_calls], and the statement that the two are
     one. It is the sentence of the field [meet_alias_left_ok] of the
     group [meet_kept_claims] (SimplifyEnvironmentsPortSpec.v) at one
     call.
   - [subkind_type_witness_calls], [port_subkind_type_witness_calls],
     and the statement that the two are one. It is the sentence of
     the field [subkind_type_witness_ok] of the group
     [subkind_claims] (the same file) at one call, AT THE WIDTH OF 64
     BITS, as the field is.
   - [meet_kept_claims_give_alias_left_calls_statement],
     [subkind_claims_give_calls_statement]: each group gives its
     premise, of each call and at each [s0].
   - THE CONVERSES, WHERE [stays] IS REFLEXIVE ([stays St s s] at
     each [s]; it is the field [stays_refl] of [stays_laws],
     SimplifyStatesSpec.v). [meet_alias_left_calls_give_field_statement]:
     the premise, of each call and at each [s0], gives THE SENTENCE OF
     THE FIELD [meet_alias_left_ok]; it does not give the group
     [meet_kept_claims], which has a second field.
     [subkind_calls_give_claims_statement]: the premise, of each call
     and at each [s0], gives the group [subkind_claims].
     THE STATES OF RECORD HAVE THAT PREMISE: [record_states]
     (SimplifyTextCallsSpec.v) is a set of reached states, and
     [reached_stays_laws] (SimplifyReachedSpec.v,
     SimplifyReachedProofs.v) proves [stays_laws] of each such set.
   The statements are proved in SimplifyAliasSubkindCallsPortProofs.v.

   WHAT THE PREMISES SAY OF A RUN: the head of
   SimplifyAliasSubkindCallsSpec.v says it in the words of their
   definitions. Here [gstays] is [stays], the calls are [T.meet] and
   [T.unknown_with_subkind], [mw64] is the width of 64 bits, and the
   readings are those of each state ([Rs], a function of the state).
   [subkind_type_witness_calls] ASKS NOTHING WHERE [subkind_of] DOES
   NOT READ THE KIND WITH A SUBKIND.

   WHAT MAY NOT HOLD OF THE COMPILER, as far as it is known: the head
   of SimplifyAliasSubkindCallsSpec.v. The comments at the two fields
   (SimplifyEnvironmentsPortSpec.v) say that each field is assumed;
   that at [meet_alias_left_ok] names what was read of the compiler
   and says that it shows less than the field. Each premise is taken
   as given. No sentence of this file says what the model shows.

   TESTED: NOT YET, of the premises as they are stated here. Of a
   count on runs of the meet of an alias at one meet of the
   compiler's text: the head of SimplifyAliasSubkindCallsSpec.v, at
   the word TESTED.

   THE LIMITS: those of the head of SimplifyAliasSubkindCallsSpec.v.
   In short: a premise is not a fact; a premise is of each state with
   [ok] that [s0] stays to and that holds the inputs; what is gained
   is only that a premise is false where it is false of that call;
   the converses are stated only where [stays] is reflexive; the
   premise of the subkind is of the width of 64 bits only. THIS FILE
   STATES HELPERS, NOT A CASE OF THE INDUCTION OVER A TERM.

   WHERE THE TEXT IS FROM. The bodies of [meet_alias_left_calls] and
   of [subkind_type_witness_calls] repeat the bodies of the fields
   [meet_alias_left_ok] of [meet_kept_claims] and
   [subkind_type_witness_ok] of [subkind_claims]
   (SimplifyEnvironmentsPortSpec.v), with [later_ok] in the place of
   [if_returns_ok]; the environment and the two types of the model,
   and the kind and the subkind, are taken at the return. The form
   follows [meet_witness_calls] and [port_meet_witness_calls]
   (SimplifyMeetClaimsCallsPortSpec.v).
   No function of the compiler is transcribed in this file. *)

From Stdlib Require Import ZArith Bool List.
From SimplifyPort Require Import Port_monad Kit_laws.
From SimplifyPort.decl Require Alloc_mode Flambda2_types Flambda_kind Name
  Or_bottom Target_system.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaMapSpec FlambdaValueSpec FlambdaHeapSpec FlambdaSemanticsSpec
  FlambdaClosuresSpec FlambdaSubkindSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaTypeWellFormedSpec FlambdaBindingTime
  FlambdaTypingEnv
  FlambdaTypingEnvSpec FlambdaTypingEnvKindedSpec FlambdaProversSpec
  FlambdaMeetSpec FlambdaMeetKeepsSpec.
From SimplifyPortAgainstModel Require Import FlambdaModelTagsSpec
  SimplifyTypingEnvContractsSpec.
From SimplifyPortAgainstModel Require Export SimplifyReadingsSpec
  SimplifyMachineSpec SimplifyCodesSpec SimplifyCodesDecl SimplifyStatesSpec
  SimplifyMachineReadingsSpec SimplifyEnvironmentsMachineSpec
  SimplifyEnvironmentsPortSpec SimplifyAliasSubkindCallsSpec.
Import ListNotations.

(* ======================================================================== *)
(* 1. The meet of an alias, at one call                                     *)
(* ======================================================================== *)

(* THE PREMISE "THIS MEET OF AN ALIAS ANSWERS THE TYPE GIVEN": asked
   from the states that [s0] stays to. On what is asked of a meet at
   the state of the call ([meet_asked]), what the field
   [meet_alias_left_ok] says. *)
Definition meet_alias_left_calls (St : states) (Rs : ocaml_state -> readings)
    (te : T.Typing_env.t) (ty1 ty2 : T.t) (s0 : ocaml_state) : Prop :=
  later_ok St s0 (te, ty1, ty2) (T.meet te ty1 ty2)
    (fun s answer _ =>
       forall (tenv : Typing_env.t) (t1 t2 : flambda_type),
         meet_asked (Rs s) te ty1 ty2 tenv t1 t2 ->
         forall (s_m : simple) (ty : T.t) (te' : T.Typing_env.t),
           get_alias_opt t1 = Some s_m ->
           Typing_env.mem_simple
             (Some FlambdaBindingTime.Name_mode.normal) tenv s_m
           = true ->
           answer = SimplifyPort.decl.Or_bottom.Ok (ty, te') ->
           ty = ty1).

(* THE INSTANCE OF THE FORM OVER A MACHINE, at the declared call. *)
Definition port_meet_alias_left_calls (St : states)
    (Rs : ocaml_state -> readings) (te : T.Typing_env.t) (ty1 ty2 : T.t)
    (s0 : ocaml_state) : Prop :=
  gmeet_alias_left_calls opaque0 El_o0 opaque1 El_o1 port_machine St
    (dcode_of T.Typing_env.t) (dcode_of T.t)
    (fun s => port_readings (Rs s)) T.meet te ty1 ty2 s0.

(* THE INSTANCE IS THE PREMISE IN THE FORM OF THE STATES. *)
Definition port_meet_alias_left_calls_iff_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings) (te : T.Typing_env.t)
    (ty1 ty2 : T.t) (s0 : ocaml_state),
    port_meet_alias_left_calls St Rs te ty1 ty2 s0
    <-> meet_alias_left_calls St Rs te ty1 ty2 s0.

(* ======================================================================== *)
(* 2. The unknown type of a subkind, at one call                            *)
(* ======================================================================== *)

(* THE PREMISE "THE UNKNOWN TYPE THAT THIS CALL ANSWERS IS TRUE OF THE
   VALUES OF THE SUBKIND", at the width of 64 bits: asked from the
   states that [s0] stays to. Where [subkind_of] reads the kind with
   a subkind, what the field [subkind_type_witness_ok] says. *)
Definition subkind_type_witness_calls (St : states)
    (Rs : ocaml_state -> readings)
    (subkind_of : K.With_subkind.t -> option (flambda_kind * param_subkind))
    (alloc_mode : option SimplifyPort.decl.Alloc_mode.For_types.t)
    (ks : K.With_subkind.t) (s0 : ocaml_state) : Prop :=
  later_ok St s0
    (alloc_mode, SimplifyPort.decl.Target_system.Machine_width.mk_Sixty_four,
     ks)
    (T.unknown_with_subkind alloc_mode
       SimplifyPort.decl.Target_system.Machine_width.mk_Sixty_four ks)
    (fun _ ty s' =>
       forall (k : flambda_kind) (sk : param_subkind),
         subkind_of ks = Some (k, sk) ->
         exists t : flambda_type,
           type_reads (Rs s') ty t
           /\ kind t = k
           /\ get_alias_opt t = None
           /\ names_nothing t
           /\ type_well_formed t = true
           /\ forall (statics : static_env) (valuation : env) (v : value),
                kind_of_value v = k ->
                value_at statics sk v = true ->
                type_satisfied statics valuation v t).

(* THE INSTANCE OF THE FORM OVER A MACHINE, at the declared call. *)
Definition port_subkind_type_witness_calls (St : states)
    (Rs : ocaml_state -> readings)
    (subkind_of : K.With_subkind.t -> option (flambda_kind * param_subkind))
    (alloc_mode : option SimplifyPort.decl.Alloc_mode.For_types.t)
    (ks : K.With_subkind.t) (s0 : ocaml_state) : Prop :=
  gsubkind_type_witness_calls opaque0 El_o0 opaque1 El_o1 port_machine St
    (dcode_of SimplifyPort.decl.Alloc_mode.For_types.t)
    (dcode_of SimplifyPort.decl.Target_system.Machine_width.t)
    (dcode_of K.With_subkind.t) (fun s => port_readings (Rs s)) subkind_of
    SimplifyPort.decl.Target_system.Machine_width.mk_Sixty_four
    T.unknown_with_subkind alloc_mode ks s0.

(* THE INSTANCE IS THE PREMISE IN THE FORM OF THE STATES. *)
Definition port_subkind_type_witness_calls_iff_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings)
    (subkind_of : K.With_subkind.t -> option (flambda_kind * param_subkind))
    (alloc_mode : option SimplifyPort.decl.Alloc_mode.For_types.t)
    (ks : K.With_subkind.t) (s0 : ocaml_state),
    port_subkind_type_witness_calls St Rs subkind_of alloc_mode ks s0
    <-> subkind_type_witness_calls St Rs subkind_of alloc_mode ks s0.

(* ======================================================================== *)
(* 3. From the groups, and back                                             *)
(* ======================================================================== *)

(* THE GROUP [meet_kept_claims] GIVES THE PREMISE OF THE ALIAS, of each
   call and at each [s0]. *)
Definition meet_kept_claims_give_alias_left_calls_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings),
    meet_kept_claims St Rs ->
    forall (te : T.Typing_env.t) (ty1 ty2 : T.t) (s0 : ocaml_state),
      meet_alias_left_calls St Rs te ty1 ty2 s0.

(* THE CONVERSE, WHERE [stays] IS REFLEXIVE: the premise, of each call
   and at each [s0], gives the sentence of the field
   [meet_alias_left_ok]. *)
Definition meet_alias_left_calls_give_field_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings),
    (forall s : ocaml_state, stays St s s) ->
    (forall (te : T.Typing_env.t) (ty1 ty2 : T.t) (s0 : ocaml_state),
       meet_alias_left_calls St Rs te ty1 ty2 s0) ->
    forall (te : T.Typing_env.t) (ty1 ty2 : T.t) (tenv : Typing_env.t)
      (t1 t2 : flambda_type),
      if_returns_ok St (te, ty1, ty2) (T.meet te ty1 ty2)
        (fun s answer _ =>
           meet_asked (Rs s) te ty1 ty2 tenv t1 t2 ->
           forall (s_m : simple) (ty : T.t) (te' : T.Typing_env.t),
             get_alias_opt t1 = Some s_m ->
             Typing_env.mem_simple
               (Some FlambdaBindingTime.Name_mode.normal) tenv s_m
             = true ->
             answer = SimplifyPort.decl.Or_bottom.Ok (ty, te') ->
             ty = ty1).

(* THE GROUP [subkind_claims] GIVES THE PREMISE OF THE SUBKIND, of each
   call and at each [s0]. *)
Definition subkind_claims_give_calls_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings)
    (subkind_of : K.With_subkind.t -> option (flambda_kind * param_subkind)),
    subkind_claims St Rs subkind_of ->
    forall (alloc_mode : option SimplifyPort.decl.Alloc_mode.For_types.t)
      (ks : K.With_subkind.t) (s0 : ocaml_state),
      subkind_type_witness_calls St Rs subkind_of alloc_mode ks s0.

(* THE CONVERSE, WHERE [stays] IS REFLEXIVE: the premise, of each call
   and at each [s0], gives the group. *)
Definition subkind_calls_give_claims_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings)
    (subkind_of : K.With_subkind.t -> option (flambda_kind * param_subkind)),
    (forall s : ocaml_state, stays St s s) ->
    (forall (alloc_mode : option SimplifyPort.decl.Alloc_mode.For_types.t)
       (ks : K.With_subkind.t) (s0 : ocaml_state),
       subkind_type_witness_calls St Rs subkind_of alloc_mode ks s0) ->
    subkind_claims St Rs subkind_of.
