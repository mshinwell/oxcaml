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


(* This file states two premises, each on one call at the machine of the Rocq
   text of Simplify. README.md explains the terms reading, contract and Rocq
   text of Simplify. For a record of states [St] (SimplifyStatesSpec.v) that
   the caller chooses, each premise ranges over every state [s] that holds the
   inputs and satisfies [ok St s] and [stays St s0 s], for a given [s0].

   [meet_alias_left_calls] is the contract [meet_alias_left_ok] of the group
   [meet_kept_claims] at one call of [T.meet], and [subkind_type_witness_calls]
   is the contract [subkind_type_witness_ok] of the group [subkind_claims] at
   one call of [T.unknown_with_subkind] (SimplifyEnvironmentsPortSpec.v). The
   proofs in SimplifyAliasSubkindCallsPortProofs.v show that:
   - each definition is equivalent to its generic form of
     SimplifyAliasSubkindCallsSpec.v at this machine;
   - each group gives its premise at every call and every [s0];
   - where [stays] is reflexive, the premise on the meet at every call and
     every [s0] gives [meet_alias_left_ok], and the premise on the subkind
     gives the group [subkind_claims]. [stays] is reflexive at the states
     reached from the starts of Simplify ([record_states]), by
     [reached_stays_laws] (SimplifyReachedSpec.v).

   The bodies repeat those of the contracts, with [later_ok] in the place of
   [if_returns_ok], and with the inputs of the model, and the kind and
   subkind, bound at the return rather than before the run. The form follows
   [meet_witness_calls] and [port_meet_witness_calls]
   (SimplifyMeetClaimsCallsPortSpec.v). *)

From Stdlib Require Import ZArith Bool List.
From Simplify Require Import Port_monad Kit_laws.
From Simplify.decl Require Alloc_mode Flambda2_types Flambda_kind Name
  Or_bottom Target_system.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaMapSpec FlambdaValueSpec FlambdaHeapSpec FlambdaSemanticsSpec
  FlambdaClosuresSpec FlambdaSubkindSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaTypeWellFormedSpec FlambdaBindingTime
  FlambdaTypingEnv
  FlambdaTypingEnvSpec FlambdaTypingEnvKindedSpec FlambdaProversSpec
  FlambdaMeetSpec FlambdaMeetKeepsSpec.
From SimplifyAgainstModel Require Import FlambdaModelTagsSpec
  SimplifyTypingEnvContractsSpec.
From SimplifyAgainstModel Require Export SimplifyReadingsSpec
  SimplifyMachineSpec SimplifyCodesSpec SimplifyCodesDecl SimplifyStatesSpec
  SimplifyMachineReadingsSpec SimplifyEnvironmentsMachineSpec
  SimplifyEnvironmentsPortSpec SimplifyAliasSubkindCallsSpec.
Import ListNotations.

(* ======================================================================== *)
(* 1. The meet of an alias, at one call                                     *)
(* ======================================================================== *)

(* Suppose the input readings at [s] satisfy [meet_asked]. If [t1] is an
   alias of a simple in [tenv] at the normal name mode and [T.meet te ty1 ty2]
   returns [Ok], the returned type is [ty1]. *)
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
           answer = Simplify.decl.Or_bottom.Ok (ty, te') ->
           ty = ty1).

(* The generic [gmeet_alias_left_calls] at the machine of the Rocq text and
   its declared [T.meet]. *)
Definition port_meet_alias_left_calls (St : states)
    (Rs : ocaml_state -> readings) (te : T.Typing_env.t) (ty1 ty2 : T.t)
    (s0 : ocaml_state) : Prop :=
  gmeet_alias_left_calls opaque0 El_o0 opaque1 El_o1 port_machine St
    (dcode_of T.Typing_env.t) (dcode_of T.t)
    (fun s => port_readings (Rs s)) T.meet te ty1 ty2 s0.

(* The two forms of the premise on the meet are equivalent. *)
Definition port_meet_alias_left_calls_iff_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings) (te : T.Typing_env.t)
    (ty1 ty2 : T.t) (s0 : ocaml_state),
    port_meet_alias_left_calls St Rs te ty1 ty2 s0
    <-> meet_alias_left_calls St Rs te ty1 ty2 s0.

(* ======================================================================== *)
(* 2. The unknown type of a subkind, at one call                            *)
(* ======================================================================== *)

(* [subkind_type_witness_ok] at the call of [T.unknown_with_subkind] on
   [alloc_mode] and [ks] at the width of 64 bits, from the states with [ok]
   after [s0] that hold the inputs: if [subkind_of] gives [k] and [sk] for
   [ks], the type answered has a reading of kind [k] that every value of
   kind [k] and subkind [sk] satisfies. *)
Definition subkind_type_witness_calls (St : states)
    (Rs : ocaml_state -> readings)
    (subkind_of : K.With_subkind.t -> option (flambda_kind * param_subkind))
    (alloc_mode : option Simplify.decl.Alloc_mode.For_types.t)
    (ks : K.With_subkind.t) (s0 : ocaml_state) : Prop :=
  later_ok St s0
    (alloc_mode, Simplify.decl.Target_system.Machine_width.mk_Sixty_four,
     ks)
    (T.unknown_with_subkind alloc_mode
       Simplify.decl.Target_system.Machine_width.mk_Sixty_four ks)
    (fun _ ty s' =>
       forall (k : flambda_kind) (sk : param_subkind),
         (* CR-someday mshinwell: When [subkind_of ks] is [None], this
            premise gives no witness for the returned type. *)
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

(* The generic [gsubkind_type_witness_calls] at the machine of the Rocq
   text and its declared [T.unknown_with_subkind]. *)
Definition port_subkind_type_witness_calls (St : states)
    (Rs : ocaml_state -> readings)
    (subkind_of : K.With_subkind.t -> option (flambda_kind * param_subkind))
    (alloc_mode : option Simplify.decl.Alloc_mode.For_types.t)
    (ks : K.With_subkind.t) (s0 : ocaml_state) : Prop :=
  gsubkind_type_witness_calls opaque0 El_o0 opaque1 El_o1 port_machine St
    (dcode_of Simplify.decl.Alloc_mode.For_types.t)
    (dcode_of Simplify.decl.Target_system.Machine_width.t)
    (dcode_of K.With_subkind.t) (fun s => port_readings (Rs s)) subkind_of
    Simplify.decl.Target_system.Machine_width.mk_Sixty_four
    T.unknown_with_subkind alloc_mode ks s0.

(* The two forms of the premise on the unknown type are equivalent. *)
Definition port_subkind_type_witness_calls_iff_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings)
    (subkind_of : K.With_subkind.t -> option (flambda_kind * param_subkind))
    (alloc_mode : option Simplify.decl.Alloc_mode.For_types.t)
    (ks : K.With_subkind.t) (s0 : ocaml_state),
    port_subkind_type_witness_calls St Rs subkind_of alloc_mode ks s0
    <-> subkind_type_witness_calls St Rs subkind_of alloc_mode ks s0.

(* ======================================================================== *)
(* 3. From the groups, and back                                             *)
(* ======================================================================== *)

(* The group [meet_kept_claims] gives [meet_alias_left_calls] at every call
   and every [s0]. *)
Definition meet_kept_claims_give_alias_left_calls_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings),
    meet_kept_claims St Rs ->
    forall (te : T.Typing_env.t) (ty1 ty2 : T.t) (s0 : ocaml_state),
      meet_alias_left_calls St Rs te ty1 ty2 s0.

(* Where [stays] is reflexive, [meet_alias_left_calls] at every call and
   every [s0] gives the contract [meet_alias_left_ok]. It does not give the
   group, whose second field is [meet_kept_witness_ok]. *)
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
             answer = Simplify.decl.Or_bottom.Ok (ty, te') ->
             ty = ty1).

(* The group [subkind_claims] gives [subkind_type_witness_calls] at every
   call and every [s0]. *)
Definition subkind_claims_give_calls_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings)
    (subkind_of : K.With_subkind.t -> option (flambda_kind * param_subkind)),
    subkind_claims St Rs subkind_of ->
    forall (alloc_mode : option Simplify.decl.Alloc_mode.For_types.t)
      (ks : K.With_subkind.t) (s0 : ocaml_state),
      subkind_type_witness_calls St Rs subkind_of alloc_mode ks s0.

(* Where [stays] is reflexive, [subkind_type_witness_calls] at every call
   and every [s0] gives the group [subkind_claims]. *)
Definition subkind_calls_give_claims_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings)
    (subkind_of : K.With_subkind.t -> option (flambda_kind * param_subkind)),
    (forall s : ocaml_state, stays St s s) ->
    (forall (alloc_mode : option Simplify.decl.Alloc_mode.For_types.t)
       (ks : K.With_subkind.t) (s0 : ocaml_state),
       subkind_type_witness_calls St Rs subkind_of alloc_mode ks s0) ->
    subkind_claims St Rs subkind_of.
