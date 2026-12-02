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

(* CR mshinwell: [loop_asks_calls] and [loop_adds_no_name_calls] ask the
   calls of the loop of [add_equations_on_params] in the order of the
   compiler's text. It is a predicate of these proofs, and not a
   transcription of that text as a function (PROVENANCE.md has the row).
   This file has the MIT header of an original file: are more credits
   owed? *)


(* A DRAFT, ON THE KIT OF CODES: THE UNIT OF THE EQUATIONS ON THE
   PARAMETERS OF A CONTINUATION AT A USE ([add_equations_on_params])
   AT THE MACHINE OF SIMPLIFY'S ROCQ TEXT: WHAT ITS TWO STATEMENTS
   TAKE. What is here: the parameters read at a state; what the two
   statements ask of the calls of the loop, as NESTS in the form of
   a call after another ([loop_asks_calls],
   [loop_adds_no_name_calls], with what a meet keeps and that a meet
   and an equation add no name; what an equation keeps is
   [equation_keeps_calls] of SimplifyEquationClaimsPortSpec.v; that
   a meet and an equation keep the simples at the normal name mode
   is [meet_terms_calls] and [equation_terms_calls] of
   SimplifyTermsCallsPortSpec.v); THE
   START CONDITION of each statement, one definition
   ([equations_start], [equations_names_start]); each with its
   instance of the form over a machine
   (SimplifyJoinEquationsMachineSpec.v) and the statement that the
   two are one (proved in SimplifyJoinEquationsStatesProofs.v). The
   groups are in SimplifyEnvironmentsPortSpec.v,
   SimplifyEquationClaimsPortSpec.v and
   SimplifyJoinParametersPortSpec.v. The two statements of the unit
   are in SimplifyJoinEquationsStatementsSpec.v. The sealed unit
   equations-states-4, on the kit before the codes, is not changed.

   THE NESTS. Each call is asked by [later_ok]
   (SimplifyStatesSpec.v) from the states of the record given with
   [ok] that FOLLOW THE STATE AFTER THE CALL BEFORE ([stays]) and
   hold its inputs; the first call of the loop from the states that
   follow [s0]. The order of the calls is that of the text
   (Join_points.v 389 to 437; the OCaml original:
   simplify/join_points.ml 267 to 301), taken from the nests of the
   sealed unit and not certified again against the compiler's text.
   - WHAT IS ASKED: of the machine width, that it is the 64-bit one;
     of the meet and of the equation, what each keeps
     ([meet_keeps_calls], [equation_keeps_calls]) AND THAT IT KEEPS
     THE SIMPLES AT THE NORMAL NAME MODE ([meet_terms_calls],
     [equation_terms_calls]) or, in the second nest, that it adds no
     name ([meet_adds_no_name_calls],
     [equation_adds_no_name_calls]). THESE ARE PREMISES OF EVERY
     READING of the environment given at the state of the call AND
     OF EVERY READING of the answer at the state after. They are not
     claims of a group, and THE ONE WITNESS OF A GROUP DOES NOT GIVE
     THEM: where a reading after does not keep, or adds a name, the
     premise is not met and a statement that takes the nest says
     nothing. What the second nest asks of a meet is KNOWN FALSE OF
     SOME MEETS (the head of SimplifyTypingEnvContractsSpec.v, 2,
     (d)).
     THE TWO PREMISES OF THE SIMPLES, IN THE FIRST NEST. They were a
     part of what the statements took as claims, at every state
     with [ok]: [meet_witness_ok] (SimplifyEnvironmentsPortSpec.v)
     had it of one reading and has it no more; [equation_ok]
     (SimplifyEquationClaimsPortSpec.v) has it of one reading, and
     the statements take [equation_sound_claims]
     (SimplifyTermsCallsPortSpec.v), which is without it, in its
     place. Here they are asked of the calls of this nest only, of
     every reading. README.md (the section "Claims
     that do not hold of the compiler", the entry AN EQUATION OR A
     MEET AFTER THE CURRENT UNIT CHANGES) records an equation and a
     meet, at a state in which the current unit is not the unit of
     a variable, that return with that variable at the name mode of
     types: under a reading of that entry's coverage, which gives
     the variable its modes, a premise of the simples is not met at
     such a call. NOTHING
     SHOWS THEM OF THE CALLS OF THE LOOP IN A RUN OF THE COMPILER.
     Tested: by a count on runs, which found no call against them
     where it asked them and which is not the premise: the head of
     SimplifyJoinEquationsMachineSpec.v, at the words WHAT A COUNT
     ON RUNS FOUND AT THE CALLS OF THE LOOP, has the counts and what
     they do not show. OF THE SECOND NEST THE SAME ITEM HAS A SECOND
     COUNT: under the reading of that count a name is added at some
     calls of the equations, and by the compiler's own membership
     at no call.
   - WHAT A NEST DOES NOT SAY: that the state after a call follows
     the state of the call. Of an arbitrary record of states the
     bare nest does not give it. AT THE STATES OF RECORD THE KEEPING
     OF EACH CALL OF THE LIST GIVES IT; with that, and with [stays]
     reflexive and transitive, every state asked along a nested path
     follows [s0]. A NEST IS NO RECORD OF ONE RUN, and it does not
     say that a call returns: each call is asked from EVERY state
     with [ok] that follows its anchor and holds its inputs.

   THE START CONDITION is of the state [s] of the call of the text:
   what reads there (the environment, the parameters, the types of
   the arguments), that the inputs fit, and THE NEST, asked from the
   states that follow [s].
   WHERE "THIS STATE FOLLOWS THE ANCHOR" COMES FROM, in the walk of
   each of the two proofs (both in
   SimplifyJoinEquationsStatementsProofs.v), at the states of
   record:
   - The first call of the nest (the name of the first parameter) is
     made after ONE call of the text, the list of the parameters
     ([Bound_parameters.to_list]), which is in the list of record:
     the state after it follows [s] BY THE KEEPING OF THAT CALL.
   - Every other call of the nest is made at the very state that its
     anchor is (the state after the call before it; for the first
     call of the rest of the loop, the state after the equation):
     that state follows itself ([stays] is reflexive). Where the
     meet answers a type and an environment, the answer is taken
     apart before the equation by a value of the list, which makes
     no step: the equation is called at the state of the answer.
   So no state of a walk needs more than that one keeping to follow
   its anchor, and the transitivity of [stays] is not used for it.

   THE READINGS are those of each state ([Rs]); the variable of a
   parameter is read through a view of the table of variables ([tv]
   with [vr]) at the state of the call ([params_read_at]).

   This file follows no file of the compiler.

   WHICH JOIN AND WHICH MEET are meant in this file: README.md of this
   folder, at those words. *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaMapSpec FlambdaValueSpec FlambdaSemanticsSpec FlambdaClosuresSpec
  FlambdaSubkindSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaBindingTime FlambdaTypingEnv
  FlambdaTypingEnvSpec FlambdaMeetSpec FlambdaMeetKeepsSpec.
From SimplifyPort Require Import Port_monad Kit_laws.
From SimplifyPort.decl Require Alloc_mode Bound_parameter Bound_parameters
  Bound_var Downwards_acc Flambda2_types Flambda_kind Name Or_bottom Simple
  Target_system Variable_.
From SimplifyPortAgainstModel Require Export SimplifyJoinUseEnvSpec
  SimplifyMachineSpec SimplifyCodesSpec SimplifyCodesDecl SimplifyStatesSpec
  SimplifyMachineReadingsSpec SimplifyEquationClaimsSpec
  SimplifyEquationClaimsPortSpec SimplifyEnvironmentsMachineSpec
  SimplifyEnvironmentsPortSpec SimplifyJoinParametersMachineSpec
  SimplifyJoinParametersPortSpec SimplifyJoinEquationsMachineSpec
  SimplifyJoinEquationsPremiseSpec SimplifyTermsCallsPortSpec.
Import ListNotations.

(* ======================================================================== *)
(* 1. The parameters read at a state                                        *)
(* ======================================================================== *)

(* THE PARAMETERS OF A CONTINUATION READ, AT A STATE, as the variables
   [params], in their order, and as the kinds and the subkinds
   [kinds], one for each: the variable of each parameter is read
   through the view [tv] of the table of variables, at that state. *)
Definition params_read_at (X : expr_readings) (J : join_readings)
    {Dv : Type} (tv : table_view SimplifyPort.decl.Variable_.t Dv)
    (vr : Dv -> variable -> Prop) (s : ocaml_state)
    (params' : SimplifyPort.decl.Bound_parameters.t) (params : list variable)
    (kinds : list (flambda_kind * param_subkind)) : Prop :=
  Forall2 (fun p x => reads_at tv vr s (fst (param_parts J p)) x)
    (params_of J params') params
  /\ Forall2 (fun p k => subkind_of X (snd (param_parts J p)) = Some k)
       (params_of J params') kinds.

(* ======================================================================== *)
(* 2. The nest of the first statement                                       *)
(* ======================================================================== *)

(* What this meet answers keeps what it was given: asked from the
   states that follow [s0] and hold the three inputs, the inputs read
   at the state of the call and the answer at the state after. A
   PREMISE, OF EVERY READING BEFORE AND OF EVERY READING AFTER. *)
Definition meet_keeps_calls (St : states) (Rs : ocaml_state -> readings)
    (te : T.Typing_env.t) (ty1 ty2 : T.t) (s0 : ocaml_state) : Prop :=
  later_ok St s0 (te, ty1, ty2) (T.meet te ty1 ty2)
    (fun s answer s' =>
       forall (ty : T.t) (te' : T.Typing_env.t) (tenv tenv' : Typing_env.t)
         (t1 t : flambda_type),
         answer = SimplifyPort.decl.Or_bottom.Ok (ty, te') ->
         env_reads (Rs s) te tenv ->
         env_reads (Rs s') te' tenv' ->
         type_reads (Rs s) ty1 t1 ->
         type_reads (Rs s') ty t ->
         typing_env_kept tenv tenv' /\ type_fits tenv' t /\ kind t = kind t1).

(* The same of what an equation answers is [equation_keeps_calls] of
   SimplifyEquationClaimsPortSpec.v, THE ONE HOME of the premise.
   That a meet and an equation keep the simples at the normal name
   mode: [meet_terms_calls] and [equation_terms_calls] of
   SimplifyTermsCallsPortSpec.v. *)

(* WHAT IS ASKED OF THE CALLS OF THE LOOP, from the states that follow
   [s0]. For a parameter whose subkind says something: the environment
   answers the 64-bit width; the meet of the unknown type of the
   subkind with the type of the argument keeps; then the equation on
   the name of the parameter (of the type answered, or of the bottom
   type where the meet is [Bottom]) keeps. For another parameter, the
   equation of the type of the argument keeps. EACH MEET AND EACH
   EQUATION THAT IS ASKED TO KEEP IS ALSO ASKED TO KEEP THE SIMPLES
   AT THE NORMAL NAME MODE ([meet_terms_calls],
   [equation_terms_calls]). And so on, from the environment that
   the equation answers, after the state after the equation. *)
Fixpoint loop_asks_calls (St : states) (Rs : ocaml_state -> readings)
    (te : T.Typing_env.t)
    (params : list SimplifyPort.decl.Bound_parameter.t) (tys : list T.t)
    (s0 : ocaml_state) {struct params} : Prop :=
  match params, tys with
  | param :: params, ty :: tys =>
    let step :=
      fun (te1 : T.Typing_env.t) (nm : SimplifyPort.decl.Name.t)
        (ty1 : T.t) (sa : ocaml_state) =>
        equation_keeps_calls St Rs te1 nm ty1 sa
        /\ equation_terms_calls St Rs te1 nm ty1 sa
        /\ later_ok St sa (te1, nm, ty1)
             (T.Typing_env.add_equation te1 nm ty1)
             (fun _ te' sb => loop_asks_calls St Rs te' params tys sb)
    in
    later_ok St s0 param (SimplifyPort.decl.Bound_parameter.name param)
      (fun _ nm s1 =>
         later_ok St s1 param (SimplifyPort.decl.Bound_parameter.kind param)
           (fun _ ks s2 =>
              later_ok St s2 ks (K.With_subkind.has_useful_subkind_info ks)
                (fun _ useful s3 =>
                   if useful
                   then
                     later_ok St s3 ks (K.With_subkind.kind ks)
                       (fun _ raw_kind s4 =>
                          later_ok St s4 te (T.Typing_env.machine_width te)
                            (fun _ width s5 =>
                               width
                               = SimplifyPort.decl.Target_system
                                 .Machine_width.mk_Sixty_four
                               /\ later_ok St s5
                                    (@None
                                       SimplifyPort.decl.Alloc_mode.For_types
                                       .t,
                                     width, ks)
                                    (T.unknown_with_subkind None width ks)
                                    (fun _ ty_kind s6 =>
                                       meet_keeps_calls St Rs te ty_kind ty s6
                                       /\ meet_terms_calls St Rs te ty_kind
                                            ty s6
                                       /\ later_ok St s6 (te, ty_kind, ty)
                                            (T.meet te ty_kind ty)
                                            (fun _ answer s7 =>
                                               match answer with
                                               | SimplifyPort.decl.Or_bottom
                                                 .Bottom =>
                                                 later_ok St s7 raw_kind
                                                   (T.bottom raw_kind)
                                                   (fun _ ty_bottom s8 =>
                                                      step te nm ty_bottom s8)
                                               | SimplifyPort.decl.Or_bottom
                                                 .Ok (meet_ty, te1) =>
                                                 step te1 nm meet_ty s7
                                               end))))
                   else step te nm ty s3)))
  | _, _ => True
  end.

(* THE INSTANCE OF THE FORM OVER A MACHINE, at the declared calls, the
   codes of the declared types and the readings of each state. *)
Definition port_loop_asks_calls (St : states) (Rs : ocaml_state -> readings)
    (te : T.Typing_env.t)
    (params : list SimplifyPort.decl.Bound_parameter.t) (tys : list T.t)
    (s0 : ocaml_state) : Prop :=
  gloop_asks_calls opaque0 El_o0 opaque1 El_o1 port_machine St
    (dcode_of T.Typing_env.t) (dcode_of T.t)
    (dcode_of SimplifyPort.decl.Bound_parameter.t)
    (dcode_of SimplifyPort.decl.Name.t) (dcode_of K.With_subkind.t)
    (dcode_of K.t)
    (dcode_of SimplifyPort.decl.Target_system.Machine_width.t)
    (dcode_of SimplifyPort.decl.Alloc_mode.For_types.t)
    SimplifyPort.decl.Downwards_acc.t SimplifyPort.decl.Simple.t
    SimplifyPort.decl.Bound_var.t (fun s => port_readings (Rs s))
    SimplifyPort.decl.Bound_parameter.name
    SimplifyPort.decl.Bound_parameter.kind
    K.With_subkind.has_useful_subkind_info K.With_subkind.kind
    T.Typing_env.machine_width
    SimplifyPort.decl.Target_system.Machine_width.mk_Sixty_four
    T.unknown_with_subkind T.meet T.bottom T.Typing_env.add_equation te
    params tys s0.

(* The instance is the nest in the form of the states. *)
Definition port_loop_asks_calls_iff_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings) (te : T.Typing_env.t)
    (params : list SimplifyPort.decl.Bound_parameter.t) (tys : list T.t)
    (s0 : ocaml_state),
    port_loop_asks_calls St Rs te params tys s0
    <-> loop_asks_calls St Rs te params tys s0.

(* ======================================================================== *)
(* 3. The nest of the second statement: no name is added                    *)
(* ======================================================================== *)

(* What this meet answers knows no name that the environment given
   did not: asked from the states that follow [s0] and hold the three
   inputs. A PREMISE, of every reading before and of every reading
   after. KNOWN FALSE OF SOME MEETS. *)
Definition meet_adds_no_name_calls (St : states)
    (Rs : ocaml_state -> readings) (te : T.Typing_env.t) (ty1 ty2 : T.t)
    (s0 : ocaml_state) : Prop :=
  later_ok St s0 (te, ty1, ty2) (T.meet te ty1 ty2)
    (fun s answer s' =>
       forall (ty : T.t) (te' : T.Typing_env.t) (tenv tenv' : Typing_env.t),
         answer = SimplifyPort.decl.Or_bottom.Ok (ty, te') ->
         env_reads (Rs s) te tenv ->
         env_reads (Rs s') te' tenv' ->
         no_new_name tenv tenv').

(* The same of what this equation answers. *)
Definition equation_adds_no_name_calls (St : states)
    (Rs : ocaml_state -> readings) (te : T.Typing_env.t)
    (nm : SimplifyPort.decl.Name.t) (ty : T.t) (s0 : ocaml_state) : Prop :=
  later_ok St s0 (te, nm, ty) (T.Typing_env.add_equation te nm ty)
    (fun s te' s' =>
       forall tenv tenv' : Typing_env.t,
         env_reads (Rs s) te tenv ->
         env_reads (Rs s') te' tenv' ->
         no_new_name tenv tenv').

(* WHAT IS ASKED OF THE CALLS OF THE LOOP, ONE THING MORE, from the
   states that follow [s0]: the calls of [loop_asks_calls] in the same
   order and at the same anchors, the meet and the equation asked
   that they add no name. The width is not asked here. *)
Fixpoint loop_adds_no_name_calls (St : states)
    (Rs : ocaml_state -> readings) (te : T.Typing_env.t)
    (params : list SimplifyPort.decl.Bound_parameter.t) (tys : list T.t)
    (s0 : ocaml_state) {struct params} : Prop :=
  match params, tys with
  | param :: params, ty :: tys =>
    let step :=
      fun (te1 : T.Typing_env.t) (nm : SimplifyPort.decl.Name.t)
        (ty1 : T.t) (sa : ocaml_state) =>
        equation_adds_no_name_calls St Rs te1 nm ty1 sa
        /\ later_ok St sa (te1, nm, ty1)
             (T.Typing_env.add_equation te1 nm ty1)
             (fun _ te' sb =>
                loop_adds_no_name_calls St Rs te' params tys sb)
    in
    later_ok St s0 param (SimplifyPort.decl.Bound_parameter.name param)
      (fun _ nm s1 =>
         later_ok St s1 param (SimplifyPort.decl.Bound_parameter.kind param)
           (fun _ ks s2 =>
              later_ok St s2 ks (K.With_subkind.has_useful_subkind_info ks)
                (fun _ useful s3 =>
                   if useful
                   then
                     later_ok St s3 ks (K.With_subkind.kind ks)
                       (fun _ raw_kind s4 =>
                          later_ok St s4 te (T.Typing_env.machine_width te)
                            (fun _ width s5 =>
                               later_ok St s5
                                 (@None
                                    SimplifyPort.decl.Alloc_mode.For_types.t,
                                  width, ks)
                                 (T.unknown_with_subkind None width ks)
                                 (fun _ ty_kind s6 =>
                                    meet_adds_no_name_calls St Rs te ty_kind
                                      ty s6
                                    /\ later_ok St s6 (te, ty_kind, ty)
                                         (T.meet te ty_kind ty)
                                         (fun _ answer s7 =>
                                            match answer with
                                            | SimplifyPort.decl.Or_bottom
                                              .Bottom =>
                                              later_ok St s7 raw_kind
                                                (T.bottom raw_kind)
                                                (fun _ ty_bottom s8 =>
                                                   step te nm ty_bottom s8)
                                            | SimplifyPort.decl.Or_bottom.Ok
                                                (meet_ty, te1) =>
                                              step te1 nm meet_ty s7
                                            end))))
                   else step te nm ty s3)))
  | _, _ => True
  end.

(* THE INSTANCE OF THE FORM OVER A MACHINE. *)
Definition port_loop_adds_no_name_calls (St : states)
    (Rs : ocaml_state -> readings) (te : T.Typing_env.t)
    (params : list SimplifyPort.decl.Bound_parameter.t) (tys : list T.t)
    (s0 : ocaml_state) : Prop :=
  gloop_adds_no_name_calls opaque0 El_o0 opaque1 El_o1 port_machine St
    (dcode_of T.Typing_env.t) (dcode_of T.t)
    (dcode_of SimplifyPort.decl.Bound_parameter.t)
    (dcode_of SimplifyPort.decl.Name.t) (dcode_of K.With_subkind.t)
    (dcode_of K.t)
    (dcode_of SimplifyPort.decl.Target_system.Machine_width.t)
    (dcode_of SimplifyPort.decl.Alloc_mode.For_types.t)
    SimplifyPort.decl.Downwards_acc.t SimplifyPort.decl.Simple.t
    SimplifyPort.decl.Bound_var.t (fun s => port_readings (Rs s))
    SimplifyPort.decl.Bound_parameter.name
    SimplifyPort.decl.Bound_parameter.kind
    K.With_subkind.has_useful_subkind_info K.With_subkind.kind
    T.Typing_env.machine_width T.unknown_with_subkind T.meet T.bottom
    T.Typing_env.add_equation te params tys s0.

Definition port_loop_adds_no_name_calls_iff_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings) (te : T.Typing_env.t)
    (params : list SimplifyPort.decl.Bound_parameter.t) (tys : list T.t)
    (s0 : ocaml_state),
    port_loop_adds_no_name_calls St Rs te params tys s0
    <-> loop_adds_no_name_calls St Rs te params tys s0.

(* ======================================================================== *)
(* 4. The start conditions                                                  *)
(* ======================================================================== *)

(* THE START CONDITION OF THE FIRST STATEMENT, of the state [s] of the
   call of the text: the environment reads as [tenv], the parameters
   as [params] and [kinds], the types as aliases of the arguments
   [args]; the inputs fit; and THE NEST, asked from the states that
   follow [s]. *)
Definition equations_start (St : states) (Rs : ocaml_state -> readings)
    (X : expr_readings) (J : join_readings) {Dv : Type}
    (tv : table_view SimplifyPort.decl.Variable_.t Dv)
    (vr : Dv -> variable -> Prop) (te : T.Typing_env.t)
    (params' : SimplifyPort.decl.Bound_parameters.t) (tys : list T.t)
    (tenv : Typing_env.t) (params : list variable)
    (kinds : list (flambda_kind * param_subkind)) (args : list simple)
    (s : ocaml_state) : Prop :=
  env_reads (Rs s) te tenv
  /\ params_read_at X J tv vr s params' params kinds
  /\ arg_types_read (Rs s) tys args
  /\ equations_inputs_fit (Rs s) tenv params kinds tys
  /\ loop_asks_calls St Rs te (params_of J params') tys s.

(* THE INSTANCE OF THE START CONDITION OVER A MACHINE
   ([gequations_start], SimplifyJoinEquationsPremiseSpec.v) at the
   machine of the text: the codes of the declared types, the readings
   of each state, the readings of the parameters of the folder and
   the declared calls. *)
Definition port_equations_start (St : states)
    (Rs : ocaml_state -> readings) (X : expr_readings) (J : join_readings)
    {Dv : Type} (tv : table_view SimplifyPort.decl.Variable_.t Dv)
    (vr : Dv -> variable -> Prop) (te : T.Typing_env.t)
    (params' : SimplifyPort.decl.Bound_parameters.t) (tys : list T.t)
    (tenv : Typing_env.t) (params : list variable)
    (kinds : list (flambda_kind * param_subkind)) (args : list simple)
    (s : ocaml_state) : Prop :=
  gequations_start opaque0 El_o0 opaque1 El_o1 port_machine St
    (dcode_of T.Typing_env.t) (dcode_of T.t)
    (dcode_of SimplifyPort.decl.Bound_parameters.t)
    (dcode_of SimplifyPort.decl.Bound_parameter.t)
    (dcode_of SimplifyPort.decl.Name.t) (dcode_of K.With_subkind.t)
    (dcode_of K.t)
    (dcode_of SimplifyPort.decl.Target_system.Machine_width.t)
    (dcode_of SimplifyPort.decl.Alloc_mode.For_types.t)
    (dcode_of SimplifyPort.decl.Downwards_acc.t)
    (dcode_of SimplifyPort.decl.Simple.t)
    (dcode_of SimplifyPort.decl.Bound_var.t) SimplifyPort.decl.Variable_.t Dv
    (fun st => port_readings (Rs st)) (port_param_readings J) tv vr
    (subkind_of X) SimplifyPort.decl.Bound_parameter.name
    SimplifyPort.decl.Bound_parameter.kind
    K.With_subkind.has_useful_subkind_info K.With_subkind.kind
    T.Typing_env.machine_width
    SimplifyPort.decl.Target_system.Machine_width.mk_Sixty_four
    T.unknown_with_subkind T.meet T.bottom T.Typing_env.add_equation te
    params' tys tenv params kinds args s.

Definition port_equations_start_iff_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings) (X : expr_readings)
    (J : join_readings) (Dv : Type)
    (tv : table_view SimplifyPort.decl.Variable_.t Dv)
    (vr : Dv -> variable -> Prop) (te : T.Typing_env.t)
    (params' : SimplifyPort.decl.Bound_parameters.t) (tys : list T.t)
    (tenv : Typing_env.t) (params : list variable)
    (kinds : list (flambda_kind * param_subkind)) (args : list simple)
    (s : ocaml_state),
    port_equations_start St Rs X J tv vr te params' tys tenv params kinds
      args s
    <-> equations_start St Rs X J tv vr te params' tys tenv params kinds args
          s.

(* THE START CONDITION OF THE SECOND STATEMENT: that of the first, and
   the second nest, asked from the states that follow [s]. *)
Definition equations_names_start (St : states)
    (Rs : ocaml_state -> readings) (X : expr_readings) (J : join_readings)
    {Dv : Type} (tv : table_view SimplifyPort.decl.Variable_.t Dv)
    (vr : Dv -> variable -> Prop) (te : T.Typing_env.t)
    (params' : SimplifyPort.decl.Bound_parameters.t) (tys : list T.t)
    (tenv : Typing_env.t) (params : list variable)
    (kinds : list (flambda_kind * param_subkind)) (args : list simple)
    (s : ocaml_state) : Prop :=
  equations_start St Rs X J tv vr te params' tys tenv params kinds args s
  /\ loop_adds_no_name_calls St Rs te (params_of J params') tys s.

Definition port_equations_names_start (St : states)
    (Rs : ocaml_state -> readings) (X : expr_readings) (J : join_readings)
    {Dv : Type} (tv : table_view SimplifyPort.decl.Variable_.t Dv)
    (vr : Dv -> variable -> Prop) (te : T.Typing_env.t)
    (params' : SimplifyPort.decl.Bound_parameters.t) (tys : list T.t)
    (tenv : Typing_env.t) (params : list variable)
    (kinds : list (flambda_kind * param_subkind)) (args : list simple)
    (s : ocaml_state) : Prop :=
  gequations_names_start opaque0 El_o0 opaque1 El_o1 port_machine St
    (dcode_of T.Typing_env.t) (dcode_of T.t)
    (dcode_of SimplifyPort.decl.Bound_parameters.t)
    (dcode_of SimplifyPort.decl.Bound_parameter.t)
    (dcode_of SimplifyPort.decl.Name.t) (dcode_of K.With_subkind.t)
    (dcode_of K.t)
    (dcode_of SimplifyPort.decl.Target_system.Machine_width.t)
    (dcode_of SimplifyPort.decl.Alloc_mode.For_types.t)
    (dcode_of SimplifyPort.decl.Downwards_acc.t)
    (dcode_of SimplifyPort.decl.Simple.t)
    (dcode_of SimplifyPort.decl.Bound_var.t) SimplifyPort.decl.Variable_.t Dv
    (fun st => port_readings (Rs st)) (port_param_readings J) tv vr
    (subkind_of X) SimplifyPort.decl.Bound_parameter.name
    SimplifyPort.decl.Bound_parameter.kind
    K.With_subkind.has_useful_subkind_info K.With_subkind.kind
    T.Typing_env.machine_width
    SimplifyPort.decl.Target_system.Machine_width.mk_Sixty_four
    T.unknown_with_subkind T.meet T.bottom T.Typing_env.add_equation te
    params' tys tenv params kinds args s.

Definition port_equations_names_start_iff_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings) (X : expr_readings)
    (J : join_readings) (Dv : Type)
    (tv : table_view SimplifyPort.decl.Variable_.t Dv)
    (vr : Dv -> variable -> Prop) (te : T.Typing_env.t)
    (params' : SimplifyPort.decl.Bound_parameters.t) (tys : list T.t)
    (tenv : Typing_env.t) (params : list variable)
    (kinds : list (flambda_kind * param_subkind)) (args : list simple)
    (s : ocaml_state),
    port_equations_names_start St Rs X J tv vr te params' tys tenv params
      kinds args s
    <-> equations_names_start St Rs X J tv vr te params' tys tenv params
          kinds args s.
