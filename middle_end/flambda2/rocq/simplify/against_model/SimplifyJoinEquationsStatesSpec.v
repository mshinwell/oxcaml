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


(* This file defines the premises that the two statements about
   [add_equations_on_params] (Join_points.v) take, in the form of the states
   at the machine of the text: the readings of the parameters of the
   continuation at a state, a nest of premises on the calls of the loop for
   each statement, and the start condition of each statement. The two
   statements are in SimplifyJoinEquationsStatementsSpec.v. README.md
   explains the terms reading, nest of premises on calls, anchored, form of
   the states, over a machine and machine of the text, and says which join
   and which meet are meant.

   The calls of the loop are in the order of Join_points.v, lines 389 to
   437, which follow simplify/join_points.ml, lines 267 to 301. The first
   nest, [loop_asks_calls], asks that each meet and each equation keeps
   what it is given ([meet_keeps_calls]; [equation_keeps_calls],
   SimplifyEquationClaimsPortSpec.v) and keeps the simples at the normal
   name mode ([meet_terms_calls], [equation_terms_calls],
   SimplifyTermsCallsPortSpec.v), and, for a parameter with useful subkind
   information, that the machine width is 64 bits. The second nest,
   [loop_adds_no_name_calls], asks that each meet and each equation adds no
   name.

   Each nest and each start condition is equivalent to its instance of the
   form over a machine (SimplifyJoinEquationsMachineSpec.v and
   SimplifyJoinEquationsPremiseSpec.v): the file states this for each, and
   SimplifyJoinEquationsStatesProofs.v proves it. *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaMapSpec FlambdaValueSpec FlambdaSemanticsSpec FlambdaClosuresSpec
  FlambdaSubkindSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaBindingTime FlambdaTypingEnv
  FlambdaTypingEnvSpec FlambdaMeetSpec FlambdaMeetKeepsSpec.
From Simplify Require Import Port_monad Kit_laws.
From Simplify.decl Require Alloc_mode Bound_parameter Bound_parameters
  Bound_var Downwards_acc Flambda2_types Flambda_kind Name Or_bottom Simple
  Target_system Variable_.
From SimplifyAgainstModel Require Export SimplifyJoinUseEnvSpec
  SimplifyMachineSpec SimplifyCodesSpec SimplifyCodesDecl SimplifyStatesSpec
  SimplifyMachineReadingsSpec SimplifyEquationClaimsSpec
  SimplifyEquationClaimsPortSpec SimplifyEnvironmentsMachineSpec
  SimplifyEnvironmentsPortSpec SimplifyJoinParametersMachineSpec
  SimplifyJoinParametersPortSpec SimplifyJoinEquationsMachineSpec
  SimplifyJoinEquationsPremiseSpec SimplifyTermsCallsPortSpec.
Import ListNotations.

(* ======================================================================== *)
(* 1. The readings of the parameters at a state                             *)
(* ======================================================================== *)

(* At the state [s], through the view [tv] of the table of variables, the
   variable of each parameter of [params'] has the reading in [params] at
   its place, and [kinds] gives the kind and subkind of each parameter. *)
Definition params_read_at (X : expr_readings) (J : join_readings)
    {Dv : Type} (tv : table_view Simplify.decl.Variable_.t Dv)
    (vr : Dv -> variable -> Prop) (s : ocaml_state)
    (params' : Simplify.decl.Bound_parameters.t) (params : list variable)
    (kinds : list (flambda_kind * param_subkind)) : Prop :=
  Forall2 (fun p x => reads_at tv vr s (fst (param_parts J p)) x)
    (params_of J params') params
  /\ Forall2 (fun p k => subkind_of X (snd (param_parts J p)) = Some k)
       (params_of J params') kinds.

(* ======================================================================== *)
(* 2. The nest of the first statement                                       *)
(* ======================================================================== *)

(* Where the meet answers [Ok]: for every reading of [te] and [ty1] before
   and of the answer after, [typing_env_kept] holds, and the type answered
   fits the new environment and has the kind of [ty1]. *)
Definition meet_keeps_calls (St : states) (Rs : ocaml_state -> readings)
    (te : T.Typing_env.t) (ty1 ty2 : T.t) (s0 : ocaml_state) : Prop :=
  later_ok St s0 (te, ty1, ty2) (T.meet te ty1 ty2)
    (fun s answer s' =>
       forall (ty : T.t) (te' : T.Typing_env.t) (tenv tenv' : Typing_env.t)
         (t1 t : flambda_type),
         answer = Simplify.decl.Or_bottom.Ok (ty, te') ->
         env_reads (Rs s) te tenv ->
         env_reads (Rs s') te' tenv' ->
         type_reads (Rs s) ty1 t1 ->
         type_reads (Rs s') ty t ->
         typing_env_kept tenv tenv' /\ type_fits tenv' t /\ kind t = kind t1).

(* The first nest, anchored at [s0]: each meet and each equation of the
   loop keeps what it is given and the simples at the normal name mode;
   for a parameter with useful subkind information, the width is 64 bits. *)
Fixpoint loop_asks_calls (St : states) (Rs : ocaml_state -> readings)
    (te : T.Typing_env.t)
    (params : list Simplify.decl.Bound_parameter.t) (tys : list T.t)
    (s0 : ocaml_state) {struct params} : Prop :=
  match params, tys with
  | param :: params, ty :: tys =>
    let step :=
      fun (te1 : T.Typing_env.t) (nm : Simplify.decl.Name.t)
        (ty1 : T.t) (sa : ocaml_state) =>
        equation_keeps_calls St Rs te1 nm ty1 sa
        /\ equation_terms_calls St Rs te1 nm ty1 sa
        /\ later_ok St sa (te1, nm, ty1)
             (T.Typing_env.add_equation te1 nm ty1)
             (fun _ te' sb => loop_asks_calls St Rs te' params tys sb)
    in
    later_ok St s0 param (Simplify.decl.Bound_parameter.name param)
      (fun _ nm s1 =>
         later_ok St s1 param (Simplify.decl.Bound_parameter.kind param)
           (fun _ ks s2 =>
              later_ok St s2 ks (K.With_subkind.has_useful_subkind_info ks)
                (fun _ useful s3 =>
                   if useful
                   then
                     later_ok St s3 ks (K.With_subkind.kind ks)
                       (fun _ raw_kind s4 =>
                          later_ok St s4 te (T.Typing_env.machine_width te)
                            (fun _ width s5 =>
                               (* CR-someday mshinwell: In the arm of a
                                  parameter with useful subkind information,
                                  this conjunct leaves out the runs where the
                                  environment gives a machine width other
                                  than 64 bits. *)
                               width
                               = Simplify.decl.Target_system
                                 .Machine_width.mk_Sixty_four
                               /\ later_ok St s5
                                    (@None
                                       Simplify.decl.Alloc_mode.For_types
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
                                               | Simplify.decl.Or_bottom
                                                 .Bottom =>
                                                 later_ok St s7 raw_kind
                                                   (T.bottom raw_kind)
                                                   (fun _ ty_bottom s8 =>
                                                      step te nm ty_bottom s8)
                                               | Simplify.decl.Or_bottom
                                                 .Ok (meet_ty, te1) =>
                                                 step te1 nm meet_ty s7
                                               end))))
                   else step te nm ty s3)))
  | _, _ => True
  end.

(* The instance of [gloop_asks_calls] (SimplifyJoinEquationsMachineSpec.v)
   at the declared calls, the codes of the declared types and the readings
   at each state. *)
Definition port_loop_asks_calls (St : states) (Rs : ocaml_state -> readings)
    (te : T.Typing_env.t)
    (params : list Simplify.decl.Bound_parameter.t) (tys : list T.t)
    (s0 : ocaml_state) : Prop :=
  gloop_asks_calls opaque0 El_o0 opaque1 El_o1 port_machine St
    (dcode_of T.Typing_env.t) (dcode_of T.t)
    (dcode_of Simplify.decl.Bound_parameter.t)
    (dcode_of Simplify.decl.Name.t) (dcode_of K.With_subkind.t)
    (dcode_of K.t)
    (dcode_of Simplify.decl.Target_system.Machine_width.t)
    (dcode_of Simplify.decl.Alloc_mode.For_types.t)
    Simplify.decl.Downwards_acc.t Simplify.decl.Simple.t
    Simplify.decl.Bound_var.t (fun s => port_readings (Rs s))
    Simplify.decl.Bound_parameter.name
    Simplify.decl.Bound_parameter.kind
    K.With_subkind.has_useful_subkind_info K.With_subkind.kind
    T.Typing_env.machine_width
    Simplify.decl.Target_system.Machine_width.mk_Sixty_four
    T.unknown_with_subkind T.meet T.bottom T.Typing_env.add_equation te
    params tys s0.

(* The instance is equivalent to [loop_asks_calls]. *)
Definition port_loop_asks_calls_iff_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings) (te : T.Typing_env.t)
    (params : list Simplify.decl.Bound_parameter.t) (tys : list T.t)
    (s0 : ocaml_state),
    port_loop_asks_calls St Rs te params tys s0
    <-> loop_asks_calls St Rs te params tys s0.

(* ======================================================================== *)
(* 3. The nest of the second statement: no name is added                    *)
(* ======================================================================== *)

(* Where the meet answers [Ok], [no_new_name] holds of every reading of the
   environment given, at the state of the call, and every reading of the
   environment answered, at the state after. *)
(* CR mshinwell: This premise is false of some meets: under the n-way join, a
   meet on a type that names nothing but has two cases can answer an
   environment with two new variables (the head of
   SimplifyTypingEnvContractsSpec.v, 2 (d)). The premise fails when a
   reading of the answer binds one of these variables and a reading of the
   input does not. *)
Definition meet_adds_no_name_calls (St : states)
    (Rs : ocaml_state -> readings) (te : T.Typing_env.t) (ty1 ty2 : T.t)
    (s0 : ocaml_state) : Prop :=
  later_ok St s0 (te, ty1, ty2) (T.meet te ty1 ty2)
    (fun s answer s' =>
       forall (ty : T.t) (te' : T.Typing_env.t) (tenv tenv' : Typing_env.t),
         answer = Simplify.decl.Or_bottom.Ok (ty, te') ->
         env_reads (Rs s) te tenv ->
         env_reads (Rs s') te' tenv' ->
         no_new_name tenv tenv').

(* The same for the environment that this equation answers. *)
(* CR mshinwell: A test on runs of the compiler found equations of the loop
   (join_points.ml, lines 298 and 299) at which, under the reading that the
   test used, the environment answered has a name of another compilation
   unit that the reading of the environment given does not have, so this
   premise does not hold of that reading there. The compiler's own
   membership has that name before and after the call. *)
Definition equation_adds_no_name_calls (St : states)
    (Rs : ocaml_state -> readings) (te : T.Typing_env.t)
    (nm : Simplify.decl.Name.t) (ty : T.t) (s0 : ocaml_state) : Prop :=
  later_ok St s0 (te, nm, ty) (T.Typing_env.add_equation te nm ty)
    (fun s te' s' =>
       forall tenv tenv' : Typing_env.t,
         env_reads (Rs s) te tenv ->
         env_reads (Rs s') te' tenv' ->
         no_new_name tenv tenv').

(* The second nest: the calls of [loop_asks_calls], in the same order and
   at the same anchors, where each meet and each equation is asked to add
   no name. It asks nothing of the machine width. *)
Fixpoint loop_adds_no_name_calls (St : states)
    (Rs : ocaml_state -> readings) (te : T.Typing_env.t)
    (params : list Simplify.decl.Bound_parameter.t) (tys : list T.t)
    (s0 : ocaml_state) {struct params} : Prop :=
  match params, tys with
  | param :: params, ty :: tys =>
    let step :=
      fun (te1 : T.Typing_env.t) (nm : Simplify.decl.Name.t)
        (ty1 : T.t) (sa : ocaml_state) =>
        equation_adds_no_name_calls St Rs te1 nm ty1 sa
        /\ later_ok St sa (te1, nm, ty1)
             (T.Typing_env.add_equation te1 nm ty1)
             (fun _ te' sb =>
                loop_adds_no_name_calls St Rs te' params tys sb)
    in
    later_ok St s0 param (Simplify.decl.Bound_parameter.name param)
      (fun _ nm s1 =>
         later_ok St s1 param (Simplify.decl.Bound_parameter.kind param)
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
                                    Simplify.decl.Alloc_mode.For_types.t,
                                  width, ks)
                                 (T.unknown_with_subkind None width ks)
                                 (fun _ ty_kind s6 =>
                                    meet_adds_no_name_calls St Rs te ty_kind
                                      ty s6
                                    /\ later_ok St s6 (te, ty_kind, ty)
                                         (T.meet te ty_kind ty)
                                         (fun _ answer s7 =>
                                            match answer with
                                            | Simplify.decl.Or_bottom
                                              .Bottom =>
                                              later_ok St s7 raw_kind
                                                (T.bottom raw_kind)
                                                (fun _ ty_bottom s8 =>
                                                   step te nm ty_bottom s8)
                                            | Simplify.decl.Or_bottom.Ok
                                                (meet_ty, te1) =>
                                              step te1 nm meet_ty s7
                                            end))))
                   else step te nm ty s3)))
  | _, _ => True
  end.

(* The instance of [gloop_adds_no_name_calls]
   (SimplifyJoinEquationsMachineSpec.v) at the machine of the text. *)
Definition port_loop_adds_no_name_calls (St : states)
    (Rs : ocaml_state -> readings) (te : T.Typing_env.t)
    (params : list Simplify.decl.Bound_parameter.t) (tys : list T.t)
    (s0 : ocaml_state) : Prop :=
  gloop_adds_no_name_calls opaque0 El_o0 opaque1 El_o1 port_machine St
    (dcode_of T.Typing_env.t) (dcode_of T.t)
    (dcode_of Simplify.decl.Bound_parameter.t)
    (dcode_of Simplify.decl.Name.t) (dcode_of K.With_subkind.t)
    (dcode_of K.t)
    (dcode_of Simplify.decl.Target_system.Machine_width.t)
    (dcode_of Simplify.decl.Alloc_mode.For_types.t)
    Simplify.decl.Downwards_acc.t Simplify.decl.Simple.t
    Simplify.decl.Bound_var.t (fun s => port_readings (Rs s))
    Simplify.decl.Bound_parameter.name
    Simplify.decl.Bound_parameter.kind
    K.With_subkind.has_useful_subkind_info K.With_subkind.kind
    T.Typing_env.machine_width T.unknown_with_subkind T.meet T.bottom
    T.Typing_env.add_equation te params tys s0.

Definition port_loop_adds_no_name_calls_iff_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings) (te : T.Typing_env.t)
    (params : list Simplify.decl.Bound_parameter.t) (tys : list T.t)
    (s0 : ocaml_state),
    port_loop_adds_no_name_calls St Rs te params tys s0
    <-> loop_adds_no_name_calls St Rs te params tys s0.

(* ======================================================================== *)
(* 4. The start conditions                                                  *)
(* ======================================================================== *)

(* The start condition of the first statement, at the state [s] of the
   call: [tenv] is a reading of [te], [params_read_at] and [arg_types_read]
   hold, the inputs satisfy [equations_inputs_fit], and the first nest is
   anchored at [s]. *)
Definition equations_start (St : states) (Rs : ocaml_state -> readings)
    (X : expr_readings) (J : join_readings) {Dv : Type}
    (tv : table_view Simplify.decl.Variable_.t Dv)
    (vr : Dv -> variable -> Prop) (te : T.Typing_env.t)
    (params' : Simplify.decl.Bound_parameters.t) (tys : list T.t)
    (tenv : Typing_env.t) (params : list variable)
    (kinds : list (flambda_kind * param_subkind)) (args : list simple)
    (s : ocaml_state) : Prop :=
  env_reads (Rs s) te tenv
  /\ params_read_at X J tv vr s params' params kinds
  /\ arg_types_read (Rs s) tys args
  /\ equations_inputs_fit (Rs s) tenv params kinds tys
  /\ loop_asks_calls St Rs te (params_of J params') tys s.

(* The instance of [gequations_start] (SimplifyJoinEquationsPremiseSpec.v)
   at the machine of the text, with the readings at each state and the
   readings of the parameters [port_param_readings J]. *)
Definition port_equations_start (St : states)
    (Rs : ocaml_state -> readings) (X : expr_readings) (J : join_readings)
    {Dv : Type} (tv : table_view Simplify.decl.Variable_.t Dv)
    (vr : Dv -> variable -> Prop) (te : T.Typing_env.t)
    (params' : Simplify.decl.Bound_parameters.t) (tys : list T.t)
    (tenv : Typing_env.t) (params : list variable)
    (kinds : list (flambda_kind * param_subkind)) (args : list simple)
    (s : ocaml_state) : Prop :=
  gequations_start opaque0 El_o0 opaque1 El_o1 port_machine St
    (dcode_of T.Typing_env.t) (dcode_of T.t)
    (dcode_of Simplify.decl.Bound_parameters.t)
    (dcode_of Simplify.decl.Bound_parameter.t)
    (dcode_of Simplify.decl.Name.t) (dcode_of K.With_subkind.t)
    (dcode_of K.t)
    (dcode_of Simplify.decl.Target_system.Machine_width.t)
    (dcode_of Simplify.decl.Alloc_mode.For_types.t)
    (dcode_of Simplify.decl.Downwards_acc.t)
    (dcode_of Simplify.decl.Simple.t)
    (dcode_of Simplify.decl.Bound_var.t) Simplify.decl.Variable_.t Dv
    (fun st => port_readings (Rs st)) (port_param_readings J) tv vr
    (subkind_of X) Simplify.decl.Bound_parameter.name
    Simplify.decl.Bound_parameter.kind
    K.With_subkind.has_useful_subkind_info K.With_subkind.kind
    T.Typing_env.machine_width
    Simplify.decl.Target_system.Machine_width.mk_Sixty_four
    T.unknown_with_subkind T.meet T.bottom T.Typing_env.add_equation te
    params' tys tenv params kinds args s.

Definition port_equations_start_iff_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings) (X : expr_readings)
    (J : join_readings) (Dv : Type)
    (tv : table_view Simplify.decl.Variable_.t Dv)
    (vr : Dv -> variable -> Prop) (te : T.Typing_env.t)
    (params' : Simplify.decl.Bound_parameters.t) (tys : list T.t)
    (tenv : Typing_env.t) (params : list variable)
    (kinds : list (flambda_kind * param_subkind)) (args : list simple)
    (s : ocaml_state),
    port_equations_start St Rs X J tv vr te params' tys tenv params kinds
      args s
    <-> equations_start St Rs X J tv vr te params' tys tenv params kinds args
          s.

(* The start condition of the second statement: that of the first, and
   the second nest anchored at [s]. *)
Definition equations_names_start (St : states)
    (Rs : ocaml_state -> readings) (X : expr_readings) (J : join_readings)
    {Dv : Type} (tv : table_view Simplify.decl.Variable_.t Dv)
    (vr : Dv -> variable -> Prop) (te : T.Typing_env.t)
    (params' : Simplify.decl.Bound_parameters.t) (tys : list T.t)
    (tenv : Typing_env.t) (params : list variable)
    (kinds : list (flambda_kind * param_subkind)) (args : list simple)
    (s : ocaml_state) : Prop :=
  equations_start St Rs X J tv vr te params' tys tenv params kinds args s
  /\ loop_adds_no_name_calls St Rs te (params_of J params') tys s.

Definition port_equations_names_start (St : states)
    (Rs : ocaml_state -> readings) (X : expr_readings) (J : join_readings)
    {Dv : Type} (tv : table_view Simplify.decl.Variable_.t Dv)
    (vr : Dv -> variable -> Prop) (te : T.Typing_env.t)
    (params' : Simplify.decl.Bound_parameters.t) (tys : list T.t)
    (tenv : Typing_env.t) (params : list variable)
    (kinds : list (flambda_kind * param_subkind)) (args : list simple)
    (s : ocaml_state) : Prop :=
  gequations_names_start opaque0 El_o0 opaque1 El_o1 port_machine St
    (dcode_of T.Typing_env.t) (dcode_of T.t)
    (dcode_of Simplify.decl.Bound_parameters.t)
    (dcode_of Simplify.decl.Bound_parameter.t)
    (dcode_of Simplify.decl.Name.t) (dcode_of K.With_subkind.t)
    (dcode_of K.t)
    (dcode_of Simplify.decl.Target_system.Machine_width.t)
    (dcode_of Simplify.decl.Alloc_mode.For_types.t)
    (dcode_of Simplify.decl.Downwards_acc.t)
    (dcode_of Simplify.decl.Simple.t)
    (dcode_of Simplify.decl.Bound_var.t) Simplify.decl.Variable_.t Dv
    (fun st => port_readings (Rs st)) (port_param_readings J) tv vr
    (subkind_of X) Simplify.decl.Bound_parameter.name
    Simplify.decl.Bound_parameter.kind
    K.With_subkind.has_useful_subkind_info K.With_subkind.kind
    T.Typing_env.machine_width
    Simplify.decl.Target_system.Machine_width.mk_Sixty_four
    T.unknown_with_subkind T.meet T.bottom T.Typing_env.add_equation te
    params' tys tenv params kinds args s.

Definition port_equations_names_start_iff_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings) (X : expr_readings)
    (J : join_readings) (Dv : Type)
    (tv : table_view Simplify.decl.Variable_.t Dv)
    (vr : Dv -> variable -> Prop) (te : T.Typing_env.t)
    (params' : Simplify.decl.Bound_parameters.t) (tys : list T.t)
    (tenv : Typing_env.t) (params : list variable)
    (kinds : list (flambda_kind * param_subkind)) (args : list simple)
    (s : ocaml_state),
    port_equations_names_start St Rs X J tv vr te params' tys tenv params
      kinds args s
    <-> equations_names_start St Rs X J tv vr te params' tys tenv params
          kinds args s.
