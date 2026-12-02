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


(* A DRAFT, ON THE KIT OF CODES. The instances of the two nests of the
   calls of the loop over a machine, at the declared calls, are the
   nests in the form of the states
   ([port_loop_asks_calls_iff_statement],
   [port_loop_adds_no_name_calls_iff_statement]), and so are the two
   start conditions ([port_equations_start_iff_statement],
   [port_equations_names_start_iff_statement],
   SimplifyJoinEquationsStatesSpec.v): call by call, by the kit's
   bridge of a call asked after another ([port_later_ok_iff]), by
   induction on the list of the parameters.

   The two statements of the unit are proved in
   SimplifyJoinEquationsStatementsProofs.v.

   This file follows no file of the compiler. *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar FlambdaTypingEnv.
From SimplifyPort Require Import Port_monad Kit_laws.
From SimplifyPort.decl Require Alloc_mode Bound_parameter Bound_parameters
  Bound_var Downwards_acc Flambda2_types Flambda_kind Name Or_bottom Simple
  Target_system Variable_.
From SimplifyPortAgainstModel Require Import SimplifyMachineSpec
  SimplifyCodesSpec SimplifyCodesDecl SimplifyStatesSpec SimplifyStatesProofs
  SimplifyMachineReadingsSpec SimplifyEquationClaimsSpec
  SimplifyEquationClaimsPortSpec SimplifyEquationClaimsPortProofs
  SimplifyJoinEquationsMachineSpec SimplifyJoinEquationsPremiseSpec
  SimplifyJoinEquationsStatesSpec SimplifyTermsCallsSpec
  SimplifyTermsCallsPortSpec SimplifyTermsCallsPortProofs.
Import ListNotations.

(* The codes of the declared types of the inputs of the calls. *)
#[local] Abbreviation c_te := (dcode_of T.Typing_env.t).
#[local] Abbreviation c_ty := (dcode_of T.t).
#[local] Abbreviation c_bp :=
  (dcode_of SimplifyPort.decl.Bound_parameter.t).
#[local] Abbreviation c_nm := (dcode_of SimplifyPort.decl.Name.t).
#[local] Abbreviation c_ks := (dcode_of K.With_subkind.t).
#[local] Abbreviation c_kd := (dcode_of K.t).
#[local] Abbreviation c_mw :=
  (dcode_of SimplifyPort.decl.Target_system.Machine_width.t).
#[local] Abbreviation c_am :=
  (dcode_of SimplifyPort.decl.Alloc_mode.For_types.t).
#[local] Abbreviation t_da := SimplifyPort.decl.Downwards_acc.t.
#[local] Abbreviation t_smp := SimplifyPort.decl.Simple.t.
#[local] Abbreviation t_bv := SimplifyPort.decl.Bound_var.t.

Lemma and_iff2 (A B C D : Prop) :
  (A <-> C) -> (B <-> D) -> (A /\ B <-> C /\ D).
Proof.
  intros [H1 H2] [H3 H4].
  split; intros [Ha Hb]; (split; [auto | auto]).
Qed.

(* ======================================================================== *)
(* 1. What a meet and an equation keep, and that they add no name           *)
(* ======================================================================== *)

Lemma meet_keeps_calls_iff (St : states) (Rs : ocaml_state -> readings)
    (te : T.Typing_env.t) (ty1 ty2 : T.t) (s0 : ocaml_state) :
  meet_keeps_calls St Rs te ty1 ty2 s0
  <-> gmeet_keeps_calls opaque0 El_o0 opaque1 El_o1 port_machine St c_te c_ty
        t_da t_smp t_bv (fun s => port_readings (Rs s)) T.meet te ty1 ty2 s0.
Proof.
  unfold meet_keeps_calls, gmeet_keeps_calls.
  pose (cx := dcode_of (T.Typing_env.t * T.t * T.t)).
  exact
    (port_later_ok_iff St s0 cx _ (te, ty1, ty2) _ _ _
       (fun _ _ _ => iff_refl _)).
Qed.

(* The premise of the equation, in the form of the states, is its
   instance of the form over a machine: the theorem of
   SimplifyEquationClaimsPortProofs.v, the other way round. *)
Lemma equation_keeps_calls_port (St : states) (Rs : ocaml_state -> readings)
    (te : T.Typing_env.t) (nm : SimplifyPort.decl.Name.t) (ty : T.t)
    (s0 : ocaml_state) :
  equation_keeps_calls St Rs te nm ty s0
  <-> port_equation_keeps_calls St Rs te nm ty s0.
Proof. exact (iff_sym (port_equation_keeps_calls_iff St Rs te nm ty s0)). Qed.

(* The two premises on the simples at the normal mode, in the form of
   the states, are their instances of the form over a machine: the
   theorems of SimplifyTermsCallsPortProofs.v, the other way round. *)
Lemma equation_terms_calls_port (St : states) (Rs : ocaml_state -> readings)
    (te : T.Typing_env.t) (nm : SimplifyPort.decl.Name.t) (ty : T.t)
    (s0 : ocaml_state) :
  equation_terms_calls St Rs te nm ty s0
  <-> port_equation_terms_calls St Rs te nm ty s0.
Proof. exact (iff_sym (port_equation_terms_calls_iff St Rs te nm ty s0)). Qed.

Lemma meet_terms_calls_port (St : states) (Rs : ocaml_state -> readings)
    (te : T.Typing_env.t) (ty1 ty2 : T.t) (s0 : ocaml_state) :
  meet_terms_calls St Rs te ty1 ty2 s0
  <-> port_meet_terms_calls St Rs te ty1 ty2 s0.
Proof. exact (iff_sym (port_meet_terms_calls_iff St Rs te ty1 ty2 s0)). Qed.

Lemma meet_adds_no_name_calls_iff (St : states)
    (Rs : ocaml_state -> readings) (te : T.Typing_env.t) (ty1 ty2 : T.t)
    (s0 : ocaml_state) :
  meet_adds_no_name_calls St Rs te ty1 ty2 s0
  <-> gmeet_adds_no_name_calls opaque0 El_o0 opaque1 El_o1 port_machine St
        c_te c_ty t_da t_smp t_bv (fun s => port_readings (Rs s)) T.meet te
        ty1 ty2 s0.
Proof.
  unfold meet_adds_no_name_calls, gmeet_adds_no_name_calls.
  pose (cx := dcode_of (T.Typing_env.t * T.t * T.t)).
  exact
    (port_later_ok_iff St s0 cx _ (te, ty1, ty2) _ _ _
       (fun _ _ _ => iff_refl _)).
Qed.

Lemma equation_adds_no_name_calls_iff (St : states)
    (Rs : ocaml_state -> readings) (te : T.Typing_env.t)
    (nm : SimplifyPort.decl.Name.t) (ty : T.t) (s0 : ocaml_state) :
  equation_adds_no_name_calls St Rs te nm ty s0
  <-> gequation_adds_no_name_calls opaque0 El_o0 opaque1 El_o1 port_machine
        St c_te c_ty c_nm t_da t_smp t_bv (fun s => port_readings (Rs s))
        T.Typing_env.add_equation te nm ty s0.
Proof.
  unfold equation_adds_no_name_calls, gequation_adds_no_name_calls.
  pose (cx := dcode_of (T.Typing_env.t * SimplifyPort.decl.Name.t * T.t)).
  exact
    (port_later_ok_iff St s0 cx _ (te, nm, ty) _ _ _
       (fun _ _ _ => iff_refl _)).
Qed.

(* ======================================================================== *)
(* 2. The two nests                                                         *)
(* ======================================================================== *)

Lemma loop_asks_calls_iff (St : states) (Rs : ocaml_state -> readings)
    (params : list SimplifyPort.decl.Bound_parameter.t) :
  forall (tys : list T.t) (te : T.Typing_env.t) (s0 : ocaml_state),
    loop_asks_calls St Rs te params tys s0
    <-> port_loop_asks_calls St Rs te params tys s0.
Proof.
  unfold port_loop_asks_calls.
  induction params as [ | param params IH]; intros tys te s0.
  { destruct tys; apply iff_refl. }
  destruct tys as [ | ty tys]; [apply iff_refl | ].
  cbn [loop_asks_calls gloop_asks_calls].
  assert
    (Hstep :
      forall (te1 : T.Typing_env.t) (nm : SimplifyPort.decl.Name.t)
        (ty1 : T.t) (sa : ocaml_state) (G1 G1' G2 : Prop),
        (equation_keeps_calls St Rs te1 nm ty1 sa <-> G1) ->
        (equation_terms_calls St Rs te1 nm ty1 sa <-> G1') ->
        ((forall (te' : T.Typing_env.t) (sb : ocaml_state),
            loop_asks_calls St Rs te' params tys sb
            <-> port_loop_asks_calls St Rs te' params tys sb) ->
         later_ok St sa (te1, nm, ty1)
           (T.Typing_env.add_equation te1 nm ty1)
           (fun _ te' sb => loop_asks_calls St Rs te' params tys sb)
         <-> G2) ->
        equation_keeps_calls St Rs te1 nm ty1 sa
        /\ equation_terms_calls St Rs te1 nm ty1 sa
        /\ later_ok St sa (te1, nm, ty1)
             (T.Typing_env.add_equation te1 nm ty1)
             (fun _ te' sb => loop_asks_calls St Rs te' params tys sb)
        <-> G1 /\ G1' /\ G2).
  { intros te1 nm ty1 sa G1 G1' G2 HA HA' HB.
    apply and_iff2; [exact HA | ]. apply and_iff2; [exact HA' | ].
    apply HB. intros te' sb. exact (IH tys te' sb). }
  pose (cp := c_bp). apply (port_later_ok_iff St s0 cp _ param).
  intros _ nm s1.
  apply (port_later_ok_iff St s1 cp _ param). intros _ ks s2.
  pose (ck := c_ks). apply (port_later_ok_iff St s2 ck _ ks).
  intros _ useful s3.
  pose (ce := dcode_of (T.Typing_env.t * SimplifyPort.decl.Name.t * T.t)).
  destruct useful.
  - apply (port_later_ok_iff St s3 ck _ ks). intros _ raw_kind s4.
    pose (cte := c_te). apply (port_later_ok_iff St s4 cte _ te).
    intros _ width s5. apply and_iff2; [apply iff_refl | ].
    pose
      (cu :=
         dcode_of
           (option SimplifyPort.decl.Alloc_mode.For_types.t
            * SimplifyPort.decl.Target_system.Machine_width.t
            * K.With_subkind.t)).
    apply
      (port_later_ok_iff St s5 cu _
         (@None SimplifyPort.decl.Alloc_mode.For_types.t, width, ks)).
    intros _ ty_kind s6.
    apply and_iff2; [apply meet_keeps_calls_iff | ].
    apply and_iff2; [exact (meet_terms_calls_port St Rs _ _ _ _) | ].
    pose (cm := dcode_of (T.Typing_env.t * T.t * T.t)).
    apply (port_later_ok_iff St s6 cm _ (te, ty_kind, ty)).
    intros _ answer s7.
    destruct answer as [[meet_ty te1] | ].
    + apply Hstep;
        [ exact (equation_keeps_calls_port St Rs _ _ _ _)
        | exact (equation_terms_calls_port St Rs _ _ _ _)
        | ].
      intro IH'.
      apply (port_later_ok_iff St s7 ce _ (te1, nm, meet_ty)).
      intros _ te' sb. exact (IH' te' sb).
    + pose (cd := c_kd). apply (port_later_ok_iff St s7 cd _ raw_kind).
      intros _ ty_bottom s8.
      apply Hstep;
        [ exact (equation_keeps_calls_port St Rs _ _ _ _)
        | exact (equation_terms_calls_port St Rs _ _ _ _)
        | ].
      intro IH'.
      apply (port_later_ok_iff St s8 ce _ (te, nm, ty_bottom)).
      intros _ te' sb. exact (IH' te' sb).
  - apply Hstep;
      [ exact (equation_keeps_calls_port St Rs _ _ _ _)
      | exact (equation_terms_calls_port St Rs _ _ _ _)
      | ].
    intro IH'.
    apply (port_later_ok_iff St s3 ce _ (te, nm, ty)).
    intros _ te' sb. exact (IH' te' sb).
Qed.

Theorem port_loop_asks_calls_iff : port_loop_asks_calls_iff_statement.
Proof.
  intros St Rs te params tys s0. apply iff_sym.
  exact (loop_asks_calls_iff St Rs params tys te s0).
Qed.

Lemma loop_adds_no_name_calls_iff (St : states)
    (Rs : ocaml_state -> readings)
    (params : list SimplifyPort.decl.Bound_parameter.t) :
  forall (tys : list T.t) (te : T.Typing_env.t) (s0 : ocaml_state),
    loop_adds_no_name_calls St Rs te params tys s0
    <-> port_loop_adds_no_name_calls St Rs te params tys s0.
Proof.
  unfold port_loop_adds_no_name_calls.
  induction params as [ | param params IH]; intros tys te s0.
  { destruct tys; apply iff_refl. }
  destruct tys as [ | ty tys]; [apply iff_refl | ].
  cbn [loop_adds_no_name_calls gloop_adds_no_name_calls].
  assert
    (Hstep :
      forall (te1 : T.Typing_env.t) (nm : SimplifyPort.decl.Name.t)
        (ty1 : T.t) (sa : ocaml_state) (G1 G2 : Prop),
        (equation_adds_no_name_calls St Rs te1 nm ty1 sa <-> G1) ->
        ((forall (te' : T.Typing_env.t) (sb : ocaml_state),
            loop_adds_no_name_calls St Rs te' params tys sb
            <-> port_loop_adds_no_name_calls St Rs te' params tys sb) ->
         later_ok St sa (te1, nm, ty1)
           (T.Typing_env.add_equation te1 nm ty1)
           (fun _ te' sb => loop_adds_no_name_calls St Rs te' params tys sb)
         <-> G2) ->
        equation_adds_no_name_calls St Rs te1 nm ty1 sa
        /\ later_ok St sa (te1, nm, ty1)
             (T.Typing_env.add_equation te1 nm ty1)
             (fun _ te' sb =>
                loop_adds_no_name_calls St Rs te' params tys sb)
        <-> G1 /\ G2).
  { intros te1 nm ty1 sa G1 G2 HA HB. apply and_iff2; [exact HA | ].
    apply HB. intros te' sb. exact (IH tys te' sb). }
  pose (cp := c_bp). apply (port_later_ok_iff St s0 cp _ param).
  intros _ nm s1.
  apply (port_later_ok_iff St s1 cp _ param). intros _ ks s2.
  pose (ck := c_ks). apply (port_later_ok_iff St s2 ck _ ks).
  intros _ useful s3.
  pose (ce := dcode_of (T.Typing_env.t * SimplifyPort.decl.Name.t * T.t)).
  destruct useful.
  - apply (port_later_ok_iff St s3 ck _ ks). intros _ raw_kind s4.
    pose (cte := c_te). apply (port_later_ok_iff St s4 cte _ te).
    intros _ width s5.
    pose
      (cu :=
         dcode_of
           (option SimplifyPort.decl.Alloc_mode.For_types.t
            * SimplifyPort.decl.Target_system.Machine_width.t
            * K.With_subkind.t)).
    apply
      (port_later_ok_iff St s5 cu _
         (@None SimplifyPort.decl.Alloc_mode.For_types.t, width, ks)).
    intros _ ty_kind s6.
    apply and_iff2; [apply meet_adds_no_name_calls_iff | ].
    pose (cm := dcode_of (T.Typing_env.t * T.t * T.t)).
    apply (port_later_ok_iff St s6 cm _ (te, ty_kind, ty)).
    intros _ answer s7.
    destruct answer as [[meet_ty te1] | ].
    + apply Hstep; [apply equation_adds_no_name_calls_iff | ]. intro IH'.
      apply (port_later_ok_iff St s7 ce _ (te1, nm, meet_ty)).
      intros _ te' sb. exact (IH' te' sb).
    + pose (cd := c_kd). apply (port_later_ok_iff St s7 cd _ raw_kind).
      intros _ ty_bottom s8.
      apply Hstep; [apply equation_adds_no_name_calls_iff | ]. intro IH'.
      apply (port_later_ok_iff St s8 ce _ (te, nm, ty_bottom)).
      intros _ te' sb. exact (IH' te' sb).
  - apply Hstep; [apply equation_adds_no_name_calls_iff | ]. intro IH'.
    apply (port_later_ok_iff St s3 ce _ (te, nm, ty)).
    intros _ te' sb. exact (IH' te' sb).
Qed.

Theorem port_loop_adds_no_name_calls_iff : port_loop_adds_no_name_calls_iff_statement.
Proof.
  intros St Rs te params tys s0. apply iff_sym.
  exact (loop_adds_no_name_calls_iff St Rs params tys te s0).
Qed.

(* ======================================================================== *)
(* 3. The start conditions                                                  *)
(* ======================================================================== *)

Theorem port_equations_start_iff : port_equations_start_iff_statement.
Proof.
  intros St Rs X J Dv tv vr te params' tys tenv params kinds args s.
  unfold port_equations_start, gequations_start, equations_start.
  split; intros (H1 & H2 & H3 & H4 & H5);
    (split;
     [exact H1 | split; [exact H2 | split; [exact H3 | split; [exact H4 | ]]]]).
  - exact (proj1 (port_loop_asks_calls_iff St Rs te _ tys s) H5).
  - exact (proj2 (port_loop_asks_calls_iff St Rs te _ tys s) H5).
Qed.

Theorem port_equations_names_start_iff : port_equations_names_start_iff_statement.
Proof.
  intros St Rs X J Dv tv vr te params' tys tenv params kinds args s.
  unfold port_equations_names_start, gequations_names_start,
    equations_names_start.
  split; intros [H1 H2]; split.
  - exact
      (proj1
         (port_equations_start_iff St Rs X J Dv tv vr te params' tys tenv
            params kinds args s)
         H1).
  - exact (proj1 (port_loop_adds_no_name_calls_iff St Rs te _ tys s) H2).
  - exact
      (proj2
         (port_equations_start_iff St Rs X J Dv tv vr te params' tys tenv
            params kinds args s)
         H1).
  - exact (proj2 (port_loop_adds_no_name_calls_iff St Rs te _ tys s) H2).
Qed.
