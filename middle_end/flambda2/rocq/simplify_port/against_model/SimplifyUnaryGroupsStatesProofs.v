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

(* THE INSTANCES OF THE FOUR GROUPS AND OF THE NEST ARE THE PORT FORMS
   (SimplifyUnaryGroupsStatesSpec.v): a claim field by field by
   [port_if_returns_ok_iff], a call after another level by level by
   [port_later_ok_iff], the code of the input given first as a local
   definition. Nothing is assumed here: the files of prints show what
   each theorem rests on (the declared names of the text).

   This file follows no file of the compiler. *)

From SimplifyPort Require Import Port_monad.
From SimplifyPortAgainstModel Require Import SimplifyMachineSpec
  SimplifyCodesSpec SimplifyCodesDecl SimplifyStatesSpec SimplifyStatesProofs
  SimplifyMachineReadingsSpec SimplifyUnaryBindersMachineSpec
  SimplifyUnaryMachineSpec SimplifyUnaryGroupsStatesSpec.

(* ======================================================================== *)
(* 1. The group of the kinds                                                *)
(* ======================================================================== *)

Theorem port_kind_contracts_iff : port_kind_contracts_iff_statement.
Proof.
  intros St Rs. unfold port_kind_contracts.
  pose (c1 := dcode_of K.Standard_int_or_float.t).
  split.
  - intros [H1 H2 H3 H4 H5 H6 H7 H8]. constructor.
    + intros k.
      exact
        (proj2
           (port_if_returns_ok_iff St c1 _ k _ _ _
              (fun _ _ _ => iff_refl _))
           (H1 k)).
    + exact H2.
    + exact H3.
    + exact H4.
    + exact H5.
    + exact H6.
    + exact H7.
    + intros s Hs. exact (H8 s Hs).
  - intros [H1 H2 H3 H4 H5 H6 H7 H8]. constructor.
    + intros k.
      exact
        (proj1
           (port_if_returns_ok_iff St c1 _ k _ _ _
              (fun _ _ _ => iff_refl _))
           (H1 k)).
    + exact H2.
    + exact H3.
    + exact H4.
    + exact H5.
    + exact H6.
    + exact H7.
    + intros s Hs. exact (H8 s Hs).
Qed.

(* ======================================================================== *)
(* 2. The group of the binders                                              *)
(* ======================================================================== *)

Theorem port_unary_binders_iff : port_unary_binders_iff_statement.
Proof.
  intros St Rs. unfold port_unary_binders.
  pose (c1 := dcode_of K.t).
  pose (c2 := dcode_of (DA.t * Bound_var.t * K.t * Named.t)).
  split.
  - intros [H1 H2]. constructor.
    + intros k.
      exact
        (proj2
           (port_if_returns_ok_iff St c1 _ k _ _ _
              (fun _ _ _ => iff_refl _))
           (H1 k)).
    + intros dacc x k term Q HQ.
      exact
        (proj2
           (port_if_returns_ok_iff St c2 _ (dacc, x, k, term) _ _ _
              (fun _ _ _ => iff_refl _))
           (H2 dacc x k term Q
              (proj1
                 (port_if_returns_ok_iff St c2 _ (dacc, x, k, term) _ _ _
                    (fun _ _ _ => iff_refl _))
                 HQ))).
  - intros [H1 H2]. constructor.
    + intros k.
      exact
        (proj1
           (port_if_returns_ok_iff St c1 _ k _ _ _
              (fun _ _ _ => iff_refl _))
           (H1 k)).
    + intros dacc x k term Q HQ.
      exact
        (proj1
           (port_if_returns_ok_iff St c2 _ (dacc, x, k, term) _ _ _
              (fun _ _ _ => iff_refl _))
           (H2 dacc x k term Q
              (proj2
                 (port_if_returns_ok_iff St c2 _ (dacc, x, k, term) _ _ _
                    (fun _ _ _ => iff_refl _))
                 HQ))).
Qed.

(* ======================================================================== *)
(* 3. The group of the makers                                               *)
(* ======================================================================== *)

Lemma port_box_reads_ok_iff (St : states) (Rs : ocaml_state -> readings)
    (box : T.t -> SimplifyPort.decl.Alloc_mode.For_types.t -> M T.t)
    (k : FlambdaKindModel.boxable_number) :
  box_reads_ok St Rs box k
  <-> gbox_reads_ok opaque0 El_o0 opaque1 El_o1 port_machine St
        (dcode_of T.t) (dcode_of SimplifyPort.decl.Alloc_mode.For_types.t)
        (fun s => port_readings (Rs s)) box k.
Proof.
  unfold box_reads_ok, gbox_reads_ok.
  pose (c := dcode_of (T.t * SimplifyPort.decl.Alloc_mode.For_types.t)).
  split; intros H ty ty_m mode.
  - exact
      (proj1
         (port_if_returns_ok_iff St c _ (ty, mode) _ _ _
            (fun _ _ _ => iff_refl _))
         (H ty ty_m mode)).
  - exact
      (proj2
         (port_if_returns_ok_iff St c _ (ty, mode) _ _ _
            (fun _ _ _ => iff_refl _))
         (H ty ty_m mode)).
Qed.

(* The field of a call after another, level by level. *)
Lemma port_this_bool_iff (St : states) (Rs : ocaml_state -> readings)
    (mw : SimplifyPort.decl.Target_system.Machine_width.t) (b : bool) :
  (if_returns_ok St (mw, b) (SimplifyPort.decl.Target_ocaml_int.bool_ mw b)
     (fun _ i s1 =>
        later_ok St s1 i (T.this_naked_immediate i)
          (fun _ ty s'' =>
             type_reads (Rs s'') ty
               (FlambdaTypeGrammar.this_naked_immediate
                  (if b then 1 else 0)%Z))))
  <-> gif_returns_ok St (mw, b) (SimplifyPort.decl.Target_ocaml_int.bool_ mw b)
        (fun _ i s1 =>
           glater_ok St s1 i (T.this_naked_immediate i)
             (fun _ ty s'' =>
                r_type (port_readings (Rs s'')) ty
                = Some (FlambdaTypeGrammar.this_naked_immediate
                          (if b then 1 else 0)%Z))).
Proof.
  pose (c1 :=
    dcode_of (SimplifyPort.decl.Target_system.Machine_width.t * bool)).
  apply (port_if_returns_ok_iff St c1 _ (mw, b)). intros _ i s1.
  pose (c2 := dcode_of SimplifyPort.decl.Target_ocaml_int.t).
  exact (port_later_ok_iff St s1 c2 _ i _ _ _ (fun _ _ _ => iff_refl _)).
Qed.

Theorem port_unary_makers_iff : port_unary_makers_iff_statement.
Proof.
  intros St Rs. unfold port_unary_makers.
  pose (c1 := dcode_of T.t).
  pose (c3 := dcode_of (DA.t * Bound_var.t * T.t)).
  pose (c4 := dcode_of (DA.t * Bound_var.t * Named.t)).
  split.
  - intros [H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15]. constructor.
    + intros ty ty_m.
      exact
        (proj2
           (port_if_returns_ok_iff St c1 _ ty _ _ _
              (fun _ _ _ => iff_refl _))
           (H1 ty ty_m)).
    + exact (proj2 (port_box_reads_ok_iff St Rs _ _) H2).
    + exact (proj2 (port_box_reads_ok_iff St Rs _ _) H3).
    + exact (proj2 (port_box_reads_ok_iff St Rs _ _) H4).
    + exact (proj2 (port_box_reads_ok_iff St Rs _ _) H5).
    + exact (proj2 (port_box_reads_ok_iff St Rs _ _) H6).
    + exact (proj2 (port_box_reads_ok_iff St Rs _ _) H7).
    + exact (proj2 (port_box_reads_ok_iff St Rs _ _) H8).
    + exact (proj2 (port_box_reads_ok_iff St Rs _ _) H9).
    + exact (proj2 (port_box_reads_ok_iff St Rs _ _) H10).
    + intros mw b. exact (proj2 (port_this_bool_iff St Rs mw b) (H11 mw b)).
    + intros dacc tenv x ty ty_m.
      exact
        (proj2
           (port_if_returns_ok_iff St c3 _ (dacc, x, ty) _ _ _
              (fun _ _ _ => iff_refl _))
           (H12 dacc tenv x ty ty_m)).
    + intros dacc tenv x ty i.
      exact
        (proj2
           (port_if_returns_ok_iff St c3 _ (dacc, x, ty) _ _ _
              (fun _ _ _ => iff_refl _))
           (H13 dacc tenv x ty i)).
    + intros dacc tenv x k term.
      exact
        (proj2
           (port_if_returns_ok_iff St c4 _ (dacc, x, term) _ _ _
              (fun _ _ _ => iff_refl _))
           (H14 dacc tenv x k term)).
    + exact H15.
  - intros [H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15]. constructor.
    + intros ty ty_m.
      exact
        (proj1
           (port_if_returns_ok_iff St c1 _ ty _ _ _
              (fun _ _ _ => iff_refl _))
           (H1 ty ty_m)).
    + exact (proj1 (port_box_reads_ok_iff St Rs _ _) H2).
    + exact (proj1 (port_box_reads_ok_iff St Rs _ _) H3).
    + exact (proj1 (port_box_reads_ok_iff St Rs _ _) H4).
    + exact (proj1 (port_box_reads_ok_iff St Rs _ _) H5).
    + exact (proj1 (port_box_reads_ok_iff St Rs _ _) H6).
    + exact (proj1 (port_box_reads_ok_iff St Rs _ _) H7).
    + exact (proj1 (port_box_reads_ok_iff St Rs _ _) H8).
    + exact (proj1 (port_box_reads_ok_iff St Rs _ _) H9).
    + exact (proj1 (port_box_reads_ok_iff St Rs _ _) H10).
    + intros mw b. exact (proj1 (port_this_bool_iff St Rs mw b) (H11 mw b)).
    + intros dacc tenv x ty ty_m.
      exact
        (proj1
           (port_if_returns_ok_iff St c3 _ (dacc, x, ty) _ _ _
              (fun _ _ _ => iff_refl _))
           (H12 dacc tenv x ty ty_m)).
    + intros dacc tenv x ty i.
      exact
        (proj1
           (port_if_returns_ok_iff St c3 _ (dacc, x, ty) _ _ _
              (fun _ _ _ => iff_refl _))
           (H13 dacc tenv x ty i)).
    + intros dacc tenv x k term.
      exact
        (proj1
           (port_if_returns_ok_iff St c4 _ (dacc, x, term) _ _ _
              (fun _ _ _ => iff_refl _))
           (H14 dacc tenv x k term)).
    + exact H15.
Qed.

(* ======================================================================== *)
(* 4. The group of the provers                                              *)
(* ======================================================================== *)

Theorem port_unary_provers_iff : port_unary_provers_iff_statement.
Proof.
  intros St Rs. unfold port_unary_provers.
  pose (c1 := dcode_of (T.Typing_env.t * T.t)).
  split.
  - intros [H1]. constructor.
    + intros te ty tenv ty_m b.
      exact
        (proj2
           (port_if_returns_ok_iff St c1 _ (te, ty) _ _ _
              (fun _ _ _ => iff_refl _))
           (H1 te ty tenv ty_m b)).
  - intros [H1]. constructor.
    + intros te ty tenv ty_m b.
      exact
        (proj1
           (port_if_returns_ok_iff St c1 _ (te, ty) _ _ _
              (fun _ _ _ => iff_refl _))
           (H1 te ty tenv ty_m b)).
Qed.

(* ======================================================================== *)
(* 5. The nest of the prover's answer                                       *)
(* ======================================================================== *)

Theorem port_need_meet_answered_iff : port_need_meet_answered_iff_statement.
Proof.
  intros St A prover dacc arg_ty s0. apply iff_sym.
  unfold port_need_meet_answered_calls, gneed_meet_answered,
    need_meet_answered_calls.
  pose (c1 := dcode_of DA.t).
  apply (port_later_ok_iff St s0 c1 _ dacc). intros _ te s1.
  pose (c2 := dcode_of (T.Typing_env.t * T.t)).
  exact
    (port_later_ok_iff St s1 c2 _ (te, arg_ty) _ _ _
       (fun _ _ _ => iff_refl _)).
Qed.
