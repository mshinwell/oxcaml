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


(* THE PROOFS OF THE THREE EQUIVALENCES OF SimplifyMakersStatesSpec.v:
   each instance of a group over a machine, at the machine of the text
   and the codes of the declared types, holds exactly where the group
   in the form of the states holds. Field by field, by the statements
   of SimplifyStatesProofs.v that carry a form over a machine to the
   form over the monad ([port_if_returns_ok_iff], and
   [port_later_ok_iff] for the second call of a nest); a field that
   has no call is the same proposition by computation. The code of
   the input of each call is given as a local definition first.
   NOTHING HERE IS PROVED OF THE COMPILER: a field is a claim, and the
   equivalence is of two ways of writing it.

   This file follows no file of the compiler. *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2 Require FlambdaModel.
From OxCamlFlambda2Types Require FlambdaTypeGrammar FlambdaTypingEnv
  FlambdaProversSpec.
From SimplifyPort Require Import Port_monad Kit_laws.
From SimplifyPortAgainstModel Require Import SimplifyMachineSpec
  SimplifyCodesSpec SimplifyCodesDecl SimplifyStatesSpec SimplifyStatesProofs
  SimplifyMachineReadingsSpec SimplifyMakersMachineSpec
  SimplifyMakersStatesSpec.
Import ListNotations.

(* ======================================================================== *)
(* 1. The makers                                                            *)
(* ======================================================================== *)

Theorem port_makers_claims_iff : port_makers_claims_iff_statement.
Proof.
  intros St Rs Xs. unfold port_makers_claims.
  pose (c_smp := dcode_of Simple.t).
  pose (c_pd := dcode_of (P.t * Debuginfo.t)).
  pose (c_pp := dcode_of (P.t * P.t)).
  pose (c_num := dcode_of Num.t).
  pose (c_cst := dcode_of SimplifyPort.decl.Reg_width_const.t).
  pose (c_mw := dcode_of Target_system.Machine_width.t).
  pose (c_mk := dcode_of (Target_system.Machine_width.t * K.t)).
  pose (c_res := dcode_of (Named.t * bool * DA.t)).
  pose (c_da := dcode_of DA.t).
  pose (c_var := dcode_of (DA.t * Bound_var.t * T.t)).
  pose (c_set := dcode_of Num.Set_.t).
  split.
  - intros [H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14]. constructor.
    + intro v.
      exact
        (proj2
           (port_if_returns_ok_iff St c_smp _ v _ _ _
              (fun _ _ _ => iff_refl _))
           (H1 v)).
    + intros prim dbg.
      exact
        (proj2
           (port_if_returns_ok_iff St c_pd _ (prim, dbg) _ _ _
              (fun _ _ _ => iff_refl _))
           (H2 prim dbg)).
    + intros p1 p2.
      exact
        (proj2
           (port_if_returns_ok_iff St c_pp _ (p1, p2) _ _ _
              (fun _ _ _ => iff_refl _))
           (H3 p1 p2)).
    + intro i.
      exact
        (proj2
           (port_if_returns_ok_iff St c_num _ i _ _ _
              (fun _ _ _ => iff_refl _))
           (H4 i)).
    + intro i.
      exact
        (proj2
           (port_if_returns_ok_iff St c_num _ i _ _ _
              (fun _ c s1 =>
                 port_later_ok_iff St s1 c_cst _ c _ _ _
                   (fun _ _ _ => iff_refl _)))
           (H5 i)).
    + intro mw.
      exact
        (proj2
           (port_if_returns_ok_iff St c_mw _ mw _ _ _
              (fun _ kind s1 =>
                 port_later_ok_iff St s1 c_mk _ (mw, kind) _ _ _
                   (fun _ _ _ => iff_refl _)))
           (H6 mw)).
    + intros term try_reify dacc.
      exact
        (proj2
           (port_if_returns_ok_iff St c_res _ (term, try_reify, dacc) _ _ _
              (fun _ _ _ => iff_refl _))
           (H7 term try_reify dacc)).
    + intro dacc.
      exact
        (proj2
           (port_if_returns_ok_iff St c_da _ dacc _ _ _
              (fun _ _ _ => iff_refl _))
           (H8 dacc)).
    + intros dacc x ty tenv ty_m.
      exact
        (proj2
           (port_if_returns_ok_iff St c_var _ (dacc, x, ty) _ _ _
              (fun _ _ _ => iff_refl _))
           (H9 dacc x ty tenv ty_m)).
    + intros dacc x ty tenv ty_m c.
      exact
        (proj2
           (port_if_returns_ok_iff St c_var _ (dacc, x, ty) _ _ _
              (fun _ _ _ => iff_refl _))
           (H10 dacc x ty tenv ty_m c)).
    + exact H11.
    + exact H12.
    + exact H13.
    + intro set.
      exact
        (proj2
           (port_if_returns_ok_iff St c_set _ set _ _ _
              (fun _ _ _ => iff_refl _))
           (H14 set)).
  - intros [H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14]. constructor.
    + intro v.
      exact
        (proj1
           (port_if_returns_ok_iff St c_smp _ v _ _ _
              (fun _ _ _ => iff_refl _))
           (H1 v)).
    + intros prim dbg.
      exact
        (proj1
           (port_if_returns_ok_iff St c_pd _ (prim, dbg) _ _ _
              (fun _ _ _ => iff_refl _))
           (H2 prim dbg)).
    + intros p1 p2.
      exact
        (proj1
           (port_if_returns_ok_iff St c_pp _ (p1, p2) _ _ _
              (fun _ _ _ => iff_refl _))
           (H3 p1 p2)).
    + intro i.
      exact
        (proj1
           (port_if_returns_ok_iff St c_num _ i _ _ _
              (fun _ _ _ => iff_refl _))
           (H4 i)).
    + intro i.
      exact
        (proj1
           (port_if_returns_ok_iff St c_num _ i _ _ _
              (fun _ c s1 =>
                 port_later_ok_iff St s1 c_cst _ c _ _ _
                   (fun _ _ _ => iff_refl _)))
           (H5 i)).
    + intro mw.
      exact
        (proj1
           (port_if_returns_ok_iff St c_mw _ mw _ _ _
              (fun _ kind s1 =>
                 port_later_ok_iff St s1 c_mk _ (mw, kind) _ _ _
                   (fun _ _ _ => iff_refl _)))
           (H6 mw)).
    + intros term try_reify dacc.
      exact
        (proj1
           (port_if_returns_ok_iff St c_res _ (term, try_reify, dacc) _ _ _
              (fun _ _ _ => iff_refl _))
           (H7 term try_reify dacc)).
    + intro dacc.
      exact
        (proj1
           (port_if_returns_ok_iff St c_da _ dacc _ _ _
              (fun _ _ _ => iff_refl _))
           (H8 dacc)).
    + intros dacc x ty tenv ty_m.
      exact
        (proj1
           (port_if_returns_ok_iff St c_var _ (dacc, x, ty) _ _ _
              (fun _ _ _ => iff_refl _))
           (H9 dacc x ty tenv ty_m)).
    + intros dacc x ty tenv ty_m c.
      exact
        (proj1
           (port_if_returns_ok_iff St c_var _ (dacc, x, ty) _ _ _
              (fun _ _ _ => iff_refl _))
           (H10 dacc x ty tenv ty_m c)).
    + exact H11.
    + exact H12.
    + exact H13.
    + intro set.
      exact
        (proj1
           (port_if_returns_ok_iff St c_set _ set _ _ _
              (fun _ _ _ => iff_refl _))
           (H14 set)).
Qed.

(* ======================================================================== *)
(* 2. The makers of results                                                 *)
(* ======================================================================== *)

Theorem port_result_makers_claims_iff : port_result_makers_claims_iff_statement.
Proof.
  intros St Rs Q. unfold port_result_makers_claims.
  pose (c_set := dcode_of Imm.Set_.t).
  pose (c_imm := dcode_of Imm.t).
  pose (c_cst := dcode_of SimplifyPort.decl.Reg_width_const.t).
  split.
  - intros [H1 H2]. constructor.
    + intro set.
      exact
        (proj2
           (port_if_returns_ok_iff St c_set _ set _ _ _
              (fun _ _ _ => iff_refl _))
           (H1 set)).
    + intro i.
      exact
        (proj2
           (port_if_returns_ok_iff St c_imm _ i _ _ _
              (fun _ c s1 =>
                 port_later_ok_iff St s1 c_cst _ c _ _ _
                   (fun _ _ _ => iff_refl _)))
           (H2 i)).
  - intros [H1 H2]. constructor.
    + intro set.
      exact
        (proj1
           (port_if_returns_ok_iff St c_set _ set _ _ _
              (fun _ _ _ => iff_refl _))
           (H1 set)).
    + intro i.
      exact
        (proj1
           (port_if_returns_ok_iff St c_imm _ i _ _ _
              (fun _ c s1 =>
                 port_later_ok_iff St s1 c_cst _ c _ _ _
                   (fun _ _ _ => iff_refl _)))
           (H2 i)).
Qed.

(* ======================================================================== *)
(* 3. The provers                                                           *)
(* ======================================================================== *)

Theorem port_provers_claims_iff : port_provers_claims_iff_statement.
Proof.
  intros St Rs. unfold port_provers_claims.
  pose (c_tt := dcode_of (T.Typing_env.t * T.t)).
  split.
  - intros [H1 H2]. constructor.
    + intros te ty tenv ty_m.
      exact
        (proj2
           (port_if_returns_ok_iff St c_tt _ (te, ty) _ _ _
              (fun _ _ _ => iff_refl _))
           (H1 te ty tenv ty_m)).
    + intros te ty tenv ty_m.
      exact
        (proj2
           (port_if_returns_ok_iff St c_tt _ (te, ty) _ _ _
              (fun _ _ _ => iff_refl _))
           (H2 te ty tenv ty_m)).
  - intros [H1 H2]. constructor.
    + intros te ty tenv ty_m.
      exact
        (proj1
           (port_if_returns_ok_iff St c_tt _ (te, ty) _ _ _
              (fun _ _ _ => iff_refl _))
           (H1 te ty tenv ty_m)).
    + intros te ty tenv ty_m.
      exact
        (proj1
           (port_if_returns_ok_iff St c_tt _ (te, ty) _ _ _
              (fun _ _ _ => iff_refl _))
           (H2 te ty tenv ty_m)).
Qed.
