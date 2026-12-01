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

(* The proofs of SimplifyPhysEqualMachineSpec.v: each instance at the
   text is its form over [M], field by field, by the equivalences of the
   forms ([port_if_returns_ok_iff], [port_later_ok_iff],
   [state_laws_iff]).

   This file follows no file of the compiler. *)

From OxCamlFlambda2 Require FlambdaModel.
From SimplifyPort.decl Require Target_system Target_ocaml_int.
From SimplifyPort Require Import Port_monad Kit_laws.
From SimplifyPortAgainstModel Require Import FlambdaPortIntArithInvalidSpec
  SimplifyMachineSpec SimplifyMachineProofs SimplifyCodesSpec
  SimplifyCodesDecl SimplifyStatesSpec SimplifyStatesProofs
  SimplifyStateLawsSpec SimplifyStateLawsMachineSpec
  SimplifyStateLawsMachineProofs SimplifyPhysEqualStatesSpec
  SimplifyPhysEqualStatesProofs SimplifyPhysEqualMachineSpec.

Definition c_mw : dcode :=
  dcode_of SimplifyPort.decl.Target_system.Machine_width.t.
Definition c_bools : dcode :=
  dcode_of SimplifyPort.decl.Target_ocaml_int.Set_.t.

(* A claim of a call, over [M] and at the machine of the text, with one
   condition. *)
Lemma iro (St : states) (cx : dcode) {A : Type} (x : dEl cx) (m : M A)
    (Q : ocaml_state -> A -> ocaml_state -> Prop) :
  if_returns_ok St x m Q <-> gif_returns_ok St x m Q.
Proof. exact (port_if_returns_ok_iff St cx A x m Q Q (fun _ _ _ => iff_refl _)).
Qed.

Theorem port_phys_equal_claims_iff : port_phys_equal_claims_iff_statement.
Proof.
  intros St Rs. unfold port_phys_equal_claims. split.
  - intros [H1 H2 H3 H4 H5 H6 H7]. constructor.
    + intros dacc tenv. exact (proj2 (iro _ _ _ _ _) (H1 dacc tenv)).
    + intros te t1 t2 tenv m1 m2.
      exact (proj2 (iro _ _ _ _ _) (H2 te t1 t2 tenv m1 m2)).
    + intros mw b. exact (proj2 (iro _ _ _ _ _) (H3 mw b)).
    + intros mw.
      apply (proj2 (port_if_returns_ok_iff St c_mw _ mw _ _ _
                      (fun s a s' =>
                         port_later_ok_iff St s' c_bools _ a _ _ _
                           (fun _ _ _ => iff_refl _)))).
      exact (H4 mw).
    + intros v. exact (proj2 (iro _ _ _ _ _) (H5 v)).
    + intros t r d. exact (proj2 (iro _ _ _ _ _) (H6 t r d)).
    + intros d x ty tenv m.
      exact (proj2 (iro _ _ _ _ _) (H7 d x ty tenv m)).
  - intros [H1 H2 H3 H4 H5 H6 H7]. constructor.
    + intros dacc tenv. exact (proj1 (iro _ _ _ _ _) (H1 dacc tenv)).
    + intros te t1 t2 tenv m1 m2.
      exact (proj1 (iro _ _ _ _ _) (H2 te t1 t2 tenv m1 m2)).
    + intros mw b. exact (proj1 (iro _ _ _ _ _) (H3 mw b)).
    + intros mw.
      apply (proj1 (port_if_returns_ok_iff St c_mw _ mw _ _ _
                      (fun s a s' =>
                         port_later_ok_iff St s' c_bools _ a _ _ _
                           (fun _ _ _ => iff_refl _)))).
      exact (H4 mw).
    + intros v. exact (proj1 (iro _ _ _ _ _) (H5 v)).
    + intros t r d. exact (proj1 (iro _ _ _ _ _) (H6 t r d)).
    + intros d x ty tenv m.
      exact (proj1 (iro _ _ _ _ _) (H7 d x ty tenv m)).
Qed.

Theorem port_phys_equal_start_iff : port_phys_equal_start_iff_statement.
Proof.
  intros Rs op dacc term arg1 arg1_ty arg2 arg2_ty x tenv arg1_m ty1_m arg2_m
    ty2_m s.
  unfold port_phys_equal_start, gphys_equal_start, phys_equal_start,
    phys_equal_inputs_read. split.
  - intros (Ha & H1 & T1 & H2 & T2 & (a1 & a2 & [dbg Hp] & R1 & R2) & Hx).
    split; [ | exact Hx].
    split; [exact Ha | split; [exact H1 | split; [exact T1 | ]]].
    split; [exact H2 | split; [exact T2 | ]].
    exists a1, a2, dbg. split; [exact Hp | split; [exact R1 | exact R2]].
  - intros [(Ha & H1 & T1 & H2 & T2 & a1 & a2 & dbg & Hp & R1 & R2) Hx].
    split; [exact Ha | split; [exact H1 | split; [exact T1 | ]]].
    split; [exact H2 | split; [exact T2 | split; [ | exact Hx]]].
    exists a1, a2. split; [exists dbg; exact Hp | split; [exact R1 | exact R2]].
Qed.

Theorem port_phys_equal_premise_iff : port_phys_equal_premise_iff_statement.
Proof.
  intros St Rs tc cr N tn nr op dacc term arg1 arg1_ty arg2 arg2_ty x tenv
    arg1_m ty1_m arg2_m ty2_m s0.
  unfold port_phys_equal_premise, gphys_equal_premise.
  pose proof (state_laws_iff St Rs tc cr N tn nr) as SL.
  pose proof (port_phys_equal_claims_iff St Rs) as CL.
  pose proof (port_phys_equal_start_iff Rs op dacc term arg1 arg1_ty arg2
                arg2_ty x tenv arg1_m ty1_m arg2_m ty2_m s0) as SS.
  unfold port_state_laws in SL. unfold port_phys_equal_claims in CL.
  unfold port_phys_equal_start in SS. split.
  - intros (L & C & P1 & P2 & P3 & P4 & P5 & P6 & Hok & Hh & Hs).
    split; [exact (proj2 SL L) | split; [exact (proj1 CL C) | ]].
    repeat (split; [assumption | ]). exact (proj1 SS Hs).
  - intros (L & C & P1 & P2 & P3 & P4 & P5 & P6 & Hok & Hh & Hs).
    split; [exact (proj1 SL L) | split; [exact (proj2 CL C) | ]].
    repeat (split; [assumption | ]). exact (proj2 SS Hs).
Qed.

Theorem machine_statement_iff : machine_statement_iff_statement.
Proof.
  unfold machine_statement_iff_statement, phys_equal_correct_machine_statement,
    phys_equal_correct_states_statement.
  split.
  - intros H starts Rs tc cr N tn nr Laws G op dacc term dbg arg1 arg1_ty arg2
      arg2_ty x tenv arg1_m ty1_m arg2_m ty2_m Hty1 Hty2 Hwf1 Hwf2 Hp Hnb n s0
      Hok Hstart Hh.
    apply (H starts Rs tc cr N tn nr op dacc term dbg arg1 arg1_ty arg2 arg2_ty
             x tenv arg1_m ty1_m arg2_m ty2_m n s0).
    apply (proj2 (port_phys_equal_premise_iff (record_states starts) Rs tc cr
                    N tn nr op dacc term arg1 arg1_ty arg2 arg2_ty x tenv
                    arg1_m ty1_m arg2_m ty2_m s0)).
    repeat (split; [assumption | ]). exact Hstart.
  - intros H starts Rs tc cr N tn nr op dacc term dbg arg1 arg1_ty arg2
      arg2_ty x tenv arg1_m ty1_m arg2_m ty2_m n s0 Hp.
    destruct (proj1 (port_phys_equal_premise_iff (record_states starts) Rs tc
                       cr N tn nr op dacc term arg1 arg1_ty arg2 arg2_ty x tenv
                       arg1_m ty1_m arg2_m ty2_m s0) Hp)
      as (Laws & G & H1 & H2 & H3 & H4 & H5 & H6 & Hok & Hh & Hs).
    exact (H starts Rs tc cr N tn nr Laws G op dacc term dbg arg1 arg1_ty arg2
             arg2_ty x tenv arg1_m ty1_m arg2_m ty2_m H1 H2 H3 H4 H5 H6 n s0
             Hok Hs Hh).
Qed.

Theorem phys_equal_correct_machine : phys_equal_correct_machine_statement.
Proof. exact (proj2 machine_statement_iff phys_equal_correct_states). Qed.
