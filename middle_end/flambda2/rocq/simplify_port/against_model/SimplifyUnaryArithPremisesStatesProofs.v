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

(* The proofs of SimplifyUnaryArithPremisesStatesSpec.v: each
   equivalence field by field (a field of one call by
   [port_if_returns_ok_iff]; a field of no call is the same
   proposition); each giving by the projection of the field.

   This file follows no file of the compiler. *)

From SimplifyPort Require Import Port_monad Kit_laws.
From SimplifyPortAgainstModel Require Import SimplifyMachineSpec
  SimplifyCodesSpec SimplifyCodesDecl SimplifyStatesSpec SimplifyStatesProofs
  SimplifyStateLawsSpec SimplifyUnaryGroupsStatesSpec
  SimplifyMakersStatesSpec SimplifyValueTextsStatesSpec
  SimplifyValueTextsStatesProofs SimplifyUnaryArithPremisesStatesSpec.

Theorem port_unary_arith_laws_iff : port_unary_arith_laws_iff_statement.
Proof.
  intros St Rs. unfold port_unary_arith_laws.
  split; intros [H1]; constructor; exact H1.
Qed.

Theorem port_unary_arith_claims_iff : port_unary_arith_claims_iff_statement.
Proof.
  intros St Rs Xs. unfold port_unary_arith_claims.
  pose (c1 := dcode_of K.Standard_int_or_float.t).
  pose (c4 := dcode_of (DA.t * Bound_var.t * Named.t)).
  split; intros [H1 H2]; constructor.
  - intro k.
    exact (proj2 (port_if_returns_ok_iff St c1 _ k _ _ _
                    (fun _ _ _ => iff_refl _)) (H1 k)).
  - intros dacc tenv x k term.
    exact (proj2 (port_if_returns_ok_iff St c4 _ (dacc, x, term) _ _ _
                    (fun _ _ _ => iff_refl _)) (H2 dacc tenv x k term)).
  - intro k.
    exact (proj1 (port_if_returns_ok_iff St c1 _ k _ _ _
                    (fun _ _ _ => iff_refl _)) (H1 k)).
  - intros dacc tenv x k term.
    exact (proj1 (port_if_returns_ok_iff St c4 _ (dacc, x, term) _ _ _
                    (fun _ _ _ => iff_refl _)) (H2 dacc tenv x k term)).
Qed.

Theorem port_invalid_maker_iff : port_invalid_maker_iff_statement.
Proof.
  intros St. unfold port_invalid_maker.
  pose (c1 := dcode_of DA.t).
  split; intros [H1]; constructor; intro dacc.
  - exact (proj2 (port_if_returns_ok_iff St c1 _ dacc _ _ _
                    (fun _ _ _ => iff_refl _)) (H1 dacc)).
  - exact (proj1 (port_if_returns_ok_iff St c1 _ dacc _ _ _
                    (fun _ _ _ => iff_refl _)) (H1 dacc)).
Qed.

Theorem port_tagged_invalid_prover_iff : port_tagged_invalid_prover_iff_statement.
Proof.
  intros St Rs. unfold port_tagged_invalid_prover.
  pose (c1 := dcode_of (T.Typing_env.t * T.t)).
  split; intros [H1]; constructor; intros te ty tenv ty_m.
  - exact (proj2 (port_if_returns_ok_iff St c1 _ (te, ty) _ _ _
                    (fun _ _ _ => iff_refl _)) (H1 te ty tenv ty_m)).
  - exact (proj1 (port_if_returns_ok_iff St c1 _ (te, ty) _ _ _
                    (fun _ _ _ => iff_refl _)) (H1 te ty tenv ty_m)).
Qed.

Theorem state_laws_give_unary_arith_laws : state_laws_give_unary_arith_laws_statement.
Proof.
  intros St Rs tc cr N tn nr [Fw _ _ _ _ _ _ _ _ _].
  constructor. exact (variable_follows St Rs Fw).
Qed.

Theorem groups_give_unary_arith_claims : groups_give_unary_arith_claims_statement.
Proof.
  intros St Rs Xs VT HK HMk.
  constructor; [exact (to_kind_ok _ _ HK) | ].
  intros dacc tenv x k term n s Hok Hh.
  eapply wp_weaken;
    [ exact (unknown_ok _ _ HMk dacc tenv x k term n s Hok Hh)
    | | intros; exact I ].
  intros r s' H He. apply H.
  exact (text_env_gives_accumulator (Rs s) (Xs s) (VT s) dacc tenv He).
Qed.

Theorem makers_give_invalid_maker : makers_give_invalid_maker_statement.
Proof.
  intros St Rs Xs HMk. constructor. exact (make_invalid_ok _ _ _ HMk).
Qed.

Theorem provers_give_tagged_invalid_prover : provers_give_tagged_invalid_prover_statement.
Proof.
  intros St Rs HP. constructor. exact (prover_invalid_ok _ _ HP).
Qed.
