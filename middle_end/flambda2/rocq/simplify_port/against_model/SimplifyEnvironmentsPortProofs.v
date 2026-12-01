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


(* A DRAFT, ON THE KIT OF CODES. The instances of the claims of a meet
   (the group that the unit of the equations takes, and the two
   claims apart) and of the unknown type of a subkind over a machine,
   at the declared calls, are the groups in the form of the states
   ([port_meet_claims_iff_statement],
   [port_meet_kept_claims_iff_statement],
   [port_subkind_claims_iff_statement],
   SimplifyEnvironmentsPortSpec.v): field by field, by the kit's
   bridge of a claim ([port_if_returns_ok_iff]).

   This file follows no file of the compiler. *)

From Stdlib Require Import ZArith Bool List.
From SimplifyPort Require Import Port_monad Kit_laws.
From SimplifyPort.decl Require Alloc_mode Flambda2_types Flambda_kind
  Or_bottom Target_system.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar FlambdaTypingEnv.
From SimplifyPortAgainstModel Require Import SimplifyTypingEnvContractsSpec
  SimplifyReadingsSpec SimplifyMachineSpec SimplifyCodesSpec SimplifyCodesDecl
  SimplifyStatesSpec SimplifyStatesProofs SimplifyMachineReadingsSpec
  SimplifyEnvironmentsMachineSpec SimplifyEnvironmentsPortSpec.

Theorem port_meet_claims_iff : port_meet_claims_iff_statement.
Proof.
  intros St Rs. unfold port_meet_claims.
  pose (cx := dcode_of (T.Typing_env.t * T.t * T.t)).
  split.
  - intros [H1 H2]. constructor.
    + intros te ty1 ty2 tenv t1 t2.
      exact
        (proj2
           (port_if_returns_ok_iff St cx _ (te, ty1, ty2) _ _ _
              (fun _ _ _ => iff_refl _))
           (H1 te ty1 ty2 tenv t1 t2)).
    + intros te ty1 ty2 tenv t1 t2.
      exact
        (proj2
           (port_if_returns_ok_iff St cx _ (te, ty1, ty2) _ _ _
              (fun _ _ _ => iff_refl _))
           (H2 te ty1 ty2 tenv t1 t2)).
  - intros [H1 H2]. constructor.
    + intros te ty1 ty2 tenv t1 t2.
      exact
        (proj1
           (port_if_returns_ok_iff St cx _ (te, ty1, ty2) _ _ _
              (fun _ _ _ => iff_refl _))
           (H1 te ty1 ty2 tenv t1 t2)).
    + intros te ty1 ty2 tenv t1 t2.
      exact
        (proj1
           (port_if_returns_ok_iff St cx _ (te, ty1, ty2) _ _ _
              (fun _ _ _ => iff_refl _))
           (H2 te ty1 ty2 tenv t1 t2)).
Qed.

Theorem port_meet_kept_claims_iff : port_meet_kept_claims_iff_statement.
Proof.
  intros St Rs. unfold port_meet_kept_claims.
  pose (cx := dcode_of (T.Typing_env.t * T.t * T.t)).
  split.
  - intros [H1 H2]. constructor.
    + intros te ty1 ty2 tenv t1 t2.
      exact
        (proj2
           (port_if_returns_ok_iff St cx _ (te, ty1, ty2) _ _ _
              (fun _ _ _ => iff_refl _))
           (H1 te ty1 ty2 tenv t1 t2)).
    + intros te ty1 ty2 tenv t1 t2.
      exact
        (proj2
           (port_if_returns_ok_iff St cx _ (te, ty1, ty2) _ _ _
              (fun _ _ _ => iff_refl _))
           (H2 te ty1 ty2 tenv t1 t2)).
  - intros [H1 H2]. constructor.
    + intros te ty1 ty2 tenv t1 t2.
      exact
        (proj1
           (port_if_returns_ok_iff St cx _ (te, ty1, ty2) _ _ _
              (fun _ _ _ => iff_refl _))
           (H1 te ty1 ty2 tenv t1 t2)).
    + intros te ty1 ty2 tenv t1 t2.
      exact
        (proj1
           (port_if_returns_ok_iff St cx _ (te, ty1, ty2) _ _ _
              (fun _ _ _ => iff_refl _))
           (H2 te ty1 ty2 tenv t1 t2)).
Qed.

Theorem port_subkind_claims_iff : port_subkind_claims_iff_statement.
Proof.
  intros St Rs subkind_of. unfold port_subkind_claims.
  pose
    (cx :=
       dcode_of
         (option SimplifyPort.decl.Alloc_mode.For_types.t
          * SimplifyPort.decl.Target_system.Machine_width.t
          * K.With_subkind.t)).
  split.
  - intros [H]. constructor. intros alloc_mode ks k sk Hks.
    exact
      (proj2
         (port_if_returns_ok_iff St cx _
            (alloc_mode,
             SimplifyPort.decl.Target_system.Machine_width.mk_Sixty_four, ks)
            _ _ _ (fun _ _ _ => iff_refl _))
         (H alloc_mode ks k sk Hks)).
  - intros [H]. constructor. intros alloc_mode ks k sk Hks.
    exact
      (proj1
         (port_if_returns_ok_iff St cx _
            (alloc_mode,
             SimplifyPort.decl.Target_system.Machine_width.mk_Sixty_four, ks)
            _ _ _ (fun _ _ _ => iff_refl _))
         (H alloc_mode ks k sk Hks)).
Qed.
