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


(* THE PROOFS OF THE STATEMENTS OF SimplifyTermsCallsPortSpec.v: each
   instance of a form over a machine is the premise or the claim in
   the form of the states (by the laws of SimplifyStatesProofs.v that
   say so of [later_ok] and of [if_returns_ok]); and the two
   statements of the claim with two parts, each from its statement
   over a machine (SimplifyTermsCallsProofs.v) at the machine of
   Simplify's Rocq text.
   The proofs of the three instances repeat the proofs of
   [port_equation_keeps_calls_iff] and [port_equation_claims_iff] of
   SimplifyEquationClaimsPortProofs.v, at these statements.

   This file follows no file of the compiler. *)

From Stdlib Require Import ZArith Bool List.
From SimplifyPort Require Import Port_monad Kit_laws.
From SimplifyPort.decl Require Flambda2_types Name Or_bottom.
From OxCamlFlambda2 Require Import FlambdaModel.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar FlambdaTypingEnv.
From SimplifyPortAgainstModel Require Import SimplifyTypingEnvContractsSpec
  SimplifyReadingsSpec SimplifyMachineSpec SimplifyCodesSpec SimplifyCodesDecl
  SimplifyStatesSpec SimplifyStatesProofs SimplifyMachineReadingsSpec
  SimplifyEquationClaimsSpec SimplifyEquationClaimsPortSpec
  SimplifyEquationClaimsPortProofs SimplifyEnvironmentsMachineSpec
  SimplifyTermsCallsSpec SimplifyTermsCallsProofs SimplifyTermsCallsPortSpec.

Theorem port_equation_terms_calls_iff : port_equation_terms_calls_iff_statement.
Proof.
  intros St Rs te nm ty s0. apply iff_sym.
  pose (cx := dcode_of (T.Typing_env.t * SimplifyPort.decl.Name.t * T.t)).
  exact
    (port_later_ok_iff St s0 cx _ (te, nm, ty) _ _ _
       (fun _ _ _ => iff_refl _)).
Qed.

Theorem port_meet_terms_calls_iff : port_meet_terms_calls_iff_statement.
Proof.
  intros St Rs te ty1 ty2 s0. apply iff_sym.
  pose (cx := dcode_of (T.Typing_env.t * T.t * T.t)).
  exact
    (port_later_ok_iff St s0 cx _ (te, ty1, ty2) _ _ _
       (fun _ _ _ => iff_refl _)).
Qed.

Theorem port_equation_sound_claims_iff : port_equation_sound_claims_iff_statement.
Proof.
  intros St Rs D tn nr. unfold port_equation_sound_claims.
  pose (cx := dcode_of (T.Typing_env.t * SimplifyPort.decl.Name.t * T.t)).
  split.
  - intros [H]. constructor. intros te nm ty tenv n t.
    exact
      (proj2
         (port_if_returns_ok_iff St cx _ (te, nm, ty) _ _ _
            (fun s a s' => iff_refl _))
         (H te nm ty tenv n t)).
  - intros [H]. constructor. intros te nm ty tenv n t.
    exact
      (proj1
         (port_if_returns_ok_iff St cx _ (te, nm, ty) _ _ _
            (fun s a s' => iff_refl _))
         (H te nm ty tenv n t)).
Qed.

Theorem equation_claims_give_sound : equation_claims_give_sound_statement.
Proof.
  intros St Rs D tn nr H.
  apply (proj1 (port_equation_sound_claims_iff St Rs D tn nr)).
  exact
    (gequation_claims_give_sound _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
       (proj2 (port_equation_claims_iff St Rs D tn nr) H)).
Qed.

Theorem equation_sound_at_call : equation_sound_at_call_statement.
Proof.
  intros St Rs D tn nr H te nm ty tenv n t s0 Hc.
  pose (cx := dcode_of (T.Typing_env.t * SimplifyPort.decl.Name.t * T.t)).
  refine
    (proj2
       (port_later_ok_iff St s0 cx _ (te, nm, ty) _ _ _
          (fun _ _ _ => iff_refl _))
       _).
  exact
    (gequation_sound_at_call _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
       (proj2 (port_equation_sound_claims_iff St Rs D tn nr) H) te nm ty
       tenv n t s0
       (proj2 (port_equation_terms_calls_iff St Rs te nm ty s0) Hc)).
Qed.
