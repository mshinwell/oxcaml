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

(* The instance of the claim of the adding of an equation over a
   machine, at the declared call, is the claim in the form of the
   states ([port_equation_claims_iff_statement],
   SimplifyEquationClaimsPortSpec.v); and the same of the premise
   "this equation keeps"
   ([port_equation_keeps_calls_iff_statement]).

   This file follows no file of the compiler. *)

From Stdlib Require Import ZArith Bool List.
From SimplifyPort Require Import Port_monad Kit_laws.
From SimplifyPort.decl Require Flambda2_types Name.
From OxCamlFlambda2 Require Import FlambdaModel.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar FlambdaTypingEnv.
From SimplifyPortAgainstModel Require Import SimplifyReadingsSpec
  SimplifyMachineSpec SimplifyCodesSpec SimplifyCodesDecl SimplifyStatesSpec
  SimplifyStatesProofs SimplifyMachineReadingsSpec SimplifyEquationClaimsSpec
  SimplifyEquationClaimsPortSpec.

Theorem port_equation_claims_iff : port_equation_claims_iff_statement.
Proof.
  intros St Rs D tn nr. unfold port_equation_claims.
  pose
    (cx :=
       dcode_of
         (SimplifyPort.decl.Flambda2_types.Typing_env.t
          * SimplifyPort.decl.Name.t * SimplifyPort.decl.Flambda2_types.t)).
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

Theorem port_equation_keeps_calls_iff : port_equation_keeps_calls_iff_statement.
Proof.
  intros St Rs te nm ty s0. apply iff_sym.
  pose
    (cx :=
       dcode_of
         (SimplifyPort.decl.Flambda2_types.Typing_env.t
          * SimplifyPort.decl.Name.t * SimplifyPort.decl.Flambda2_types.t)).
  exact
    (port_later_ok_iff St s0 cx _ (te, nm, ty) _ _ _
       (fun _ _ _ => iff_refl _)).
Qed.
