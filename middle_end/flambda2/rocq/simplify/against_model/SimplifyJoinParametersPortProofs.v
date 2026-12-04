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


(* A DRAFT, ON THE KIT OF CODES. The instance of the claims of the
   parameters of a continuation over a machine, at the declared
   calls, is the group in the form of the states
   ([port_parameter_claims_iff_statement],
   SimplifyJoinParametersPortSpec.v): field by field, by the kit's
   bridge of a claim ([port_if_returns_ok_iff]).

   This file follows no file of the compiler. *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2 Require FlambdaModel FlambdaKindModel.
From OxCamlFlambda2Types Require FlambdaTypeGrammar.
From SimplifyPort Require Import Port_monad Kit_laws.
From SimplifyPort.decl Require Bound_parameter Bound_parameters
  Flambda2_types Flambda_kind Name Variable_.
From SimplifyPortAgainstModel Require Import SimplifyMachineSpec
  SimplifyCodesSpec SimplifyCodesDecl SimplifyStatesSpec SimplifyStatesProofs
  SimplifyMachineReadingsSpec SimplifyJoinParametersMachineSpec
  SimplifyJoinParametersPortSpec.

Theorem port_parameter_claims_iff : port_parameter_claims_iff_statement.
Proof.
  intros St Rs X J Dv Dn tv vr tn nr. unfold port_parameter_claims.
  pose (c1 := dcode_of SimplifyPort.decl.Bound_parameters.t).
  pose (c2 := dcode_of SimplifyPort.decl.Bound_parameter.t).
  pose (c3 := dcode_of K.With_subkind.t).
  pose (c4 := dcode_of K.t).
  split.
  - intros [H1 H2 H3 H4 H5]. constructor.
    + intros params'.
      exact
        (proj2
           (port_if_returns_ok_iff St c1 _ params' _ _ _
              (fun _ _ _ => iff_refl _))
           (H1 params')).
    + intros p.
      exact
        (proj2
           (port_if_returns_ok_iff St c2 _ p _ _ _ (fun _ _ _ => iff_refl _))
           (H2 p)).
    + intros p.
      exact
        (proj2
           (port_if_returns_ok_iff St c2 _ p _ _ _ (fun _ _ _ => iff_refl _))
           (H3 p)).
    + intros ks k sk Hks.
      exact
        (proj2
           (port_if_returns_ok_iff St c3 _ ks _ _ _ (fun _ _ _ => iff_refl _))
           (H4 ks k sk Hks)).
    + intros k'.
      exact
        (proj2
           (port_if_returns_ok_iff St c4 _ k' _ _ _ (fun _ _ _ => iff_refl _))
           (H5 k')).
  - intros [H1 H2 H3 H4 H5]. constructor.
    + intros params'.
      exact
        (proj1
           (port_if_returns_ok_iff St c1 _ params' _ _ _
              (fun _ _ _ => iff_refl _))
           (H1 params')).
    + intros p.
      exact
        (proj1
           (port_if_returns_ok_iff St c2 _ p _ _ _ (fun _ _ _ => iff_refl _))
           (H2 p)).
    + intros p.
      exact
        (proj1
           (port_if_returns_ok_iff St c2 _ p _ _ _ (fun _ _ _ => iff_refl _))
           (H3 p)).
    + intros ks k sk Hks.
      exact
        (proj1
           (port_if_returns_ok_iff St c3 _ ks _ _ _ (fun _ _ _ => iff_refl _))
           (H4 ks k sk Hks)).
    + intros k'.
      exact
        (proj1
           (port_if_returns_ok_iff St c4 _ k' _ _ _ (fun _ _ _ => iff_refl _))
           (H5 k')).
Qed.
