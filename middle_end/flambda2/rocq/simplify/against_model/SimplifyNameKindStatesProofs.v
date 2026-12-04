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


(* THE PROOF OF THE EQUIVALENCE OF SimplifyNameKindStatesSpec.v: the
   instance of the group over a machine, at the machine of the text
   and the codes of the declared types, holds exactly where the group
   in the form of the states holds. By the statement of
   SimplifyStatesProofs.v that carries a form over a machine to the
   form over the monad. NOTHING HERE IS PROVED OF THE COMPILER: a
   field is a claim, and the equivalence is of two ways of writing
   it.

   This file follows no file of the compiler. *)

From Stdlib Require Import ZArith Bool List.
From SimplifyPort Require Import Port_monad Kit_laws.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar.
From SimplifyPortAgainstModel Require Import SimplifyMachineSpec
  SimplifyCodesSpec SimplifyCodesDecl SimplifyStatesSpec SimplifyStatesProofs
  SimplifyMachineReadingsSpec SimplifyNameKindMachineSpec
  SimplifyNameKindStatesSpec.
Import ListNotations.

Theorem port_name_kind_claims_iff : port_name_kind_claims_iff_statement.
Proof.
  intros St Rs ND tnm nmr Vs kind_of. unfold port_name_kind_claims.
  pose (c_v := dcode_of SimplifyPort.decl.Variable_.t).
  pose (c_ty := dcode_of T.t).
  split.
  - intros [H1 H2]. constructor.
    + intro v.
      exact
        (proj2
           (port_if_returns_ok_iff St c_v _ v _ _ _
              (fun _ _ _ => iff_refl _))
           (H1 v)).
    + intros ty ty_m.
      exact
        (proj2
           (port_if_returns_ok_iff St c_ty _ ty _ _ _
              (fun _ _ _ => iff_refl _))
           (H2 ty ty_m)).
  - intros [H1 H2]. constructor.
    + intro v.
      exact
        (proj1
           (port_if_returns_ok_iff St c_v _ v _ _ _
              (fun _ _ _ => iff_refl _))
           (H1 v)).
    + intros ty ty_m.
      exact
        (proj1
           (port_if_returns_ok_iff St c_ty _ ty _ _ _
              (fun _ _ _ => iff_refl _))
           (H2 ty ty_m)).
Qed.
