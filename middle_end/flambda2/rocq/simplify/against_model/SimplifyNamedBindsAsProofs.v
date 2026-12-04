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


(* The proofs of the statements of SimplifyNamedBindsAsSpec.v. Nothing
   here needs review but that each theorem has the statement of its
   name. Nothing is assumed in this file.

   The way. A start under an environment satisfies it (the model's
   [starts_satisfies]); so what is said of every state that satisfies
   the environment is said of every start. The third theorem is the
   model's [let_wrong]. The fourth unfolds the two forms, and weakens
   what is asked of the getter of the bindings if it returns. *)

From Stdlib Require Import ZArith List.
From SimplifyPort Require Import Port_monad Kit_laws.
From SimplifyPort.decl Require Or_invalid Simplified_named.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaValueSpec FlambdaSemanticsSpec.
From OxCamlFlambda2Types Require Import FlambdaTypingEnv.
From SimplifyPortAgainstModel Require Import FlambdaPortIntArithInvalidProofs
  FlambdaModelExitsSpec FlambdaModelExitsProofs SimplifyNamedBindsAsSpec.
Import ListNotations.

Theorem never_runs_no_value : never_runs_no_value_statement.
Proof.
  intros good tenv kind d Hnever statics hp hp' rc rc' vars valuation v
    Hstart _ Hexec.
  rewrite
    (Hnever statics hp rc vars
       (starts_satisfies good tenv statics vars valuation Hstart))
    in Hexec.
  discriminate Hexec.
Qed.

Theorem runs_as_named_as : runs_as_named_as_statement.
Proof.
  intros good tenv kind d d' Hruns statics hp hp' rc rc' vars valuation v
    Hstart _ Hexec _.
  exact
    (Hruns statics hp hp' rc rc' vars v
       (starts_satisfies good tenv statics vars valuation Hstart) Hexec).
Qed.

Theorem no_value_goes_wrong : no_value_goes_wrong_statement.
Proof.
  intros good tenv x kind d body Hnone.
  exact (let_wrong good tenv x kind d body Hnone).
Qed.

Theorem named_binds_as_itself : named_binds_as_itself_statement.
Proof.
  intros R good good' x_m kind tenv d pattern original answer.
  unfold named_binds, named_binds_as.
  destruct answer as [[outcome removed] | rewrite]; [ | exact (fun H => H)].
  destruct outcome as [named_result | ].
  - intros [Hplace _]. apply (if_returns_weaken _ _ _ Hplace).
    intros bindings (sn & d' & Hbindings & Hrd & Hruns).
    exists sn, d'. split; [exact Hbindings | split; [exact Hrd | ]].
    exact (runs_as_named_as good tenv kind d d' Hruns).
  - exact (never_runs_no_value good tenv kind d).
Qed.
