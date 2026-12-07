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

(* The proofs of the statements of FlambdaModelParamsDroppedSpec.v. This
   file names the model only; it moves to the model's folder later.
   Nothing here needs review.

   The relation of the Spec file is that of FlambdaUnusedParamsProofs.v
   ([drops]), rule for rule; two states so related at the start are in
   the simulation of that file ([state_drops], [drops_round]), which
   gives the refinement (FlambdaRoundsProofs.rounds_refines). *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaContainerTypesSpec
  FlambdaHeapSpec FlambdaSemanticsSpec FlambdaSemanticsLawsProofs
  FlambdaNominalSpec FlambdaRoundsProofs FlambdaUnusedParamsSpec.
From OxCamlFlambda2 Require FlambdaUnusedParamsProofs.
From OxCamlFlambda2Types Require Import FlambdaTypingEnv
  FlambdaTypingEnvRefinementSpec FlambdaTypingEnvRefinementProofs.
From SimplifyAgainstModel Require Import FlambdaModelParamsDroppedSpec.
Import ListNotations.

(* Each rule of the relation is the rule of the same place of [drops].
   [mask_fits] and [metadata_kept] are written here as they are there,
   so a premise of the one is a premise of the other as it stands. *)
Fixpoint params_dropped_drops (known : masks) (e e' : expr)
    (H : params_dropped known e e') {struct H} :
  FlambdaUnusedParamsProofs.drops known e e'
with handlers_dropped_drop (inside loop : masks)
    (handlers handlers' : list (continuation * continuation_handler))
    (H : handlers_dropped inside loop handlers handlers') {struct H} :
  FlambdaUnusedParamsProofs.handlers_drop inside loop handlers handlers'.
Proof.
  - destruct H
      as [ known x kind d body body' Hbody
         | known xs decls slots body body' Hbody
         | known bindings body body' Hbody
         | known k params metadata metadata' handler handler' mask body
             body' Hhandler Hfits Hkinds Hbody
         | known loop handlers handlers' body body' Hhandlers Hbinds Hbody
         | known ap Hreturn Hraise
         | known ac
         | known scrutinee arms
         | known
         | known x kind d body e' Hheap Hbody Hunused ].
    + apply FlambdaUnusedParamsProofs.Drops_let.
      exact (params_dropped_drops _ _ _ Hbody).
    + apply FlambdaUnusedParamsProofs.Drops_let_set.
      exact (params_dropped_drops _ _ _ Hbody).
    + apply FlambdaUnusedParamsProofs.Drops_let_static.
      exact (params_dropped_drops _ _ _ Hbody).
    + apply FlambdaUnusedParamsProofs.Drops_let_cont;
        [ exact (params_dropped_drops _ _ _ Hhandler) | assumption
        | assumption | exact (params_dropped_drops _ _ _ Hbody) ].
    + apply (FlambdaUnusedParamsProofs.Drops_let_cont_recursive known loop);
        [ exact (handlers_dropped_drop _ _ _ _ Hhandlers) | assumption
        | exact (params_dropped_drops _ _ _ Hbody) ].
    + apply FlambdaUnusedParamsProofs.Drops_apply;
        [ assumption | assumption ].
    + apply FlambdaUnusedParamsProofs.Drops_apply_cont.
    + apply FlambdaUnusedParamsProofs.Drops_switch.
    + apply FlambdaUnusedParamsProofs.Drops_invalid.
    + apply FlambdaUnusedParamsProofs.Drops_let_unused;
        [ assumption | exact (params_dropped_drops _ _ _ Hbody)
        | assumption ].
  - destruct H
      as [ inside
         | inside k mask params metadata metadata' handler handler' loop
             handlers handlers' Hhandler Hfits Hkinds Hhandlers ].
    + apply FlambdaUnusedParamsProofs.Handlers_drop_nil.
    + apply FlambdaUnusedParamsProofs.Handlers_drop_cons;
        [ exact (params_dropped_drops _ _ _ Hhandler) | assumption
        | assumption | exact (handlers_dropped_drop _ _ _ _ Hhandlers) ].
Qed.

Theorem params_dropped_refines : params_dropped_refines_statement.
Proof.
  intros e e' Hdropped vars conts statics hp rd.
  apply
    (rounds_refines FlambdaUnusedParamsProofs.state_drops
       FlambdaUnusedParamsProofs.drops_round).
  apply (FlambdaUnusedParamsProofs.State_drops []);
    [ apply params_dropped_drops, Hdropped | reflexivity
    | intros k; apply FlambdaUnusedParamsProofs.Same_drops ].
Qed.

Theorem params_dropped_refines_under : params_dropped_refines_under_statement.
Proof.
  intros tenv e e' Hdropped.
  apply expr_refines_under_weaken, params_dropped_refines, Hdropped.
Qed.
