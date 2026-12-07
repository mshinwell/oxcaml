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

(* Proofs of the statements of FlambdaExamplePlusOneSpec.v. Nothing here
   needs review.

   The runs, the checks of well formedness and the two answers of the
   check are computed by vm_compute. The other three statements follow
   from the answer [Related_once_lifted] by the theorems of soundness of
   the check and by observed_static_variant. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaContainerTypesSpec
  FlambdaValueSpec FlambdaHeapSpec FlambdaSemanticsSpec
  FlambdaUnusedStaticsSpec FlambdaLiftSpec FlambdaImportsSpec
  FlambdaExitWorldSpec FlambdaObserversSpec FlambdaStaticNamesSpec
  FlambdaStaticNamesVariantSpec FlambdaWellFormedSpec
  FlambdaValidateRelatedSpec FlambdaValidateRelatedRenamedSpec
  FlambdaValidateRelatedRenamedProofs FlambdaStaticNamesVariantProofs
  FlambdaExamplePlusOneSpec.
Import ListNotations.

(* Proves a statement of the form of [plus_one_given_exits_statement]
   where the run is a state after [n] steps. Each part is computed: the
   state after [n] steps, the exit at the next step, and the world of
   that exit with its bindings. *)
Ltac exits n :=
  split; [ eexists; vm_compute; reflexivity | ];
  split; [ vm_compute; reflexivity | ];
  eexists (Exit_world _ _ _ _ _); split;
  [ exists n; eexists; split; [ vm_compute; reflexivity | ];
    split; [ vm_compute; reflexivity | cbn; reflexivity ]
  | repeat split; vm_compute; reflexivity ].

Theorem plus_one_given_exits : plus_one_given_exits_statement.
Proof. exits 8%nat. Qed.

Theorem plus_one_returned_exits : plus_one_returned_exits_statement.
Proof. exits 4%nat. Qed.

Theorem plus_one_well_formed : plus_one_well_formed_statement.
Proof. split; vm_compute; reflexivity. Qed.

Theorem plus_one_accepted : plus_one_accepted_statement.
Proof. vm_compute. reflexivity. Qed.

Theorem plus_one_refused_without_renaming :
  plus_one_refused_without_renaming_statement.
Proof. vm_compute. reflexivity. Qed.

Theorem plus_one_under_observers : plus_one_under_observers_statement.
Proof.
  exact (validate_unit_related_renamed_under_observers plus_one_renaming []
           50%nat plus_one_dropped [] [] [plus_one_lifting] [] plus_one_given
           plus_one_returned plus_one_accepted).
Qed.

Theorem plus_one_observed : plus_one_observed_statement.
Proof.
  exact (validate_unit_related_renamed_sound plus_one_renaming [] 50%nat
           plus_one_dropped [] [] [plus_one_lifting] [] plus_one_given
           plus_one_returned plus_one_accepted).
Qed.

(* There is no import, so the premise on the symbols of the imports is
   of an empty list; the code of the term returned is closed by
   computation. *)
Theorem plus_one_variant_observed : plus_one_variant_observed_statement.
Proof.
  intros symbols code_ids returned' Hvariant.
  apply (observed_static_variant [] [] symbols code_ids plus_one_given
           plus_one_returned returned').
  - intros s Hin. destruct Hin.
  - vm_compute. reflexivity.
  - exact Hvariant.
  - exact plus_one_observed.
Qed.
