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

(* Proofs of the statements of FlambdaExampleExportedFunctionSpec.v.
   Nothing here needs review.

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
  FlambdaExampleExportedFunctionSpec.
Import ListNotations.

(* Proves a statement of the form of
   [exported_function_given_exits_statement] where the run is a state
   after [n] steps. Each part is computed: the state after [n] steps,
   the exit at the next step, and the world of that exit with its
   bindings. *)
Ltac exits n :=
  split; [ eexists; vm_compute; reflexivity | ];
  split; [ vm_compute; reflexivity | ];
  eexists (Exit_world _ _ _ _ _); split;
  [ exists n; eexists; split; [ vm_compute; reflexivity | ];
    split; [ vm_compute; reflexivity | cbn; reflexivity ]
  | repeat split; vm_compute; reflexivity ].

Theorem exported_function_given_exits : exported_function_given_exits_statement.
Proof. exits 14%nat. Qed.

Theorem exported_function_returned_exits :
  exported_function_returned_exits_statement.
Proof. exits 6%nat. Qed.

Theorem exported_function_well_formed : exported_function_well_formed_statement.
Proof. split; vm_compute; reflexivity. Qed.

Theorem exported_function_accepted : exported_function_accepted_statement.
Proof. vm_compute. reflexivity. Qed.

Theorem exported_function_refused_without_renaming :
  exported_function_refused_without_renaming_statement.
Proof. vm_compute. reflexivity. Qed.

Theorem exported_function_under_observers :
  exported_function_under_observers_statement.
Proof.
  exact (validate_unit_related_renamed_under_observers
           exported_function_renaming [] 50%nat exported_function_dropped [] []
           [exported_function_lifting] [] exported_function_given
           exported_function_returned exported_function_accepted).
Qed.

Theorem exported_function_observed : exported_function_observed_statement.
Proof.
  exact (validate_unit_related_renamed_sound exported_function_renaming []
           50%nat exported_function_dropped [] [] [exported_function_lifting] []
           exported_function_given exported_function_returned
           exported_function_accepted).
Qed.

(* There is no import, so the premise on the symbols of the imports is
   of an empty list; the code of the term returned is closed by
   computation. *)
Theorem exported_function_variant_observed :
  exported_function_variant_observed_statement.
Proof.
  intros symbols code_ids returned' Hvariant.
  apply (observed_static_variant [] [] symbols code_ids
           exported_function_given exported_function_returned returned').
  - intros s Hin. destruct Hin.
  - vm_compute. reflexivity.
  - exact Hvariant.
  - exact exported_function_observed.
Qed.
