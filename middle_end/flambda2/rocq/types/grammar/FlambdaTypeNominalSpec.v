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

(* The types of Flambda 2 as things that contain names.

   This file is to be reviewed: the two instances, against the
   interface of FlambdaNameAbstractionSpec.v, and the statements.

   [type_names] is the instance for types of the interface for things
   that contain names ([Nominal.contains_names], the model's
   [Contains_names.S]), at the sort of variables. A permutation [p] acts by
   [rename_type] (FlambdaTypeRenameSpec.v) applied to [variables_renaming p],
   which permutes the variables by [p] and no continuation; the free names
   are [free_variables]; and the equality is that of Rocq, since a type
   binds no name. [env_extension_names] is the same for environment
   extensions. An extension does not bind the variables on the left of its
   equations: they are free in the extension.

   A type holds no continuation, so at the sort of continuations its
   instance would be [Nominal.no_names], and is not written. The symbols
   and code ids of a type are not names here: no renaming of the model
   moves them.

   The statements say that the two instances have the laws of the
   interface ([Nominal.nominal]), that [kind], [type_well_formed] and
   [type_eqb] commute with renaming ([Nominal.equivariant]), as does the
   meaning of types ([type_satisfied], FlambdaTypeMeaningSpec.v). They
   restate theorems of FlambdaTypeRenameProofs.v in the form of the
   interface, and are proved in FlambdaTypeNominalProofs.v. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec FlambdaValueSpec FlambdaSemanticsSpec
  FlambdaNominalSpec
  FlambdaNameAbstractionSpec FlambdaNominalInstancesSpec
  FlambdaFreshQuantifierSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaTypeWellFormedSpec FlambdaTypeEqualSpec
  FlambdaTypeRenameSpec.
Import ListNotations.
Import Nominal.

Definition type_names : contains_names flambda_type :=
  Contains_names (fun p t => rename_type (variables_renaming p) t)
    free_variables eq.

Definition env_extension_names : contains_names env_extension :=
  Contains_names
    (fun p extension => rename_env_extension (variables_renaming p) extension)
    free_variables_of_env_extension eq.

Definition type_names_nominal_statement : Prop := nominal type_names.

Definition env_extension_names_nominal_statement : Prop :=
  nominal env_extension_names.

(* The results of these functions on types hold no name. *)
Definition kind_equivariant_statement : Prop :=
  equivariant type_names (no_names flambda_kind) kind.

Definition type_well_formed_equivariant_statement : Prop :=
  equivariant type_names (no_names bool) type_well_formed.

Definition type_eqb_equivariant_statement : Prop :=
  equivariant (pair_names type_names type_names) (no_names bool)
    (fun types => type_eqb (fst types) (snd types)).

(* Renaming the environment and the type together preserves [type_satisfied]
   in both directions. Values contain no variables, and [type_satisfied]
   uses the symbol bindings of the static environment, not its code. *)
Definition type_satisfied_equivariant_statement : Prop :=
  ∀ (statics : static_env) (v : value),
    equivariant (pair_names env_names type_names) propositions
      (fun vars_and_type =>
         type_satisfied statics (fst vars_and_type) v (snd vars_and_type)).

Definition env_extension_satisfied_equivariant_statement : Prop :=
  ∀ statics : static_env,
    equivariant (pair_names env_names env_extension_names) propositions
      (fun vars_and_extension =>
         env_extension_satisfied statics (fst vars_and_extension)
           (snd vars_and_extension)).
