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


(* A renaming of variables keeps [typing_env_fits].

   [rename_typing_env] (FlambdaEnvRenameSpec.v) applies a renaming of
   variables to a typing environment, and [rename_type]
   (FlambdaTypeRenameSpec.v) applies it to a type. The README.md of
   middle_end/flambda2/rocq/ explains the term renaming.

   [typing_env_fits] (FlambdaMeetSpec.v) is five conditions on a typing
   environment. FlambdaEnvRenameSpec.v states that a renaming keeps the
   first four. This file states it of the fifth, [no_bottom_types], and so
   of [typing_env_fits]. It states the same of [type_fits]
   (FlambdaMeetSpec.v), which says that a type may be met in an
   environment, and of [typing_env_kept] (FlambdaMeetKeepsSpec.v), which
   says that a second environment has [typing_env_fits] and keeps the
   types that fit, the kinds of simples and the names of a first. Each
   statement is an equivalence and holds at every renaming. The proofs are
   in FlambdaTypingEnvFitsRenameProofs.v. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaContainerTypesSpec
  FlambdaNominalSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeRenameSpec FlambdaBindingTime FlambdaTypingEnv
  FlambdaEnvRenameSpec FlambdaMeetSpec FlambdaMeetKeepsSpec.
Import ListNotations.

(* [no_bottom_types] asks that, where the environment is not bottom, no
   type that it has for a name is obviously bottom. The renamed
   environment has it exactly when the environment has it. *)
Definition no_bottom_types_rename_statement : Prop :=
  ∀ (r : renaming) (tenv : Typing_env.t),
    no_bottom_types (rename_typing_env r tenv) <-> no_bottom_types tenv.

(* The renamed environment has [typing_env_fits] exactly when the
   environment has it. *)
Definition typing_env_fits_rename_statement : Prop :=
  ∀ (r : renaming) (tenv : Typing_env.t),
    typing_env_fits (rename_typing_env r tenv) <-> typing_env_fits tenv.

(* The renamed type fits the renamed environment exactly when the type
   fits the environment. *)
Definition type_fits_rename_statement : Prop :=
  ∀ (r : renaming) (tenv : Typing_env.t) (ty : flambda_type),
    type_fits (rename_typing_env r tenv) (rename_type r ty)
    <-> type_fits tenv ty.

(* [typing_env_kept] holds of two environments renamed by one renaming
   exactly when it holds of the two environments. *)
Definition typing_env_kept_rename_statement : Prop :=
  ∀ (r : renaming) (tenv tenv' : Typing_env.t),
    typing_env_kept (rename_typing_env r tenv) (rename_typing_env r tenv')
    <-> typing_env_kept tenv tenv'.
