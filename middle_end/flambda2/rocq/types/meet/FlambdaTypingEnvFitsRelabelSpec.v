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


(* Renaming symbols and code ids neither makes nor breaks [typing_env_fits].

   [typing_env_fits] (FlambdaMeetSpec.v) is the condition on a typing
   environment in which a meet may be made, and [type_fits] the condition on a
   type that may be met in it. [relabel_typing_env] (FlambdaEnvRelabelSpec.v)
   applies a renaming of symbols and code ids ([static_renaming],
   FlambdaStaticNamesSpec.v) to a typing environment, and [relabel_type]
   (FlambdaTypeRelabelSpec.v) applies it to a type; the result is said to be
   relabelled. This file states, at every renaming, that relabelling neither
   makes nor breaks [no_bottom_types], [typing_env_fits] and [type_fits], nor
   [typing_env_kept] (FlambdaMeetKeepsSpec.v) when both environments are
   relabelled by the same renaming. FlambdaEnvRelabelSpec.v states the same of
   the four other conditions of [typing_env_fits]. The proofs are in
   FlambdaTypingEnvFitsRelabelProofs.v. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaContainerTypesSpec
  FlambdaStaticNamesSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaBindingTime FlambdaTypingEnv FlambdaTypeRelabelSpec
  FlambdaEnvRelabelSpec FlambdaMeetSpec FlambdaMeetKeepsSpec.
Import ListNotations.

(* The environment relabelled has [no_bottom_types] exactly when the
   environment has it. *)
Definition no_bottom_types_relabel_statement : Prop :=
  ∀ (r : static_renaming) (tenv : Typing_env.t),
    no_bottom_types (relabel_typing_env r tenv) <-> no_bottom_types tenv.

(* The environment relabelled has [typing_env_fits] exactly when the
   environment has it. *)
Definition typing_env_fits_relabel_statement : Prop :=
  ∀ (r : static_renaming) (tenv : Typing_env.t),
    typing_env_fits (relabel_typing_env r tenv) <-> typing_env_fits tenv.

(* [type_fits] holds of a type relabelled in an environment relabelled by
   the same renaming exactly when it holds of the type in the environment. *)
Definition type_fits_relabel_statement : Prop :=
  ∀ (r : static_renaming) (tenv : Typing_env.t) (ty : flambda_type),
    type_fits (relabel_typing_env r tenv) (relabel_type r ty)
    <-> type_fits tenv ty.

(* [typing_env_kept] holds from one environment relabelled to another
   relabelled by the same renaming exactly when it holds from the first to
   the second. *)
Definition typing_env_kept_relabel_statement : Prop :=
  ∀ (r : static_renaming) (tenv tenv' : Typing_env.t),
    typing_env_kept (relabel_typing_env r tenv) (relabel_typing_env r tenv')
    <-> typing_env_kept tenv tenv'.
