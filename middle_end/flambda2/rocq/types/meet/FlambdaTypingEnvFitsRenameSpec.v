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

   This file is to be reviewed: the statements. It has no definition.

   FlambdaEnvRenameSpec.rename_typing_env is the action of a renaming of
   variables (FlambdaNominalSpec.renaming) on a typing environment, and
   FlambdaTypeRenameSpec.rename_type its action on a type.
   FlambdaMeetSpec.typing_env_fits is five conditions on a typing
   environment. FlambdaEnvRenameSpec.v states of four of them that the
   renamed environment has the condition exactly when the environment
   has it: the invariant
   (FlambdaTypingEnvInvariantSpec.typing_env_invariant), well-formed
   types ([types_well_formed]), that the environment is kinded
   (FlambdaTypingEnvKindedSpec.typing_env_kinded), and that the name of
   each equation inside a type is of the kind of its type
   ([types_equations_kinded]). The fifth is
   FlambdaMeetSpec.no_bottom_types: where the environment is not
   bottom, no type that it has for a name is obviously bottom.

   What is stated, each at every renaming and with no premise on the
   environments:
   - the renamed environment has [no_bottom_types] exactly when the
     environment has it, and so the renamed environment has
     [typing_env_fits] exactly when the environment has it;
   - a type fits an environment (FlambdaMeetSpec.type_fits) where the
     type is well formed, its free variables are bound in the
     environment, and its [Simple]s and the names of the equations
     inside it are of the kinds that the type asks; the renamed type
     fits the renamed environment exactly when the type fits the
     environment;
   - FlambdaMeetKeepsSpec.typing_env_kept holds from a first
     environment to a second where the second has [typing_env_fits],
     each type that fits the first fits the second, each [Simple] of a
     kind in the first is of that same kind in the second, and each
     name that is bound in the first is bound in the second; it holds
     from the first renamed to the second renamed, by one renaming,
     exactly when it holds from the first to the second.
   The proofs are in FlambdaTypingEnvFitsRenameProofs.v. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaMapSpec
  FlambdaNominalSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeRenameSpec FlambdaBindingTime FlambdaTypingEnv
  FlambdaEnvRenameSpec FlambdaMeetSpec FlambdaMeetKeepsSpec.
Import ListNotations.

(* The renamed environment has [no_bottom_types] exactly when the
   environment has it. A renaming keeps whether the environment is
   bottom; the type that the renamed environment has for a renamed
   name is the renamed type; and a renamed type is obviously bottom
   exactly when the type is. *)
Definition no_bottom_types_rename_statement : Prop :=
  ∀ (r : renaming) (tenv : Typing_env.t),
    no_bottom_types (rename_typing_env r tenv) <-> no_bottom_types tenv.

(* The renamed environment has [typing_env_fits] exactly when the
   environment has it. *)
Definition typing_env_fits_rename_statement : Prop :=
  ∀ (r : renaming) (tenv : Typing_env.t),
    typing_env_fits (rename_typing_env r tenv) <-> typing_env_fits tenv.

(* The type renamed fits the environment renamed exactly when the type
   fits the environment. *)
Definition type_fits_rename_statement : Prop :=
  ∀ (r : renaming) (tenv : Typing_env.t) (ty : flambda_type),
    type_fits (rename_typing_env r tenv) (rename_type r ty)
    <-> type_fits tenv ty.

(* [typing_env_kept] holds from the first environment renamed to the
   second renamed, by one renaming, exactly when it holds from the
   first to the second. Nothing is asked of the first environment. *)
Definition typing_env_kept_rename_statement : Prop :=
  ∀ (r : renaming) (tenv tenv' : Typing_env.t),
    typing_env_kept (rename_typing_env r tenv) (rename_typing_env r tenv')
    <-> typing_env_kept tenv tenv'.
