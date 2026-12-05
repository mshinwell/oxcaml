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


(* An environment relabelled by a renaming of symbols and code ids has
   [typing_env_fits] exactly when the environment has it.

   This file has no definition.

   FlambdaEnvRelabelSpec.relabel_typing_env is the action of a
   renaming of symbols and code ids
   (FlambdaStaticNamesSpec.static_renaming) on a typing environment,
   and FlambdaTypeRelabelSpec.relabel_type its action on a type.
   FlambdaMeetSpec.typing_env_fits is five conditions on a typing
   environment. FlambdaEnvRelabelSpec.v states of four of them that
   the environment relabelled has the condition exactly when the
   environment has it: the invariant
   (FlambdaTypingEnvInvariantSpec.typing_env_invariant), well-formed
   types ([types_well_formed]), that the environment is kinded
   (FlambdaTypingEnvKindedSpec.typing_env_kinded), and that the name of
   each equation inside a type is of the kind of its type
   ([types_equations_kinded]). The fifth is
   FlambdaMeetSpec.no_bottom_types: where the environment is not
   bottom, no type that it has for a name is obviously bottom.

   What is stated, each at every renaming and with no premise on the
   environments:
   - the environment relabelled has [no_bottom_types] exactly when the
     environment has it, and so the environment relabelled has
     [typing_env_fits] exactly when the environment has it;
   - a type fits an environment (FlambdaMeetSpec.type_fits) where the
     type is well formed, its free variables are bound in the
     environment, and the simples that it lists with their kinds
     (FlambdaTypeGrammar.aliases_with_kinds) and the names of the
     equations inside it are of the kinds that the type asks; the type
     relabelled fits the environment relabelled, by one renaming,
     exactly when the type fits the environment;
   - FlambdaMeetKeepsSpec.typing_env_kept holds from a first
     environment to a second where the second has [typing_env_fits],
     each type that fits the first fits the second, each simple of a
     kind in the first is of that same kind in the second, and each
     name that is bound in the first is bound in the second; it holds
     from the first relabelled to the second relabelled, by one
     renaming, exactly when it holds from the first to the second.
   The proofs are in FlambdaTypingEnvFitsRelabelProofs.v. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaMapSpec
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

(* The type relabelled fits the environment relabelled, by one
   renaming, exactly when the type fits the environment. *)
Definition type_fits_relabel_statement : Prop :=
  ∀ (r : static_renaming) (tenv : Typing_env.t) (ty : flambda_type),
    type_fits (relabel_typing_env r tenv) (relabel_type r ty)
    <-> type_fits tenv ty.

(* [typing_env_kept] holds from the first environment relabelled to
   the second relabelled, by one renaming, exactly when it holds from
   the first to the second. *)
Definition typing_env_kept_relabel_statement : Prop :=
  ∀ (r : static_renaming) (tenv tenv' : Typing_env.t),
    typing_env_kept (relabel_typing_env r tenv) (relabel_typing_env r tenv')
    <-> typing_env_kept tenv tenv'.
