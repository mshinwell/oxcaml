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


(* The functions that compute the type of an argument commute with renaming.

   This file is to be reviewed: [rename_answer] and the three
   statements.

   In FlambdaSimplifyPrimitivesSpec.v, [simplify_simple] takes a typing
   environment and an argument of a term (a variable, a symbol or a
   constant), and answers the type of the argument and the canonical
   element of its alias class, or [None]. [simplify_simples] does the same
   for a list of arguments, and answers [None] if it does for one of them.
   The statements say that renaming the arguments and the environment
   renames each type and canonical element answered and keeps [None], and
   that renaming the environment and the type does not change the answer
   of [well_formed_input_b]. Renaming acts on environments by
   [rename_typing_env] (FlambdaEnvRenameSpec.v) and on types by
   [rename_type] (FlambdaTypeRenameSpec.v). The README.md of
   middle_end/flambda2/rocq/ explains renaming. The three statements have
   no premise.

   The statements are kept apart from those about the function built on
   these (FlambdaSimplifyPassRenamingSpec.v), so that another function
   that looks up [Simple]s can state its own equation.

   Nothing is trusted here. The proofs are in
   FlambdaSimplifyPrimitivesRenamingProofs.v, which needs no review. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaNominalSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar FlambdaTypingEnv
  FlambdaTypeRenameSpec FlambdaEnvRenameSpec FlambdaSimplifyPrimitivesSpec.
Import ListNotations.

(* The action of a renaming on an answer of [simplify_simple]: it renames
   the type and the canonical element. *)
Definition rename_answer (r : renaming) (answer : flambda_type * simple)
    : flambda_type * simple :=
  (rename_type r (fst answer), rename_simple r (snd answer)).

Definition simplify_simple_equivariant_statement : Prop :=
  ∀ (r : renaming) (tenv : Typing_env.t) (s : simple),
    simplify_simple (rename_typing_env r tenv) (rename_simple r s)
    = option_map (rename_answer r) (simplify_simple tenv s).

Definition simplify_simples_equivariant_statement : Prop :=
  ∀ (r : renaming) (tenv : Typing_env.t) (args : list simple),
    simplify_simples (rename_typing_env r tenv) (map (rename_simple r) args)
    = option_map (map (rename_answer r)) (simplify_simples tenv args).

Definition well_formed_input_b_rename_statement : Prop :=
  ∀ (r : renaming) (tenv : Typing_env.t) (ty : flambda_type),
    well_formed_input_b (rename_typing_env r tenv) (rename_type r ty)
    = well_formed_input_b tenv ty.
