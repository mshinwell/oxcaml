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

(* Replacing a projection of a value slot by a [Simple] known from types.

   This file is to be reviewed: the definition and the statements,
   against middle_end/flambda2/simplify/simplify_unary_primitive.ml
   ([simplify_project_value_slot], the case [Known_result]). The proofs
   are in FlambdaSimplifyValueSlotsProofs.v, which needs no review. The
   README.md of middle_end/flambda2/rocq/ explains the term refinement.

   [simplify_project_value_slot] gives the [Simple] that the prover
   answers for a value slot of the type of a closure, if it answers one.
   Where it gives [s], and the closure has that type ([argument_type]),
   replacing the projection in a [Let] by [Simple s] is a refinement under
   the typing environment, whether the projection names a function slot or
   not. The function commutes with renaming.

   [let_project_value_slot_statement] (FlambdaSimplifyProjectionsSpec.v)
   also covers the answer [Invalid]. It assumes that any value that the
   projection has under the typing environment is of the kind of the value
   slot. A value slot of the model has no kind (discrepancy T6-4), so
   nothing gives that premise. The statements here do not need it
   (FlambdaProversSpec.v, [meet_project_value_slot_simple_known_statement]). *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec FlambdaValueSpec FlambdaSemanticsSpec
  FlambdaNominalSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaBindingTime FlambdaTypingEnv
  FlambdaTypingEnvSpec FlambdaTypingEnvRefinementSpec FlambdaTypeRenameSpec
  FlambdaEnvRenameSpec FlambdaProvers FlambdaProversSpec
  FlambdaSimplifyPrimitivesSpec.
Import ListNotations.

(* ======================================================================== *)
(* The rewrite                                                              *)
(* ======================================================================== *)

(* The case [Known_result] of
   [Simplify_unary_primitive.simplify_project_value_slot]. The prover is
   asked, at the kind [value_slot_kind], for the value slot [slot] of a
   closure of the type [ty]. The function gives the [Simple] it answers, or
   [None] if it answers anything else. The caller gives the kind; in the
   compiler it is the kind of the value slot. *)
Definition simplify_project_value_slot (tenv : Typing_env.t)
    (value_slot_kind : flambda_kind) (slot : value_slot) (ty : flambda_type)
    : option simple :=
  match
    Provers.meet_project_value_slot_simple tenv Name_mode.normal ty slot
      value_slot_kind
  with
  | Some (Meet_shortcut.Known_result s) => Some s
  (* CR-someday mshinwell: [Need_meet]: where the prover answers it, the
     compiler meets the type of the closure with that of a closure that has
     at least this value slot ([Simplify_common.simplify_projection]). The
     model does not have that meet and answers [None]. *)
  | Some Meet_shortcut.Invalid | Some Meet_shortcut.Need_meet | None => None
  end.

(* The projection that names a function slot. The prover is not told that
   slot. A projection from a closure at another slot is undefined (decision
   D3), and there the [Let] of [s] refines an undefined term. *)
Definition let_project_value_slot_from_known_statement : Prop :=
  ∀ (tenv : Typing_env.t) (x : variable) (declared : flambda_kind)
    (project_from : function_slot) (slot : value_slot)
    (value_slot_kind : flambda_kind) (closure : simple) (ty : flambda_type)
    (s : simple) (body : expr),
    argument_type tenv closure ty ->
    simplify_project_value_slot tenv value_slot_kind slot ty = Some s ->
    expr_refines_under tenv
      (Let x declared (Project_value_slot_from project_from slot closure)
         body)
      (Let x declared (Simple s) body).

(* The projection that names no function slot. *)
Definition let_project_value_slot_known_statement : Prop :=
  ∀ (tenv : Typing_env.t) (x : variable) (declared : flambda_kind)
    (slot : value_slot) (value_slot_kind : flambda_kind) (closure : simple)
    (ty : flambda_type) (s : simple) (body : expr),
    argument_type tenv closure ty ->
    simplify_project_value_slot tenv value_slot_kind slot ty = Some s ->
    expr_refines_under tenv
      (Let x declared (Project_value_slot slot closure) body)
      (Let x declared (Simple s) body).

(* ======================================================================== *)
(* Renaming                                                                 *)
(* ======================================================================== *)

(* The answer for the renamed environment and the renamed type is the
   answer renamed. A kind and a value slot contain no variable and no
   continuation, and are not renamed. *)
Definition simplify_project_value_slot_rename_statement : Prop :=
  ∀ (r : renaming) (tenv : Typing_env.t) (value_slot_kind : flambda_kind)
    (slot : value_slot) (ty : flambda_type),
    simplify_project_value_slot (rename_typing_env r tenv) value_slot_kind
      slot (rename_type r ty)
    = option_map (rename_simple r)
        (simplify_project_value_slot tenv value_slot_kind slot ty).
