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


(* This file says, in the model's terms, when the outcome of simplifying a
   defining expression is right. A defining expression is the [named] term
   that a [Let] binds. The file names the model only, not Simplify, and
   follows no file of the compiler. README.md explains the terms model and
   reading.

   [outcome_correct] states again, arm for arm, the model's [outcome_sound]
   (deprecated/simplify/FlambdaSimplifyPassProofs.v).
   [outcome_correct_is_the_models_statement] says that the two are
   equivalent, and SimplifyOutcomeProofs.v proves it.

   [decision] adds to the model's [outcome] the constructor
   [Becomes_primitive]: the defining expression becomes the primitive [d'],
   and its variable has a type. [decision_correct] says when a decision is
   right. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec FlambdaValueSpec FlambdaPrimitive FlambdaPrimitiveSpec
  FlambdaHeapSpec FlambdaSemanticsSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaTypingEnv FlambdaTypingEnvSpec
  FlambdaTypingEnvRefinementSpec FlambdaSimplifyPassSpec.
From OxCamlFlambda2Types Require FlambdaSimplifyPassProofs.
Import ListNotations.

(* What an outcome of the model says of a defining expression [d] under the
   typing environment [tenv]. *)
Definition outcome_correct (tenv : Typing_env.t) (d : named) (o : outcome)
    : Prop :=
  match o with
  (* Under [tenv], the [Let] of [d], with any variable, kind and body, is
     equivalent to [Invalid]. *)
  | Becomes_invalid =>
    forall (x : variable) (declared : flambda_kind) (body : expr),
      expr_equivalent_under tenv (Let x declared d body) Invalid
  (* Under [tenv], the [Let] of [d] refines the [Let] of the simple [s] with
     the same variable, kind and body. *)
  | Becomes_simple s =>
    forall (x : variable) (declared : flambda_kind) (body : expr),
      expr_refines_under tenv (Let x declared d body)
        (Let x declared (Simple s) body)
  (* In every state that satisfies [tenv] strictly, every value that a run
     of [d] returns satisfies the type [ty]. *)
  | Stays_with_type ty =>
    forall (statics : static_env) (hp hp' : heap) (rd rd' : read_record)
      (vars : env) (v : value),
      env_satisfies_strictly tenv statics vars ->
      exec_named statics hp rd vars d = Some (v, hp', rd') ->
      type_satisfied statics vars v ty
  (* In every such state, every value that a run of [d] returns is of the
     kind [kind]. *)
  | Stays_with_kind kind =>
    forall (statics : static_env) (hp hp' : heap) (rd rd' : read_record)
      (vars : env) (v : value),
      env_satisfies_strictly tenv statics vars ->
      exec_named statics hp rd vars d = Some (v, hp', rd') ->
      kind_of_value v = kind
  (* Nothing is said. No result of Simplify has this outcome as a reading
     ([result_reads], SimplifyReadingsSpec.v). *)
  | Not_known => True
  end.

(* [outcome_correct] and the model's [outcome_sound] are equivalent. *)
Definition outcome_correct_is_the_models_statement : Prop :=
  forall (tenv : Typing_env.t) (d : named) (o : outcome),
    outcome_correct tenv d o
    <-> FlambdaSimplifyPassProofs.outcome_sound tenv d o.

(* What Simplify decides of a defining expression. *)
Inductive decision : Type :=
  (* One of the model's outcomes. *)
  | Decides (o : outcome)
  (* The defining expression becomes the primitive [d'], and its variable
     has the type [ty]. *)
  | Becomes_primitive (d' : named) (ty : flambda_type).

(* For [Becomes_primitive], the [Let] of [d] refines the [Let] of [d']
   under [tenv], and each value that [d] returns in a state that satisfies
   [tenv] strictly satisfies [ty]. *)
Definition decision_correct (tenv : Typing_env.t) (d : named) (a : decision)
    : Prop :=
  match a with
  | Decides o => outcome_correct tenv d o
  | Becomes_primitive d' ty =>
    (forall (x : variable) (declared : flambda_kind) (body : expr),
       expr_refines_under tenv (Let x declared d body)
         (Let x declared d' body))
    /\ outcome_correct tenv d (Stays_with_type ty)
  end.
