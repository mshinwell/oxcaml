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


(* WHAT IT IS FOR A REWRITE OF A DEFINING EXPRESSION TO BE RIGHT, in the
   model's own terms. This file names the model only: nothing of
   Simplify is here.

   [outcome_correct] is the model's [outcome_sound], stated again branch
   for branch. The model has it in a file of proofs
   (deprecated/simplify/FlambdaSimplifyPassProofs.v), which nobody reviews as a
   statement. Here it is a definition to be reviewed, and
   SimplifyOutcomeProofs.v proves that the two say the same.

   [decision] adds to the model's [outcome] the one answer of Simplify
   that the model's type has not: the defining expression becomes
   another primitive. [decision_correct] says what is right of it.

   No REACH line: definitions in the model's terms and one statement,
   that [outcome_correct] is the model's [outcome_sound]
   ([outcome_correct_is_the_models_statement]); it is about no run of
   Simplify. This file follows no file of the compiler. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaMapSpec FlambdaValueSpec FlambdaPrimitiveModel FlambdaPrimitiveSpec
  FlambdaHeapSpec FlambdaSemanticsSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaTypingEnv FlambdaTypingEnvSpec
  FlambdaTypingEnvRefinementSpec FlambdaSimplifyPassSpec.
From OxCamlFlambda2Types Require FlambdaSimplifyPassProofs.
Import ListNotations.

(* What an outcome of the model says of a defining expression [d], under
   a typing environment [tenv]. *)
Definition outcome_correct (tenv : Typing_env.t) (d : named) (o : outcome)
    : Prop :=
  match o with
  (* The [Let] of [d], with any variable, kind and body, is equivalent
     to [Invalid] under [tenv]. *)
  | Becomes_invalid =>
    forall (x : variable) (declared : flambda_kind) (body : expr),
      expr_equivalent_under tenv (Let x declared d body) Invalid
  (* The [Let] of [d] refines, under [tenv], the [Let] of the simple
     [s] with the same variable, kind and body. *)
  | Becomes_simple s =>
    forall (x : variable) (declared : flambda_kind) (body : expr),
      expr_refines_under tenv (Let x declared d body)
        (Let x declared (Simple s) body)
  (* In a state that satisfies [tenv] strictly, every value that a run
     of [d] gives satisfies the type [ty]. NOTHING SAYS HERE THAT THE
     TERM IS LEFT AS IT IS: that is in the reading of a result. *)
  | Stays_with_type ty =>
    forall (statics : static_env) (hp hp' : heap) (rd rd' : read_record)
      (vars : env) (v : value),
      env_satisfies_strictly tenv statics vars ->
      exec_named statics hp rd vars d = Some (v, hp', rd') ->
      type_satisfied statics vars v ty
  (* In such a state, every value that a run of [d] gives is of the
     kind [kind]. *)
  | Stays_with_kind kind =>
    forall (statics : static_env) (hp hp' : heap) (rd rd' : read_record)
      (vars : env) (v : value),
      env_satisfies_strictly tenv statics vars ->
      exec_named statics hp rd vars d = Some (v, hp', rd') ->
      kind_of_value v = kind
  (* Nothing is said. NO RESULT OF SIMPLIFY IS READ AS THIS OUTCOME
     (SimplifyReadingsSpec.v, [result_reads]). *)
  | Not_known => True
  end.

(* The two say the same. *)
Definition outcome_correct_is_the_models_statement : Prop :=
  forall (tenv : Typing_env.t) (d : named) (o : outcome),
    outcome_correct tenv d o
    <-> FlambdaSimplifyPassProofs.outcome_sound tenv d o.

(* What Simplify decides of a defining expression. *)
Inductive decision : Type :=
  (* One of the model's outcomes. *)
  | Decides (o : outcome)
  (* The expression becomes the primitive [d'], and its variable has
     the type [ty]. *)
  | Becomes_primitive (d' : named) (ty : flambda_type).

(* What a decision says of a defining expression [d]. Of another
   primitive: the [Let] of [d] refines the [Let] of [d'], and every
   value of [d] satisfies the type (the third branch above). *)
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
