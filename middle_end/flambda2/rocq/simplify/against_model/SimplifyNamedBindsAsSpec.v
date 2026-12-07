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


(* This file gives two definitions, and four theorems about them, that put
   what [simplify_named] (Simplify_named.v) gives a [Let] into the forms
   that the model's rules for a [Let] take (FlambdaModelExitsSpec.v). No
   theorem is about a run of Simplify. The file assumes no contract; the
   proofs are in SimplifyNamedBindsAsProofs.v. README.md explains the
   terms model and reading.

   For a binary primitive with a reading, the theorem of
   SimplifyNamedBinaryBindsSpec.v gives [named_binds] if [simplify_named]
   returns under its premises. For an Invalid answer, [d] has no value in
   any state that strictly satisfies [tenv]. For an Ok answer, if the
   getter of the bindings returns, it gives one kept binding, whose term
   has a reading [d'] that gives the same value, heap and record as [d]
   wherever [d] returns in such a state. The model's rules ask less:
   [let_wrong_statement] asks [named_no_value], and [let_rebuilt_statement]
   and [let_rebuilt_unused_statement] ask [named_as], which compares [d']
   with [d] only where [d] runs in range from a start under [tenv] to a
   value of the [Let]'s kind. [named_binds_as] gives what [named_binds]
   says of the term kept in these weaker forms, so that a theorem that
   gives only them can feed a statement about a [Let]. It leaves out the
   accumulator of a result: a statement about a [Let] asks what it needs
   of the accumulator that goes to the body.

   This file follows no file of the compiler. *)

From Stdlib Require Import ZArith List.
From Simplify Require Import Port_monad Kit_laws.
Require Simplify.env.Downwards_acc.
From Simplify.decl Require Bound_pattern Continuation Downwards_acc
  Flambda Or_invalid Removed_operations Simplified_named
  Simplify_named_result.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaValueSpec FlambdaSemanticsSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypingEnv FlambdaMeetSpec.
From SimplifyAgainstModel Require Export SimplifyNamedBinaryBindsSpec.
Import ListNotations.

(* ======================================================================== *)
(* 1. The two weaker forms                                                  *)
(* ======================================================================== *)

(* No run of [d] in range from a start under [tenv] gives a value of kind
   [kind]. This is the premise of [let_wrong_statement]
   (FlambdaModelExitsSpec.v), under a name. *)
Definition named_no_value
    (good : Typing_env.t -> static_env -> env -> Prop) (tenv : Typing_env.t)
    (kind : flambda_kind) (d : named) : Prop :=
  forall (statics : static_env) (hp hp' : heap) (rc rc' : read_record)
    (vars valuation : env) (v : value),
    starts good tenv statics vars valuation ->
    named_run_in_range vars statics hp v hp' ->
    exec_named statics hp rc vars d = Some (v, hp', rc') ->
    kind_of_value v <> kind.

(* Each form of FlambdaModelPrimitiveRunsSpec.v gives the weaker form of
   this file, for every [good] and [kind]: [never_runs] gives
   [named_no_value], and [runs_as] gives [named_as]. *)
Definition never_runs_no_value_statement : Prop :=
  forall (good : Typing_env.t -> static_env -> env -> Prop)
    (tenv : Typing_env.t) (kind : flambda_kind) (d : named),
    never_runs tenv d -> named_no_value good tenv kind d.

Definition runs_as_named_as_statement : Prop :=
  forall (good : Typing_env.t -> static_env -> env -> Prop)
    (tenv : Typing_env.t) (kind : flambda_kind) (d d' : named),
    runs_as tenv d d' -> named_as good tenv kind d d'.

(* If [named_no_value] holds of the defining expression, the [Let] goes
   wrong from every start under [tenv] that is in range and has closed
   static code. This is [let_wrong_statement] with its premise named. *)
Definition no_value_goes_wrong_statement : Prop :=
  forall (good : Typing_env.t -> static_env -> env -> Prop)
    (tenv : Typing_env.t) (x : variable) (kind : flambda_kind) (d : named)
    (body : expr),
    named_no_value good tenv kind d ->
    goes_wrong_from good tenv (Let x kind d body).

(* ======================================================================== *)
(* 2. What [simplify_named] gives, with the reading of the term given       *)
(* ======================================================================== *)

(* [named_binds_as rd] is [named_binds] in the weaker forms: [rd] gives
   the reading of the term kept, [named_no_value] and [named_as] stand in
   place of [never_runs] and [runs_as], and the accumulator is left out. *)
Definition named_binds_as
    (rd : Simplify.decl.Simplified_named.simplified_named -> named ->
          Prop)
    (good : Typing_env.t -> static_env -> env -> Prop) (tenv : Typing_env.t)
    (kind : flambda_kind) (d : named)
    (pattern : Simplify.decl.Bound_pattern.t) (original : Named.t)
    (answer :
       Simplify.decl.Simplified_named.or_rewritten
         (Simplify.decl.Or_invalid.t SNR.t
          * Simplify.decl.Removed_operations.t))
    : Prop :=
  match answer with
  | Simplify.decl.Simplified_named.Rewritten _ => False
  | Simplify.decl.Simplified_named.Simplified (outcome, _) =>
    match outcome with
    | Simplify.decl.Or_invalid.Invalid => named_no_value good tenv kind d
    | Simplify.decl.Or_invalid.Ok named_result =>
      if_returns (SNR.bindings_to_place named_result)
        (fun bindings =>
           exists (sn : Simplify.decl.Simplified_named.t) (d' : named),
             bindings
             = [Simplify.decl.Simplified_named.Keep_binding pattern sn
                  (Some original)]
             /\ rd (Simplify.decl.Simplified_named.named sn) d'
             /\ named_as good tenv kind d d')
    end
  end.

(* [named_binds] gives [named_binds_as] at the reading [result_term_reads]
   of terms (SimplifyResultBindsSpec.v). *)
Definition named_binds_as_itself_statement : Prop :=
  forall (R : readings)
    (good good' : Typing_env.t -> static_env -> env -> Prop)
    (x_m : variable) (kind : flambda_kind) (tenv : Typing_env.t) (d : named)
    (pattern : Simplify.decl.Bound_pattern.t) (original : Named.t)
    (answer :
       Simplify.decl.Simplified_named.or_rewritten
         (Simplify.decl.Or_invalid.t SNR.t
          * Simplify.decl.Removed_operations.t)),
    named_binds R good good' x_m kind tenv d pattern original answer ->
    named_binds_as (result_term_reads R) good tenv kind d pattern original
      answer.
