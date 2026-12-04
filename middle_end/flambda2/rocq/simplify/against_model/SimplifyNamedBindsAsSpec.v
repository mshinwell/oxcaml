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


(* WHAT [simplify_named] GIVES TO A [Let], IN THE FORMS THAT THE
   STATEMENTS OF A [Let] TAKE: two definitions, and four statements
   about them. NO STATEMENT OF THIS FILE IS OF A RUN OF SIMPLIFY: each
   is between two forms of what an answer of [simplify_named]
   (Simplify_named.v) says of a defining expression of the model, or
   between a form and a rule of the model.
   THE FOUR ARE PROVED (SimplifyNamedBindsAsProofs.v). Nothing is
   assumed: this file has no group of claims.

   WHY. A statement of the way down or of the way up of a [Let] takes
   what [simplify_named] gives as a premise. The theorem about
   [simplify_named] (SimplifyNamedBinaryBindsSpec.v) concludes
   [named_binds], which says of the defining expression [d], in every
   state that satisfies the environment:
   - of an Invalid answer, that [d] never runs ([never_runs],
     FlambdaModelPrimitiveRunsSpec.v);
   - of a result, that the term kept reads as some [d'] that [d] runs
     as ([runs_as], that file).
   THE MODEL'S RULES FOR A [Let] TAKE LESS (FlambdaModelExitsSpec.v).
   [let_wrong_statement] asks that [d] has, from no start, a value of
   the kind in range. [let_rebuilt_statement] and
   [let_rebuilt_unused_statement] ask [named_as]: [d'] does as [d]
   does from a start, where [d] has run in range to a value of the
   kind. A proof of a [Let] by these rules needs no more of the term
   that is kept. So a [Let] takes the weaker forms, and a theorem of
   which only the weaker forms are true may feed it.

   THE DEFINITIONS.
   - [named_no_value good tenv kind d]: the premise of [let_wrong],
     under a name.
   - [named_binds_as rd]: WHAT [named_binds] SAYS OF WHAT IS KEPT,
     with the reading of the term kept given ([rd]) and the two
     weaker forms. WHAT [named_binds] SAYS OF THE ACCUMULATOR OF A
     RESULT IS NOT IN IT. The text of a [Let] changes that
     accumulator by two calls more before the body is run under it:
     a statement of a [Let] asks what it needs of the accumulator
     that goes to the body.

   THE STATEMENTS.
   - [never_runs_no_value_statement], [runs_as_named_as_statement]:
     each of the two stronger forms gives the weaker one, at every
     property [good] of the valuation.
   - [no_value_goes_wrong_statement]: a [Let] whose defining
     expression has [named_no_value] goes wrong from every start
     under the environment whose static code is closed and that is
     in range ([goes_wrong_from], FlambdaModelExitsSpec.v). NOTHING
     IS SAID OF ANOTHER START. It is the model's [let_wrong] under
     the name.
   - [named_binds_as_itself_statement]: [named_binds] gives
     [named_binds_as] at the reading of a term of
     SimplifyResultBindsSpec.v. So the theorem of
     SimplifyNamedBinaryBindsSpec.v feeds the [Let]. THE CONVERSE IS
     NOT SAID, AND IS NOT TRUE OF EVERY ANSWER.

   THE PREMISES ARE NOT EMPTY. The model has theorems that conclude
   [never_runs] (FlambdaModelKindMismatchRunsSpec.v: a primitive on
   an argument of another kind) and [runs_as]
   (FlambdaModelPrimitiveRunsSpec.v: an arithmetic whose result is
   known). [named_binds] is the conclusion of the theorem of
   SimplifyNamedBinaryBindsSpec.v.

   REACH: reach not shown. No statement of this file is of a run of
   Simplify: each is between two forms of what an answer says, or
   between a form and a rule of the model.

   NOT SAID: that [simplify_named] gives any of the forms. That is
   said by the theorems about it, under their premises.

   This file follows no file of the compiler: it names the types of
   the Rocq text of Simplify, and writes out no function of it. *)

From Stdlib Require Import ZArith List.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.env.Downwards_acc.
From SimplifyPort.decl Require Bound_pattern Continuation Downwards_acc
  Flambda Or_invalid Removed_operations Simplified_named
  Simplify_named_result.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaValueSpec FlambdaSemanticsSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypingEnv FlambdaMeetSpec.
From SimplifyPortAgainstModel Require Export SimplifyNamedBinaryBindsSpec.
Import ListNotations.

(* ======================================================================== *)
(* 1. The two weaker forms                                                  *)
(* ======================================================================== *)

(* FROM NO START UNDER [tenv] HAS [d] A VALUE OF THE KIND: every value
   that a run of [d] in range gives from such a start is of another
   kind. It is the premise of the model's rule for a [Let] that goes
   wrong ([let_wrong_statement], FlambdaModelExitsSpec.v), under a
   name. *)
Definition named_no_value
    (good : Typing_env.t -> static_env -> env -> Prop) (tenv : Typing_env.t)
    (kind : flambda_kind) (d : named) : Prop :=
  forall (statics : static_env) (hp hp' : heap) (rc rc' : read_record)
    (vars valuation : env) (v : value),
    starts good tenv statics vars valuation ->
    named_run_in_range vars statics hp v hp' ->
    exec_named statics hp rc vars d = Some (v, hp', rc') ->
    kind_of_value v <> kind.

(* THE TWO FORMS OF FlambdaModelPrimitiveRunsSpec.v GIVE THE TWO THAT
   THIS FILE TAKES. A defining expression that never runs has, from no
   start, a value of the kind. One that [d] runs as does as [d] does
   ([named_as], FlambdaModelExitsSpec.v). So a theorem that concludes
   [never_runs] or [runs_as] feeds the [Let]. *)
Definition never_runs_no_value_statement : Prop :=
  forall (good : Typing_env.t -> static_env -> env -> Prop)
    (tenv : Typing_env.t) (kind : flambda_kind) (d : named),
    never_runs tenv d -> named_no_value good tenv kind d.

Definition runs_as_named_as_statement : Prop :=
  forall (good : Typing_env.t -> static_env -> env -> Prop)
    (tenv : Typing_env.t) (kind : flambda_kind) (d d' : named),
    runs_as tenv d d' -> named_as good tenv kind d d'.

(* [named_no_value] IS THE PREMISE OF THE MODEL'S RULE FOR A [Let]
   THAT GOES WRONG: a [Let] whose defining expression has it goes
   wrong from every start under the environment whose static code is
   closed and that is in range ([goes_wrong_from],
   FlambdaModelExitsSpec.v), whatever its variable and its body.
   Nothing is said of another start. *)
Definition no_value_goes_wrong_statement : Prop :=
  forall (good : Typing_env.t -> static_env -> env -> Prop)
    (tenv : Typing_env.t) (x : variable) (kind : flambda_kind) (d : named)
    (body : expr),
    named_no_value good tenv kind d ->
    goes_wrong_from good tenv (Let x kind d body).

(* ======================================================================== *)
(* 2. What [simplify_named] gives, with the reading of the term given       *)
(* ======================================================================== *)

(* WHAT [named_binds] OF SimplifyNamedBinaryBindsSpec.v SAYS OF WHAT IS
   KEPT, WITH THE READING OF THE TERM THAT IS KEPT GIVEN ([rd]), AND
   IN TWO WEAKER FORMS. An Invalid answer asks that [d] has, from no
   start, a value of the kind ([named_no_value]), where [named_binds]
   asks that it never runs. Of a result, the term kept reads as some
   [d'] that does as [d] does where [d] gives a value of the kind in
   range ([named_as]), where [named_binds] asks [runs_as]. THE WEAKER
   FORMS ARE ENOUGH: they are what the model's rules for a [Let] take
   ([let_wrong] on the way down and up, [let_rebuilt] and
   [let_rebuilt_unused] on the way up). An answer that is rewritten is
   rejected; of a result, the getter of the bindings is asked if it
   returns. WHAT [named_binds] SAYS OF THE ACCUMULATOR OF A RESULT IS
   LEFT OUT (the head). *)
Definition named_binds_as
    (rd : SimplifyPort.decl.Simplified_named.simplified_named -> named ->
          Prop)
    (good : Typing_env.t -> static_env -> env -> Prop) (tenv : Typing_env.t)
    (kind : flambda_kind) (d : named)
    (pattern : SimplifyPort.decl.Bound_pattern.t) (original : Named.t)
    (answer :
       SimplifyPort.decl.Simplified_named.or_rewritten
         (SimplifyPort.decl.Or_invalid.t SNR.t
          * SimplifyPort.decl.Removed_operations.t))
    : Prop :=
  match answer with
  | SimplifyPort.decl.Simplified_named.Rewritten _ => False
  | SimplifyPort.decl.Simplified_named.Simplified (outcome, _) =>
    match outcome with
    | SimplifyPort.decl.Or_invalid.Invalid => named_no_value good tenv kind d
    | SimplifyPort.decl.Or_invalid.Ok named_result =>
      if_returns (SNR.bindings_to_place named_result)
        (fun bindings =>
           exists (sn : SimplifyPort.decl.Simplified_named.t) (d' : named),
             bindings
             = [SimplifyPort.decl.Simplified_named.Keep_binding pattern sn
                  (Some original)]
             /\ rd (SimplifyPort.decl.Simplified_named.named sn) d'
             /\ named_as good tenv kind d d')
    end
  end.

(* [named_binds] GIVES [named_binds_as] at the reading of a term of
   SimplifyResultBindsSpec.v. *)
Definition named_binds_as_itself_statement : Prop :=
  forall (R : readings)
    (good good' : Typing_env.t -> static_env -> env -> Prop)
    (x_m : variable) (kind : flambda_kind) (tenv : Typing_env.t) (d : named)
    (pattern : SimplifyPort.decl.Bound_pattern.t) (original : Named.t)
    (answer :
       SimplifyPort.decl.Simplified_named.or_rewritten
         (SimplifyPort.decl.Or_invalid.t SNR.t
          * SimplifyPort.decl.Removed_operations.t)),
    named_binds R good good' x_m kind tenv d pattern original answer ->
    named_binds_as (result_term_reads R) good tenv kind d pattern original
      answer.
