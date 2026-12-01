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

(* THE ORIGIN OF THIS FILE. [let_cont_masked_exits_shown_statement]
   and [let_cont_rec_masked_shown_statement] are
   [let_cont_exits_shown_statement] and
   [let_cont_rec_exits_shown_statement] of FlambdaModelExitsSpec.v, a
   file of the same writer, with [exits_admit_masked] and
   [entries_admit_masked] of FlambdaModelLetContExtraMaskedSpec.v (of
   the same writer) in the place of [exits_admit] and
   [entries_admit]. The three other statements are written after no
   statement. No file of the compiler was read for this file. *)

(* THE WAY DOWN of a [Let_cont] whose handler gains extra parameters:
   lemmas of the model, stated with the conditions of
   FlambdaModelExitsSpec.v and FlambdaModelLetContExtraMaskedSpec.v,
   which this file requires; nothing of those files changes. This
   file names the model only. It is to be reviewed: the statements.
   It defines nothing.

   WHAT WAS MISSING. The rules of the way down of a [Let_cont] in
   FlambdaModelExitsSpec.v ask that every entry start a run under the
   environment of the handler with the parameters of the handler of
   the term bound and no other ([exits_admit], [entries_admit]). An
   environment that defines an extra parameter is satisfied with that
   parameter bound to a value that may be passed, and need not be
   without it: so those rules do not serve a handler that is judged
   with extra parameters, and the heads of
   FlambdaModelLetContExtraSpec.v and
   FlambdaModelLetContExtraMaskedSpec.v say that they have no rule of
   the way down.

   THE TWO RULES. They are of THE TERM BEFORE, as every rule of the
   way down is: the [Let_cont] of the term, with the handler of the
   term and its own parameters. What changes is the environment under
   which the exits of the handler are shown: it is one under which
   every entry starts a run with the parameters AND ALL THE EXTRA
   PARAMETERS bound, to values that may be passed
   ([exits_admit_masked], [entries_admit_masked]: the same premises
   as the way up has). The handler of the term, run by the machine
   with its own parameters bound, ends as it does with the extra
   parameters bound too, because it reads the same values there
   ([handler_reads_same], a part of those premises): so an exit of
   the [Let_cont] through the handler is an exit of the handler from
   a start that the judgement of the handler counts.
   - [let_cont_masked_exits_shown_statement]: a [Let_cont] that is
     not recursive. The exits of the [Let_cont] by a continuation are
     among the uses of the body and those of the handler.
   - [let_cont_rec_masked_shown_statement]: a recursive one.
     One list covers the exits of the body and those of each handler
     that has an environment.
   ONE PROPERTY OF THE VALUATIONS IS KEPT ALL THE WAY, and it is a
   thing that the user chooses: [good] is the same at the start of
   the [Let_cont], at the start of the handler and at the uses (in a
   recursive group, [within good tenv] at the handlers, as in
   FlambdaModelExitsSpec.v). No rule here fixes it.

   WHERE THE PREMISE COMES FROM. With no extra parameter it is
   [exits_admit] ([exits_admit_masked_plain_statement]). The
   premises of the first form of the rules
   (FlambdaModelLetContExtraSpec.v: [exits_admit_extra],
   [entries_admit_extra]) give it where no extra parameter is free in
   the handler of the term
   ([exits_admit_masked_of_extra_statement],
   [entries_admit_masked_of_extra_statement]): so the two rules here
   are rules of the way down for that file too.

   WHAT THE USER OWES. The premise on the entries, as for the way up:
   at every exit of the body by the continuation, and in a group at
   every exit of a handler by a continuation of the group, some
   values may be passed for the extra parameters, and whatever values
   may be, a run starts under the environment of the handler with all
   bound and the handler of the term reads the same values. And the
   exits of the handler shown under that environment.

   NOT HERE. What the rebuilt term does: the way up
   (FlambdaModelLetContExtraMaskedSpec.v). The masks and the places:
   the way down is of the term before, which has neither. That every
   entry starts a run under an environment which Simplify makes for a
   handler: the rules are about the model only.

   The proofs are in FlambdaModelLetContExtraDownProofs.v, which
   needs no review. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaMapSpec FlambdaValueSpec FlambdaHeapSpec FlambdaSemanticsSpec
  FlambdaExitWorldSpec FlambdaBindersSpec FlambdaRunUnderSpec
  FlambdaNominalSpec FlambdaUnusedParamsSpec FlambdaWellFormedSpec
  FlambdaRangeSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaBindingTime FlambdaTypingEnv FlambdaTypingEnvSpec.
From SimplifyPortAgainstModel Require Import FlambdaModelParamsDroppedSpec
  FlambdaModelTagsSpec FlambdaModelExitsSpec FlambdaModelLetContExtraSpec
  FlambdaModelLetContExtraMaskedSpec.
Import ListNotations.

(* ======================================================================== *)
(* A [Let_cont] that is not recursive                                       *)
(* ======================================================================== *)

(* THE WAY DOWN. As [let_cont_exits_shown_statement] of
   FlambdaModelExitsSpec.v: the exits of the [Let_cont] by a
   continuation are those of the body and those of the handler. Every
   exit of the body by [k] admits [target] with the parameters and
   the extra parameters bound, where the handler reads the same
   values ([exits_admit_masked], with one property of the valuations
   at both places); the exits of the handler are shown under
   [target]. *)
Definition let_cont_masked_exits_shown_statement : Prop :=
  ∀ (good : Typing_env.t -> static_env -> env -> Prop)
    (tenv target : Typing_env.t) (k k0 : continuation)
    (params : list variable) (metadata metadata0 : handler_metadata)
    (handler : expr) (extra : list variable)
    (passes : env -> exit_world -> list value -> Prop) (body : expr)
    (uses_body uses_handler : list (Typing_env.t * list simple)),
    code_closed body = true ->
    exits_admit_masked good good tenv body k params metadata handler extra
      passes target ->
    exits_shown good tenv body k0 metadata0 uses_body ->
    exits_shown good target handler k0 metadata0 uses_handler ->
    exits_shown good tenv
      (Let_cont_non_recursive k (Handler params metadata handler) body) k0
      metadata0 (uses_body ++ uses_handler).

(* With no extra parameter, the premise on the entries is
   [exits_admit]: nothing may be passed but no value. *)
Definition exits_admit_masked_plain_statement : Prop :=
  ∀ (good good' : Typing_env.t -> static_env -> env -> Prop)
    (tenv : Typing_env.t) (e : expr) (k : continuation)
    (params : list variable) (metadata : handler_metadata) (handler : expr)
    (target : Typing_env.t),
    exits_admit good good' tenv e k params metadata target ->
    exits_admit_masked good good' tenv e k params metadata handler []
      (fun (_ : env) (_ : exit_world) (extras : list value) => extras = [])
      target.

(* The premise of the first form gives it, where no extra parameter is
   free in the handler of the term; what may be passed reads no
   variable. *)
Definition exits_admit_masked_of_extra_statement : Prop :=
  ∀ (good good' : Typing_env.t -> static_env -> env -> Prop)
    (tenv : Typing_env.t) (e : expr) (k : continuation)
    (params : list variable) (metadata : handler_metadata) (handler : expr)
    (extra : list variable) (passes : exit_world -> list value -> Prop)
    (target : Typing_env.t),
    (∀ z : variable, z ∈ extra -> ~ var_free_in_expr z handler) ->
    exits_admit_extra good good' tenv e k params metadata extra passes
      target ->
    exits_admit_masked good good' tenv e k params metadata handler extra
      (fun _ : env => passes) target.

(* ======================================================================== *)
(* A recursive [Let_cont]                                                   *)
(* ======================================================================== *)

(* THE WAY DOWN. As [let_cont_rec_exits_shown_statement] of
   FlambdaModelExitsSpec.v: every exit of the [Let_cont] is covered
   by one list of uses that covers the exits of the body and those of
   each handler that has an environment. Every entry into a handler
   starts a run under its environment with its parameters and all its
   extra parameters bound, where the handler reads the same values
   ([entries_admit_masked]); the exits of each handler are shown
   under its environment, with a valuation that keeps what the place
   of the [Let_cont] knew. *)
Definition let_cont_rec_masked_shown_statement : Prop :=
  ∀ (good : Typing_env.t -> static_env -> env -> Prop) (tenv : Typing_env.t)
    (target : continuation -> option Typing_env.t)
    (extra_at : continuation -> list variable)
    (passes_at : continuation -> env -> exit_world -> list value -> Prop)
    (k0 : continuation) (metadata0 : handler_metadata)
    (handlers : list (continuation * continuation_handler)) (body : expr)
    (uses : list (Typing_env.t * list simple)),
    code_closed (Let_cont_recursive handlers body) = true ->
    entries_admit_masked good tenv target extra_at passes_at handlers body ->
    exits_shown good tenv body k0 metadata0 uses ->
    (∀ (k : continuation) (params : list variable)
       (metadata : handler_metadata) (handler : expr)
       (target_env : Typing_env.t),
      lookup k handlers = Some (Handler params metadata handler) ->
      target k = Some target_env ->
      ∀ def_vars : env,
        exits_shown (within good tenv def_vars) target_env handler k0
          metadata0 uses) ->
    exits_shown good tenv (Let_cont_recursive handlers body) k0 metadata0
      uses.

(* The premise of the first form gives the entries, where no extra
   parameter of a handler is free in that handler of the term. *)
Definition entries_admit_masked_of_extra_statement : Prop :=
  ∀ (good : Typing_env.t -> static_env -> env -> Prop) (tenv : Typing_env.t)
    (target : continuation -> option Typing_env.t)
    (extra_at : continuation -> list variable)
    (passes_at : continuation -> exit_world -> list value -> Prop)
    (handlers : list (continuation * continuation_handler)) (body : expr),
    (∀ (k : continuation) (params : list variable)
       (metadata : handler_metadata) (handler : expr) (z : variable),
      lookup k handlers = Some (Handler params metadata handler) ->
      z ∈ extra_at k ->
      ~ var_free_in_expr z handler) ->
    entries_admit_extra good tenv target extra_at passes_at handlers body ->
    entries_admit_masked good tenv target extra_at
      (fun (k : continuation) (_ : env) => passes_at k) handlers body.
