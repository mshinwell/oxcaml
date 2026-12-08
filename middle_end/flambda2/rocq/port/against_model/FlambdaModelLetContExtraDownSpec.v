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

(* Rules of the model for [exits_shown] at a [Let_cont] whose handlers keep
   their own parameters, under premises on the entries that bind extra
   parameters as well ([exits_admit_masked], [entries_admit_masked]). These
   premises ask for starts under the handler's environment with the extra
   parameters bound, and that binding them leaves the values of the free
   variables of the handler unchanged ([handler_reads_same]). The statements
   name the model only, and FlambdaModelLetContExtraDownProofs.v proves
   them. README.md explains the terms model and [exits_shown].

   The two rules, [let_cont_masked_exits_shown_statement] and
   [let_cont_rec_masked_shown_statement], are about the term before Simplify
   rewrites it. They are [let_cont_exits_shown_statement] and
   [let_cont_rec_exits_shown_statement] of FlambdaModelExitsSpec.v with the
   masked premises in place of [exits_admit] and [entries_admit]. The three
   other statements give the masked premises: from [exits_admit] when there
   is no extra parameter, and from the premises of
   FlambdaModelLetContExtraSpec.v when no extra parameter is free in the
   handler. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec FlambdaValueSpec FlambdaHeapSpec FlambdaSemanticsSpec
  FlambdaExitWorldSpec FlambdaBindersSpec FlambdaRunUnderSpec
  FlambdaNominalSpec FlambdaUnusedParamsSpec FlambdaWellFormedSpec
  FlambdaRangeSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaBindingTime FlambdaTypingEnv FlambdaTypingEnvSpec.
From SimplifyAgainstModel Require Import FlambdaModelParamsDroppedSpec
  FlambdaModelTagsSpec FlambdaModelExitsSpec FlambdaModelLetContExtraSpec
  FlambdaModelLetContExtraMaskedSpec.
Import ListNotations.

(* ======================================================================== *)
(* A [Let_cont] that is not recursive                                       *)
(* ======================================================================== *)

(* Under the premises below, the uses of the body followed by those of the
   handler cover the exits by [k0] of the [Let_cont] that is not
   recursive. *)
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

(* With no extra parameter, where only the empty list may be passed,
   [exits_admit] gives [exits_admit_masked]. *)
Definition exits_admit_masked_plain_statement : Prop :=
  ∀ (good good' : Typing_env.t -> static_env -> env -> Prop)
    (tenv : Typing_env.t) (e : expr) (k : continuation)
    (params : list variable) (metadata : handler_metadata) (handler : expr)
    (target : Typing_env.t),
    exits_admit good good' tenv e k params metadata target ->
    exits_admit_masked good good' tenv e k params metadata handler []
      (fun (_ : env) (_ : exit_world) (extras : list value) => extras = [])
      target.

(* Where no extra parameter is free in the handler, [exits_admit_extra]
   gives [exits_admit_masked], with a [passes] that ignores the environment
   of variables. *)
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

(* Under the premises below, one list of uses covers the exits by [k0] of
   the recursive [Let_cont] if it covers those of the body and of each
   handler that has a target environment. *)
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

(* Where no extra parameter of a handler is free in that handler,
   [entries_admit_extra] gives [entries_admit_masked]. *)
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
