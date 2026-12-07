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

(* These definitions describe the calls and environments involved when
   [simplify_named] considers reifying a primitive result.
   README.md explains the common terms.

   [kept_by_with_denv] and [kept_by_every_map_denv] say when [kept]
   relates an accumulator to the results of calls that change its
   downward environment.

   [reify_calls] specifies the calls that determine the kind and lifting
   flag passed to [try_to_reify]. The two predicates [reifies_by_keeping]
   and [reifies_by_equation] describe the keeping and equation cases.
   Neither predicate tests [try_reify].

   The theorem in SimplifyNamedPrimitiveBindsFullySpec.v takes the
   keeping case as an alternative to [does_not_reify]. *)

From Stdlib Require Import ZArith Bool List.
From Simplify Require Import Port_monad Kit_laws.
From Simplify.decl Require Bound_var Downwards_acc Downwards_env
  Flambda_kind Flambda_primitive Name_mode Or_invalid Simplified_named
  Simplify_primitive_result Variable_.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaValueSpec FlambdaHeapSpec FlambdaSemanticsSpec.
From OxCamlFlambda2 Require Import FlambdaHeapLawsSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypingEnv FlambdaTypingEnvSpec FlambdaMeetSpec
  FlambdaMeetKeepsSpec.
From SimplifyAgainstModel Require Export SimplifyBindsFullySpec
  SimplifyReifyBindsSpec FlambdaModelReifyRunsSpec.
Import ListNotations.

(* ======================================================================== *)
(* 1. Two closures of [kept]                                                *)
(* ======================================================================== *)

(* [kept] holds from an accumulator to what [DA.with_denv] returns of it,
   whatever the environment given. *)
Definition kept_by_with_denv (kept : DA.t -> DA.t -> Prop) : Prop :=
  forall (dacc : DA.t) (denv : Simplify.decl.Downwards_env.t),
    if_returns (Simplify.decl.Downwards_acc.with_denv dacc denv)
      (fun dacc' => kept dacc dacc').

(* [kept] holds from an accumulator to what [DA.map_denv] returns of it,
   for every function. [kept_by_map_denv] (SimplifyBindsFullySpec.v) asks
   this only of the functions that keep the typing environment. *)
Definition kept_by_every_map_denv (kept : DA.t -> DA.t -> Prop) : Prop :=
  forall (dacc : DA.t)
    (f : Simplify.decl.Downwards_env.t ->
         M Simplify.decl.Downwards_env.t),
    if_returns (Simplify.decl.Downwards_acc.map_denv dacc f)
      (fun dacc' => kept dacc dacc').

(* ======================================================================== *)
(* 2. The calls before [try_to_reify]                                       *)
(* ======================================================================== *)

(* [asks] constrains the returned kind and lifting flag (Simplify_named.v
   lines 224 to 232). If [P.only_generative_effects] returns false, the flag
   is false; if it returns true, the flag is what [Name_mode.is_normal]
   returns. *)
Definition reify_calls (prim : P.t) (x : Bound_var.t)
    (asks : K.t -> bool -> Prop) : Prop :=
  if_returns (P.only_generative_effects prim)
    (fun generative =>
       (generative = true ->
        if_returns (Simplify.decl.Bound_var.name_mode x)
          (fun mode =>
             if_returns (Simplify.decl.Name_mode.is_normal mode)
               (fun normal =>
                  if_returns (P.result_kind' prim)
                    (fun kind_c => asks kind_c normal))))
       /\ (generative = false ->
           if_returns (P.result_kind' prim)
             (fun kind_c => asks kind_c false))).

(* ======================================================================== *)
(* 3. The two ways                                                          *)
(* ======================================================================== *)

(* The result has a term and the calls satisfy [reify_keeps]. If
   [try_to_reify] returns, it gives back that term and the accumulator
   it was given (SimplifyReifyKeepsSpec.v). *)
Definition reifies_by_keeping (prim : P.t) (x : Bound_var.t) (r : SPR.t)
    : Prop :=
  match r with
  | Simplify.decl.Simplified_named.Rewritten _ => False
  | Simplify.decl.Simplified_named.Simplified simplified =>
    match SPR.simplified_named simplified with
    | Simplify.decl.Or_invalid.Invalid => False
    | Simplify.decl.Or_invalid.Ok _ =>
      reify_calls prim x (reify_keeps (SPR.dacc simplified) x)
    end
  end.

(* Reification may yield another simple or Invalid. This case requires a
   term and excludes heap primitives. One reading of the result's accumulator
   must meet all the conditions on the environment after the [Let]. *)
Definition reifies_by_equation (R : readings) (X : expr_readings)
    (var_of : Simplify.decl.Variable_.t -> variable)
    (good good' : Typing_env.t -> static_env -> env -> Prop) (prim : P.t)
    (x : Bound_var.t) (x_m : variable) (kind : flambda_kind)
    (tenv : Typing_env.t) (d : named) (r : SPR.t) : Prop :=
  match r with
  | Simplify.decl.Simplified_named.Rewritten _ => False
  | Simplify.decl.Simplified_named.Simplified simplified =>
    match SPR.simplified_named simplified with
    | Simplify.decl.Or_invalid.Invalid => False
    | Simplify.decl.Or_invalid.Ok _ =>
      named_changes_heap d = false
      /\ good_valid good'
      /\ bound_variable_reads var_of x x_m
      /\ exists tenv1 : Typing_env.t,
           accumulator_reads R (SPR.dacc simplified) tenv1
           /\ let_starts_all good good' tenv x_m kind d tenv1
           /\ in_scope_in_terms tenv1 x_m
           /\ typing_env_kept tenv tenv1
           /\ terms_kept tenv tenv1
           /\ good_kept_by_equation good' tenv1
           /\ reify_calls prim x
                (reify_binds_asks R X (SPR.dacc simplified) x)
    end
  end.
