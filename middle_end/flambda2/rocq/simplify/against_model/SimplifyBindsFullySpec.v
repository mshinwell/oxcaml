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


(* This file defines two forms of what a result of Simplify gives a [Let]:
   [result_binds_fully], of a result of [simplify_primitive] or of the
   functions that it calls, and [named_binds_fully], of an answer of
   [simplify_named]. README.md explains the terms reading, contract,
   model, Rocq text of Simplify and accumulator, and the definition
   [result_binds].

   For a result that is [Simplified] with a term, the forms add two parts
   to [result_binds] and [named_binds_as] (SimplifyNamedBindsAsSpec.v):
   the free names of the kept term, the term that the result keeps, have
   as a reading the free variables of a term [d'] of the model that is a
   reading of the kept term ([names_read]); and the accumulator of the
   result satisfies [binding_after]. In [named_binds_fully] each part is
   asked if its getter returns. The relation [kept] between the
   accumulator given and that of the result is a parameter. Like
   [named_binds_as], the forms ask [named_no_value] and [named_as] where
   [result_binds] asks [never_runs] and [runs_as].

   The group [result_names] holds one contract, on the free names of the
   term that [SPR.create] keeps. The one theorem,
   [named_binds_fully_gives_as] (SimplifyBindsFullyProofs.v), proves
   [named_binds_fully_gives_as_statement]: [named_binds_fully] implies
   [named_binds_as]. It is not about a run of Simplify. This file follows
   no file of the compiler, and copies none of the compiler lines that it
   names. *)

From Stdlib Require Import ZArith List.
From Simplify Require Import Port_monad Kit_laws.
From Simplify.decl Require Bound_pattern Bound_var Debuginfo
  Downwards_acc Downwards_env Flambda Flambda2_types Or_invalid
  Removed_operations Simple Simplified_named Simplify_named_result
  Simplify_primitive_result.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaValueSpec FlambdaSemanticsSpec.
From OxCamlFlambda2 Require FlambdaBindersSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypingEnv FlambdaMeetSpec FlambdaMeetKeepsSpec.
From SimplifyAgainstModel Require Export SimplifyNamedBindsAsSpec
  SimplifyExprUpReadingsSpec SimplifyBindingTermsSpec.
Import ListNotations.

(* ======================================================================== *)
(* 1. What the calls on the accumulator keep                                *)
(* ======================================================================== *)

(* [kept] holds from an accumulator to any accumulator that
   [DA.add_variable] returns from it, whatever the variable and the type
   are. *)
Definition kept_by_add_variable (kept : DA.t -> DA.t -> Prop) : Prop :=
  forall (dacc : DA.t) (x : Bound_var.t) (ty : T.t),
    if_returns (Simplify.decl.Downwards_acc.add_variable dacc x ty)
      (fun dacc' => kept dacc dacc').

(* [kept] holds from an accumulator to any accumulator that [DA.map_denv]
   returns from it with a function that keeps the typing environment
   ([denv_typing_env], SimplifyExprReadingsSpec.v). *)
Definition kept_by_map_denv (X : expr_readings)
    (kept : DA.t -> DA.t -> Prop) : Prop :=
  forall (dacc : DA.t)
    (f : Simplify.decl.Downwards_env.t ->
         M Simplify.decl.Downwards_env.t),
    (forall denv : Simplify.decl.Downwards_env.t,
       if_returns (f denv)
         (fun denv' => denv_typing_env X denv' = denv_typing_env X denv)) ->
    if_returns (Simplify.decl.Downwards_acc.map_denv dacc f)
      (fun dacc' => kept dacc dacc').

(* [kept] holds from an accumulator to any accumulator that
   [DA.merge_debuginfo_rewrite] returns from it, whatever the simple and
   the debugging information are. *)
Definition kept_by_merge_debuginfo (kept : DA.t -> DA.t -> Prop) : Prop :=
  forall (dacc : DA.t) (bound_to : Simple.t) (dbg : Debuginfo.t),
    if_returns
      (Simplify.decl.Downwards_acc.merge_debuginfo_rewrite dacc bound_to
         dbg)
      (fun dacc' => kept dacc dacc').

(* ======================================================================== *)
(* 2. The accumulator of a result                                           *)
(* ======================================================================== *)

(* What the forms ask of the accumulator [dacc'] of a result, [dacc] being
   the accumulator given: [kept] holds, and one [tenv'] that satisfies
   [accumulator_reads R dacc' tenv'] has the three properties below. *)
Definition binding_after (kept : DA.t -> DA.t -> Prop) (R : readings)
    (good good' : Typing_env.t -> static_env -> env -> Prop)
    (tenv : Typing_env.t) (x_m : variable) (kind : flambda_kind) (d : named)
    (dacc dacc' : DA.t) : Prop :=
  kept dacc dacc'
  /\ exists tenv' : Typing_env.t,
       accumulator_reads R dacc' tenv'
       /\ typing_env_kept tenv tenv'
       /\ terms_kept tenv tenv'
       /\ let_starts_all good good' tenv x_m kind d tenv'.

(* ======================================================================== *)
(* 3. What a result gives the [Let], with more                              *)
(* ======================================================================== *)

(* [result_binds] (SimplifyResultBindsSpec.v) with the reading [rd] of the
   kept term as a parameter, [named_no_value] and [named_as] in place of
   [never_runs] and [runs_as], and the two parts that the head adds. *)
Definition result_binds_fully
    (rd : Simplify.decl.Simplified_named.simplified_named -> named ->
          Prop)
    (U : up_readings) (kept : DA.t -> DA.t -> Prop)
    (good good' : Typing_env.t -> static_env -> env -> Prop) (R : readings)
    (x_m : variable) (kind : flambda_kind) (tenv : Typing_env.t) (d : named)
    (dacc : DA.t) (r : SPR.t) : Prop :=
  match r with
  | Simplify.decl.Simplified_named.Rewritten _ => False
  | Simplify.decl.Simplified_named.Simplified simplified =>
    match SPR.simplified_named simplified with
    | Simplify.decl.Or_invalid.Invalid => named_no_value good tenv kind d
    | Simplify.decl.Or_invalid.Ok sn =>
      (exists d' : named,
         rd (Simplify.decl.Simplified_named.named sn) d'
         /\ named_as good tenv kind d d'
         /\ names_read U (Simplify.decl.Simplified_named.free_names sn)
              (FlambdaBindersSpec.free_variables_of_named d'))
      /\ binding_after kept R good good' tenv x_m kind d dacc
           (SPR.dacc simplified)
    end
  end.

(* [named_binds_as] (SimplifyNamedBindsAsSpec.v) with the two parts that
   the head adds, [dacc] being the accumulator given to [simplify_named]. *)
Definition named_binds_fully
    (rd : Simplify.decl.Simplified_named.simplified_named -> named ->
          Prop)
    (U : up_readings) (kept : DA.t -> DA.t -> Prop) (R : readings)
    (good good' : Typing_env.t -> static_env -> env -> Prop)
    (x_m : variable) (kind : flambda_kind) (tenv : Typing_env.t) (d : named)
    (pattern : Simplify.decl.Bound_pattern.t) (original : Named.t)
    (dacc : DA.t)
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
             /\ named_as good tenv kind d d'
             /\ names_read U (Simplify.decl.Simplified_named.free_names sn)
                  (FlambdaBindersSpec.free_variables_of_named d'))
      /\ if_returns (SNR.dacc named_result)
           (binding_after kept R good good' tenv x_m kind d dacc)
    end
  end.

(* [named_binds_fully] gives [named_binds_as], whatever [kept] is. *)
Definition named_binds_fully_gives_as_statement : Prop :=
  forall (rd : Simplify.decl.Simplified_named.simplified_named ->
               named -> Prop)
    (U : up_readings) (kept : DA.t -> DA.t -> Prop) (R : readings)
    (good good' : Typing_env.t -> static_env -> env -> Prop)
    (x_m : variable) (kind : flambda_kind) (tenv : Typing_env.t) (d : named)
    (pattern : Simplify.decl.Bound_pattern.t) (original : Named.t)
    (dacc : DA.t)
    (answer :
       Simplify.decl.Simplified_named.or_rewritten
         (Simplify.decl.Or_invalid.t SNR.t
          * Simplify.decl.Removed_operations.t)),
    named_binds_fully rd U kept R good good' x_m kind tenv d pattern original
      dacc answer ->
    named_binds_as rd good tenv kind d pattern original answer.

(* ======================================================================== *)
(* 4. The free names of the term that a result keeps                        *)
(* ======================================================================== *)

(* The reading of the kept term at which [result_names] is assumed. It is
   [result_term_reads] of SimplifyResultBindsSpec.v without its parts
   [unary_primitive_reads] and [kinds_primitive_reads], and no term that
   it covers has an allocation mode. *)
Definition binary_result_reads (R : readings)
    (term : Simplify.decl.Simplified_named.simplified_named)
    (d' : named) : Prop :=
  match term with
  | Simplify.decl.Simplified_named.Simple s =>
    exists s_m : simple, simple_reads R s s_m /\ d' = FlambdaTermLanguage.Simple s_m
  | Simplify.decl.Simplified_named.Prim prim _ =>
    primitive_reads R prim d'
    \/ (exists (binary : P.binary_primitive) (arg1 arg2 : Simple.t)
         (prim_m : FlambdaPrimitive.binary_primitive)
         (arg1_m arg2_m : simple),
         prim = P.Binary binary arg1 arg2
         /\ binary_primitive_reads binary = Some prim_m
         /\ simple_reads R arg1 arg1_m
         /\ simple_reads R arg2 arg2_m
         /\ d' = binary_term prim_m arg1_m arg2_m)
  | Simplify.decl.Simplified_named.Set_of_closures _ _
  | Simplify.decl.Simplified_named.Rec_info _ =>
    False
  end.

Record result_names (R : readings) (U : up_readings) : Prop := {
  (* If [SPR.create] returns a result that is [Simplified] with a term,
     the free names of the kept term have as a reading the free variables
     of every term [d'] of the model that [binary_result_reads] relates to
     the kept term. Evidence: simplify/simplify_primitive_result.ml lines
     27 to 33 and simplify/simplified_named.ml lines 38 to 61, where the
     free names kept are those of the term given, and
     terms/flambda_primitive.ml, where the free names of a primitive
     include those of its arguments and of its allocation mode, if it has
     one. *)
  names_of_create :
    forall (term : Named.t) (try_reify : bool) (dacc : DA.t),
      if_returns (SPR.create term try_reify dacc)
        (fun r =>
           match r with
           | Simplify.decl.Simplified_named.Simplified simplified =>
             match SPR.simplified_named simplified with
             | Simplify.decl.Or_invalid.Ok sn =>
               forall d' : named,
                 binary_result_reads R
                   (Simplify.decl.Simplified_named.named sn) d' ->
                 names_read U
                   (Simplify.decl.Simplified_named.free_names sn)
                   (FlambdaBindersSpec.free_variables_of_named d')
             | Simplify.decl.Or_invalid.Invalid => True
             end
           | Simplify.decl.Simplified_named.Rewritten _ => True
           end)
}.
