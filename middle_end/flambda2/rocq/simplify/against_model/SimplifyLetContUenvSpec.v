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

(* CR mshinwell: one statement of this file writes calls of the
   compiler's text in their order: [kept_handler_entry_correct_statement]
   is of the four calls by which [rebuild_single_non_recursive_handler]
   records a kept handler in the upwards environment (UA.map_uenv with
   UE.add_apply_cont_rewrite, UA.uenv, UE.add_non_inlinable_continuation
   with a known handler, UA.with_uenv;
   middle_end/flambda2/simplify/simplify_let_cont_expr.ml, lines 710 to
   711 and 769 to 778); [handler_text] follows the PORT-GAP of
   env/Upwards_env.v 231 to 238. They are statements of these proofs,
   not a transcription of that text as a function (PROVENANCE.md has the
   row). This file has the MIT header of an original file: are more
   credits owed? *)

(* WHAT THE UPWARDS ENVIRONMENT READS AFTER A KEPT HANDLER IS RECORDED.

   WHY. The way up of a [Let_cont] that is not recursive, where the
   handler is kept (neither inlined, nor a shortcut, nor invalid),
   records in the upwards environment a rewrite of the arguments of its
   continuation and an entry [Non_inlinable_...], and rebuilds the body
   under that environment. The relation of the answers at the body's
   accumulator ([uacc_relates_unchanged], SimplifyExprRewriteUnchangedSpec.v)
   is to be given there; what it needs of the environment is here.

   1. THE CONTRACTS ([uenv_adds]), ASSUMED: the declared
      [UE.add_apply_cont_rewrite], [UE.add_non_inlinable_continuation],
      [UA.map_uenv] and [UA.with_uenv] run as their Rocq texts
      (env/Upwards_env.v, env/Upwards_acc.v), under the readings
      [ue_text], [ua_text] of the readings of expressions; and [add] of
      the maps of continuations holds the value added at its key and
      what the map held at every other key ([cmap_find]).
   2. THE STATEMENTS. (a) [add_apply_cont_rewrite_correct]: the
      environment returned has the rewrite at the continuation, the
      rewrites it had at every other one, and the same entries and
      shortcuts. (b) [add_non_inlinable_continuation_correct]: it has an
      entry [Non_inlinable_zero_arity] or [Non_inlinable_non_zero_arity]
      at the continuation, the entries it had at every other one, and
      the same rewrites and shortcuts. (c) [kept_handler_entry_correct]:
      after the four calls of the text, at a continuation that had no
      shortcut, it STAYS with its rewrite: [stays_unchanged] where the
      rewrite changes nothing, the landed [stays_dropping] at [mask]
      where it reads as [mask]; and at every other continuation the
      accumulator reads as before (entry, shortcut and rewrite). *)

From Stdlib Require Import ZArith List.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.env.Upwards_env SimplifyPort.env.Upwards_acc.
From SimplifyPort.decl Require Apply_cont_rewrite Are_rebuilding_terms
  Bound_parameters Continuation Continuation_in_env Or_unknown
  Upwards_acc Upwards_env.
From SimplifyPortAgainstModel Require Import SimplifyExprContractsSpec
  SimplifyExprUpContractsSpec SimplifyExprUpRelationSpec
  SimplifyExprRewriteUnchangedSpec.
Import ListNotations.

(* The handler that the declared function takes, as its text's. *)
Definition handler_text
    (h : SimplifyPort.decl.Or_unknown.t
           SimplifyPort.decl.Upwards_env.handler_tuple)
    : SimplifyPort.decl.Or_unknown.t
        SimplifyPort.env.Upwards_env.handler_with_labels :=
  match h with
  | SimplifyPort.decl.Or_unknown.Known
      (SimplifyPort.decl.Upwards_env.Handler_tuple e is_exn names) =>
    SimplifyPort.decl.Or_unknown.Known
      (SimplifyPort.env.Upwards_env.Handler_with_labels e is_exn names)
  | SimplifyPort.decl.Or_unknown.Unknown => SimplifyPort.decl.Or_unknown.Unknown
  end.

Record uenv_adds (X : expr_readings) : Prop := {
  (* [UE.add_apply_cont_rewrite] runs as its text. *)
  (* ASSUMED. Text: env/Upwards_env.v 388 to 400; the original:
     simplify/env/upwards_env.ml 190.
     TESTED outside this tree, of what the statements below read of it
     (eight sets: the .fl
     tests and the standard library, default and -O3, each also under the
     n-way join): at every call of the kept arm and of the others met,
     none against it. NOT TESTED: the arm of an invalid
     handler; the recursive handlers. *)
  text_ue_add_apply_cont_rewrite :
    forall (ue : SimplifyPort.decl.Upwards_env.t)
      (k : SimplifyPort.decl.Continuation.t)
      (rw : SimplifyPort.decl.Apply_cont_rewrite.t),
      runs_as_text
        (SimplifyPort.decl.Upwards_env.add_apply_cont_rewrite ue k rw)
        (ue_text X)
        (SimplifyPort.env.Upwards_env.add_apply_cont_rewrite (ue_text X ue) k
           rw);
  (* [UE.add_non_inlinable_continuation] runs as its text. *)
  (* ASSUMED. Text: env/Upwards_env.v 243 to 272; the original:
     simplify/env/upwards_env.ml 114.
     TESTED outside this tree, of what the statements below read of it
     (eight sets: the .fl
     tests and the standard library, default and -O3, each also under the
     n-way join): at every call of the kept arm and of the others met,
     none against it. NOT TESTED: the arm of an invalid
     handler; the recursive handlers.
     The cold set and the map of unique handlers, which no claim here
     names, change at some calls. *)
  text_ue_add_non_inlinable_continuation :
    forall (art : SimplifyPort.decl.Are_rebuilding_terms.t)
      (ue : SimplifyPort.decl.Upwards_env.t)
      (k : SimplifyPort.decl.Continuation.t) (is_cold : bool)
      (params : SimplifyPort.decl.Bound_parameters.t)
      (h : SimplifyPort.decl.Or_unknown.t
             SimplifyPort.decl.Upwards_env.handler_tuple),
      runs_as_text
        (SimplifyPort.decl.Upwards_env.add_non_inlinable_continuation art ue k
           is_cold params h)
        (ue_text X)
        (SimplifyPort.env.Upwards_env.add_non_inlinable_continuation art
           (ue_text X ue) k is_cold params (handler_text h));
  (* [UA.map_uenv] runs as its text. *)
  (* ASSUMED. Text: env/Upwards_acc.v 181 to 184; the original:
     simplify/env/upwards_acc.ml 101.
     TESTED outside this tree, of what the statements below read of it
     (eight sets: the .fl
     tests and the standard library, default and -O3, each also under the
     n-way join): at every call of the kept arm and of the others met,
     none against it. NOT TESTED: the arm of an invalid
     handler; the recursive handlers. *)
  text_ua_map_uenv :
    forall (uacc : SimplifyPort.decl.Upwards_acc.t)
      (f : SimplifyPort.decl.Upwards_env.t ->
           M SimplifyPort.decl.Upwards_env.t),
      runs_as_text (SimplifyPort.decl.Upwards_acc.map_uenv uacc f)
        (ua_text X)
        (SimplifyPort.env.Upwards_acc.map_uenv (ua_text X uacc) f);
  (* [UA.with_uenv] runs as its text. *)
  (* ASSUMED. Text: env/Upwards_acc.v 187 to 188; the original:
     simplify/env/upwards_acc.ml 103.
     TESTED outside this tree, of what the statements below read of it
     (eight sets: the .fl
     tests and the standard library, default and -O3, each also under the
     n-way join): at every call of the kept arm and of the others met,
     none against it. NOT TESTED: the arm of an invalid
     handler; the recursive handlers. *)
  text_ua_with_uenv :
    forall (uacc : SimplifyPort.decl.Upwards_acc.t)
      (ue : SimplifyPort.decl.Upwards_env.t),
      runs_as_text (SimplifyPort.decl.Upwards_acc.with_uenv uacc ue)
        (ua_text X)
        (SimplifyPort.env.Upwards_acc.with_uenv (ua_text X uacc) ue);
  (* [add] of a map of continuations: the map returned holds the value at
     the key, and at every other key what the map held. *)
  (* ASSUMED. The maps of continuations are those of
     algorithms/patricia_tree.ml (as the fields of [cmaps]).
     TESTED outside this tree (
     eight sets: the .fl tests and the standard library, default and -O3,
     each also under the n-way join): the checker calling it on the
     compiler's maps at every call, none against it. NOT TESTED: the arm
     of an invalid handler; the recursive handlers. *)
  cmap_add :
    forall (A : Type) (k : SimplifyPort.decl.Continuation.t) (v : A)
      (m : SimplifyPort.decl.Continuation.Map.t A),
      if_returns (SimplifyPort.decl.Continuation.Map.add k v m)
        (fun m' =>
           cmap_find X A m' k = Some v
           /\ forall k' : SimplifyPort.decl.Continuation.t,
                k' <> k -> cmap_find X A m' k' = cmap_find X A m k')
}.

(* The three maps of an upwards environment, read at [k']. *)
Definition entry_at (X : expr_readings)
    (ue : SimplifyPort.decl.Upwards_env.t)
    (k' : SimplifyPort.decl.Continuation.t)
    : option SimplifyPort.decl.Continuation_in_env.t :=
  cmap_find X _ (SimplifyPort.env.Upwards_env.continuations (ue_text X ue)) k'.

Definition shortcut_at (X : expr_readings)
    (ue : SimplifyPort.decl.Upwards_env.t)
    (k' : SimplifyPort.decl.Continuation.t)
    : option SimplifyPort.decl.Continuation_shortcut.t :=
  cmap_find X _
    (SimplifyPort.env.Upwards_env.continuation_shortcuts (ue_text X ue)) k'.

Definition rewrite_at (X : expr_readings)
    (ue : SimplifyPort.decl.Upwards_env.t)
    (k' : SimplifyPort.decl.Continuation.t)
    : option SimplifyPort.decl.Apply_cont_rewrite.t :=
  cmap_find X _
    (SimplifyPort.env.Upwards_env.apply_cont_rewrites (ue_text X ue)) k'.

(* (a) *)
Definition add_apply_cont_rewrite_correct_statement : Prop :=
  forall X : expr_readings,
    uenv_adds X ->
    forall (ue : SimplifyPort.decl.Upwards_env.t)
      (k : SimplifyPort.decl.Continuation.t)
      (rw : SimplifyPort.decl.Apply_cont_rewrite.t),
      if_returns (SimplifyPort.decl.Upwards_env.add_apply_cont_rewrite ue k rw)
        (fun ue' =>
           rewrite_at X ue' k = Some rw
           /\ (forall k', k' <> k -> rewrite_at X ue' k' = rewrite_at X ue k')
           /\ (forall k', entry_at X ue' k' = entry_at X ue k')
           /\ (forall k', shortcut_at X ue' k' = shortcut_at X ue k')).

(* (b) *)
Definition add_non_inlinable_continuation_correct_statement : Prop :=
  forall X : expr_readings,
    uenv_adds X ->
    forall (art : SimplifyPort.decl.Are_rebuilding_terms.t)
      (ue : SimplifyPort.decl.Upwards_env.t)
      (k : SimplifyPort.decl.Continuation.t) (is_cold : bool)
      (params : SimplifyPort.decl.Bound_parameters.t)
      (h : SimplifyPort.decl.Or_unknown.t
             SimplifyPort.decl.Upwards_env.handler_tuple),
      if_returns
        (SimplifyPort.decl.Upwards_env.add_non_inlinable_continuation art ue k
           is_cold params h)
        (fun ue' =>
           match entry_at X ue' k with
           | Some (SimplifyPort.decl.Continuation_in_env
                     .Non_inlinable_zero_arity _)
           | Some (SimplifyPort.decl.Continuation_in_env
                     .Non_inlinable_non_zero_arity _) => True
           | _ => False
           end
           /\ (forall k', k' <> k -> entry_at X ue' k' = entry_at X ue k')
           /\ (forall k', rewrite_at X ue' k' = rewrite_at X ue k')
           /\ (forall k', shortcut_at X ue' k' = shortcut_at X ue k')).

(* (c) The four calls of the text, for a kept handler. *)
Definition kept_handler_entry_correct_statement : Prop :=
  forall (X : expr_readings) (W : rewrite_readings),
    up_texts X ->
    uenv_adds X ->
    forall (uacc : SimplifyPort.decl.Upwards_acc.t)
      (k : SimplifyPort.decl.Continuation.t)
      (rw : SimplifyPort.decl.Apply_cont_rewrite.t)
      (art : SimplifyPort.decl.Are_rebuilding_terms.t) (is_cold : bool)
      (params : SimplifyPort.decl.Bound_parameters.t)
      (h : SimplifyPort.decl.Upwards_env.handler_tuple),
      shortcut_of X uacc k = None ->
      if_returns
        (let* uacc1 :=
           SimplifyPort.decl.Upwards_acc.map_uenv uacc
             (fun ue => SimplifyPort.decl.Upwards_env.add_apply_cont_rewrite
                          ue k rw)
         in
         let* ue := SimplifyPort.decl.Upwards_acc.uenv uacc1 in
         let* ue' :=
           SimplifyPort.decl.Upwards_env.add_non_inlinable_continuation art ue
             k is_cold params (SimplifyPort.decl.Or_unknown.Known h)
         in
         SimplifyPort.decl.Upwards_acc.with_uenv uacc1 ue')
        (fun uacc' =>
           (rewrite_does_nothing W rw -> stays_unchanged X W uacc' k)
           /\ (forall mask : list bool,
                 rewrite_reads W rw mask -> stays_dropping X W uacc' k mask)
           /\ forall k' : SimplifyPort.decl.Continuation.t,
                k' <> k ->
                cont_in_env X uacc' k' = cont_in_env X uacc k'
                /\ shortcut_of X uacc' k' = shortcut_of X uacc k'
                /\ rewrite_of X uacc' k' = rewrite_of X uacc k').
