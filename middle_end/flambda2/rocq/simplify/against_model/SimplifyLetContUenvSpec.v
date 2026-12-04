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

(* The theorems here, proved in SimplifyLetContUenvProofs.v, are about the
   upwards environment on the way up of a [Let_cont] that is not recursive
   and whose handler is kept: neither inlined, nor a shortcut, nor invalid.
   The way up records a rewrite of the arguments of the continuation and an
   entry [Non_inlinable_...], and rebuilds the body under that environment;
   the relation [uacc_relates_unchanged] (SimplifyExprRewriteUnchangedSpec.v)
   at the body's accumulator needs what these theorems give. README.md
   explains the terms contract, reading, Rocq text of Simplify, runs as a
   text and [if_returns]. Each theorem assumes the contracts [uenv_adds],
   unproved claims that four declared functions run as their texts and that
   [add] on a map of continuations sets one key and keeps the others.
   - [add_apply_cont_rewrite_correct_statement]: the environment returned
     has the rewrite at the continuation, the rewrites it had at every other
     one, and the same entries and shortcuts.
   - [add_non_inlinable_continuation_correct_statement]: the environment
     returned has an entry [Non_inlinable_zero_arity] or
     [Non_inlinable_non_zero_arity] at the continuation, the entries it had
     at every other one, and the same rewrites and shortcuts.
   - [kept_handler_entry_correct_statement] also assumes [up_texts] and
     that [k] has no shortcut before the four calls. After them,
     [stays_unchanged] holds at [k] if the rewrite uses all original
     parameters and no extra ones, and [stays_dropping] holds at [k] for
     each mask that [rewrite_reads] gives the rewrite (true for a used
     original parameter, false for an unused one). Every other continuation
     keeps its entry, shortcut and rewrite. *)

From Stdlib Require Import ZArith List.
From Simplify Require Import Port_monad Kit_laws.
Require Simplify.env.Upwards_env Simplify.env.Upwards_acc.
From Simplify.decl Require Apply_cont_rewrite Are_rebuilding_terms
  Bound_parameters Continuation Continuation_in_env Or_unknown
  Upwards_acc Upwards_env.
From SimplifyAgainstModel Require Import SimplifyExprContractsSpec
  SimplifyExprUpContractsSpec SimplifyExprUpRelationSpec
  SimplifyExprRewriteUnchangedSpec.
Import ListNotations.

(* This gives the handler that [UE.add_non_inlinable_continuation] takes as
   the handler of its Rocq text. The definition follows the PORT-GAP of
   env/Upwards_env.v, lines 231 to 238. *)
Definition handler_text
    (h : Simplify.decl.Or_unknown.t
           Simplify.decl.Upwards_env.handler_tuple)
    : Simplify.decl.Or_unknown.t
        Simplify.env.Upwards_env.handler_with_labels :=
  match h with
  | Simplify.decl.Or_unknown.Known
      (Simplify.decl.Upwards_env.Handler_tuple e is_exn names) =>
    Simplify.decl.Or_unknown.Known
      (Simplify.env.Upwards_env.Handler_with_labels e is_exn names)
  | Simplify.decl.Or_unknown.Unknown => Simplify.decl.Or_unknown.Unknown
  end.

Record uenv_adds (X : expr_readings) : Prop := {
  (* [UE.add_apply_cont_rewrite] runs as its text, env/Upwards_env.v lines
     388 to 400, which follows simplify/env/upwards_env.ml line 190. *)
  text_ue_add_apply_cont_rewrite :
    forall (ue : Simplify.decl.Upwards_env.t)
      (k : Simplify.decl.Continuation.t)
      (rw : Simplify.decl.Apply_cont_rewrite.t),
      runs_as_text
        (Simplify.decl.Upwards_env.add_apply_cont_rewrite ue k rw)
        (ue_text X)
        (Simplify.env.Upwards_env.add_apply_cont_rewrite (ue_text X ue) k
           rw);
  (* [UE.add_non_inlinable_continuation] runs as its text,
     env/Upwards_env.v lines 243 to 272, which follows
     simplify/env/upwards_env.ml line 114. *)
  text_ue_add_non_inlinable_continuation :
    forall (art : Simplify.decl.Are_rebuilding_terms.t)
      (ue : Simplify.decl.Upwards_env.t)
      (k : Simplify.decl.Continuation.t) (is_cold : bool)
      (params : Simplify.decl.Bound_parameters.t)
      (h : Simplify.decl.Or_unknown.t
             Simplify.decl.Upwards_env.handler_tuple),
      runs_as_text
        (Simplify.decl.Upwards_env.add_non_inlinable_continuation art ue k
           is_cold params h)
        (ue_text X)
        (Simplify.env.Upwards_env.add_non_inlinable_continuation art
           (ue_text X ue) k is_cold params (handler_text h));
  (* [UA.map_uenv] runs as its text, env/Upwards_acc.v lines 181 to 184,
     which follows simplify/env/upwards_acc.ml line 101. *)
  text_ua_map_uenv :
    forall (uacc : Simplify.decl.Upwards_acc.t)
      (f : Simplify.decl.Upwards_env.t ->
           M Simplify.decl.Upwards_env.t),
      runs_as_text (Simplify.decl.Upwards_acc.map_uenv uacc f)
        (ua_text X)
        (Simplify.env.Upwards_acc.map_uenv (ua_text X uacc) f);
  (* [UA.with_uenv] runs as its text, env/Upwards_acc.v lines 187 to 188,
     which follows simplify/env/upwards_acc.ml line 103. *)
  text_ua_with_uenv :
    forall (uacc : Simplify.decl.Upwards_acc.t)
      (ue : Simplify.decl.Upwards_env.t),
      runs_as_text (Simplify.decl.Upwards_acc.with_uenv uacc ue)
        (ua_text X)
        (Simplify.env.Upwards_acc.with_uenv (ua_text X uacc) ue);
  (* If [add] of a map of continuations returns a map, it holds [v] at [k]
     and agrees with [m] at every other key. The maps are those of
     algorithms/patricia_tree.ml, as for the fields of [cmaps]. *)
  cmap_add :
    forall (A : Type) (k : Simplify.decl.Continuation.t) (v : A)
      (m : Simplify.decl.Continuation.Map.t A),
      if_returns (Simplify.decl.Continuation.Map.add k v m)
        (fun m' =>
           cmap_find X A m' k = Some v
           /\ forall k' : Simplify.decl.Continuation.t,
                k' <> k -> cmap_find X A m' k' = cmap_find X A m k')
}.

(* What an upwards environment holds at [k'] in each of its three maps
   keyed by continuations: the entry, the shortcut and the rewrite of the
   arguments. *)
Definition entry_at (X : expr_readings)
    (ue : Simplify.decl.Upwards_env.t)
    (k' : Simplify.decl.Continuation.t)
    : option Simplify.decl.Continuation_in_env.t :=
  cmap_find X _ (Simplify.env.Upwards_env.continuations (ue_text X ue)) k'.

Definition shortcut_at (X : expr_readings)
    (ue : Simplify.decl.Upwards_env.t)
    (k' : Simplify.decl.Continuation.t)
    : option Simplify.decl.Continuation_shortcut.t :=
  cmap_find X _
    (Simplify.env.Upwards_env.continuation_shortcuts (ue_text X ue)) k'.

Definition rewrite_at (X : expr_readings)
    (ue : Simplify.decl.Upwards_env.t)
    (k' : Simplify.decl.Continuation.t)
    : option Simplify.decl.Apply_cont_rewrite.t :=
  cmap_find X _
    (Simplify.env.Upwards_env.apply_cont_rewrites (ue_text X ue)) k'.

(* The environment that [UE.add_apply_cont_rewrite] returns has the
   rewrite [rw] at [k] and keeps every other rewrite, every entry and every
   shortcut. *)
Definition add_apply_cont_rewrite_correct_statement : Prop :=
  forall X : expr_readings,
    uenv_adds X ->
    forall (ue : Simplify.decl.Upwards_env.t)
      (k : Simplify.decl.Continuation.t)
      (rw : Simplify.decl.Apply_cont_rewrite.t),
      if_returns (Simplify.decl.Upwards_env.add_apply_cont_rewrite ue k rw)
        (fun ue' =>
           rewrite_at X ue' k = Some rw
           /\ (forall k', k' <> k -> rewrite_at X ue' k' = rewrite_at X ue k')
           /\ (forall k', entry_at X ue' k' = entry_at X ue k')
           /\ (forall k', shortcut_at X ue' k' = shortcut_at X ue k')).

(* The environment that [UE.add_non_inlinable_continuation] returns has a
   non-inlinable entry at [k] and keeps every other entry, every rewrite
   and every shortcut. *)
Definition add_non_inlinable_continuation_correct_statement : Prop :=
  forall X : expr_readings,
    uenv_adds X ->
    forall (art : Simplify.decl.Are_rebuilding_terms.t)
      (ue : Simplify.decl.Upwards_env.t)
      (k : Simplify.decl.Continuation.t) (is_cold : bool)
      (params : Simplify.decl.Bound_parameters.t)
      (h : Simplify.decl.Or_unknown.t
             Simplify.decl.Upwards_env.handler_tuple),
      if_returns
        (Simplify.decl.Upwards_env.add_non_inlinable_continuation art ue k
           is_cold params h)
        (fun ue' =>
           match entry_at X ue' k with
           | Some (Simplify.decl.Continuation_in_env
                     .Non_inlinable_zero_arity _)
           | Some (Simplify.decl.Continuation_in_env
                     .Non_inlinable_non_zero_arity _) => True
           | _ => False
           end
           /\ (forall k', k' <> k -> entry_at X ue' k' = entry_at X ue k')
           /\ (forall k', rewrite_at X ue' k' = rewrite_at X ue k')
           /\ (forall k', shortcut_at X ue' k' = shortcut_at X ue k')).

(* The four calls by which [rebuild_single_non_recursive_handler] records a
   kept handler (simplify_let_cont_expr.ml, lines 710 to 711 and 769 to
   778). *)
Definition kept_handler_entry_correct_statement : Prop :=
  forall (X : expr_readings) (W : rewrite_readings),
    up_texts X ->
    uenv_adds X ->
    forall (uacc : Simplify.decl.Upwards_acc.t)
      (k : Simplify.decl.Continuation.t)
      (rw : Simplify.decl.Apply_cont_rewrite.t)
      (art : Simplify.decl.Are_rebuilding_terms.t) (is_cold : bool)
      (params : Simplify.decl.Bound_parameters.t)
      (h : Simplify.decl.Upwards_env.handler_tuple),
      (* CR-someday mshinwell: This premise leaves out accumulators that
         already have a shortcut at [k]. *)
      shortcut_of X uacc k = None ->
      if_returns
        (let* uacc1 :=
           Simplify.decl.Upwards_acc.map_uenv uacc
             (fun ue => Simplify.decl.Upwards_env.add_apply_cont_rewrite
                          ue k rw)
         in
         let* ue := Simplify.decl.Upwards_acc.uenv uacc1 in
         let* ue' :=
           Simplify.decl.Upwards_env.add_non_inlinable_continuation art ue
             k is_cold params (Simplify.decl.Or_unknown.Known h)
         in
         Simplify.decl.Upwards_acc.with_uenv uacc1 ue')
        (fun uacc' =>
           (* CR-someday mshinwell: For a rewrite that neither satisfies
              [rewrite_does_nothing] nor has a mask given by [rewrite_reads],
              the conclusion covers only the other continuations. *)
           (rewrite_does_nothing W rw -> stays_unchanged X W uacc' k)
           /\ (forall mask : list bool,
                 rewrite_reads W rw mask -> stays_dropping X W uacc' k mask)
           /\ forall k' : Simplify.decl.Continuation.t,
                k' <> k ->
                cont_in_env X uacc' k' = cont_in_env X uacc k'
                /\ shortcut_of X uacc' k' = shortcut_of X uacc k'
                /\ rewrite_of X uacc' k' = rewrite_of X uacc k').
