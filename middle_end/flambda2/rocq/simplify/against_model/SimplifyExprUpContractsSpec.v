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


(* The contracts of the way up of an [Apply_cont], where Simplify
   rebuilds the term: claims about the compiler that the theorem about
   [rebuild_apply_cont] (SimplifyApplyContUpSpec.v) assumes, under the
   readings of SimplifyExprReadingsSpec.v and SimplifyExprUpReadingsSpec.v.
   README.md explains the terms reading, contract, [if_returns] and Rocq
   text of Simplify. UA, UE, DA, EB and RE stand for the modules
   Upwards_acc, Upwards_env, Downwards_acc, Expr_builder and Rebuilt_expr.

   This file declares two groups of contracts. Their fields are unproved
   claims.
   - [up_texts]: declared functions of the accumulators, of the upwards
     environment and of [Expr_builder] that run as their Rocq texts. A
     declared function runs as its text ([runs_as_text],
     SimplifyExprContractsSpec.v) when, at every fuel and from every
     state, the call followed by a reading of its result has the same run
     as the text: either both run out of fuel, or both return the same
     value or raise the same exception, with the same final state.
     The accumulator and environment readings used here are [ua_text],
     [da_text] and [ue_text].
   - [up_terms]: the maps of continuations and of call sites, functions
     on [Apply_cont], the builders of rebuilt terms, and name occurrences. *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2 Require FlambdaModel FlambdaBindersSpec.
From Simplify Require Import Port_monad Kit_laws.
Require Simplify.Expr_builder.
Require Simplify.env.Downwards_acc Simplify.env.Upwards_acc
  Simplify.env.Upwards_env.
From Simplify.decl Require Apply_cont_expr Apply_cont_rewrite_id
  Continuation Continuation_callsite_map Continuation_shortcut Cost_metrics
  Downwards_acc Expr_builder Flambda Name_occurrences Or_null Rebuilt_expr
  Simple Simplify_common Upwards_acc Upwards_env.
From SimplifyAgainstModel Require Export SimplifyExprContractsSpec
  SimplifyExprUpReadingsSpec.
Import ListNotations.

(* [rewrite_result_text] turns a result of the declared
   [EB.no_rewrite_apply_cont] into a result of its Rocq text. *)
Definition rewrite_result_text
    (r : Simplify.decl.Expr_builder.rewrite_apply_cont_result)
    : Simplify.Expr_builder.rewrite_apply_cont_result :=
  match r with
  | Simplify.decl.Expr_builder.Invalid message =>
    Simplify.Expr_builder.Invalid message
  | Simplify.decl.Expr_builder.Apply_cont ac =>
    Simplify.Expr_builder.Apply_cont ac
  | Simplify.decl.Expr_builder.Expr f =>
    Simplify.Expr_builder.Expr f
  end.

(* [or_null_of] gives what a map holds for a key as an [Or_null]. *)
Definition or_null_of {A : Type} (o : option A)
    : Simplify.decl.Or_null.t A :=
  match o with
  | None => Simplify.decl.Or_null.Null
  | Some a => Simplify.decl.Or_null.This a
  end.

(* ======================================================================== *)
(* 1. The texts                                                             *)
(* ======================================================================== *)

Record up_texts (X : expr_readings) : Prop := {
  (* [UA.uenv] is the projection of its field. The Rocq text is
     env/Upwards_acc.v lines 113 to 117; the OCaml source is
     simplify/env/upwards_acc.ml line 81. *)
  text_ua_uenv :
    forall uacc : Simplify.decl.Upwards_acc.t,
      runs_as_text (Simplify.decl.Upwards_acc.uenv uacc) (fun u => u)
        (ret (Simplify.env.Upwards_acc.uenv (ua_text X uacc)));
  (* [UA.specialization_map] runs as its text. The Rocq text
     is env/Upwards_acc.v lines 420 to 422; the OCaml source is
     simplify/env/upwards_acc.ml, function specialization_map. *)
  text_ua_specialization_map :
    forall uacc : Simplify.decl.Upwards_acc.t,
      runs_as_text (Simplify.decl.Upwards_acc.specialization_map uacc)
        (fun m => m)
        (Simplify.env.Upwards_acc.specialization_map (ua_text X uacc));
  (* [DA.specialization_map] is the projection of its field. The Rocq
     text is env/Downwards_acc.v lines 162 to 165; the OCaml source is
     simplify/env/downwards_acc.ml, function specialization_map. *)
  text_da_specialization_map :
    forall dacc : Simplify.decl.Downwards_acc.t,
      runs_as_text (Simplify.decl.Downwards_acc.specialization_map dacc)
        (fun m => m)
        (ret (Simplify.env.Downwards_acc.specialization_map
                (da_text X dacc)));
  (* [UE.find_apply_cont_rewrite] runs as its text. The Rocq text
     is env/Upwards_env.v lines 416 to 419; the OCaml source is
     simplify/env/upwards_env.ml lines 210 to 211. *)
  text_ue_find_apply_cont_rewrite :
    forall (uenv : Simplify.decl.Upwards_env.t)
      (k : Simplify.decl.Continuation.t),
      runs_as_text
        (Simplify.decl.Upwards_env.find_apply_cont_rewrite uenv k)
        (fun r => r)
        (Simplify.env.Upwards_env.find_apply_cont_rewrite (ue_text X uenv)
           k);
  (* [UE.find_continuation] runs as its text. The Rocq text
     is env/Upwards_env.v lines 87 to 96; the OCaml source is
     simplify/env/upwards_env.ml lines 59 to 64. *)
  text_ue_find_continuation :
    forall (uenv : Simplify.decl.Upwards_env.t)
      (k : Simplify.decl.Continuation.t),
      runs_as_text (Simplify.decl.Upwards_env.find_continuation uenv k)
        (fun c => c)
        (Simplify.env.Upwards_env.find_continuation (ue_text X uenv) k);
  (* [UE.find_continuation_shortcut] runs as its text. The Rocq text
     is env/Upwards_env.v lines 123 to 133; the OCaml source is
     simplify/env/upwards_env.ml lines 81 to 87. *)
  text_ue_find_continuation_shortcut :
    forall (uenv : Simplify.decl.Upwards_env.t)
      (k : Simplify.decl.Continuation.t),
      runs_as_text
        (Simplify.decl.Upwards_env.find_continuation_shortcut uenv k)
        (fun s => s)
        (Simplify.env.Upwards_env.find_continuation_shortcut
           (ue_text X uenv) k);
  (* [EB.no_rewrite_apply_cont] runs as its text. The Rocq text
     is Expr_builder.v lines 817 to 820; the OCaml source is
     simplify/expr_builder.ml lines 580 to 582. *)
  text_eb_no_rewrite_apply_cont :
    forall (uenv : Simplify.decl.Upwards_env.t)
      (ac : Simplify.decl.Apply_cont_expr.t),
      runs_as_text
        (Simplify.decl.Expr_builder.no_rewrite_apply_cont uenv ac)
        rewrite_result_text
        (Simplify.Expr_builder.no_rewrite_apply_cont uenv ac);
  (* [UA.add_free_names] runs as its text. The Rocq text
     is env/Upwards_acc.v lines 248 to 253; the OCaml source is
     simplify/env/upwards_acc.ml lines 127 to 129. *)
  text_ua_add_free_names :
    forall (uacc : Simplify.decl.Upwards_acc.t)
      (no : Simplify.decl.Name_occurrences.t),
      runs_as_text (Simplify.decl.Upwards_acc.add_free_names uacc no)
        (ua_text X)
        (Simplify.env.Upwards_acc.add_free_names (ua_text X uacc) no);
  (* [UA.add_cost_metrics] runs as its text. The Rocq text
     is env/Upwards_acc.v lines 310 to 315; the OCaml source is
     simplify/env/upwards_acc.ml lines 153 to 154. *)
  text_ua_add_cost_metrics :
    forall (cm : Simplify.decl.Cost_metrics.t)
      (uacc : Simplify.decl.Upwards_acc.t),
      runs_as_text (Simplify.decl.Upwards_acc.add_cost_metrics cm uacc)
        (ua_text X)
        (Simplify.env.Upwards_acc.add_cost_metrics cm (ua_text X uacc))
}.

(* ======================================================================== *)
(* 2. The terms, maps and name occurrences                                  *)
(* ======================================================================== *)

Record up_terms (R : readings) (X : expr_readings) (U : up_readings)
    : Prop := {
  (* Where [cmap_find] gives [a] for [k] in [m], [find] returns [a]. The
     maps of continuations are those of algorithms/patricia_tree.ml
     (identifiers/continuation.ml lines 164 to 166; patricia_tree.ml lines
     2186 to 2189 and 2244 to 2245). Read: patricia_tree.ml lines 1272 to
     1277, find, and 1260 to 1270, find_tree. *)
  cmap_find_found :
    forall (A : Type) (k : Simplify.decl.Continuation.t)
      (m : Simplify.decl.Continuation.Map.t A) (a : A),
      cmap_find X A m k = Some a ->
      runs_as_text (Simplify.decl.Continuation.Map.find k m) (fun b => b)
        (ret a);
  (* [find_or_null] returns what [cmap_find] gives, as [This] or [Null].
     Read: algorithms/patricia_tree.ml lines 1737 to 1740, find_or_null,
     and 1260 to 1270, find_tree. *)
  cmap_find_or_null :
    forall (A : Type) (k : Simplify.decl.Continuation.t)
      (m : Simplify.decl.Continuation.Map.t A),
      runs_as_text (Simplify.decl.Continuation.Map.find_or_null k m)
        (fun o => o) (ret (or_null_of (cmap_find X A m k)));
  (* Where [callsite_find] gives nothing for [k] and [id] in [m],
     [Continuation_callsite_map.find] does not return a value. Read:
     identifiers/continuation_callsite_map.ml lines 16 and 22 to 24, a map
     of continuations to maps of rewrite ids: [find] looks up the
     continuation, then the rewrite id in the map found. The outer map is
     that of algorithms/patricia_tree.ml, whose find (lines 1272 to 1277)
     raises [Not_found]. The inner map is that of Container_types.Make
     (identifiers/apply_cont_rewrite_id.ml line 17, numbers/numeric_types.ml
     lines 17 and 29 to 37, algorithms/container_types.ml lines 316 to 320
     and 33 to 34), the standard library's Map.Make, whose find raises
     [Not_found]. *)
  callsite_find_none :
    forall (m : Simplify.decl.Continuation_callsite_map.t
                  Simplify.decl.Continuation.t)
      (k : Simplify.decl.Continuation.t)
      (id : Simplify.decl.Apply_cont_rewrite_id.t),
      callsite_find U m k id = None ->
      if_returns (Simplify.decl.Continuation_callsite_map.find k id m)
        (fun _ => False);
  (* The getter of the continuation of [Flambda.Import.Apply_cont] returns
     the continuation of [ac_parts]. Read: terms/apply_cont_expr.ml,
     function continuation. *)
  ac_import_continuation :
    forall ac : Simplify.decl.Apply_cont_expr.t,
      runs_as_text
        (Simplify.decl.Flambda.Import_.Apply_cont.continuation ac)
        (fun k => k) (ret (fst (fst (ac_parts X ac))));
  (* If [update_args] returns, its [Apply_cont] keeps the continuation and
     the trap action of [ac] and has the arguments [args]. Read:
     terms/apply_cont_expr.ml, function update_args. *)
  ac_update_args :
    forall (ac : Simplify.decl.Apply_cont_expr.t)
      (args : list Simplify.decl.Simple.t),
      if_returns (Simplify.decl.Flambda.Apply_cont.update_args ac args)
        (fun ac' =>
           ac_parts X ac'
           = (fst (fst (ac_parts X ac)), args, snd (ac_parts X ac)));
  (* If [ac] has no trap action and
     [clear_demoted_trap_action_and_patch_unused_exn_bucket] returns, its
     result has the parts of [ac]. Read: simplify/simplify_common.ml, where
     that function changes only a trap action and the argument of a
     raise. *)
  clear_demoted_no_trap :
    forall (uacc : Simplify.decl.Upwards_acc.t)
      (ac : Simplify.decl.Apply_cont_expr.t),
      snd (ac_parts X ac) = None ->
      if_returns
        (Simplify.decl.Simplify_common
           .clear_demoted_trap_action_and_patch_unused_exn_bucket uacc ac)
        (fun ac' => ac_parts X ac' = ac_parts X ac);
  (* If [ac] has the reading [ac_m] and [free_names] returns, [names_of]
     gives for its result the variables of
     [free_variables_of_apply_cont ac_m], those of its arguments. Read:
     terms/apply_cont_expr.ml, function free_names. *)
  (* CR mshinwell: [ac_free_names] is false at a state whose table of simples
     has, for a flagged handle (a simple with auxiliary data, which that table
     holds), an entry that is a bare constant, under a fixed reading that gives
     the handle a variable, and the reading of names that the comment at
     [names_of] gives as meant: [Apply_cont.free_names] looks the handle up,
     takes the branch of a constant and returns with no name for it, while the
     variable is free in the reading of the [Apply_cont]. Such a state exists as
     a value; no call of the compiler is known to make it, and the field is
     asked at every state. The theorem for "let id" takes this field at three
     places. *)
  ac_free_names :
    forall (ac : Simplify.decl.Apply_cont_expr.t)
      (ac_m : FlambdaModel.apply_cont),
      apply_cont_reads R X ac ac_m ->
      if_returns (Simplify.decl.Flambda.Apply_cont.free_names ac)
        (fun no =>
           names_read U no
             (FlambdaBindersSpec.free_variables_of_apply_cont ac_m));
  (* If [ac] has the reading [ac_m] and [RE.create_apply_cont] returns,
     the rebuilt term has the reading [Apply_cont ac_m]. Read:
     simplify/rebuilt_expr.ml, function create_apply_cont; its Rocq text
     is Rebuilt_expr.v line 293. *)
  re_create_apply_cont :
    forall (is_cold : bool) (ac : Simplify.decl.Apply_cont_expr.t)
      (ac_m : FlambdaModel.apply_cont),
      apply_cont_reads R X ac ac_m ->
      if_returns (Simplify.decl.Rebuilt_expr.create_apply_cont is_cold ac)
        (fun re => rebuilt_reads X re (FlambdaModel.Apply_cont ac_m));
  (* If [RE.create_invalid] returns, the rebuilt term has the reading
     [Invalid]. Read: simplify/rebuilt_expr.ml, function create_invalid;
     its Rocq text is Rebuilt_expr.v lines 520 to 522. *)
  re_create_invalid :
    forall reason : Simplify.decl.Flambda.Invalid.t,
      if_returns (Simplify.decl.Rebuilt_expr.create_invalid reason)
        (fun re => rebuilt_reads X re FlambdaModel.Invalid);
  (* If [union] returns, by [names_of] its result has the variables of
     both sets of name occurrences and no other. Read:
     nominal/name_occurrences.ml, function union. *)
  names_union :
    forall a b : Simplify.decl.Name_occurrences.t,
      if_returns (Simplify.decl.Name_occurrences.union a b)
        (fun c =>
           forall x : FlambdaModel.variable,
             In x (names_of U c)
             <-> In x (names_of U a) \/ In x (names_of U b));
  (* By [names_of], the empty set of name occurrences has no variable.
     Read: nominal/name_occurrences.ml, value empty. *)
  names_empty : names_of U Simplify.decl.Name_occurrences.empty = []
}.
