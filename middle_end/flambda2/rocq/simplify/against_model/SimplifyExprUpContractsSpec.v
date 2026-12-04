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


(* THE CONTRACTS OF THE WAY UP of an [Apply_cont]: the claims about the
   compiler that the theorem about [rebuild_apply_cont] takes, under the
   readings of SimplifyExprReadingsSpec.v and
   SimplifyExprUpReadingsSpec.v. They continue
   SimplifyExprContractsSpec.v, IN TWO NEW GROUPS, and change nothing of
   it: [up_texts] (declared functions of Simplify that run as their
   Rocq texts) and [up_terms] (the declared terms, maps and name
   occurrences of the compiler).

   WHAT WAS TESTED, of every field of this file and of
   SimplifyExprContractsSpec.v: none fails a run of the tests of the
   contracts. For a field that says a function runs as its text, the
   compiler's function and the OCaml extracted from its Rocq text were
   called on the same inputs and what they return compared word for
   word; they agree, also where neither returns (the same exception).
   LIMITS of that evidence: one OCaml state, the inputs tried, the
   extraction trusted; not every fuel and every state. Five fields
   ([cont_of_injective], [cmap_find_opt], [ac_get_continuation],
   [ac_get_args], [ac_import_continuation]) hold under the readings that
   the test uses (the compiler's own getters) and by reading the
   source, and a run says nothing of them; under an ARBITRARY reading
   [X] nothing is shown, and every one of them STAYS ASSUMED.

   A CONTRACT IS ASSUMED, NOT PROVED. The form [runs_as_text] and what
   can make a claim of a text false are in the head of
   SimplifyExprContractsSpec.v. LIMITS: those of
   SimplifyContractsSpec.v. *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2 Require FlambdaModel FlambdaBindersSpec.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Expr_builder.
Require SimplifyPort.env.Downwards_acc SimplifyPort.env.Upwards_acc
  SimplifyPort.env.Upwards_env.
From SimplifyPort.decl Require Apply_cont_expr Apply_cont_rewrite_id
  Continuation Continuation_callsite_map Continuation_shortcut Cost_metrics
  Downwards_acc Expr_builder Flambda Name_occurrences Or_null Rebuilt_expr
  Simple Simplify_common Upwards_acc Upwards_env.
From SimplifyPortAgainstModel Require Export SimplifyExprContractsSpec
  SimplifyExprUpReadingsSpec.
Import ListNotations.

(* The answer of [EB.no_rewrite_apply_cont] of the declaration, as the
   answer of its text. *)
Definition rewrite_result_text
    (r : SimplifyPort.decl.Expr_builder.rewrite_apply_cont_result)
    : SimplifyPort.Expr_builder.rewrite_apply_cont_result :=
  match r with
  | SimplifyPort.decl.Expr_builder.Invalid message =>
    SimplifyPort.Expr_builder.Invalid message
  | SimplifyPort.decl.Expr_builder.Apply_cont ac =>
    SimplifyPort.Expr_builder.Apply_cont ac
  | SimplifyPort.decl.Expr_builder.Expr f =>
    SimplifyPort.Expr_builder.Expr f
  end.

(* What a map holds for a key, as [Or_null]. *)
Definition or_null_of {A : Type} (o : option A)
    : SimplifyPort.decl.Or_null.t A :=
  match o with
  | None => SimplifyPort.decl.Or_null.Null
  | Some a => SimplifyPort.decl.Or_null.This a
  end.

(* ======================================================================== *)
(* 1. The texts                                                             *)
(* ======================================================================== *)

Record up_texts (X : expr_readings) : Prop := {
  (* [UA.uenv] is the projection of its field. *)
  (* ASSUMED. Text: env/Upwards_acc.v 113 to 117 (the projection); the
     original: simplify/env/upwards_acc.ml 81. MAY FAIL IF the reading of
     the declared type as the text's record is not the compiler's value
     field for field, or if the text no longer follows the original. *)
  text_ua_uenv :
    forall uacc : SimplifyPort.decl.Upwards_acc.t,
      runs_as_text (SimplifyPort.decl.Upwards_acc.uenv uacc) (fun u => u)
        (ret (SimplifyPort.env.Upwards_acc.uenv (ua_text X uacc)));
  (* [UA.specialization_map] runs as its text. *)
  (* ASSUMED. Text: env/Upwards_acc.v 420 to 422; the original:
     simplify/env/upwards_acc.ml (specialization_map). MAY FAIL IF as
     above. *)
  text_ua_specialization_map :
    forall uacc : SimplifyPort.decl.Upwards_acc.t,
      runs_as_text (SimplifyPort.decl.Upwards_acc.specialization_map uacc)
        (fun m => m)
        (SimplifyPort.env.Upwards_acc.specialization_map (ua_text X uacc));
  (* [DA.specialization_map] is the projection of its field. *)
  (* ASSUMED. Text: env/Downwards_acc.v 162 to 165 (the projections);
     the original: simplify/env/downwards_acc.ml (specialization_map).
     MAY FAIL IF as above. *)
  text_da_specialization_map :
    forall dacc : SimplifyPort.decl.Downwards_acc.t,
      runs_as_text (SimplifyPort.decl.Downwards_acc.specialization_map dacc)
        (fun m => m)
        (ret (SimplifyPort.env.Downwards_acc.specialization_map
                (da_text X dacc)));
  (* [UE.find_apply_cont_rewrite] runs as its text. *)
  (* ASSUMED. Text: env/Upwards_env.v 416 to 419; the original:
     simplify/env/upwards_env.ml 210 to 211. MAY FAIL IF as above. *)
  text_ue_find_apply_cont_rewrite :
    forall (uenv : SimplifyPort.decl.Upwards_env.t)
      (k : SimplifyPort.decl.Continuation.t),
      runs_as_text
        (SimplifyPort.decl.Upwards_env.find_apply_cont_rewrite uenv k)
        (fun r => r)
        (SimplifyPort.env.Upwards_env.find_apply_cont_rewrite (ue_text X uenv)
           k);
  (* [UE.find_continuation] runs as its text. *)
  (* ASSUMED. Text: env/Upwards_env.v 87 to 96; the original:
     simplify/env/upwards_env.ml 59 to 64. MAY FAIL IF as above. *)
  text_ue_find_continuation :
    forall (uenv : SimplifyPort.decl.Upwards_env.t)
      (k : SimplifyPort.decl.Continuation.t),
      runs_as_text (SimplifyPort.decl.Upwards_env.find_continuation uenv k)
        (fun c => c)
        (SimplifyPort.env.Upwards_env.find_continuation (ue_text X uenv) k);
  (* [UE.find_continuation_shortcut] runs as its text. *)
  (* ASSUMED. Text: env/Upwards_env.v 123 to 133; the original:
     simplify/env/upwards_env.ml 81 to 87. MAY FAIL IF as above. *)
  text_ue_find_continuation_shortcut :
    forall (uenv : SimplifyPort.decl.Upwards_env.t)
      (k : SimplifyPort.decl.Continuation.t),
      runs_as_text
        (SimplifyPort.decl.Upwards_env.find_continuation_shortcut uenv k)
        (fun s => s)
        (SimplifyPort.env.Upwards_env.find_continuation_shortcut
           (ue_text X uenv) k);
  (* [EB.no_rewrite_apply_cont] runs as its text. *)
  (* ASSUMED. Text: Expr_builder.v 817 to 820; the original:
     simplify/expr_builder.ml 580 to 582. MAY FAIL IF the text no longer
     follows the original. *)
  text_eb_no_rewrite_apply_cont :
    forall (uenv : SimplifyPort.decl.Upwards_env.t)
      (ac : SimplifyPort.decl.Apply_cont_expr.t),
      runs_as_text
        (SimplifyPort.decl.Expr_builder.no_rewrite_apply_cont uenv ac)
        rewrite_result_text
        (SimplifyPort.Expr_builder.no_rewrite_apply_cont uenv ac);
  (* [UA.add_free_names] runs as its text. *)
  (* ASSUMED. Text: env/Upwards_acc.v 248 to 253; the original:
     simplify/env/upwards_acc.ml 127 to 129. MAY FAIL IF as above. *)
  text_ua_add_free_names :
    forall (uacc : SimplifyPort.decl.Upwards_acc.t)
      (no : SimplifyPort.decl.Name_occurrences.t),
      runs_as_text (SimplifyPort.decl.Upwards_acc.add_free_names uacc no)
        (ua_text X)
        (SimplifyPort.env.Upwards_acc.add_free_names (ua_text X uacc) no);
  (* [UA.add_cost_metrics] runs as its text. *)
  (* ASSUMED. Text: env/Upwards_acc.v 310 to 315; the original:
     simplify/env/upwards_acc.ml 153 to 154. MAY FAIL IF as above. *)
  text_ua_add_cost_metrics :
    forall (cm : SimplifyPort.decl.Cost_metrics.t)
      (uacc : SimplifyPort.decl.Upwards_acc.t),
      runs_as_text (SimplifyPort.decl.Upwards_acc.add_cost_metrics cm uacc)
        (ua_text X)
        (SimplifyPort.env.Upwards_acc.add_cost_metrics cm (ua_text X uacc))
}.

(* ======================================================================== *)
(* 2. The terms, maps and name occurrences                                  *)
(* ======================================================================== *)

Record up_terms (R : readings) (X : expr_readings) (U : up_readings)
    : Prop := {
  (* [find] of a map of continuations answers what the map holds. *)
  (* ASSUMED. The maps of continuations are those of
     algorithms/patricia_tree.ml (identifiers/continuation.ml 164 to
     166; patricia_tree.ml 2186 to 2189 and 2244 to 2245). Read:
     algorithms/patricia_tree.ml 1272 to 1277 (find), with 1260 to
     1270 (find_tree).
     Tested outside this tree (test 92): of 104 pairs of a map and a
     continuation built by hand, the 39 where the map holds something:
     [find] answers it in 39, none against it (in the other 65 it
     raises [Not_found]); the control (that value plus one) fails on
     39 of 39. NOT TRIED: two continuations that compare equal and
     differ; maps of more than six bindings. *)
  cmap_find_found :
    forall (A : Type) (k : SimplifyPort.decl.Continuation.t)
      (m : SimplifyPort.decl.Continuation.Map.t A) (a : A),
      cmap_find X A m k = Some a ->
      runs_as_text (SimplifyPort.decl.Continuation.Map.find k m) (fun b => b)
        (ret a);
  (* [find_or_null] answers what the map holds. *)
  (* ASSUMED. As the field before this one: algorithms/patricia_tree.ml
     1737 to 1740 (find_or_null), with 1260 to 1270 (find_tree).
     Tested outside this tree (test 92): on the 104 pairs,
     [find_or_null] answers what the map holds, as [This] or [Null], in
     104, none against it; the control (asked [Null] where the map holds
     something) fails on 39 of 39. NOT TRIED: as the field before this
     one. *)
  cmap_find_or_null :
    forall (A : Type) (k : SimplifyPort.decl.Continuation.t)
      (m : SimplifyPort.decl.Continuation.Map.t A),
      runs_as_text (SimplifyPort.decl.Continuation.Map.find_or_null k m)
        (fun o => o) (ret (or_null_of (cmap_find X A m k)));
  (* [Continuation_callsite_map.find] returns nothing where the map holds
     nothing. *)
  (* ASSUMED. Read: identifiers/continuation_callsite_map.ml 16 and 22
     to 24 (a map of continuations of maps of rewrite ids; [find] finds
     in both): the first is algorithms/patricia_tree.ml (find, 1272 to
     1277, raises [Not_found]); the second is the map of
     Container_types.Make (identifiers/apply_cont_rewrite_id.ml 17,
     numbers/numeric_types.ml 17 and 29 to 37,
     algorithms/container_types.ml 316 to 320 and 33 to 34: the standard
     library's Map.Make, whose [find] raises [Not_found]). *)
  callsite_find_none :
    forall (m : SimplifyPort.decl.Continuation_callsite_map.t
                  SimplifyPort.decl.Continuation.t)
      (k : SimplifyPort.decl.Continuation.t)
      (id : SimplifyPort.decl.Apply_cont_rewrite_id.t),
      callsite_find U m k id = None ->
      if_returns (SimplifyPort.decl.Continuation_callsite_map.find k id m)
        (fun _ => False);
  (* The getter of the continuation of [Flambda.Import.Apply_cont]
     answers the part. *)
  (* ASSUMED. Read: terms/apply_cont_expr.ml (continuation). *)
  ac_import_continuation :
    forall ac : SimplifyPort.decl.Apply_cont_expr.t,
      runs_as_text
        (SimplifyPort.decl.Flambda.Import_.Apply_cont.continuation ac)
        (fun k => k) (ret (fst (fst (ac_parts X ac))));
  (* [update_args] keeps the continuation and the trap action, and puts
     the arguments given. *)
  (* ASSUMED. Read: terms/apply_cont_expr.ml (update_args). *)
  ac_update_args :
    forall (ac : SimplifyPort.decl.Apply_cont_expr.t)
      (args : list SimplifyPort.decl.Simple.t),
      if_returns (SimplifyPort.decl.Flambda.Apply_cont.update_args ac args)
        (fun ac' =>
           ac_parts X ac'
           = (fst (fst (ac_parts X ac)), args, snd (ac_parts X ac)));
  (* An [Apply_cont] without a trap action is left as it is by
     [clear_demoted_trap_action_and_patch_unused_exn_bucket]. *)
  (* ASSUMED. Read: simplify/simplify_common.ml
     (clear_demoted_trap_action_and_patch_unused_exn_bucket: it changes
     only a trap action, and the argument of a raise). *)
  clear_demoted_no_trap :
    forall (uacc : SimplifyPort.decl.Upwards_acc.t)
      (ac : SimplifyPort.decl.Apply_cont_expr.t),
      snd (ac_parts X ac) = None ->
      if_returns
        (SimplifyPort.decl.Simplify_common
           .clear_demoted_trap_action_and_patch_unused_exn_bucket uacc ac)
        (fun ac' => ac_parts X ac' = ac_parts X ac);
  (* The free names of an [Apply_cont] that reads are the variables of
     its arguments. *)
  (* ASSUMED. Read: terms/apply_cont_expr.ml (free_names); the model:
     terms/FlambdaBindersSpec.v (free_variables_of_apply_cont). *)
  ac_free_names :
    forall (ac : SimplifyPort.decl.Apply_cont_expr.t)
      (ac_m : FlambdaModel.apply_cont),
      apply_cont_reads R X ac ac_m ->
      if_returns (SimplifyPort.decl.Flambda.Apply_cont.free_names ac)
        (fun no =>
           names_read U no
             (FlambdaBindersSpec.free_variables_of_apply_cont ac_m));
  (* [RE.create_apply_cont] of an [Apply_cont] that reads is that
     [Apply_cont]. *)
  (* ASSUMED. Read: simplify/rebuilt_expr.ml (create_apply_cont); its
     text: Rebuilt_expr.v 293. *)
  re_create_apply_cont :
    forall (is_cold : bool) (ac : SimplifyPort.decl.Apply_cont_expr.t)
      (ac_m : FlambdaModel.apply_cont),
      apply_cont_reads R X ac ac_m ->
      if_returns (SimplifyPort.decl.Rebuilt_expr.create_apply_cont is_cold ac)
        (fun re => rebuilt_reads X re (FlambdaModel.Apply_cont ac_m));
  (* [RE.create_invalid] is [Invalid]. *)
  (* ASSUMED. Read: simplify/rebuilt_expr.ml (create_invalid); its text:
     Rebuilt_expr.v 520 to 522. *)
  re_create_invalid :
    forall reason : SimplifyPort.decl.Flambda.Invalid.t,
      if_returns (SimplifyPort.decl.Rebuilt_expr.create_invalid reason)
        (fun re => rebuilt_reads X re FlambdaModel.Invalid);
  (* The union of name occurrences has the variables of both. *)
  (* ASSUMED. Read: nominal/name_occurrences.ml (union). *)
  names_union :
    forall a b : SimplifyPort.decl.Name_occurrences.t,
      if_returns (SimplifyPort.decl.Name_occurrences.union a b)
        (fun c =>
           forall x : FlambdaModel.variable,
             In x (names_of U c)
             <-> In x (names_of U a) \/ In x (names_of U b));
  (* The empty name occurrences have no variable. *)
  (* ASSUMED. Read: nominal/name_occurrences.ml (empty). *)
  names_empty : names_of U SimplifyPort.decl.Name_occurrences.empty = []
}.
