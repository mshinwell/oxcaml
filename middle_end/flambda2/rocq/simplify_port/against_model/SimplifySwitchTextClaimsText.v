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

(* CR mshinwell: the four definitions of this file write out lines of
   Simplify_switch_expr.v, Simplify's Rocq text, each under a name of
   its own: [used_flow_text] lines 1716 to 1717 (with the free names of
   1715 named), [arm_flow_text] lines 1419 to 1420 (with the continuation
   of 1418 named), [arm_arity_text] lines 1400 to 1407 and
   [specialize_text] lines 1726 to 1741. That file follows
   middle_end/flambda2/simplify/simplify_switch_expr.ml and carries
   its header. This file has the MIT header of the files written for
   these proofs; the transcription rule gives that
   donor's LGPL 2.1/linking-exception notice. Are additional donor
   credits needed for the lines written out? *)

(* THE TEXTS OF FOUR PIECES OF THE WAY DOWN OF A [Switch], as the module
   [Text] of SimplifySwitchTextClaimsSpec.v (which names it by
   [Module Text := SimplifySwitchTextClaimsText.Text]): [used_flow_text],
   [arm_flow_text], [arm_arity_text] and [specialize_text], each the
   text of Simplify_switch_expr.v, Simplify's Rocq text, at the lines
   named, with the names of that file. The keeps of the calls that take
   them are in SimplifySwitchTextClaimsSpec.v. The lines written out are
   of Simplify's Rocq text, which follows a file of the compiler (the CR
   above). *)

From Stdlib Require Import List.
From SimplifyPort Require Import Port_monad.
Require SimplifyPort.Simplify_switch_expr.
From SimplifyPort.decl Require Simplify_import Downwards_acc Flow Flambda
  Flambda2_types Flambda_arity Flambda_kind List Name_occurrences Simple
  Target_ocaml_int Apply_cont_rewrite_id Continuation Are_lifting_conts
  Switch_arm Or_bottom.
Import ListNotations.

Module Text.
Import SimplifyPort.decl.Simplify_import.

(* Simplify_switch_expr.v 1716 to 1717, the branch of more than one arm
   kept, with the free names of 1715 named. *)
Definition used_flow_text (dacc : DA.t) (names : Name_occurrences.t)
    : M DA.t :=
  let! tmp3 := papp1 Flow.Acc.add_used_in_current_handler names in
  DA.map_flow_acc dacc tmp3.

(* Simplify_switch_expr.v 1419 to 1420, with the continuation of 1418
   named. *)
Definition arm_flow_text (dacc : DA.t)
    (rewrite_id : Apply_cont_rewrite_id.t) (k : Continuation.t)
    (args : list Simple.t) : M DA.t :=
  let! tmp2 := papp3 Flow.Acc.add_apply_cont_args rewrite_id k args in
  DA.map_flow_acc dacc tmp2.

(* Simplify_switch_expr.v 1400 to 1407. *)
Definition arm_arity_text (arg_types : list Flambda2_types.t)
    : M Flambda_arity.t :=
  let! tmp1 :=
    List.map
      (fun ty =>
        let! tmp2 := Flambda2_types.kind ty in
        Flambda_kind.With_subkind.anything tmp2)
      arg_types
  in
  Flambda_arity.create_singletons tmp1.

(* Simplify_switch_expr.v 1726 to 1741. *)
Definition specialize_text (dacc : DA.t) (switch : Flambda.Switch.t)
    (scrutinee : Simple.t) : M DA.t :=
  let! tmp1 :=
    SimplifyPort.Simplify_switch_expr.decide_continuation_specialization
      dacc switch scrutinee
  in
  match tmp1 with
  | SimplifyPort.Simplify_switch_expr.Specialized continuation lifting_cost =>
    let* dacc := DA.decrease_continuation_lifting_budget dacc lifting_cost in
    let* dacc :=
      let! tmp1 :=
        SimplifyPort.decl.Are_lifting_conts.lift_continuations_out_of
          continuation
      in
      DA.with_are_lifting_conts dacc tmp1
    in
    let* dacc := DA.add_continuation_to_specialize dacc continuation in
    ret dacc
  | _ => ret dacc
  end.

End Text.
