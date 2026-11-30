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

(* CR mshinwell: two statements of this file write out the beginning of a
   function of the Rocq text of Simplify, before the call that the
   function ends with: pattern_match_in_text_statement, the two binds
   and the test of add_symbol_projection (Simplify_common.v, lines 632
   to 636); projection_in_text_statement, the bind of
   simplify_immutable_block_load0 in simplify_immutable_block_load
   (Simplify_unary_primitive.v, lines 1572 to 1576). Those files of the
   text follow files of middle_end/flambda2/simplify/ and carry their
   headers. This original file has the MIT header of the files written
   for these proofs; the transcription rule gives those donors' LGPL
   2.1/linking-exception notice. Are additional donor credits needed for
   these two statements? *)

(* THAT THE TEXT MAKES THE CALLS OF THREE ENTRIES OF THE LIST
  : for three entries of [text_calls]
   (SimplifyTextCallsSpec.v) whose call is the last of a function of
   the text, the function of the text is what comes before, then the
   call of the entry ([call_run]), so the entry is the text's call
   and not a copy that differs. Proved by computation
   (SimplifyTextSitesProofs.v), which also finds the functions of two
   more entries in the text (1 and 4 of [Load_sites]). Of the other
   entries, a walk whose tactics unify a call of the text with an entry
   shows, where it compiles, that the entry is that call there; that is
   not shown of every entry, nor of a use that no such walk makes.

   This file follows no file of the compiler. *)

From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Simplify_apply_expr SimplifyPort.Simplify_common
  SimplifyPort.Simplify_unary_primitive.
From SimplifyPort.decl Require Apply_cont_rewrite_id Bound_var Debuginfo
  Downwards_acc Downwards_env Flambda Flambda2_types Flambda_kind
  Flambda_primitive Name_mode Simple Symbol_projection Target_ocaml_int.
From SimplifyPortAgainstModel Require Import SimplifyStatesSpec
  SimplifyReachedSpec SimplifyDeclCallsSpec SimplifyTextCallsSpec.

(* Of Simplify's Rocq text: [record_free_names_of_apply_as_used] is the call
   of the entry [Apply_sites.site_flow_of_apply] of the list of record on its
   four arguments. *)
Definition flow_of_apply_in_text_statement : Prop :=
  forall (dacc : SimplifyPort.decl.Downwards_acc.t)
    (use_id : option SimplifyPort.decl.Apply_cont_rewrite_id.t)
    (exn_cont_use_id : SimplifyPort.decl.Apply_cont_rewrite_id.t)
    (apply : SimplifyPort.decl.Flambda.Apply.t),
    SimplifyPort.Simplify_apply_expr.record_free_names_of_apply_as_used
      dacc use_id exn_cont_use_id apply
    = call_run Apply_sites.site_flow_of_apply
        (dacc, apply, use_id, exn_cont_use_id).

(* Of Simplify's Rocq text: [simplify_immutable_block_load] is
   [simplify_immutable_block_load0], then the call of the entry
   [Load_sites.site_map_dacc_projection] on its answer and four of the
   arguments. *)
Definition projection_in_text_statement : Prop :=
  forall (access_kind : SimplifyPort.decl.Flambda_primitive.Block_access_kind.t)
    (field : SimplifyPort.decl.Target_ocaml_int.t)
    (min_name_mode : SimplifyPort.decl.Name_mode.t)
    (dacc : SimplifyPort.decl.Downwards_acc.t)
    (term : SimplifyPort.decl.Flambda.Named.t)
    (dbg : SimplifyPort.decl.Debuginfo.t) (arg : SimplifyPort.decl.Simple.t)
    (arg_ty : SimplifyPort.decl.Flambda2_types.t)
    (x : SimplifyPort.decl.Bound_var.t),
    SimplifyPort.Simplify_unary_primitive.simplify_immutable_block_load
      access_kind field min_name_mode dacc term dbg arg arg_ty x
    = bind
        (SimplifyPort.Simplify_unary_primitive.simplify_immutable_block_load0
           access_kind field min_name_mode dacc term dbg arg arg_ty x)
        (fun result =>
           call_run Load_sites.site_map_dacc_projection
             (result, access_kind, field, arg, x)).

(* Of Simplify's Rocq text: [add_symbol_projection] answers the accumulator
   where its environment is at the top level of the unit, and is the call of
   the entry [Load_sites.site_pattern_match] elsewhere. *)
Definition pattern_match_in_text_statement : Prop :=
  forall (dacc : SimplifyPort.decl.Downwards_acc.t)
    (projected_from : SimplifyPort.decl.Simple.t)
    (projection : SimplifyPort.decl.Symbol_projection.Projection.t)
    (x : SimplifyPort.decl.Bound_var.t)
    (kind : SimplifyPort.decl.Flambda_kind.With_subkind.t),
    SimplifyPort.Simplify_common.add_symbol_projection dacc projected_from
      projection x kind
    = bind (SimplifyPort.decl.Downwards_acc.denv dacc)
        (fun tmp1 =>
           bind (SimplifyPort.decl.Downwards_env.at_unit_toplevel tmp1)
             (fun tmp2 : bool =>
                if tmp2
                then ret dacc
                else
                  call_run Load_sites.site_pattern_match
                    (projected_from, dacc, projection, kind, x))).
