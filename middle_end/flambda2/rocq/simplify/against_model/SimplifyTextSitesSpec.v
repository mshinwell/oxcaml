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

(* The three statements here say that three entries of [text_calls]
   (SimplifyTextCallsSpec.v), call sites of the list of record, are the
   calls that the Rocq text of Simplify makes, and not copies that differ.
   Each statement is an equality that writes a function of the text with
   [call_run], the run of the entry's call: for the whole function in the
   first statement, for what follows [simplify_immutable_block_load0] in
   the second, and for the branch where [at_unit_toplevel] returns false in
   the third. The proofs, by computation, are in SimplifyTextSitesProofs.v.
   README.md explains the terms Rocq text of Simplify and list of record.

   This file follows no file of the compiler. *)

From Simplify Require Import Port_monad Kit_laws.
Require Simplify.Simplify_apply_expr Simplify.Simplify_common
  Simplify.Simplify_unary_primitive.
From Simplify.decl Require Apply_cont_rewrite_id Bound_var Debuginfo
  Downwards_acc Downwards_env Flambda Flambda2_types Flambda_kind
  Flambda_primitive Name_mode Simple Symbol_projection Target_ocaml_int.
From SimplifyAgainstModel Require Import SimplifyStatesSpec
  SimplifyReachedSpec SimplifyDeclCallsSpec SimplifyTextCallsSpec.

(* The function [record_free_names_of_apply_as_used] of the text is the
   call of the entry [Apply_sites.site_flow_of_apply] on its four
   arguments. *)
(* CR-someday mshinwell: The statements of this file do not identify
   every callback entry of [text_calls] with its use in the Rocq text of
   Simplify. *)
Definition flow_of_apply_in_text_statement : Prop :=
  forall (dacc : Simplify.decl.Downwards_acc.t)
    (use_id : option Simplify.decl.Apply_cont_rewrite_id.t)
    (exn_cont_use_id : Simplify.decl.Apply_cont_rewrite_id.t)
    (apply : Simplify.decl.Flambda.Apply.t),
    Simplify.Simplify_apply_expr.record_free_names_of_apply_as_used
      dacc use_id exn_cont_use_id apply
    = call_run Apply_sites.site_flow_of_apply
        (dacc, apply, use_id, exn_cont_use_id).

(* The function [simplify_immutable_block_load] of the text is
   [simplify_immutable_block_load0], then the call of the entry
   [Load_sites.site_map_dacc_projection] on its answer and four of the
   arguments. *)
Definition projection_in_text_statement : Prop :=
  forall (access_kind : Simplify.decl.Flambda_primitive.Block_access_kind.t)
    (field : Simplify.decl.Target_ocaml_int.t)
    (min_name_mode : Simplify.decl.Name_mode.t)
    (dacc : Simplify.decl.Downwards_acc.t)
    (term : Simplify.decl.Flambda.Named.t)
    (dbg : Simplify.decl.Debuginfo.t) (arg : Simplify.decl.Simple.t)
    (arg_ty : Simplify.decl.Flambda2_types.t)
    (x : Simplify.decl.Bound_var.t),
    Simplify.Simplify_unary_primitive.simplify_immutable_block_load
      access_kind field min_name_mode dacc term dbg arg arg_ty x
    = bind
        (Simplify.Simplify_unary_primitive.simplify_immutable_block_load0
           access_kind field min_name_mode dacc term dbg arg arg_ty x)
        (fun result =>
           call_run Load_sites.site_map_dacc_projection
             (result, access_kind, field, arg, x)).

(* The function [add_symbol_projection] of the text returns [dacc] when
   its environment is at the top level of the unit, and otherwise is the
   call of the entry [Load_sites.site_pattern_match]. *)
Definition pattern_match_in_text_statement : Prop :=
  forall (dacc : Simplify.decl.Downwards_acc.t)
    (projected_from : Simplify.decl.Simple.t)
    (projection : Simplify.decl.Symbol_projection.Projection.t)
    (x : Simplify.decl.Bound_var.t)
    (kind : Simplify.decl.Flambda_kind.With_subkind.t),
    Simplify.Simplify_common.add_symbol_projection dacc projected_from
      projection x kind
    = bind (Simplify.decl.Downwards_acc.denv dacc)
        (fun tmp1 =>
           bind (Simplify.decl.Downwards_env.at_unit_toplevel tmp1)
             (fun tmp2 : bool =>
                if tmp2
                then ret dacc
                else
                  call_run Load_sites.site_pattern_match
                    (projected_from, dacc, projection, kind, x))).
