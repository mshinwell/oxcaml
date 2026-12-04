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


(* The proofs of SimplifyTextSitesSpec.v, by computation; and two
   checks that find the functions of entries 1 and 4 of [Load_sites]
   in the text unfolded (Rocq unifies them in the proof body; the
   lemma proves a reflexive equality).

   This file follows no file of the compiler. *)

From Simplify Require Import Port_monad Kit_laws.
Require Simplify.Simplify_unary_primitive.
From Simplify.decl Require Bound_var Debuginfo Downwards_acc Flambda
  Flambda2_types Flambda_primitive Name_mode Or_unknown Simple
  Simplify_primitive_result Tag Target_ocaml_int.
From SimplifyAgainstModel Require Import SimplifyStatesSpec
  SimplifyReachedSpec SimplifyDeclCallsSpec SimplifyTextCallsSpec
  SimplifyTextSitesSpec.

Theorem flow_of_apply_in_text : flow_of_apply_in_text_statement.
Proof. unfold flow_of_apply_in_text_statement. intros. reflexivity. Qed.

Theorem projection_in_text : projection_in_text_statement.
Proof. unfold projection_in_text_statement. intros. reflexivity. Qed.

Theorem pattern_match_in_text : pattern_match_in_text_statement.
Proof. unfold pattern_match_in_text_statement. intros. reflexivity. Qed.

Lemma cse_and_tag_found_in_text :
  forall (access_kind : Simplify.decl.Flambda_primitive.Block_access_kind.t)
    (field : Simplify.decl.Target_ocaml_int.t)
    (min_name_mode : Simplify.decl.Name_mode.t)
    (dacc : Simplify.decl.Downwards_acc.t)
    (term : Simplify.decl.Flambda.Named.t)
    (dbg : Simplify.decl.Debuginfo.t) (block : Simplify.decl.Simple.t)
    (block_ty : Simplify.decl.Flambda2_types.t)
    (x : Simplify.decl.Bound_var.t),
    Simplify.Simplify_unary_primitive.simplify_immutable_block_load0
      access_kind field min_name_mode dacc term dbg block block_ty x
    = Simplify.Simplify_unary_primitive.simplify_immutable_block_load0
        access_kind field min_name_mode dacc term dbg block block_ty x.
Proof.
  intros.
  unfold Simplify.Simplify_unary_primitive.simplify_immutable_block_load0
    at 1.
  match goal with
  | |- context [Simplify.decl.Simplify_primitive_result.map_dacc _ ?f] =>
      unify f (Load_sites.load_cse_function block_ty access_kind x block)
  end.
  match goal with
  | |- context [Simplify.decl.Or_unknown.map _ ?f] =>
      unify f Simplify.decl.Tag.Scannable.to_tag
  end.
  reflexivity.
Qed.
