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


(* This file declares the group [rewrites]: the contracts of the rewrite of
   the arguments of an [Apply_cont] and of continuation shortcuts, which the
   theorems of the way up take where arguments are dropped or a shortcut is
   followed. Its fields are unproved claims about the compiler, stated under
   the readings of SimplifyExprReadingsSpec.v, SimplifyExprUpReadingsSpec.v
   and SimplifyExprRewriteReadingsSpec.v. README.md explains the terms
   reading, contract, claim of text and the way up.

   The eleven fields are about [EB.rewrite_apply_cont] and
   [Apply_cont_rewrite.make_rewrite], which run as their Rocq texts; [find]
   in a map of the uses of a continuation; three functions of lists on empty
   lists; three functions of [Flambda.Import.Apply_cont]; and applying a
   shortcut. A field stated with [if_returns] constrains a call only where
   it returns. *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2 Require FlambdaTermLanguage FlambdaForwardSpec.
From Simplify Require Import Port_monad Kit_laws.
Require Simplify.Expr_builder Simplify.Apply_cont_rewrite.
From Simplify.decl Require Apply_cont_expr Apply_cont_rewrite
  Apply_cont_rewrite_id Continuation Continuation_shortcut Expr_builder
  Flambda List Simple Target_system Upwards_acc.
From SimplifyAgainstModel Require Export SimplifyExprUpContractsSpec
  SimplifyExprRewriteReadingsSpec.
Import ListNotations.

Record rewrites (R : readings) (X : expr_readings) (W : rewrite_readings)
    : Prop := {
  (* [EB.rewrite_apply_cont] runs as its text, [rewrite_apply_cont0] and
     [rewrite_apply_cont] of Expr_builder.v, which follow
     simplify/expr_builder.ml lines 584 to 607. *)
  text_eb_rewrite_apply_cont :
    forall (uacc : Simplify.decl.Upwards_acc.t)
      (rw : Simplify.decl.Apply_cont_rewrite.t)
      (id : Simplify.decl.Apply_cont_rewrite_id.t)
      (ac : Simplify.decl.Apply_cont_expr.t),
      runs_as_text
        (Simplify.decl.Expr_builder.rewrite_apply_cont uacc rw id ac)
        rewrite_result_text
        (Simplify.Expr_builder.rewrite_apply_cont uacc rw id ac);
  (* For an [Apply_cont], [make_rewrite] runs as its text on
     [acr_text W rw] (Apply_cont_rewrite.v; simplify/apply_cont_rewrite.ml
     lines 155 to 240). *)
  text_acr_make_rewrite :
    forall (rw : Simplify.decl.Apply_cont_rewrite.t)
      (mw : Simplify.decl.Target_system.Machine_width.t)
      (id : Simplify.decl.Apply_cont_rewrite_id.t)
      (args : list Simplify.decl.Simple.t),
      runs_as_text
        (Simplify.decl.Apply_cont_rewrite.make_rewrite rw mw
           Simplify.decl.Apply_cont_rewrite.Apply_cont id args)
        (fun r => r)
        (Simplify.Apply_cont_rewrite.make_rewrite (acr_text W rw) mw
           Simplify.Apply_cont_rewrite.Apply_cont id args);
  (* Where [rid_find] gives nothing, [find] of the map does not return
     (stdlib/map.ml: [find] raises [Not_found]). *)
  rid_find_none :
    forall (A : Type) (m : Simplify.decl.Apply_cont_rewrite_id.Map.t A)
      (id : Simplify.decl.Apply_cont_rewrite_id.t),
      rid_find W A m id = None ->
      if_returns (Simplify.decl.Apply_cont_rewrite_id.Map.find id m)
        (fun _ => False);
  (* Where [rid_find] gives [a], [find] answers [a] (stdlib/map.ml). *)
  rid_find_some :
    forall (A : Type) (m : Simplify.decl.Apply_cont_rewrite_id.Map.t A)
      (id : Simplify.decl.Apply_cont_rewrite_id.t) (a : A),
      rid_find W A m id = Some a ->
      if_returns (Simplify.decl.Apply_cont_rewrite_id.Map.find id m)
        (fun b => b = a);
  (* [List.fold_left2] of two empty lists answers the start
     (stdlib/list.ml). *)
  list_fold_left2_nil :
    forall (Acc A B : Type) (f : Acc -> A -> B -> M Acc) (a : Acc),
      if_returns (Simplify.decl.List.fold_left2 f a [] [])
        (fun b => b = a);
  (* [List.rev] of the empty list answers the empty list
     (stdlib/list.ml). *)
  list_rev_nil :
    forall A : Type,
      if_returns (Simplify.decl.List.rev (@nil A)) (fun l => l = []);
  (* [List.rev_append] of the empty list and [l] answers [l]
     (stdlib/list.ml). *)
  list_rev_append_nil :
    forall (A : Type) (l : list A),
      if_returns (Simplify.decl.List.rev_append [] l)
        (fun l' => l' = l);
  (* The getter of the arguments of [Flambda.Import.Apply_cont] answers
     the arguments that [ac_parts] gives (terms/apply_cont_expr.ml,
     [args]). *)
  ac_import_args :
    forall ac : Simplify.decl.Apply_cont_expr.t,
      runs_as_text (Simplify.decl.Flambda.Import_.Apply_cont.args ac)
        (fun a => a) (ret (snd (fst (ac_parts X ac))));
  (* [update_args] of [Flambda.Import.Apply_cont] answers an application
     whose parts ([ac_parts]) are those of [ac] with the arguments [args]
     (terms/apply_cont_expr.ml). *)
  ac_import_update_args :
    forall (ac : Simplify.decl.Apply_cont_expr.t)
      (args : list Simplify.decl.Simple.t),
      if_returns
        (Simplify.decl.Flambda.Import_.Apply_cont.update_args ac args)
        (fun ac' =>
           ac_parts X ac'
           = (fst (fst (ac_parts X ac)), args, snd (ac_parts X ac)));
  (* [with_continuation_and_args] of [Flambda.Import.Apply_cont] answers an
     application whose parts ([ac_parts]) are those of [ac] with the
     continuation [k] and the arguments [args] (terms/apply_cont_expr.ml). *)
  ac_import_with_continuation_and_args :
    forall (ac : Simplify.decl.Apply_cont_expr.t)
      (k : Simplify.decl.Continuation.t)
      (args : list Simplify.decl.Simple.t),
      if_returns
        (Simplify.decl.Flambda.Import_.Apply_cont
           .with_continuation_and_args ac k args)
        (fun ac' => ac_parts X ac' = (k, args, snd (ac_parts X ac)));
  (* For a shortcut with the reading [params] and [target]
     ([shortcut_reads]), distinct parameters, and arguments given with
     readings, [apply] answers the continuation of [target] and arguments
     with the readings of the arguments of [target] after [subst_simple]
     (FlambdaForwardSpec.v). The compiler applies a matched parameter's
     coercion to the argument that replaces it
     (simplify/continuation_shortcut.ml lines 36 to 57; [apply] of
     Continuation_shortcut.v). *)
  (* CR mshinwell: [cs_apply] can be false of the compiler under a reading
     that reads a simple with a coercion other than the identity. It can
     also be false when [params_of] and [simple_reads] give different model
     variables for the same shortcut parameter. *)
  cs_apply :
    forall (sc : Simplify.decl.Continuation_shortcut.t)
      (params : list FlambdaIdentifiers.variable)
      (target : FlambdaApplyContExpr.apply_cont)
      (sargs : list Simplify.decl.Simple.t)
      (sargs_m : list FlambdaIdentifiers.simple),
      shortcut_reads R X W sc params target ->
      NoDup params ->
      Forall2 (simple_reads R) sargs sargs_m ->
      if_returns (Simplify.decl.Continuation_shortcut.apply sc sargs)
        (fun p =>
           cont_of X (fst p) = FlambdaApplyContExpr.ac_continuation target
           /\ Forall2 (simple_reads R) (snd p)
                (map (FlambdaForwardSpec.subst_simple params sargs_m)
                   (FlambdaApplyContExpr.ac_args target)))
}.
