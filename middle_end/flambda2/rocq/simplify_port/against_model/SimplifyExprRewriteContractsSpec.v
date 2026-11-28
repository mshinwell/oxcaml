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


(* THE CONTRACTS OF A REWRITE of the arguments of an [Apply_cont] and of
   a SHORTCUT: the claims about the compiler that the theorems of the
   way up where arguments are dropped or a shortcut is followed take,
   under the readings of SimplifyExprReadingsSpec.v,
   SimplifyExprUpReadingsSpec.v and SimplifyExprRewriteReadingsSpec.v.
   ONE NEW GROUP, [rewrites], of ELEVEN fields: the two declared
   functions that make the rewrite run as their Rocq texts, two of the
   map of the extra arguments, the three functions of lists that the
   text of [make_rewrite] calls, three functions of
   [Flambda.Import.Apply_cont], and what applying a shortcut answers.
   It changes no other group.

   WHAT WAS TESTED: ten of the eleven fields were run by a test outside
   this tree, on a 64-bit target, and none fails; [ac_import_args] was
   not run. Each field says what was run. For the two fields that say a
   function runs as its text, the compiler's function and the OCaml
   extracted from its Rocq text were called on the same inputs and what
   they return compared word for word. LIMITS of that evidence: one
   OCaml state, the inputs tried, the extraction trusted; the flow
   result in an upwards accumulator is a placeholder, and only 4
   upwards environments were made; the model's reading of a simple
   was not used. Of [cs_apply] with a coercion that is not the
   identity, see the field. The
   readings of the test are the compiler's own getters and maps: under
   an ARBITRARY reading nothing is shown, and every field STAYS
   ASSUMED.

   A CONTRACT IS ASSUMED, NOT PROVED. The form [runs_as_text] and what
   can make a claim of a text false are in the head of
   SimplifyExprContractsSpec.v. LIMITS: those of
   SimplifyContractsSpec.v. *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2 Require FlambdaModel FlambdaForwardSpec.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Expr_builder SimplifyPort.Apply_cont_rewrite.
From SimplifyPort.decl Require Apply_cont_expr Apply_cont_rewrite
  Apply_cont_rewrite_id Continuation Continuation_shortcut Expr_builder
  Flambda List Simple Target_system Upwards_acc.
From SimplifyPortAgainstModel Require Export SimplifyExprUpContractsSpec
  SimplifyExprRewriteReadingsSpec.
Import ListNotations.

Record rewrites (R : readings) (X : expr_readings) (W : rewrite_readings)
    : Prop := {
  (* [EB.rewrite_apply_cont] runs as its text. *)
  (* ASSUMED. Text: Expr_builder.v (rewrite_apply_cont0 and
     rewrite_apply_cont); the original: simplify/expr_builder.ml 584 to
     607. MAY FAIL IF the text no longer follows the original. Tested: a
     test outside this tree ran the compiler's function and the
     extracted text on 80640 inputs (8 upwards accumulators of 4
     upwards environments, 120 rewrites, 3 ids, applications with and
     without a trap action): all agree, in 49240 of them where neither
     returns. Where the answer is [Expr], the two functions that it
     holds are applied to one function and the results compared; the
     functions themselves are not compared. A control (the text on
     another application) differs in 2752 of 4024. NOT TESTED: an
     accumulator with a flow result that is not a placeholder. *)
  text_eb_rewrite_apply_cont :
    forall (uacc : SimplifyPort.decl.Upwards_acc.t)
      (rw : SimplifyPort.decl.Apply_cont_rewrite.t)
      (id : SimplifyPort.decl.Apply_cont_rewrite_id.t)
      (ac : SimplifyPort.decl.Apply_cont_expr.t),
      runs_as_text
        (SimplifyPort.decl.Expr_builder.rewrite_apply_cont uacc rw id ac)
        rewrite_result_text
        (SimplifyPort.Expr_builder.rewrite_apply_cont uacc rw id ac);
  (* [Apply_cont_rewrite.make_rewrite], for an [Apply_cont], runs as its
     text through the reading of the rewrite. *)
  (* ASSUMED. Text: Apply_cont_rewrite.v (make_rewrite); the original:
     simplify/apply_cont_rewrite.ml 155 to 240. MAY FAIL IF the reading of
     the declared rewrite as the text's record is not the compiler's
     value field for field, or if the text no longer follows the
     original. Tested: as the field before, with the reading of a
     rewrite the identity of the representation, on 1260 inputs (120
     rewrites, 3 ids, lists of arguments): all agree, in 720 of them
     where neither returns. A control (the text on another list of
     arguments) differs in 336 of 432. *)
  text_acr_make_rewrite :
    forall (rw : SimplifyPort.decl.Apply_cont_rewrite.t)
      (mw : SimplifyPort.decl.Target_system.Machine_width.t)
      (id : SimplifyPort.decl.Apply_cont_rewrite_id.t)
      (args : list SimplifyPort.decl.Simple.t),
      runs_as_text
        (SimplifyPort.decl.Apply_cont_rewrite.make_rewrite rw mw
           SimplifyPort.decl.Apply_cont_rewrite.Apply_cont id args)
        (fun r => r)
        (SimplifyPort.Apply_cont_rewrite.make_rewrite (acr_text W rw) mw
           SimplifyPort.Apply_cont_rewrite.Apply_cont id args);
  (* [find] of a map of uses returns nothing where the map holds
     nothing. *)
  (* ASSUMED. Read: stdlib/map.ml (find: it raises [Not_found]).
     Tested, with [rid_find] read as [find_opt] (4 maps, 3 ids): 6
     cases hold, none fails. *)
  rid_find_none :
    forall (A : Type) (m : SimplifyPort.decl.Apply_cont_rewrite_id.Map.t A)
      (id : SimplifyPort.decl.Apply_cont_rewrite_id.t),
      rid_find W A m id = None ->
      if_returns (SimplifyPort.decl.Apply_cont_rewrite_id.Map.find id m)
        (fun _ => False);
  (* [find] answers what the map holds. *)
  (* ASSUMED. Read: stdlib/map.ml (find). Tested: as the field before,
     6 cases hold, none fails. *)
  rid_find_some :
    forall (A : Type) (m : SimplifyPort.decl.Apply_cont_rewrite_id.Map.t A)
      (id : SimplifyPort.decl.Apply_cont_rewrite_id.t) (a : A),
      rid_find W A m id = Some a ->
      if_returns (SimplifyPort.decl.Apply_cont_rewrite_id.Map.find id m)
        (fun b => b = a);
  (* [List.fold_left2] of two empty lists is the start. *)
  (* ASSUMED. Read: stdlib/list.ml (fold_left2). Tested (3 functions,
     one of which raises if it is called; 4 starts): 12 cases hold,
     none fails. *)
  list_fold_left2_nil :
    forall (Acc A B : Type) (f : Acc -> A -> B -> M Acc) (a : Acc),
      if_returns (SimplifyPort.decl.List.fold_left2 f a [] [])
        (fun b => b = a);
  (* [List.rev] of the empty list is the empty list. *)
  (* ASSUMED. Read: stdlib/list.ml (rev). Tested (at three types): 3
     cases hold, none fails. *)
  list_rev_nil :
    forall A : Type,
      if_returns (SimplifyPort.decl.List.rev (@nil A)) (fun l => l = []);
  (* [List.rev_append] of the empty list and [l] is [l]. *)
  (* ASSUMED. Read: stdlib/list.ml (rev_append). Tested (5 lists): 5
     cases hold, none fails. *)
  list_rev_append_nil :
    forall (A : Type) (l : list A),
      if_returns (SimplifyPort.decl.List.rev_append [] l)
        (fun l' => l' = l);
  (* The getter of the arguments of [Flambda.Import.Apply_cont] answers
     the part. *)
  (* ASSUMED. Read: terms/apply_cont_expr.ml (args). NOT RUN: under
     the reading of the test (the compiler's own getter) it holds by
     that reading, and a run says nothing of it. *)
  ac_import_args :
    forall ac : SimplifyPort.decl.Apply_cont_expr.t,
      runs_as_text (SimplifyPort.decl.Flambda.Import_.Apply_cont.args ac)
        (fun a => a) (ret (snd (fst (ac_parts X ac))));
  (* [update_args] of [Flambda.Import.Apply_cont] changes the arguments
     only. *)
  (* ASSUMED. Read: terms/apply_cont_expr.ml (update_args). Tested,
     with the parts read by the compiler's getters (32 applications, 4
     lists): 128 cases hold, none fails; each call returns. *)
  ac_import_update_args :
    forall (ac : SimplifyPort.decl.Apply_cont_expr.t)
      (args : list SimplifyPort.decl.Simple.t),
      if_returns
        (SimplifyPort.decl.Flambda.Import_.Apply_cont.update_args ac args)
        (fun ac' =>
           ac_parts X ac'
           = (fst (fst (ac_parts X ac)), args, snd (ac_parts X ac)));
  (* [with_continuation_and_args] of [Flambda.Import.Apply_cont] changes
     the continuation and the arguments only. *)
  (* ASSUMED. Read: terms/apply_cont_expr.ml
     (with_continuation_and_args). Tested, as the field before (32
     applications, 3 continuations, 4 lists): 384 cases hold, none
     fails; each call returns. *)
  ac_import_with_continuation_and_args :
    forall (ac : SimplifyPort.decl.Apply_cont_expr.t)
      (k : SimplifyPort.decl.Continuation.t)
      (args : list SimplifyPort.decl.Simple.t),
      if_returns
        (SimplifyPort.decl.Flambda.Import_.Apply_cont
           .with_continuation_and_args ac k args)
        (fun ac' => ac_parts X ac' = (k, args, snd (ac_parts X ac)));
  (* [Continuation_shortcut.apply] of a shortcut that reads, with
     distinct parameters, to arguments that read: the continuation of
     the target, and its arguments with each parameter replaced by the
     argument for it (FlambdaForwardSpec.subst_simple). *)
  (* ASSUMED. Read: simplify/continuation_shortcut.ml 36 to 57 (apply:
     a map from the parameters to the arguments, applied to each
     argument of the target with its coercion); text:
     Continuation_shortcut.v (apply). MAY FAIL IF the reading admits a
     simple with a coercion that is not the identity, or if the reading
     of the parameters is not that of the variables of the arguments.
     The field is safe only as long as the reading refuses such a
     simple, as the intended reading does; an arbitrary [R] need not.
     Where the target's argument is a parameter with a coercion, the
     compiler's [apply] puts the argument given WITH that coercion
     applied. A test outside this tree made a suite of 9 cases, EIGHT
     with a coercion that is not the identity (made with
     [Coercion.change_depth]) and ONE control without: under the
     reading of the tests, which refuses such a simple, a premise is
     false in each of the 8 with a coercion and the field claims
     nothing there, and the control without a coercion holds; under a
     reading that read a simple with a coercion as itself, the
     conclusion would fail in 6 of the 9.
     Tested, without coercions: a test outside this tree ran
     [Continuation_shortcut.apply] on 288 cases (4 lists of distinct
     parameters, 2 continuations, 6 lists of arguments of the target,
     6 lists of arguments given): 288 hold, none fails; it returns in
     72 of them (in the others the numbers of parameters and of
     arguments differ). A control (the arguments given, reversed)
     fails in 32. NOT TESTED: the model's reading of a simple (the
     test writes the substitution again on the compiler's simples). *)
  cs_apply :
    forall (sc : SimplifyPort.decl.Continuation_shortcut.t)
      (params : list FlambdaModel.variable)
      (target : FlambdaModel.apply_cont)
      (sargs : list SimplifyPort.decl.Simple.t)
      (sargs_m : list FlambdaModel.simple),
      shortcut_reads R X W sc params target ->
      NoDup params ->
      Forall2 (simple_reads R) sargs sargs_m ->
      if_returns (SimplifyPort.decl.Continuation_shortcut.apply sc sargs)
        (fun p =>
           cont_of X (fst p) = FlambdaModel.ac_continuation target
           /\ Forall2 (simple_reads R) (snd p)
                (map (FlambdaForwardSpec.subst_simple params sargs_m)
                   (FlambdaModel.ac_args target)))
}.
