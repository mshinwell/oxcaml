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


(* THE WAY UP OF AN [Apply_cont] OF THE INDUCTION OVER A TERM, AT THE
   ONE CHOICE (SimplifyExprCorrectSpec.v): the premise [correct_up_case]
   at [is_apply_cont], AT READINGS OF NO STATE. Statement only; the
   proof is in SimplifyApplyContUpCorrectProofs.v.

   IT ASSUMES [re_create_apply_cont] (what
   [Rebuilt_expr.create_apply_cont] answers reads as the model's
   [Apply_cont]), A FIELD OF THE LANDED GROUP [up_terms], THROUGH THAT
   GROUP. With a [Pop] read with its raise kind ([trap_reads] of
   SimplifyExprReadingsSpec.v), that claim names one term of the model.

   At a simplified [Apply_cont] (its data, [apply_cont_data]), the text of
   [rebuild_expr] takes its parts by the eliminator of a simplified
   [Apply_cont] and calls the declared
   [Simplify_apply_cont_expr.rebuild_apply_cont] with the continuation
   that notes the removed operations, marks the term cold where the
   expression is, and calls [after_rebuild]; the declared function runs
   as its text. What the text hands that continuation is, where
   the continuation stays or is unreachable, what the landed
   [rebuild_apply_cont_up] says, at the answers [after1] that the
   landed [relates_answers] gives of the choice's relation, the
   rebuilding under [after1] being one under the answers given by the
   landed [rebuilt_weaker]; and, where its handler is inlined at this
   use under a rewrite that reads as a mask (the choice's
   [inlined_here]), what the landed [rebuild_ac_dropped_inlined] says,
   at the start of the handler at the kept parameters that the
   choice's relation gives for the use that [inlined_here] links to
   this [Apply_cont], the rebuilding being one under the answers given
   by the landed [relates_dropped_inlined]; and, where the continuation
   stays or is unreachable with a rewrite that reads as a mask, what the
   landed [rebuild_apply_cont_dropping] says, at the answers that the
   landed [relates_dropping] gives, through [rebuilt_weaker]. The proof
   copies the three landed theorems to say also that the two fields
   that the choice's [the_acc_ok] reads are those of the accumulator
   given.
   THE PREMISES: the landed groups ([cmaps], [apply_conts], [up_texts],
   [up_terms], [switches_up] for [UA.notify_removed]),
   [simplified_eliminator], [inline_terms], [rewrites] (for a rewrite
   that reads as a mask), and, for the inlined handler, [inline_texts]
   and [create_simple_is_simple];
   what the run asks is the choice's [asks_up_apply_cont]; and three
   new:
   - [apply_cont_up_texts], TWO CLAIMS ABOUT THE COMPILER: the
     eliminator of a simplified [Apply_cont] runs its function on the
     parts that [sac_parts] reads; the declared [rebuild_apply_cont]
     runs as its text;
   - [apply_cont_parts_held], A LAW OF THE STATES: the parts of a held
     simplified [Apply_cont] and its count of removed operations are
     held;
   - [rebuild_apply_cont_text_keeps], A WALK OWED: the text with the
     [after_rebuild] that answers what it is given ([rebuilt_pair])
     keeps the states of record, WHEN THE LIST OF RECORD HAS THE CALL OF
     THE TEXT THAT TAKES A FUNCTION: [match_exn] at
     [Continuation_callsite_map.find] (Simplify_apply_cont_expr.v 117
     to 125).
   THE RESTRICTION: READINGS OF NO STATE, as of the way down
   (SimplifyApplyContCorrectSpec.v).

   This file follows no file of the compiler. *)

From SimplifyPort Require Import Port_monad Kit_laws.
From SimplifyPort.decl Require Name.
From OxCamlFlambda2Types Require FlambdaTypeGrammar.
From SimplifyPortAgainstModel Require SimplifyApplyContSpec
  SimplifySwitchContractsSpec SimplifySwitchUpContractsSpec
  SimplifyExprInlineContractsSpec SimplifyExprUpContractsSpec
  SimplifyExprRewriteContractsSpec FlambdaPortIntArithOtherSideResultSpec.
From SimplifyPort.decl Require Apply_cont_rewrite_id Rebuilt_expr
  Removed_operations Simple Simplified_expr Simplify_apply_cont_expr
  Simplify_common Upwards_acc.
Require SimplifyPort.Simplify_apply_cont_expr.
From SimplifyPortAgainstModel Require Export SimplifyExprCorrectSpec.
(* ======================================================================== *)
(* The way up                                                               *)
(* ======================================================================== *)

(* The [after_rebuild] that answers what it is given. *)
Definition rebuilt_pair : SimplifyPort.decl.Simplify_common.after_rebuild :=
  fun re uacc => ret (re, uacc).

(* TWO CLAIMS ABOUT THE COMPILER, at the way up of an [Apply_cont]. *)
Record apply_cont_up_texts (X : expr_readings) : Prop := {
  (* [SE.match_simplified_apply_cont_ sac f] runs as [f] on the three
     parts of [sac]. *)
  (* ASSUMED. Read: decl/Simplified_expr.v 92 to 93 (the extraction is
     the record pattern of the three fields) and simplify/
     simplified_expr.ml (the type). FALSE IF [sac_parts] reads the
     parts wrongly. Tested outside this tree, the record of the test
     being kept there with the same claim: 52 inputs built by hand,
     none against it (no file of this tree holds that record or the
     inputs). *)
  sac_parts_eliminated :
    forall (A : Type)
      (sac : SimplifyPort.decl.Simplified_expr.simplified_apply_cont_)
      (f : SimplifyPort.decl.Flambda.Import_.Apply_cont.t ->
           list SimplifyPort.decl.Simple.t ->
           SimplifyPort.decl.Apply_cont_rewrite_id.t -> M A)
      (n : nat) (s : ocaml_state),
      SimplifyPort.Port_monad.run
        (SimplifyPort.decl.Simplified_expr.match_simplified_apply_cont_ sac
           f) n s
      = SimplifyPort.Port_monad.run
          (let '(ac, args, id) := sac_parts X sac in f ac args id) n s;
  (* The declared [rebuild_apply_cont] runs as its text, with every
     [after_rebuild]. *)
  (* ASSUMED. Text: Simplify_apply_cont_expr.v 110 to 240; the original:
     simplify/simplify_apply_cont_expr.ml 72 to 174. Tested outside this
     tree (recorded there with the claim above): 312 inputs built by
     hand, none against it; not an inlined handler, a rewrite with
     extra arguments, a specialised use. TAKEN NOW ALSO WHERE THE
     HANDLER IS INLINED, which that test did not have. *)
  text_up_apply_cont :
    forall (args : list SimplifyPort.decl.Simple.t)
      (id : SimplifyPort.decl.Apply_cont_rewrite_id.t)
      (ac : SimplifyPort.decl.Apply_cont_expr.t)
      (uacc : SimplifyPort.decl.Upwards_acc.t)
      (after_rebuild : SimplifyPort.decl.Simplify_common.after_rebuild),
      runs_as_text
        (SimplifyPort.decl.Simplify_apply_cont_expr.rebuild_apply_cont args
           id ac uacc after_rebuild)
        (fun p => p)
        (SimplifyPort.Simplify_apply_cont_expr.rebuild_apply_cont args id
           ac uacc after_rebuild)
}.

(* THE PARTS OF A HELD SIMPLIFIED [Apply_cont] ARE HELD: its [Apply_cont],
   its arguments, its rewrite id and its count of removed operations. A
   LAW OF THE STATES, ASSUMED. *)
Definition apply_cont_parts_held (St : states) (X : expr_readings) : Prop :=
  forall (s : ocaml_state) (se : SimplifyPort.decl.Simplified_expr.t)
    (lets : SimplifyPort.decl.Simplified_expr.simplified_lets_and_let_conts_)
    (sac : SimplifyPort.decl.Simplified_expr.simplified_apply_cont_)
    (removed : SimplifyPort.decl.Removed_operations.t) (is_cold : bool)
    (ac : SimplifyPort.decl.Apply_cont_expr.t)
    (args : list SimplifyPort.decl.Simple.t)
    (id : SimplifyPort.decl.Apply_cont_rewrite_id.t),
    ok St s -> held St s se ->
    se_parts X se
    = (lets, SimplifyPort.decl.Simplified_expr.Simplified_apply_cont sac,
       removed, is_cold) ->
    sac_parts X sac = (ac, args, id) ->
    held St s (args, id, ac) /\ held St s removed.

(* THE WALK OWED: the text with [rebuilt_pair] keeps the states of record
   (the state after holds what the state of the call held). *)
Definition rebuild_apply_cont_text_keeps (starts : run_start -> Prop)
    : Prop :=
  forall (args : list SimplifyPort.decl.Simple.t)
    (id : SimplifyPort.decl.Apply_cont_rewrite_id.t)
    (ac : SimplifyPort.decl.Apply_cont_expr.t)
    (uacc : SimplifyPort.decl.Upwards_acc.t) (n : nat) (s : ocaml_state),
    ok (record_states starts) s ->
    held (record_states starts) s (args, id, ac, uacc) ->
    wp (SimplifyPort.Simplify_apply_cont_expr.rebuild_apply_cont args id ac
          uacc rebuilt_pair)
      (fun p s1 =>
         ok (record_states starts) s1
         /\ held (record_states starts) s1 p
         /\ grows (record_states starts) s s1
         /\ SimplifyStatesSpec.stays (record_states starts) s s1)
      any_exn n s.

Definition simplify_apply_cont_up_correct_statement : Prop :=
  forall (starts : run_start -> Prop) (R : readings) (X : expr_readings)
    (S : switch_readings) (U : up_readings) (W : rewrite_readings)
    (I : inline_readings)
    (SU : SimplifySwitchUpContractsSpec.switch_up_readings)
    (Gs : ocaml_state -> SimplifyLetStaticCaseSpec.static_readings)
    (Iu : ocaml_state -> SimplifyExprInlineUseReadingsSpec.inline_use_readings)
    (good : good_type),
    cmaps X -> apply_conts X -> SimplifyExprUpContractsSpec.up_texts X ->
    SimplifyExprUpContractsSpec.up_terms R X U ->
    SimplifySwitchUpContractsSpec.switches_up R X S U SU ->
    simplified_eliminator X ->
    SimplifyExprInlineContractsSpec.inline_terms R X U I ->
    SimplifyExprInlineContractsSpec.inline_texts X ->
    FlambdaPortIntArithOtherSideResultSpec.create_simple_is_simple ->
    SimplifyExprRewriteContractsSpec.rewrites R X W ->
    apply_cont_up_texts X ->
    apply_cont_parts_held (record_states starts) X ->
    rebuild_apply_cont_text_keeps starts ->
    correct_up_case starts (fun _ => R) (fun _ => X) (fun _ => S) Gs
      (fun _ => U) (fun _ => W) (fun _ => I) Iu good is_apply_cont.
