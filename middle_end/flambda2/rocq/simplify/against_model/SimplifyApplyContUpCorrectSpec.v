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


(* This file states the way up of an [Apply_cont] in the induction over a term:
   the premise [correct_up_case] at [is_apply_cont], at the choice of
   SimplifyExprCorrectSpec.v and at every choice of the clauses at a direct
   call. The proofs are in SimplifyApplyContUpCorrectProofs.v. README.md
   explains reading, contract, way up, choice, states of record and walk owed.

   At a simplified [Apply_cont], [rebuild_expr] calls the declared
   [Simplify_apply_cont_expr.rebuild_apply_cont] with a continuation that notes
   the removed operations, marks the term cold when [is_cold] holds, and calls
   [after_rebuild]; by [text_up_apply_cont] the declared function runs as its
   text. Given the way up at smaller fuels, [correct_up_case] concludes [up_at]
   (SimplifyExprInductionSpec.v): if [rebuild_expr] returns from a state [s] of
   record with [ok] that satisfies [up_pre], including [asks_up_apply_cont],
   then some state [s1] at or after [s] has [ok], and some rebuilt term and
   accumulator satisfy [up_post] there; given them, [after_rebuild] returns
   from [s1] the same result and final state at the same fuel.

   The theorem assumes the groups of contracts [cmaps], [apply_conts],
   [up_texts], [up_terms], [switches_up], [simplified_eliminator],
   [inline_terms], [inline_texts], [rewrites], [lists_extra],
   [apply_cont_up_texts] below and, at [PRp] and [PRt] of each state,
   [extra_let_texts]. It also assumes the claims [create_simple_is_simple] and
   [simple_equal_is_equality], the law [apply_cont_parts_held] and the walk
   owed [rebuild_apply_cont_text_keeps]. [R], [X], [S], [U], [W] and [I] are
   the same at every state. *)

From Simplify Require Import Port_monad Kit_laws.
From Simplify.decl Require Name.
From OxCamlFlambda2Types Require FlambdaTypeGrammar.
From SimplifyAgainstModel Require SimplifyApplyContSpec
  SimplifySwitchContractsSpec SimplifySwitchUpContractsSpec
  SimplifyExprInlineContractsSpec SimplifyExprUpContractsSpec
  SimplifyExprRewriteContractsSpec FlambdaPortIntArithOtherSideResultSpec.
From Simplify.decl Require Apply_cont_rewrite_id Rebuilt_expr
  Removed_operations Simple Simplified_expr Simplify_apply_cont_expr
  Simplify_common Upwards_acc.
Require Simplify.Simplify_apply_cont_expr.
From SimplifyAgainstModel Require SimplifyApplyContExtraSpec
  SimplifyApplyContExtraLetSpec.
From SimplifyAgainstModel Require Export SimplifyExprCorrectSpec.
From SimplifyAgainstModel Require SimplifyExprGeneralChoiceSpec.
(* ======================================================================== *)
(* The way up                                                               *)
(* ======================================================================== *)

(* The [after_rebuild] that returns the term and the accumulator that it is
   given. *)
Definition rebuilt_pair : Simplify.decl.Simplify_common.after_rebuild :=
  fun re uacc => ret (re, uacc).

(* Two contracts at the way up of an [Apply_cont]. *)
Record apply_cont_up_texts (X : expr_readings) : Prop := {
  (* [SE.match_simplified_apply_cont_ sac f] runs as [f] on the three parts
     of [sac] that [sac_parts] gives. Evidence: decl/Simplified_expr.v 92 to
     93, where the eliminator stands for the record pattern of the three
     fields, and the type in simplify/simplified_expr.ml. *)
  sac_parts_eliminated :
    forall (A : Type)
      (sac : Simplify.decl.Simplified_expr.simplified_apply_cont_)
      (f : Simplify.decl.Flambda.Import_.Apply_cont.t ->
           list Simplify.decl.Simple.t ->
           Simplify.decl.Apply_cont_rewrite_id.t -> M A)
      (n : nat) (s : ocaml_state),
      Simplify.Port_monad.run
        (Simplify.decl.Simplified_expr.match_simplified_apply_cont_ sac
           f) n s
      = Simplify.Port_monad.run
          (let '(ac, args, id) := sac_parts X sac in f ac args id) n s;
  (* The declared [rebuild_apply_cont] runs as its text, for every
     [after_rebuild]. Text: Simplify_apply_cont_expr.v 110 to 240; the
     original: simplify/simplify_apply_cont_expr.ml 72 to 174. *)
  text_up_apply_cont :
    forall (args : list Simplify.decl.Simple.t)
      (id : Simplify.decl.Apply_cont_rewrite_id.t)
      (ac : Simplify.decl.Apply_cont_expr.t)
      (uacc : Simplify.decl.Upwards_acc.t)
      (after_rebuild : Simplify.decl.Simplify_common.after_rebuild),
      runs_as_text
        (Simplify.decl.Simplify_apply_cont_expr.rebuild_apply_cont args
           id ac uacc after_rebuild)
        (fun p => p)
        (Simplify.Simplify_apply_cont_expr.rebuild_apply_cont args id
           ac uacc after_rebuild)
}.

(* A law of the states: at a state with [ok], if [se_parts] gives a held
   simplified expression the terminator [Simplified_apply_cont sac] and the
   removed operations [removed], and [sac_parts] gives [sac] the parts [ac],
   [args] and [id], then the triple ([args], [id], [ac]) and [removed] are
   held. *)
Definition apply_cont_parts_held (St : states) (X : expr_readings) : Prop :=
  forall (s : ocaml_state) (se : Simplify.decl.Simplified_expr.t)
    (lets : Simplify.decl.Simplified_expr.simplified_lets_and_let_conts_)
    (sac : Simplify.decl.Simplified_expr.simplified_apply_cont_)
    (removed : Simplify.decl.Removed_operations.t) (is_cold : bool)
    (ac : Simplify.decl.Apply_cont_expr.t)
    (args : list Simplify.decl.Simple.t)
    (id : Simplify.decl.Apply_cont_rewrite_id.t),
    ok St s -> held St s se ->
    se_parts X se
    = (lets, Simplify.decl.Simplified_expr.Simplified_apply_cont sac,
       removed, is_cold) ->
    sac_parts X sac = (ac, args, id) ->
    held St s (args, id, ac) /\ held St s removed.

(* The walk owed: from a state of record with [ok] that holds the inputs, if
   the text of [rebuild_apply_cont] with [rebuilt_pair] returns, the state
   after has [ok], holds the answer and what the state before held ([grows]),
   and comes after it. *)
Definition rebuild_apply_cont_text_keeps (starts : run_start -> Prop)
    : Prop :=
  forall (args : list Simplify.decl.Simple.t)
    (id : Simplify.decl.Apply_cont_rewrite_id.t)
    (ac : Simplify.decl.Apply_cont_expr.t)
    (uacc : Simplify.decl.Upwards_acc.t) (n : nat) (s : ocaml_state),
    ok (record_states starts) s ->
    held (record_states starts) s (args, id, ac, uacc) ->
    wp (Simplify.Simplify_apply_cont_expr.rebuild_apply_cont args id ac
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
    (Ps : ocaml_state -> SimplifyExprExtraUseReadingsSpec.extra_use_readings)
    (PRp : ocaml_state -> Simplify.decl.Flambda_primitive.t ->
           FlambdaTermLanguage.named -> Prop)
    (PRt : ocaml_state -> Simplify.decl.Flambda.Named.t ->
           FlambdaTermLanguage.named -> Prop)
    (good : good_type),
    cmaps X -> apply_conts X -> SimplifyExprUpContractsSpec.up_texts X ->
    SimplifyExprUpContractsSpec.up_terms R X U ->
    SimplifySwitchUpContractsSpec.switches_up R X S U SU ->
    simplified_eliminator X ->
    SimplifyExprInlineContractsSpec.inline_terms R X U I ->
    SimplifyExprInlineContractsSpec.inline_texts X ->
    FlambdaPortIntArithOtherSideResultSpec.create_simple_is_simple ->
    SimplifyExprInlineContractsSpec.simple_equal_is_equality R ->
    SimplifyExprRewriteContractsSpec.rewrites R X W ->
    SimplifyApplyContExtraSpec.lists_extra ->
    (forall s : ocaml_state,
       SimplifyApplyContExtraLetSpec.extra_let_texts X U I (PRp s) (PRt s)) ->
    apply_cont_up_texts X ->
    apply_cont_parts_held (record_states starts) X ->
    rebuild_apply_cont_text_keeps starts ->
    correct_up_case starts (fun _ => R) (fun _ => X) (fun _ => S) Gs
      (fun _ => U) (fun _ => W) (fun _ => I) Iu Ps PRp PRt good is_apply_cont.

(* This is the statement above at every record [D] of clauses at a direct
   call (SimplifyExprGeneralChoiceSpec.v), with the same premises. At
   [D_none], which picks no call, it is the statement above. *)
Definition simplify_apply_cont_up_correct_gen_statement : Prop :=
  forall (D : SimplifyExprGeneralChoiceSpec.direct_clauses)
    (starts : run_start -> Prop) (R : readings) (X : expr_readings)
    (S : switch_readings) (U : up_readings) (W : rewrite_readings)
    (I : inline_readings)
    (SU : SimplifySwitchUpContractsSpec.switch_up_readings)
    (Gs : ocaml_state -> SimplifyLetStaticCaseSpec.static_readings)
    (Iu : ocaml_state -> SimplifyExprInlineUseReadingsSpec.inline_use_readings)
    (Ps : ocaml_state -> SimplifyExprExtraUseReadingsSpec.extra_use_readings)
    (PRp : ocaml_state -> Simplify.decl.Flambda_primitive.t ->
           FlambdaTermLanguage.named -> Prop)
    (PRt : ocaml_state -> Simplify.decl.Flambda.Named.t ->
           FlambdaTermLanguage.named -> Prop)
    (good : good_type),
    cmaps X -> apply_conts X -> SimplifyExprUpContractsSpec.up_texts X ->
    SimplifyExprUpContractsSpec.up_terms R X U ->
    SimplifySwitchUpContractsSpec.switches_up R X S U SU ->
    simplified_eliminator X ->
    SimplifyExprInlineContractsSpec.inline_terms R X U I ->
    SimplifyExprInlineContractsSpec.inline_texts X ->
    FlambdaPortIntArithOtherSideResultSpec.create_simple_is_simple ->
    SimplifyExprInlineContractsSpec.simple_equal_is_equality R ->
    SimplifyExprRewriteContractsSpec.rewrites R X W ->
    SimplifyApplyContExtraSpec.lists_extra ->
    (forall s : ocaml_state,
       SimplifyApplyContExtraLetSpec.extra_let_texts X U I (PRp s) (PRt s)) ->
    apply_cont_up_texts X ->
    apply_cont_parts_held (record_states starts) X ->
    rebuild_apply_cont_text_keeps starts ->
    SimplifyExprGeneralChoiceSpec.correct_up_case_gen D starts (fun _ => R) (fun
      _ => X) (fun _ => S) Gs
      (fun _ => U) (fun _ => W) (fun _ => I) Iu Ps PRp PRt good is_apply_cont.
