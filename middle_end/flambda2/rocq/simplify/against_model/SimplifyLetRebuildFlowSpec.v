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


(* This file strengthens [rebuild_let_one_binding_statement] of
   SimplifyLetRebuildSpec.v, about [rebuild_let] at a [Let] of one variable.
   For a run of [rebuild_let] that returns, that statement gives a run of
   [after_rebuild] with the same answer and final state, on an accumulator
   [uacc']. The statement here, [rebuild_let_one_binding_flow_statement],
   adds that the records ([ua_text]) of [uacc'] and of the accumulator [uacc]
   given to [rebuild_let] have the same field [UAt.flow_result]. The
   condition [up_post] of the way up of the induction over a term
   (SimplifyExprInductionSpec.v) has a like equation. README.md explains the
   terms contract, the way up and the induction over a term.

   The premises are those of [rebuild_let_one_binding_statement], including
   its contracts. The proof is in SimplifyLetRebuildFlowProofs.v. This file
   follows no file of the compiler. *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2 Require Import FlambdaTermLanguage.
From OxCamlFlambda2 Require FlambdaBindersSpec FlambdaHeapSpec.
From Simplify Require Import Port_monad Kit_laws.
Require Simplify.Simplify_let_expr Simplify.Expr_builder
  Simplify.env.Upwards_acc.
From Simplify.decl Require Bound_pattern Bound_var Debuginfo
  Downwards_acc Downwards_env Flambda Flambda_primitive Flow_types
  Lifted_constant Lifted_constant_state List Name_mode Name_occurrences
  Named_rewrite_id Rebuilt_expr Simplified_expr Simplified_named
  Simplify_common Simplify_let_expr Target_system Upwards_acc Variable_.
From SimplifyAgainstModel Require Import SimplifyStatesSpec
  SimplifyReachedSpec SimplifyTextCallsSpec SimplifyResultBindsSpec
  SimplifyExprInlineContractsSpec SimplifyLetRebuildSpec.
Import ListNotations.

Definition rebuild_let_one_binding_flow_statement : Prop :=
  forall (starts : run_start -> Prop) (R : readings) (X : expr_readings)
    (U : up_readings) (I : inline_readings),
    let_rebuild_claims R X U I -> inline_texts X -> inline_terms R X U I ->
    forall (sde : SEd.simplified_defining_expr)
      (xb : Simplify.decl.Bound_var.t)
      (sn : Simplify.decl.Simplified_named.t)
      (original : option Simplify.decl.Flambda.Import_.Named.t)
      (x : variable) (d' : FlambdaTermLanguage.named)
      (re_b : Simplify.decl.Rebuilt_expr.t)
      (e_b : FlambdaTermLanguage.expr) (uacc : Simplify.decl.Upwards_acc.t)
      (after_rebuild : Simplify.decl.Simplify_common.after_rebuild)
      (n : nat) (s : ocaml_state)
      (out : Simplify.decl.Rebuilt_expr.t
             * Simplify.decl.Upwards_acc.t)
      (s' : ocaml_state),
      SimplifyStatesSpec.ok (record_states starts) s ->
      held (record_states starts) s (sde, re_b, uacc) ->
      (* CR-someday mshinwell: This premise leaves out a simplified [Let] whose
         bindings to place are not one [Keep_binding] of a [Singleton]
         pattern. *)
      SEd.bindings_to_place sde
      = [SNd.Keep_binding (BPd.Singleton xb) sn original] ->
      (* CR-someday mshinwell: This premise leaves out a defining expression
         from which constants are lifted. *)
      SEd.lifted_constants_from_defining_expr sde = LCSd.empty ->
      var_of I (bv_var I xb) = Some x ->
      (* CR-someday mshinwell: This premise leaves out a bound variable whose
         name mode is not normal. *)
      bv_mode I xb = Simplify.decl.Name_mode.normal ->
      result_term_reads R (SNd.named sn) d' ->
      names_read U (SNd.free_names sn)
        (FlambdaBindersSpec.free_variables_of_named d') ->
      acc_text_ok X uacc ->
      (* CR-someday mshinwell: This premise leaves out runs in which the flag
         of phantom lets is set. *)
      if_returns (UAt.generate_phantom_lets (ua_text X uacc))
        (fun b => b = false) ->
      (* CR-someday mshinwell: This premise leaves out runs in which terms are
         not rebuilt ([art_rebuilds]). *)
      if_returns (UAt.are_rebuilding_terms (ua_text X uacc)) (art_rebuilds I) ->
      (* CR-someday mshinwell: This premise leaves out a variable whose
         greatest name mode among the names of the accumulator is neither
         absent nor normal. *)
      if_returns
        (Simplify.decl.Name_occurrences.greatest_name_mode_var
           (UAt.name_occurrences (ua_text X uacc)) (bv_var I xb))
        (fun m =>
           m = Simplify.decl.Name_mode.Or_absent.Absent
           \/ m = Simplify.decl.Name_mode.Or_absent.Present
                    Simplify.decl.Name_mode.normal) ->
      rebuilt_reads X re_b e_b ->
      run
        (Simplify.decl.Simplify_let_expr.rebuild_let (sde, re_b) uacc
           after_rebuild)
        n s
      = Returned out s' ->
      exists (s1 : ocaml_state) (re : Simplify.decl.Rebuilt_expr.t)
        (uacc' : Simplify.decl.Upwards_acc.t),
        SimplifyStatesSpec.ok (record_states starts) s1
        /\ SimplifyStatesSpec.stays (record_states starts) s s1
        /\ held (record_states starts) s1 (re, uacc')
        /\ ue_of X uacc' = ue_of X uacc
        /\ UAt.creation_dacc (ua_text X uacc')
           = UAt.creation_dacc (ua_text X uacc)
        /\ UAt.flow_result (ua_text X uacc') = UAt.flow_result (ua_text X uacc)
        /\ acc_text_ok X uacc'
        /\ ((rebuilt_reads X re (Let x (var_kind I (bv_var I xb)) d' e_b)
             /\ forall y : variable,
                  In y (acc_names X U uacc')
                  <-> (In y (acc_names X U uacc) /\ y <> x)
                      \/ In y (FlambdaBindersSpec.free_variables_of_named d'))
            \/ (rebuilt_reads X re e_b
                /\ FlambdaHeapLawsSpec.named_changes_heap d' = false
                /\ ~ In x (acc_names X U uacc)
                /\ forall y : variable,
                     In y (acc_names X U uacc') <-> In y (acc_names X U uacc)))
        /\ run (after_rebuild re uacc') n s1 = Returned out s'.
