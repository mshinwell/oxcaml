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


(* THE WALK OF [rebuild_let] AT ONE BINDING, WITH THE FLOW RESULT: the
   statement [rebuild_let_one_binding_statement] of
   SimplifyLetRebuildSpec.v (landed), with one more thing said
   of the accumulator handed on: its text has the flow result of the
   text of the accumulator given ([UAt.flow_result]). The way up of the
   induction keeps it (SimplifyExprInductionSpec.v,
   [up_post]). Same premises: the claims of that file. Statement only;
   the proof is in SimplifyLetRebuildFlowProofs.v.

   This file follows no file of the compiler. *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2 Require Import FlambdaModel.
From OxCamlFlambda2 Require FlambdaBindersSpec FlambdaHeapSpec.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Simplify_let_expr SimplifyPort.Expr_builder
  SimplifyPort.env.Upwards_acc.
From SimplifyPort.decl Require Bound_pattern Bound_var Debuginfo
  Downwards_acc Downwards_env Flambda Flambda_primitive Flow_types
  Lifted_constant Lifted_constant_state List Name_mode Name_occurrences
  Named_rewrite_id Rebuilt_expr Simplified_expr Simplified_named
  Simplify_common Simplify_let_expr Target_system Upwards_acc Variable_.
From SimplifyPortAgainstModel Require Import SimplifyStatesSpec
  SimplifyReachedSpec SimplifyTextCallsSpec SimplifyResultBindsSpec
  SimplifyExprInlineContractsSpec SimplifyLetRebuildSpec.
Import ListNotations.

Definition rebuild_let_one_binding_flow_statement : Prop :=
  forall (starts : run_start -> Prop) (R : readings) (X : expr_readings)
    (U : up_readings) (I : inline_readings),
    let_rebuild_claims R X U I -> inline_texts X -> inline_terms R X U I ->
    forall (sde : SEd.simplified_defining_expr)
      (xb : SimplifyPort.decl.Bound_var.t)
      (sn : SimplifyPort.decl.Simplified_named.t)
      (original : option SimplifyPort.decl.Flambda.Import_.Named.t)
      (x : variable) (d' : FlambdaModel.named)
      (re_b : SimplifyPort.decl.Rebuilt_expr.t)
      (e_b : FlambdaModel.expr) (uacc : SimplifyPort.decl.Upwards_acc.t)
      (after_rebuild : SimplifyPort.decl.Simplify_common.after_rebuild)
      (n : nat) (s : ocaml_state)
      (out : SimplifyPort.decl.Rebuilt_expr.t
             * SimplifyPort.decl.Upwards_acc.t)
      (s' : ocaml_state),
      SimplifyStatesSpec.ok (record_states starts) s ->
      held (record_states starts) s (sde, re_b, uacc) ->
      SEd.bindings_to_place sde
      = [SNd.Keep_binding (BPd.Singleton xb) sn original] ->
      SEd.lifted_constants_from_defining_expr sde = LCSd.empty ->
      var_of I (bv_var I xb) = Some x ->
      bv_mode I xb = SimplifyPort.decl.Name_mode.normal ->
      result_term_reads R (SNd.named sn) d' ->
      names_read U (SNd.free_names sn)
        (FlambdaBindersSpec.free_variables_of_named d') ->
      acc_text_ok X uacc ->
      if_returns (UAt.generate_phantom_lets (ua_text X uacc))
        (fun b => b = false) ->
      if_returns (UAt.are_rebuilding_terms (ua_text X uacc)) (art_rebuilds I) ->
      if_returns
        (SimplifyPort.decl.Name_occurrences.greatest_name_mode_var
           (UAt.name_occurrences (ua_text X uacc)) (bv_var I xb))
        (fun m =>
           m = SimplifyPort.decl.Name_mode.Or_absent.Absent
           \/ m = SimplifyPort.decl.Name_mode.Or_absent.Present
                    SimplifyPort.decl.Name_mode.normal) ->
      rebuilt_reads X re_b e_b ->
      run
        (SimplifyPort.decl.Simplify_let_expr.rebuild_let (sde, re_b) uacc
           after_rebuild)
        n s
      = Returned out s' ->
      exists (s1 : ocaml_state) (re : SimplifyPort.decl.Rebuilt_expr.t)
        (uacc' : SimplifyPort.decl.Upwards_acc.t),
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
