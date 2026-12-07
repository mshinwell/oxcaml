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

(* This file states the way up of an [Apply] in the induction over a term
   (SimplifyExprInductionSpec.v), for one class of calls; the proofs are in
   SimplifyApplyUpCorrectProofs.v. README.md explains the terms reading,
   contract, the way up, the induction over a term, the choice and [stays].

   [apply_up_general_statement] gives the premise [up_case .. is_apply] of
   the induction, when the data of an [Apply] implies [apply_kept_data] and
   what it asks on the way up implies [asks_up_apply]
   (SimplifyApplyClausesSpec.v). [apply_up_at_statement] gives the same for
   the [Apply]s whose call satisfies [Q], from those two premises at such
   calls only, and [simplify_apply_up_correct_statement] gives the premise
   [correct_up_case .. is_apply] at the choice (SimplifyExprCorrectSpec.v).

   The class is [asks_up_apply]: the simplified expression is a call with
   nothing around it and a use [id] of its return continuation; a
   continuation whose reading is the model's return continuation satisfies
   [return_stays], and its use [id] is specialised to no continuation; a
   continuation whose reading is the model's exception continuation stays;
   and the accumulator rebuilds terms ([rebuilds_terms]). A continuation
   satisfies [return_stays] when it stays, or when it meets the conditions
   of [stays] except that it has a rewrite under which every original
   parameter is used and every extra one unused ([stays_unchanged]).

   The statements assume the unproved claims of [apply_up_claims] and the
   group [simplified_eliminator] (SimplifyExprFormsSpec.v). *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2 Require FlambdaTermLanguage FlambdaBindersSpec.
From OxCamlFlambda2Types Require FlambdaTypingEnv.
From Simplify Require Import Port_monad Kit_laws.
Require Simplify.Simplify_apply_expr Simplify.Simplify_expr.
Require Simplify.env.Upwards_acc.
From Simplify.decl Require Continuation Simplified_expr
  Simplify_apply_expr Simplify_common Expr_builder Upwards_acc
  Rebuilt_expr Removed_operations Apply_cont_rewrite_id Flambda_arity
  Cost_metrics.
From SimplifyAgainstModel Require FlambdaModelCallsSpec
  SimplifyExprUpReadingsSpec SimplifyExprUpRelationSpec
  SimplifyExprRewriteUnchangedSpec SimplifySwitchUpSpec.
From SimplifyAgainstModel Require Export SimplifyApplyClausesSpec.
From SimplifyAgainstModel Require SimplifyExprCorrectSpec.

Local Abbreviation Kc := Simplify.decl.Continuation.t.
Local Abbreviation UAt := Simplify.decl.Upwards_acc.t.
Local Abbreviation REt := Simplify.decl.Rebuilt_expr.t.
Local Abbreviation TEm := FlambdaTypingEnv.Typing_env.t.

(* ======================================================================== *)
(* 1. The claims                                                            *)
(* ======================================================================== *)

(* The lifted constants and the flow result of the text of [uacc'] are
   those of [uacc]: the two fields that [the_acc_ok] of the choice looks
   at. *)
Definition acc_same (X : expr_readings) (uacc uacc' : UAt) : Prop :=
  Simplify.env.Upwards_acc.lifted_constants (ua_text X uacc')
  = Simplify.env.Upwards_acc.lifted_constants (ua_text X uacc)
  /\ Simplify.env.Upwards_acc.flow_result (ua_text X uacc')
     = Simplify.env.Upwards_acc.flow_result (ua_text X uacc).

(* The claims on the declared calls that [rebuild_expr] makes at a
   simplified call with nothing around it, through [SE.match_t],
   [rebuild_terminator] and the text of [rebuild_apply], and one law of the
   states. *)
Record apply_up_claims (St : states) (R : readings) (X : expr_readings)
    (U : up_readings) (W : rewrite_readings) : Prop := {
  (* The declared [rebuild_apply] runs as its text. Evidence:
     decl/Simplify_apply_expr.v declares the function of
     Simplify_apply_expr.v lines 304 to 333, which follows
     simplify/simplify_apply_expr.ml lines 199 to 222. *)
  au_text_rebuild_apply :
    forall (sa : Simplify.decl.Simplified_expr.simplified_apply_)
      (uacc : UAt)
      (after_rebuild : Simplify.decl.Simplify_common.after_rebuild),
      runs_as_text
        (Simplify.decl.Simplify_apply_expr.rebuild_apply sa uacc
           after_rebuild)
        (fun p => p)
        (Simplify.Simplify_apply_expr.rebuild_apply sa uacc
           after_rebuild);
  (* This is a law of the states, of the form of [switch_parts_held]: a
     state with [ok] that holds a simplified expression whose terminator is
     a call, with any [Let]s and [Let_cont]s around it, holds the four
     fields of the call that the text uses and the removed operations. *)
  au_parts_held :
    forall (s : ocaml_state) (se : Simplify.decl.Simplified_expr.t)
      (lets :
         Simplify.decl.Simplified_expr.simplified_lets_and_let_conts_)
      (sa : Simplify.decl.Simplified_expr.simplified_apply_)
      (removed : Simplify.decl.Removed_operations.t) (is_cold : bool),
      ok St s -> held St s se ->
      se_parts X se
      = (lets, Simplify.decl.Simplified_expr.Simplified_apply sa,
         removed, is_cold) ->
      held St s
        (Simplify.decl.Simplified_expr.apply sa,
         Simplify.decl.Simplified_expr.use_id sa,
         Simplify.decl.Simplified_expr.exn_cont_use_id sa,
         Simplify.decl.Simplified_expr.result_arity sa)
      /\ held St s removed;
  (* Suppose that the call has the reading [ap_m] at a state [s0], that the
     state of the call comes after [s0], and that a continuation whose
     reading is the exception continuation of [ap_m] has no rewrite in
     [uacc]. Then, from a state with [ok] that holds its inputs, if
     [update_exn_continuation_extra_args] returns, it answers the call
     given. Evidence: simplify/simplify_common.ml
     (update_exn_continuation_extra_args looks up [find_apply_cont_rewrite]
     of the handler; [None] answers the call). *)
  au_update_exn :
    forall (uacc : UAt) (id : Simplify.decl.Apply_cont_rewrite_id.t)
      (apply : Simplify.decl.Apply_expr.t),
      if_returns_ok St (uacc, id, apply)
        (Simplify.decl.Simplify_common.update_exn_continuation_extra_args
           uacc id apply)
        (fun s r _ =>
           forall (s0 : ocaml_state) (ap_m : FlambdaApplyExpr.apply_expr)
             (h : Kc),
             SimplifyStatesSpec.stays St s0 s ->
             call_reads St (fun _ => R) (fun _ => X) s0 apply ap_m ->
             cont_of X h = FlambdaApplyExpr.ap_exn_continuation ap_m ->
             SimplifyExprUpReadingsSpec.rewrite_of X uacc h = None ->
             r = apply);
  (* Suppose that the call has the reading [ap_m] at a state [s0], that the
     state of the call comes after [s0], and that the continuations and the
     accumulator are as the class of the head comment asks. Then, from a
     state with [ok] that holds its inputs, if [EB.rewrite_fixed_arity_apply]
     at the use [id] returns, the term answered has the reading [Apply ap_m].
     The accumulator answered keeps the upwards environment, the creation
     accumulator and the two fields of [acc_same] of [uacc], and its free
     names are those of [uacc] with the free variables of the call.
     Evidence: simplify/expr_builder.ml lines 775 to 800
     (rewrite_fixed_arity_apply) and 621 to 741
     (rewrite_fixed_arity_continuation0: with no rewrite and no
     specialisation it answers [This_continuation] of the alias, and with no
     shortcut there is no alias; for a rewrite under which every original
     parameter is used and every extra one unused, it does the same after a
     check of the arity); [apply_exn_continuation_aliases] (with
     no shortcut it answers the continuation); [make_apply]
     ([UA.add_free_names] of [Apply.free_names], [UA.notify_added],
     [RE.create_apply]). *)
  au_rewrite_apply :
    forall (uacc : UAt) (id : Simplify.decl.Apply_cont_rewrite_id.t)
      (is_cold : bool) (arity : Simplify.decl.Flambda_arity.t_Unarized)
      (apply : Simplify.decl.Apply_expr.t),
      if_returns_ok St (uacc, Some id, is_cold, arity, apply)
        (Simplify.decl.Expr_builder.rewrite_fixed_arity_apply uacc
           (Some id) is_cold arity apply)
        (fun s r _ =>
           forall (s0 : ocaml_state) (ap_m : FlambdaApplyExpr.apply_expr)
             (k h : Kc),
             SimplifyStatesSpec.stays St s0 s ->
             call_reads St (fun _ => R) (fun _ => X) s0 apply ap_m ->
             cont_of X k = FlambdaApplyExpr.ap_continuation ap_m ->
             return_stays X W uacc k ->
             SimplifyExprUpReadingsSpec.specialised_to X U uacc k id = None ->
             cont_of X h = FlambdaApplyExpr.ap_exn_continuation ap_m ->
             SimplifyExprUpReadingsSpec.stays X uacc h ->
             SimplifySwitchUpSpec.rebuilds_terms X uacc ->
             SimplifyExprUpReadingsSpec.rebuilt_reads X (snd r)
               (FlambdaTermLanguage.Apply ap_m)
             /\ Simplify.env.Upwards_acc.uenv (ua_text X (fst r))
                = Simplify.env.Upwards_acc.uenv (ua_text X uacc)
             /\ Simplify.env.Upwards_acc.creation_dacc
                  (ua_text X (fst r))
                = Simplify.env.Upwards_acc.creation_dacc
                    (ua_text X uacc)
             /\ acc_same X uacc (fst r)
             /\ forall names : list FlambdaIdentifiers.variable,
                  SimplifyExprUpReadingsSpec.uacc_names X U uacc names ->
                  SimplifyExprUpReadingsSpec.uacc_names X U (fst r)
                    (names
                     ++ FlambdaBindersSpec.free_variables_of_expr
                          (FlambdaTermLanguage.Apply ap_m)));
  (* Where [UA.notify_removed] returns, it changes only the cost metrics of
     the accumulator. Evidence: simplify/env/upwards_acc.ml
     (notify_removed). *)
  au_notify_removed :
    forall (op : Simplify.decl.Removed_operations.t) (uacc : UAt),
      if_returns (Simplify.decl.Upwards_acc.notify_removed op uacc)
        (fun uacc1 =>
           exists cm : Simplify.decl.Cost_metrics.t,
             ua_text X uacc1
             = Simplify.env.Upwards_acc.update_cost_metrics
                 (ua_text X uacc) cm);
  (* [RE.mark_as_cold] keeps the reading of a rebuilt term; the claim has
     the form of [re_mark_as_cold] (SimplifyExprInlineContractsSpec.v).
     Evidence: simplify/rebuilt_expr.ml (mark_as_cold). *)
  au_mark_as_cold :
    forall (re : REt) (e : FlambdaTermLanguage.expr),
      SimplifyExprUpReadingsSpec.rebuilt_reads X re e ->
      if_returns (Simplify.decl.Rebuilt_expr.mark_as_cold re)
        (fun re' => SimplifyExprUpReadingsSpec.rebuilt_reads X re' e)
}.

(* ======================================================================== *)
(* 2. The statement                                                         *)
(* ======================================================================== *)

(* This statement gives the way up of an [Apply] of the class. Besides the
   claims, it assumes of the parameters of the induction that the data of an
   [Apply] implies [apply_kept_data], that what it asks on the way up
   implies [asks_up_apply], that each answer of [answers_of] satisfies
   [uacc_relates_unchanged] for some [handler_of], and that [acc_ok]
   depends on no state and only on the two fields of [acc_same]. *)
Definition apply_up_general_statement : Prop :=
  forall (starts : run_start -> Prop) (R : readings) (X : expr_readings)
    (S : switch_readings) (Wks : ocaml_state -> in_work) (U : up_readings)
    (W : rewrite_readings) (I : inline_readings) (good : good_type)
    (covered : FlambdaTermLanguage.expr -> Prop)
    (uses_of :
       ocaml_state -> DA.t -> Kc -> uses_type -> Prop)
    (kept : ocaml_state -> DA.t -> ocaml_state -> DA.t -> Prop)
    (reads :
       ocaml_state -> Simplify.decl.Flambda.Expr.t ->
       FlambdaTermLanguage.expr -> Prop)
    (asks :
       ocaml_state -> DA.t -> TEm -> (Kc -> FlambdaTermLanguage.handler_metadata) ->
       Simplify.decl.Flambda.Expr.t -> FlambdaTermLanguage.expr -> Prop)
    (answers_of : answers_of_type)
    (answers_ok :
       FlambdaTermLanguage.expr -> FlambdaModelExitsSpec.answers -> Prop)
    (asks_up :
       ocaml_state -> UAt -> TEm -> Simplify.decl.Simplified_expr.t ->
       FlambdaTermLanguage.expr -> Prop)
    (acc_ok : ocaml_state -> UAt -> Prop),
    apply_up_claims (record_states starts) R X U W ->
    SimplifyExprFormsSpec.simplified_eliminator X ->
    (forall s tenv ap_m se,
       apply_data (Wks s) tenv ap_m se ->
       apply_kept_data (record_states starts) (fun _ => R) (fun _ => X) good
         s tenv ap_m se) ->
    (forall s uacc tenv se ap_m,
       asks_up s uacc tenv se (FlambdaTermLanguage.Apply ap_m) ->
       asks_up_apply (fun _ => X) (fun _ => U) (fun _ => W) s uacc se ap_m) ->
    (forall s uacc tenv after,
       answers_of s uacc tenv after ->
       exists handler_of : Kc -> FlambdaTermLanguage.continuation_handler,
         SimplifyExprRewriteUnchangedSpec.uacc_relates_unchanged R X U W I
           handler_of uacc after) ->
    (forall s s' uacc uacc',
       acc_ok s uacc -> acc_same X uacc uacc' -> acc_ok s' uacc') ->
    up_case (record_states starts) (fun _ => R) (fun _ => X) (fun _ => S) Wks
      (fun _ => U) (fun _ => W) (fun _ => I) good covered uses_of kept reads
      asks answers_of answers_ok asks_up acc_ok is_apply.

(* This statement is [apply_up_general_statement] with the premises on the
   data and on what is asked only at the calls of [Q], for the [Apply]s
   whose call satisfies [Q]. *)
Definition apply_up_at_statement : Prop :=
  forall (Q : FlambdaApplyExpr.apply_expr -> Prop)
    (starts : run_start -> Prop) (R : readings) (X : expr_readings)
    (S : switch_readings) (Wks : ocaml_state -> in_work) (U : up_readings)
    (W : rewrite_readings) (I : inline_readings) (good : good_type)
    (covered : FlambdaTermLanguage.expr -> Prop)
    (uses_of :
       ocaml_state -> DA.t -> Kc -> uses_type -> Prop)
    (kept : ocaml_state -> DA.t -> ocaml_state -> DA.t -> Prop)
    (reads :
       ocaml_state -> Simplify.decl.Flambda.Expr.t ->
       FlambdaTermLanguage.expr -> Prop)
    (asks :
       ocaml_state -> DA.t -> TEm -> (Kc -> FlambdaTermLanguage.handler_metadata) ->
       Simplify.decl.Flambda.Expr.t -> FlambdaTermLanguage.expr -> Prop)
    (answers_of : answers_of_type)
    (answers_ok :
       FlambdaTermLanguage.expr -> FlambdaModelExitsSpec.answers -> Prop)
    (asks_up :
       ocaml_state -> UAt -> TEm -> Simplify.decl.Simplified_expr.t ->
       FlambdaTermLanguage.expr -> Prop)
    (acc_ok : ocaml_state -> UAt -> Prop),
    apply_up_claims (record_states starts) R X U W ->
    SimplifyExprFormsSpec.simplified_eliminator X ->
    (forall s tenv ap_m se,
       Q ap_m ->
       apply_data (Wks s) tenv ap_m se ->
       apply_kept_data (record_states starts) (fun _ => R) (fun _ => X) good
         s tenv ap_m se) ->
    (forall s uacc tenv se ap_m,
       Q ap_m ->
       asks_up s uacc tenv se (FlambdaTermLanguage.Apply ap_m) ->
       asks_up_apply (fun _ => X) (fun _ => U) (fun _ => W) s uacc se ap_m) ->
    (forall s uacc tenv after,
       answers_of s uacc tenv after ->
       exists handler_of : Kc -> FlambdaTermLanguage.continuation_handler,
         SimplifyExprRewriteUnchangedSpec.uacc_relates_unchanged R X U W I
           handler_of uacc after) ->
    (forall s s' uacc uacc',
       acc_ok s uacc -> acc_same X uacc uacc' -> acc_ok s' uacc') ->
    up_case (record_states starts) (fun _ => R) (fun _ => X) (fun _ => S) Wks
      (fun _ => U) (fun _ => W) (fun _ => I) good covered uses_of kept reads
      asks answers_of answers_ok asks_up acc_ok
      (fun e_m => exists ap_m, e_m = FlambdaTermLanguage.Apply ap_m /\ Q ap_m).

(* The premise [correct_up_case .. is_apply] of SimplifyExprCorrectSpec.v,
   for every [Gs], [Iu], [Ps], [PRp] and [PRt], which depend on the state.
   The four premises of [apply_up_general_statement] on the parameters of
   the induction hold at the choice, so the statement assumes only the
   claims and [simplified_eliminator]. *)
Definition simplify_apply_up_correct_statement : Prop :=
  forall (starts : run_start -> Prop) (R : readings) (X : expr_readings)
    (S : switch_readings)
    (Gs : ocaml_state -> SimplifyLetStaticCaseSpec.static_readings)
    (U : up_readings) (W : rewrite_readings) (I : inline_readings)
    (Iu : ocaml_state ->
          SimplifyExprInlineUseReadingsSpec.inline_use_readings)
    (Ps : ocaml_state ->
          SimplifyExprExtraUseReadingsSpec.extra_use_readings)
    (PRp : ocaml_state -> Simplify.decl.Flambda_primitive.t ->
           FlambdaTermLanguage.named -> Prop)
    (PRt : ocaml_state -> Simplify.decl.Flambda.Named.t ->
           FlambdaTermLanguage.named -> Prop)
    (good : good_type),
    apply_up_claims (record_states starts) R X U W ->
    SimplifyExprFormsSpec.simplified_eliminator X ->
    SimplifyExprCorrectSpec.correct_up_case starts (fun _ => R) (fun _ => X)
      (fun _ => S) Gs (fun _ => U) (fun _ => W) (fun _ => I) Iu Ps PRp PRt
      good is_apply.
