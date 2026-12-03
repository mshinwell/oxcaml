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

(* THE WAY UP OF AN [Apply] IN THE INDUCTION OVER A TERM, AT ONE CLASS
   OF CALLS: the premise [up_case .. is_apply] of the induction
   (SimplifyExprInductionSpec.v), where an [Apply] has the data of
   [apply_kept_data] and asks [asks_up_apply]
   (SimplifyApplyClausesSpec.v) ([apply_up_general_statement]); and so
   the premise at the one choice, [correct_up_case .. is_apply] of
   SimplifyExprCorrectSpec.v ([simplify_apply_up_correct_statement]).
   Statements only; the proofs are in SimplifyApplyUpCorrectProofs.v.

   AT THE CALLS OF A PREDICATE ([apply_up_at_statement]): the first
   statement with its premises on the data and on the asking only at
   the calls of a predicate [Q], and the case at the [Apply]s whose call
   is of [Q]. At [Q] every call it gives the first statement (which is
   proved from it); the way up of the calls that a record of clauses at
   a direct call does not pick, at the choice at that record
   (SimplifyExprGeneralChoiceSpec.v), whose data and asking are the
   landed ones only there, is to be had from it.

   THE READINGS: the readings [R], [X], [S], [U], [W] and [I] are FIXED,
   the same at every state (each statement takes them as [fun _ => ..]).
   The others are families of the state: the data [Wks] in the first
   statement; [Gs], [Iu], [Ps], [PRp] and [PRt] in the second, which
   holds at every one of them.

   THE CLASS ON THE WAY UP ([asks_up_apply]): the simplified expression
   is a call and nothing around it ([Simplified_terminator]) with a use
   [id] of its return continuation ([use_id] is [Some id]); a
   continuation that reads as the return continuation of the model's
   call stays or has a rewrite that keeps every parameter and adds none
   ([return_stays]), and its use [id] is specialised to no continuation;
   a continuation that reads as the exception continuation stays; and
   the accumulator rebuilds terms ([rebuilds_terms]).
   Here a continuation STAYS ([stays]): it has no shortcut, no
   rewrite, and its entry in the environment is a non-inlinable
   continuation (of zero arity or not) or a toplevel, function return
   or exception continuation. It HAS A REWRITE THAT KEEPS EVERY
   PARAMETER AND ADDS NONE ([stays_unchanged]): it has no shortcut, a
   rewrite whose original parameters are all used and whose extra
   parameters are all unused ([rewrite_does_nothing]), and an entry of
   one of those same three forms. The accumulator REBUILDS TERMS: where
   [UA.are_rebuilding_terms] of its text returns, and then
   [do_rebuild_terms] of that, the answer is [true].

   THE TEXT WALKED: [rebuild_expr] at a simplified call and nothing
   around it: [SE.match_t], the local [rebuild_lets_and_let_conts] at
   [Simplified_terminator], [rebuild_terminator] at [Simplified_apply],
   the declared [rebuild_apply], as its text (Simplify_apply_expr.v
   304 to 333): [update_exn_continuation_extra_args],
   [Flambda_arity.unarize_t], [EB.rewrite_fixed_arity_apply]; then the
   continuation of [rebuild_expr]: [UA.notify_removed],
   [RE.mark_as_cold] where the call is cold, and [after_rebuild].

   THE RESULT: the rebuilt term reads as the call that the data says
   does as the model's call does, with its two continuations; so, by
   the model's FlambdaModelCallsProofs.apply_rebuilt_as, it is a
   rebuilding of the model's call under the answers, whose exits by
   the two continuations leave as the call does
   (SimplifyExprUpRelationSpec.uacc_relates at [stays], or, for the
   return continuation with a rewrite that keeps every parameter and
   adds none, SimplifyExprRewriteUnchangedSpec.relates_unchanged).
   That is the route of the proof; what the statement gives is the
   whole of [up_case] of SimplifyExprInductionSpec.v at [is_apply].

   THE PREMISES:
   - [apply_up_claims], each field ASSUMED: claims on declared
     functions ([rebuild_apply] runs as its text;
     [update_exn_continuation_extra_args] answers the call given where
     the call reads as the model's call at a state from which the
     state of the call stays and the exception continuation has no
     rewrite;
     [EB.rewrite_fixed_arity_apply], where the call reads as the
     model's call from a state that the state of the call stays
     from, its return continuation stays or has a rewrite that keeps
     every parameter and adds none, its exception continuation stays
     (each as THE CLASS above says), the use is specialised to none
     and the accumulator rebuilds terms, answers a term that reads as
     the call, an accumulator
     with the upwards environment, the creation accumulator and the
     two fields of [acc_same] of the one given, and free names grown
     by those of the call ([au_rewrite_apply]);
     [UA.notify_removed] changes only the cost metrics;
     [RE.mark_as_cold] keeps the reading) and a law of the states (the
     parts of a held simplified call are held);
   - [simplified_eliminator], the landed group of [SE.match_t];
   - of the arguments of the induction: the data of an [Apply] is that
     of [apply_kept_data], it asks [asks_up_apply], the answers are
     related to the accumulator by [uacc_relates_unchanged] at some
     [handler_of], and [acc_ok] reads only the two fields that
     [acc_same] compares, and no state.

   This file follows no file of the compiler. *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2 Require FlambdaModel FlambdaBindersSpec.
From OxCamlFlambda2Types Require FlambdaTypingEnv.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Simplify_apply_expr SimplifyPort.Simplify_expr.
Require SimplifyPort.env.Upwards_acc.
From SimplifyPort.decl Require Continuation Simplified_expr
  Simplify_apply_expr Simplify_common Expr_builder Upwards_acc
  Rebuilt_expr Removed_operations Apply_cont_rewrite_id Flambda_arity
  Cost_metrics.
From SimplifyPortAgainstModel Require FlambdaModelCallsSpec
  SimplifyExprUpReadingsSpec SimplifyExprUpRelationSpec
  SimplifyExprRewriteUnchangedSpec SimplifySwitchUpSpec.
From SimplifyPortAgainstModel Require Export SimplifyApplyClausesSpec.
From SimplifyPortAgainstModel Require SimplifyExprCorrectSpec.

Local Abbreviation Kc := SimplifyPort.decl.Continuation.t.
Local Abbreviation UAt := SimplifyPort.decl.Upwards_acc.t.
Local Abbreviation REt := SimplifyPort.decl.Rebuilt_expr.t.
Local Abbreviation TEm := FlambdaTypingEnv.Typing_env.t.

(* ======================================================================== *)
(* 1. The claims                                                            *)
(* ======================================================================== *)

(* The two fields of the text of an upwards accumulator that the
   choice's [the_acc_ok] reads are those of another. *)
Definition acc_same (X : expr_readings) (uacc uacc' : UAt) : Prop :=
  SimplifyPort.env.Upwards_acc.lifted_constants (ua_text X uacc')
  = SimplifyPort.env.Upwards_acc.lifted_constants (ua_text X uacc)
  /\ SimplifyPort.env.Upwards_acc.flow_result (ua_text X uacc')
     = SimplifyPort.env.Upwards_acc.flow_result (ua_text X uacc).

(* THE CLAIMS, each ASSUMED. *)
Record apply_up_claims (St : states) (R : readings) (X : expr_readings)
    (U : up_readings) (W : rewrite_readings) : Prop := {
  (* The declared [rebuild_apply] runs as its text. *)
  (* ASSUMED. Read: decl/Simplify_apply_expr.v declares the function of
     Simplify_apply_expr.v 304 to 333, which follows
     simplify/simplify_apply_expr.ml 199 to 222. *)
  au_text_rebuild_apply :
    forall (sa : SimplifyPort.decl.Simplified_expr.simplified_apply_)
      (uacc : UAt)
      (after_rebuild : SimplifyPort.decl.Simplify_common.after_rebuild),
      runs_as_text
        (SimplifyPort.decl.Simplify_apply_expr.rebuild_apply sa uacc
           after_rebuild)
        (fun p => p)
        (SimplifyPort.Simplify_apply_expr.rebuild_apply sa uacc
           after_rebuild);
  (* THE PARTS OF A HELD SIMPLIFIED CALL ARE HELD: at a state with
     [ok] that holds a simplified expression whose terminator is a
     call (with any [Let]s and [Let_cont]s around it): the four fields
     of the call that the text reads, and the count of removed
     operations.
     A LAW OF THE STATES, in the form of the Switch's
     [switch_parts_held]. *)
  (* ASSUMED. *)
  au_parts_held :
    forall (s : ocaml_state) (se : SimplifyPort.decl.Simplified_expr.t)
      (lets :
         SimplifyPort.decl.Simplified_expr.simplified_lets_and_let_conts_)
      (sa : SimplifyPort.decl.Simplified_expr.simplified_apply_)
      (removed : SimplifyPort.decl.Removed_operations.t) (is_cold : bool),
      ok St s -> held St s se ->
      se_parts X se
      = (lets, SimplifyPort.decl.Simplified_expr.Simplified_apply sa,
         removed, is_cold) ->
      held St s
        (SimplifyPort.decl.Simplified_expr.apply sa,
         SimplifyPort.decl.Simplified_expr.use_id sa,
         SimplifyPort.decl.Simplified_expr.exn_cont_use_id sa,
         SimplifyPort.decl.Simplified_expr.result_arity sa)
      /\ held St s removed;
  (* [update_exn_continuation_extra_args] answers the call given where
     the call reads as the model's call at a state from which the state
     of the call stays, and the handler of its exception continuation
     has no rewrite. *)
  (* ASSUMED. Read: simplify/simplify_common.ml
     (update_exn_continuation_extra_args: [find_apply_cont_rewrite] of
     the handler; [None] answers the call). *)
  au_update_exn :
    forall (uacc : UAt) (id : SimplifyPort.decl.Apply_cont_rewrite_id.t)
      (apply : SimplifyPort.decl.Apply_expr.t),
      if_returns_ok St (uacc, id, apply)
        (SimplifyPort.decl.Simplify_common.update_exn_continuation_extra_args
           uacc id apply)
        (fun s r _ =>
           forall (s0 : ocaml_state) (ap_m : FlambdaModel.apply_expr)
             (h : Kc),
             SimplifyStatesSpec.stays St s0 s ->
             call_reads St (fun _ => R) (fun _ => X) s0 apply ap_m ->
             cont_of X h = FlambdaModel.ap_exn_continuation ap_m ->
             SimplifyExprUpReadingsSpec.rewrite_of X uacc h = None ->
             r = apply);
  (* [EB.rewrite_fixed_arity_apply] at a use [id] of the return
     continuation, where the call reads as the model's call at a state
     from which the state of the call stays, the return continuation
     of the call stays or
     has a rewrite that keeps every parameter and adds none
     ([return_stays]: [stays] or [stays_unchanged], with their guards
     as the head of this file says; such a rewrite takes the branch of
     no rewrite of [rewrite_fixed_arity_continuation0]), its exception
     continuation stays ([stays]), the use is specialised to none, and
     the accumulator rebuilds terms:
     the term answered reads as the call as it reads; the upwards
     environment and the creation accumulator are those given; the two
     fields of [acc_same] are those given; the free names grow by those
     of the call. *)
  (* ASSUMED. Read: simplify/expr_builder.ml 775 to 800
     (rewrite_fixed_arity_apply) and 621 to 741
     (rewrite_fixed_arity_continuation0: no rewrite and no
     specialisation answer [This_continuation] of the alias, and no
     shortcut is no alias); [apply_exn_continuation_aliases] (no
     shortcut answers the continuation); [make_apply]
     ([UA.add_free_names] of [Apply.free_names], [UA.notify_added],
     [RE.create_apply]). *)
  au_rewrite_apply :
    forall (uacc : UAt) (id : SimplifyPort.decl.Apply_cont_rewrite_id.t)
      (is_cold : bool) (arity : SimplifyPort.decl.Flambda_arity.t_Unarized)
      (apply : SimplifyPort.decl.Apply_expr.t),
      if_returns_ok St (uacc, Some id, is_cold, arity, apply)
        (SimplifyPort.decl.Expr_builder.rewrite_fixed_arity_apply uacc
           (Some id) is_cold arity apply)
        (fun s r _ =>
           forall (s0 : ocaml_state) (ap_m : FlambdaModel.apply_expr)
             (k h : Kc),
             SimplifyStatesSpec.stays St s0 s ->
             call_reads St (fun _ => R) (fun _ => X) s0 apply ap_m ->
             cont_of X k = FlambdaModel.ap_continuation ap_m ->
             return_stays X W uacc k ->
             SimplifyExprUpReadingsSpec.specialised_to X U uacc k id = None ->
             cont_of X h = FlambdaModel.ap_exn_continuation ap_m ->
             SimplifyExprUpReadingsSpec.stays X uacc h ->
             SimplifySwitchUpSpec.rebuilds_terms X uacc ->
             SimplifyExprUpReadingsSpec.rebuilt_reads X (snd r)
               (FlambdaModel.Apply ap_m)
             /\ SimplifyPort.env.Upwards_acc.uenv (ua_text X (fst r))
                = SimplifyPort.env.Upwards_acc.uenv (ua_text X uacc)
             /\ SimplifyPort.env.Upwards_acc.creation_dacc
                  (ua_text X (fst r))
                = SimplifyPort.env.Upwards_acc.creation_dacc
                    (ua_text X uacc)
             /\ acc_same X uacc (fst r)
             /\ forall names : list FlambdaModel.variable,
                  SimplifyExprUpReadingsSpec.uacc_names X U uacc names ->
                  SimplifyExprUpReadingsSpec.uacc_names X U (fst r)
                    (names
                     ++ FlambdaBindersSpec.free_variables_of_expr
                          (FlambdaModel.Apply ap_m)));
  (* [UA.notify_removed] changes only the cost metrics (the form of the
     Switch's [text_ua_notify_removed]). *)
  (* ASSUMED. Read: simplify/env/upwards_acc.ml (notify_removed). *)
  au_notify_removed :
    forall (op : SimplifyPort.decl.Removed_operations.t) (uacc : UAt),
      if_returns (SimplifyPort.decl.Upwards_acc.notify_removed op uacc)
        (fun uacc1 =>
           exists cm : SimplifyPort.decl.Cost_metrics.t,
             ua_text X uacc1
             = SimplifyPort.env.Upwards_acc.update_cost_metrics
                 (ua_text X uacc) cm);
  (* [RE.mark_as_cold] keeps the reading of a rebuilt term (the form of
     the landed [re_mark_as_cold]). *)
  (* ASSUMED. Read: simplify/rebuilt_expr.ml (mark_as_cold). *)
  au_mark_as_cold :
    forall (re : REt) (e : FlambdaModel.expr),
      SimplifyExprUpReadingsSpec.rebuilt_reads X re e ->
      if_returns (SimplifyPort.decl.Rebuilt_expr.mark_as_cold re)
        (fun re' => SimplifyExprUpReadingsSpec.rebuilt_reads X re' e)
}.

(* ======================================================================== *)
(* 2. The statement                                                         *)
(* ======================================================================== *)

(* THE WAY UP OF AN [Apply] AT THE CLASS, at the fixed readings [R],
   [X], [S], [U], [W] and [I], and at data [Wks] of the state. *)
Definition apply_up_general_statement : Prop :=
  forall (starts : run_start -> Prop) (R : readings) (X : expr_readings)
    (S : switch_readings) (Wks : ocaml_state -> in_work) (U : up_readings)
    (W : rewrite_readings) (I : inline_readings) (good : good_type)
    (covered : FlambdaModel.expr -> Prop)
    (uses_of :
       ocaml_state -> DA.t -> Kc -> uses_type -> Prop)
    (kept : ocaml_state -> DA.t -> ocaml_state -> DA.t -> Prop)
    (reads :
       ocaml_state -> SimplifyPort.decl.Flambda.Expr.t ->
       FlambdaModel.expr -> Prop)
    (asks :
       ocaml_state -> DA.t -> TEm -> (Kc -> FlambdaModel.handler_metadata) ->
       SimplifyPort.decl.Flambda.Expr.t -> FlambdaModel.expr -> Prop)
    (answers_of : answers_of_type)
    (answers_ok :
       FlambdaModel.expr -> FlambdaModelExitsSpec.answers -> Prop)
    (asks_up :
       ocaml_state -> UAt -> TEm -> SimplifyPort.decl.Simplified_expr.t ->
       FlambdaModel.expr -> Prop)
    (acc_ok : ocaml_state -> UAt -> Prop),
    apply_up_claims (record_states starts) R X U W ->
    SimplifyExprFormsSpec.simplified_eliminator X ->
    (forall s tenv ap_m se,
       apply_data (Wks s) tenv ap_m se ->
       apply_kept_data (record_states starts) (fun _ => R) (fun _ => X) good
         s tenv ap_m se) ->
    (forall s uacc tenv se ap_m,
       asks_up s uacc tenv se (FlambdaModel.Apply ap_m) ->
       asks_up_apply (fun _ => X) (fun _ => U) (fun _ => W) s uacc se ap_m) ->
    (forall s uacc tenv after,
       answers_of s uacc tenv after ->
       exists handler_of : Kc -> FlambdaModel.continuation_handler,
         SimplifyExprRewriteUnchangedSpec.uacc_relates_unchanged R X U W I
           handler_of uacc after) ->
    (forall s s' uacc uacc',
       acc_ok s uacc -> acc_same X uacc uacc' -> acc_ok s' uacc') ->
    up_case (record_states starts) (fun _ => R) (fun _ => X) (fun _ => S) Wks
      (fun _ => U) (fun _ => W) (fun _ => I) good covered uses_of kept reads
      asks answers_of answers_ok asks_up acc_ok is_apply.

(* THE WAY UP OF AN [Apply] AT THE CALLS OF [Q]: the statement above with
   its premises on the data and on the asking only at the calls of [Q];
   the case at the [Apply]s whose call is of [Q]. *)
Definition apply_up_at_statement : Prop :=
  forall (Q : FlambdaModel.apply_expr -> Prop)
    (starts : run_start -> Prop) (R : readings) (X : expr_readings)
    (S : switch_readings) (Wks : ocaml_state -> in_work) (U : up_readings)
    (W : rewrite_readings) (I : inline_readings) (good : good_type)
    (covered : FlambdaModel.expr -> Prop)
    (uses_of :
       ocaml_state -> DA.t -> Kc -> uses_type -> Prop)
    (kept : ocaml_state -> DA.t -> ocaml_state -> DA.t -> Prop)
    (reads :
       ocaml_state -> SimplifyPort.decl.Flambda.Expr.t ->
       FlambdaModel.expr -> Prop)
    (asks :
       ocaml_state -> DA.t -> TEm -> (Kc -> FlambdaModel.handler_metadata) ->
       SimplifyPort.decl.Flambda.Expr.t -> FlambdaModel.expr -> Prop)
    (answers_of : answers_of_type)
    (answers_ok :
       FlambdaModel.expr -> FlambdaModelExitsSpec.answers -> Prop)
    (asks_up :
       ocaml_state -> UAt -> TEm -> SimplifyPort.decl.Simplified_expr.t ->
       FlambdaModel.expr -> Prop)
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
       asks_up s uacc tenv se (FlambdaModel.Apply ap_m) ->
       asks_up_apply (fun _ => X) (fun _ => U) (fun _ => W) s uacc se ap_m) ->
    (forall s uacc tenv after,
       answers_of s uacc tenv after ->
       exists handler_of : Kc -> FlambdaModel.continuation_handler,
         SimplifyExprRewriteUnchangedSpec.uacc_relates_unchanged R X U W I
           handler_of uacc after) ->
    (forall s s' uacc uacc',
       acc_ok s uacc -> acc_same X uacc uacc' -> acc_ok s' uacc') ->
    up_case (record_states starts) (fun _ => R) (fun _ => X) (fun _ => S) Wks
      (fun _ => U) (fun _ => W) (fun _ => I) good covered uses_of kept reads
      asks answers_of answers_ok asks_up acc_ok
      (fun e_m => exists ap_m, e_m = FlambdaModel.Apply ap_m /\ Q ap_m).

(* THE WAY UP OF AN [Apply] AT THE CLASS, AT THE ONE CHOICE: the
   premise [correct_up_case .. is_apply] of SimplifyExprCorrectSpec.v,
   at the fixed readings [R], [X], [S], [U], [W] and [I], and at every
   family of the state [Gs], [Iu], [Ps], [PRp] and [PRt], from the
   claims ([apply_up_claims]) and [simplified_eliminator]. The four
   other premises of the statement above are the choice's: the data of
   an [Apply] of [the_work] is [apply_kept_data], the arm of an [Apply]
   of [asks_up_clause] is [asks_up_apply], [the_answers_of] gives
   [uacc_relates_unchanged] at some [handler_of] (by
   SimplifyLetContAnswersExtraProofs.answers_related_extra_gives and
   the first conjunct of [answers_related_at_use]), and [the_acc_ok]
   reads the two fields of [acc_same] and no state. *)
Definition simplify_apply_up_correct_statement : Prop :=
  forall (starts : run_start -> Prop) (R : readings) (X : expr_readings)
    (S : switch_readings)
    (Gs : ocaml_state -> SimplifyLetStaticCaseSpec.static_readings)
    (U : up_readings) (W : rewrite_readings) (I : inline_readings)
    (Iu : ocaml_state ->
          SimplifyExprInlineUseReadingsSpec.inline_use_readings)
    (Ps : ocaml_state ->
          SimplifyExprExtraUseReadingsSpec.extra_use_readings)
    (PRp : ocaml_state -> SimplifyPort.decl.Flambda_primitive.t ->
           FlambdaModel.named -> Prop)
    (PRt : ocaml_state -> SimplifyPort.decl.Flambda.Named.t ->
           FlambdaModel.named -> Prop)
    (good : good_type),
    apply_up_claims (record_states starts) R X U W ->
    SimplifyExprFormsSpec.simplified_eliminator X ->
    SimplifyExprCorrectSpec.correct_up_case starts (fun _ => R) (fun _ => X)
      (fun _ => S) Gs (fun _ => U) (fun _ => W) (fun _ => I) Iu Ps PRp PRt
      good is_apply.
