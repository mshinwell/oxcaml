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


(* This file splits an [Apply] of the model by its call kind, and states
   that the cases of the induction over a term (SimplifyExprInductionSpec.v)
   can be joined and weakened. The proofs are in
   SimplifyApplyCasesJoinProofs.v. README.md explains the term model.

   The case at a predicate [is_c] on terms of the model is [down_case] at
   [is_c] on the way down ([simplify_expr]) and [up_case] at [is_c] on the
   way up ([rebuild_expr]); these are the premises of the induction. They
   conclude [down_at] and [up_at] at the terms that [covered] admits and of
   which [is_c] holds, and [down_at] and [up_at] ask that the term be
   admitted ([down_pre], [up_pre]). Their hypotheses, [down_below] and
   [up_below], do not name [is_c]. The statements are:
   - [is_apply_split_statement]: every [Apply] satisfies [is_apply_direct]
     or [is_apply_not_direct];
   - [down_case_join_statement], [up_case_join_statement]: the cases at [P]
     and at [Q] give the case at a [C] whose terms satisfy [P] or [Q];
   - [down_case_weaken_statement], [up_case_weaken_statement]: the case at
     [P] gives the case at a [Q] whose terms satisfy [P];
   - [apply_cases_join_statement]: the cases at [is_apply_direct] and at
     [is_apply_not_direct] give the case at [is_apply], on each way.

   This file follows no file of the compiler. *)

From Simplify Require Import Port_monad Kit_laws.
From OxCamlFlambda2 Require FlambdaTermLanguage.
From SimplifyAgainstModel Require Import SimplifyExprInductionSpec
  SimplifyExprFormsSpec.

(* An [Apply] whose call kind in the model is a direct call of a code id. *)
Definition is_apply_direct (e_m : FlambdaTermLanguage.expr) : Prop :=
  exists (ap : FlambdaApplyExpr.apply_expr) (c : FlambdaIdentifiers.code_id),
    e_m = FlambdaTermLanguage.Apply ap
    /\ FlambdaApplyExpr.ap_call_kind ap = FlambdaApplyExpr.Direct c.

(* An [Apply] whose call kind in the model is not a direct call. *)
Definition is_apply_not_direct (e_m : FlambdaTermLanguage.expr) : Prop :=
  exists ap : FlambdaApplyExpr.apply_expr,
    e_m = FlambdaTermLanguage.Apply ap
    /\ forall c, FlambdaApplyExpr.ap_call_kind ap <> FlambdaApplyExpr.Direct c.

(* Every [Apply] is one or the other. *)
Definition is_apply_split_statement : Prop :=
  forall e_m : FlambdaTermLanguage.expr,
    is_apply e_m -> is_apply_direct e_m \/ is_apply_not_direct e_m.

(* The join on the way down. *)
Definition down_case_join_statement : Prop :=
  forall St Rs Xs Ss Wks Us Ws Is good covered uses_of kept reads asks
    answers_of answers_ok asks_up acc_ok
    (P Q C : FlambdaTermLanguage.expr -> Prop),
    (forall e_m, C e_m -> P e_m \/ Q e_m) ->
    down_case St Rs Xs Ss Wks Us Ws Is good covered uses_of kept reads asks
      answers_of answers_ok asks_up acc_ok P ->
    down_case St Rs Xs Ss Wks Us Ws Is good covered uses_of kept reads asks
      answers_of answers_ok asks_up acc_ok Q ->
    down_case St Rs Xs Ss Wks Us Ws Is good covered uses_of kept reads asks
      answers_of answers_ok asks_up acc_ok C.

(* The join on the way up. *)
Definition up_case_join_statement : Prop :=
  forall St Rs Xs Ss Wks Us Ws Is good covered uses_of kept reads asks
    answers_of answers_ok asks_up acc_ok
    (P Q C : FlambdaTermLanguage.expr -> Prop),
    (forall e_m, C e_m -> P e_m \/ Q e_m) ->
    up_case St Rs Xs Ss Wks Us Ws Is good covered uses_of kept reads asks
      answers_of answers_ok asks_up acc_ok P ->
    up_case St Rs Xs Ss Wks Us Ws Is good covered uses_of kept reads asks
      answers_of answers_ok asks_up acc_ok Q ->
    up_case St Rs Xs Ss Wks Us Ws Is good covered uses_of kept reads asks
      answers_of answers_ok asks_up acc_ok C.

(* The weakening on the way down. *)
Definition down_case_weaken_statement : Prop :=
  forall St Rs Xs Ss Wks Us Ws Is good covered uses_of kept reads asks
    answers_of answers_ok asks_up acc_ok
    (P Q : FlambdaTermLanguage.expr -> Prop),
    (forall e_m, Q e_m -> P e_m) ->
    down_case St Rs Xs Ss Wks Us Ws Is good covered uses_of kept reads asks
      answers_of answers_ok asks_up acc_ok P ->
    down_case St Rs Xs Ss Wks Us Ws Is good covered uses_of kept reads asks
      answers_of answers_ok asks_up acc_ok Q.

(* The weakening on the way up. *)
Definition up_case_weaken_statement : Prop :=
  forall St Rs Xs Ss Wks Us Ws Is good covered uses_of kept reads asks
    answers_of answers_ok asks_up acc_ok
    (P Q : FlambdaTermLanguage.expr -> Prop),
    (forall e_m, Q e_m -> P e_m) ->
    up_case St Rs Xs Ss Wks Us Ws Is good covered uses_of kept reads asks
      answers_of answers_ok asks_up acc_ok P ->
    up_case St Rs Xs Ss Wks Us Ws Is good covered uses_of kept reads asks
      answers_of answers_ok asks_up acc_ok Q.

(* At an [Apply], the case at the direct calls and the case at the other
   calls give the case at [is_apply], on each way. *)
Definition apply_cases_join_statement : Prop :=
  forall St Rs Xs Ss Wks Us Ws Is good covered uses_of kept reads asks
    answers_of answers_ok asks_up acc_ok,
    (down_case St Rs Xs Ss Wks Us Ws Is good covered uses_of kept reads asks
       answers_of answers_ok asks_up acc_ok is_apply_direct ->
     down_case St Rs Xs Ss Wks Us Ws Is good covered uses_of kept reads asks
       answers_of answers_ok asks_up acc_ok is_apply_not_direct ->
     down_case St Rs Xs Ss Wks Us Ws Is good covered uses_of kept reads asks
       answers_of answers_ok asks_up acc_ok is_apply)
    /\ (up_case St Rs Xs Ss Wks Us Ws Is good covered uses_of kept reads
          asks answers_of answers_ok asks_up acc_ok is_apply_direct ->
        up_case St Rs Xs Ss Wks Us Ws Is good covered uses_of kept reads
          asks answers_of answers_ok asks_up acc_ok is_apply_not_direct ->
        up_case St Rs Xs Ss Wks Us Ws Is good covered uses_of kept reads
          asks answers_of answers_ok asks_up acc_ok is_apply).
