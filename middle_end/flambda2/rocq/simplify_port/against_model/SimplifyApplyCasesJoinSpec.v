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


(* AN [Apply] SPLIT BY THE MODEL'S CALL KIND, AND THE CASES OF THE
   INDUCTION JOINED. [is_apply_direct]: an [Apply] whose model call kind
   is the direct call of a code id; [is_apply_not_direct]: one whose call
   kind is no direct call; every [Apply] is one or the other
   ([is_apply_split_statement]). [down_at] and [up_at]
   (SimplifyExprInductionSpec.v) quantify over a world whose term must be
   covered ([down_pre], [up_pre]); [down_case] and [up_case] cover
   [covered /\ is_c], and their hypotheses ([down_below], [up_below]) do
   not name [is_c]. So two cases that together cover a predicate give the
   case at it ([down_case_join_statement], [up_case_join_statement]), and
   a case at a predicate gives the case at a smaller one
   ([down_case_weaken_statement], [up_case_weaken_statement]). At an
   [Apply]: the case at the direct calls and the case at the others give
   the case at [is_apply], each way ([apply_cases_join_statement]).
   Statements only; the proofs are in SimplifyApplyCasesJoinProofs.v.

   WHAT IT DOES NOT GIVE: either case. The cases are of the choice that a
   statement gives them ([reads], [asks], the data); the join asks that
   both be of ONE choice, and the choice of SimplifyExprCorrectSpec.v has
   today at an [Apply] the clauses of the indirect kinds only. A choice
   that reads a direct call, by its own clauses where the model's call
   kind is direct, is not in this file.

   This file follows no file of the compiler. *)

From SimplifyPort Require Import Port_monad Kit_laws.
From OxCamlFlambda2 Require FlambdaModel.
From SimplifyPortAgainstModel Require Import SimplifyExprInductionSpec
  SimplifyExprFormsSpec.

(* An [Apply] whose model call kind is the direct call of a code id. *)
Definition is_apply_direct (e_m : FlambdaModel.expr) : Prop :=
  exists (ap : FlambdaModel.apply_expr) (c : FlambdaModel.code_id),
    e_m = FlambdaModel.Apply ap
    /\ FlambdaModel.ap_call_kind ap = FlambdaModel.Direct c.

(* An [Apply] whose model call kind is no direct call. *)
Definition is_apply_not_direct (e_m : FlambdaModel.expr) : Prop :=
  exists ap : FlambdaModel.apply_expr,
    e_m = FlambdaModel.Apply ap
    /\ forall c, FlambdaModel.ap_call_kind ap <> FlambdaModel.Direct c.

(* Every [Apply] is one or the other. *)
Definition is_apply_split_statement : Prop :=
  forall e_m : FlambdaModel.expr,
    is_apply e_m -> is_apply_direct e_m \/ is_apply_not_direct e_m.

(* THE JOIN ON THE WAY DOWN: cases at [P] and at [Q] that together cover
   [C] give the case at [C]. *)
Definition down_case_join_statement : Prop :=
  forall St Rs Xs Ss Wks Us Ws Is good covered uses_of kept reads asks
    answers_of answers_ok asks_up acc_ok
    (P Q C : FlambdaModel.expr -> Prop),
    (forall e_m, C e_m -> P e_m \/ Q e_m) ->
    down_case St Rs Xs Ss Wks Us Ws Is good covered uses_of kept reads asks
      answers_of answers_ok asks_up acc_ok P ->
    down_case St Rs Xs Ss Wks Us Ws Is good covered uses_of kept reads asks
      answers_of answers_ok asks_up acc_ok Q ->
    down_case St Rs Xs Ss Wks Us Ws Is good covered uses_of kept reads asks
      answers_of answers_ok asks_up acc_ok C.

(* THE JOIN ON THE WAY UP. *)
Definition up_case_join_statement : Prop :=
  forall St Rs Xs Ss Wks Us Ws Is good covered uses_of kept reads asks
    answers_of answers_ok asks_up acc_ok
    (P Q C : FlambdaModel.expr -> Prop),
    (forall e_m, C e_m -> P e_m \/ Q e_m) ->
    up_case St Rs Xs Ss Wks Us Ws Is good covered uses_of kept reads asks
      answers_of answers_ok asks_up acc_ok P ->
    up_case St Rs Xs Ss Wks Us Ws Is good covered uses_of kept reads asks
      answers_of answers_ok asks_up acc_ok Q ->
    up_case St Rs Xs Ss Wks Us Ws Is good covered uses_of kept reads asks
      answers_of answers_ok asks_up acc_ok C.

(* A CASE AT [P] GIVES THE CASE AT EVERY SMALLER [Q], on the way down. *)
Definition down_case_weaken_statement : Prop :=
  forall St Rs Xs Ss Wks Us Ws Is good covered uses_of kept reads asks
    answers_of answers_ok asks_up acc_ok
    (P Q : FlambdaModel.expr -> Prop),
    (forall e_m, Q e_m -> P e_m) ->
    down_case St Rs Xs Ss Wks Us Ws Is good covered uses_of kept reads asks
      answers_of answers_ok asks_up acc_ok P ->
    down_case St Rs Xs Ss Wks Us Ws Is good covered uses_of kept reads asks
      answers_of answers_ok asks_up acc_ok Q.

(* The same on the way up. *)
Definition up_case_weaken_statement : Prop :=
  forall St Rs Xs Ss Wks Us Ws Is good covered uses_of kept reads asks
    answers_of answers_ok asks_up acc_ok
    (P Q : FlambdaModel.expr -> Prop),
    (forall e_m, Q e_m -> P e_m) ->
    up_case St Rs Xs Ss Wks Us Ws Is good covered uses_of kept reads asks
      answers_of answers_ok asks_up acc_ok P ->
    up_case St Rs Xs Ss Wks Us Ws Is good covered uses_of kept reads asks
      answers_of answers_ok asks_up acc_ok Q.

(* AT AN [Apply]: the case at the direct calls and the case at the
   others give the case at [is_apply], each way. *)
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
