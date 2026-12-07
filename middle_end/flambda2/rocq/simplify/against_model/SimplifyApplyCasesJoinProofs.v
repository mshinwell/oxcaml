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
(* The proofs of the statements of SimplifyApplyCasesJoinSpec.v. This
   file follows no file of the compiler. *)

From Simplify Require Import Port_monad Kit_laws.
From OxCamlFlambda2 Require FlambdaTermLanguage.
From SimplifyAgainstModel Require Import SimplifyExprInductionSpec
  SimplifyExprFormsSpec SimplifyApplyCasesJoinSpec.

Theorem is_apply_split : is_apply_split_statement.
Proof.
  intros e_m [ap ->].
  destruct (FlambdaApplyExpr.ap_call_kind ap) as [c | |] eqn:Hk.
  - left. exists ap, c. split; [reflexivity | exact Hk].
  - right. exists ap. split; [reflexivity |]. intros c Hc.
    rewrite Hk in Hc. discriminate Hc.
  - right. exists ap. split; [reflexivity |]. intros c Hc.
    rewrite Hk in Hc. discriminate Hc.
Qed.

Theorem down_case_join : down_case_join_statement.
Proof.
  intros St Rs Xs Ss Wks Us Ws Is good covered uses_of kept reads asks
    answers_of answers_ok asks_up acc_ok P Q C HC HP HQ f Hb w dacc expr dtu
    n s out s' Hok Hpre Hrun.
  destruct Hpre as (Hh & [Hcov Hc] & Hrest).
  destruct (HC _ Hc) as [Hp | Hq].
  - exact (HP f Hb w dacc expr dtu n s out s' Hok
             (conj Hh (conj (conj Hcov Hp) Hrest)) Hrun).
  - exact (HQ f Hb w dacc expr dtu n s out s' Hok
             (conj Hh (conj (conj Hcov Hq) Hrest)) Hrun).
Qed.

Theorem up_case_join : up_case_join_statement.
Proof.
  intros St Rs Xs Ss Wks Us Ws Is good covered uses_of kept reads asks
    answers_of answers_ok asks_up acc_ok P Q C HC HP HQ f Hb w se uacc ar
    n s out s' Hok Hpre Hrun.
  destruct Hpre as (Hh & [Hcov Hc] & Hrest).
  destruct (HC _ Hc) as [Hp | Hq].
  - exact (HP f Hb w se uacc ar n s out s' Hok
             (conj Hh (conj (conj Hcov Hp) Hrest)) Hrun).
  - exact (HQ f Hb w se uacc ar n s out s' Hok
             (conj Hh (conj (conj Hcov Hq) Hrest)) Hrun).
Qed.

Theorem down_case_weaken : down_case_weaken_statement.
Proof.
  intros St Rs Xs Ss Wks Us Ws Is good covered uses_of kept reads asks
    answers_of answers_ok asks_up acc_ok P Q HQ HP f Hb w dacc expr dtu n s
    out s' Hok Hpre Hrun.
  destruct Hpre as (Hh & [Hcov Hq] & Hrest).
  exact (HP f Hb w dacc expr dtu n s out s' Hok
           (conj Hh (conj (conj Hcov (HQ _ Hq)) Hrest)) Hrun).
Qed.

Theorem up_case_weaken : up_case_weaken_statement.
Proof.
  intros St Rs Xs Ss Wks Us Ws Is good covered uses_of kept reads asks
    answers_of answers_ok asks_up acc_ok P Q HQ HP f Hb w se uacc ar n s
    out s' Hok Hpre Hrun.
  destruct Hpre as (Hh & [Hcov Hq] & Hrest).
  exact (HP f Hb w se uacc ar n s out s' Hok
           (conj Hh (conj (conj Hcov (HQ _ Hq)) Hrest)) Hrun).
Qed.

Theorem apply_cases_join : apply_cases_join_statement.
Proof.
  intros. split.
  - apply down_case_join. exact is_apply_split.
  - apply up_case_join. exact is_apply_split.
Qed.
