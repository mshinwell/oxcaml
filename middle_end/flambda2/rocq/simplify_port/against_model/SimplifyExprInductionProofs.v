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


(* The proofs of the statements of SimplifyExprInductionSpec.v. This
   file follows no file of the compiler. *)

From SimplifyPort Require Import Port_monad Kit_laws.
From SimplifyPortAgainstModel Require Import SimplifyExprInductionSpec.

(* No fuel is below [Out]. *)
Lemma below_out : forall f' : fuel, below f' Out -> False.
Proof.
  intros f' H. inversion H.
Qed.

(* Below [More f] is [f] and what is below [f]. *)
Lemma below_more :
  forall f' f : fuel, below f' (More f) -> f' = f \/ below f' f.
Proof.
  intros f' f H. inversion H; subst; auto.
Qed.

(* Strong induction on the fuel. *)
Lemma fuel_strong :
  forall P : fuel -> Prop,
    (forall f : fuel, (forall f' : fuel, below f' f -> P f') -> P f) ->
    forall f : fuel, P f.
Proof.
  intros P step.
  assert (H : forall f f' : fuel, below f' f -> P f').
  { fix IH 1. intros f f' Hb. destruct f as [| f].
    - exfalso. exact (below_out f' Hb).
    - destruct (below_more f' f Hb) as [-> | Hb'].
      + apply step. intros g Hg. exact (IH f g Hg).
      + exact (IH f f' Hb'). }
  intro f. apply step. apply H.
Qed.

(* The run of the machine of the text returns where the run of [M]
   does. *)
Lemma port_result_returned :
  forall (A : Type) (r : result A) (a : A) (s : ocaml_state),
    port_result r = GReturned a s <-> r = Returned a s.
Proof.
  intros A r a s. destruct r; simpl; split; intro H;
    try discriminate; inversion H; subst; reflexivity.
Qed.

Theorem gexpr_induction : gexpr_induction_statement.
Proof.
  unfold gexpr_induction_statement.
  intros MC ok_s stays_s C W1 X1 Y1 A1 B1 O1 W2 X2 Y2 A2 B2 O2 simp reb
    pre1 post1 pre2 post2 case1 case2 cover1 cover2 step1 step2.
  apply fuel_strong. intros f IH. split.
  - intros w x y k n s out s' Hok Hpre Hrun.
    destruct (cover1 w s x y Hpre) as [c Hc].
    exact (step1 c f IH w x y k n s out s' Hok (conj Hc Hpre) Hrun).
  - intros w x y k n s out s' Hok Hpre Hrun.
    destruct (cover2 w s x y Hpre) as [c Hc].
    exact (step2 c f IH w x y k n s out s' Hok (conj Hc Hpre) Hrun).
Qed.

Theorem gexpr_up_then_down : gexpr_up_then_down_statement.
Proof.
  unfold gexpr_up_then_down_statement.
  intros MC ok_s stays_s C W1 X1 Y1 A1 B1 O1 W2 X2 Y2 A2 B2 O2 simp reb
    pre1 post1 pre2 post2 case1 case2 cover1 cover2 step2 step1.
  assert (Hup : forall f : fuel,
             gcalled MC ok_s stays_s pre2 post2 (reb f)).
  { apply fuel_strong. intros f IH w x y k n s out s' Hok Hpre Hrun.
    destruct (cover2 w s x y Hpre) as [c Hc].
    exact (step2 c f IH w x y k n s out s' Hok (conj Hc Hpre) Hrun). }
  assert (Hdown : forall f : fuel,
             gcalled MC ok_s stays_s pre1 post1 (simp f)).
  { apply fuel_strong. intros f IH w x y k n s out s' Hok Hpre Hrun.
    destruct (cover1 w s x y Hpre) as [c Hc].
    exact (step1 c f (conj IH Hup) w x y k n s out s' Hok (conj Hc Hpre)
             Hrun). }
  intros f. split; [exact (Hdown f) | exact (Hup f)].
Qed.

Theorem simplify_expr_induction : simplify_expr_induction_statement.
Proof.
  unfold simplify_expr_induction_statement.
  intros starts Rs Xs Ss Wks Us Ws Is good covered uses_of kept reads asks
    answers_of answers_ok asks_up acc_ok eight dlet dlc dlcr dap dac dsw dinv
      dls ulet
    ulc ulcr uap uac usw uinv uls.
  assert (Hup : forall f : fuel,
             up_at (record_states starts) Rs Xs Ss Wks Us Ws Is good
               answers_of answers_ok covered asks_up acc_ok
               (SimplifyPort.Simplify_expr.rebuild_expr f)).
  { apply fuel_strong. intros f IH.
    intros w se uacc after_rebuild n s out s' Hok Hpre Hrun.
    unfold up_pre in Hpre. destruct Hpre as (Hh & Hc & Hpre).
    assert (Hu : forall is_c : FlambdaModel.expr -> Prop,
              is_c (uw_term w) ->
              up_case (record_states starts) Rs Xs Ss Wks Us Ws Is good
                covered uses_of kept reads asks answers_of answers_ok asks_up
                  acc_ok
                is_c ->
              exists s1 re uacc1,
                ok (record_states starts) s1
                /\ SimplifyStatesSpec.stays (record_states starts) s s1
                /\ up_post (record_states starts) Xs Us good acc_ok w s se
                     uacc s1 re uacc1
                /\ run (after_rebuild re uacc1) n s1 = Returned out s').
    { intros is_c Hi Hcase.
      exact (Hcase f IH w se uacc after_rebuild n s out s' Hok
               (conj Hh (conj (conj Hc Hi) Hpre)) Hrun). }
    destruct (eight (uw_term w) Hc)
      as [Hi | [Hi | [Hi | [Hi | [Hi | [Hi | [Hi | Hi]]]]]]];
      [exact (Hu _ Hi ulet) | exact (Hu _ Hi ulc) | exact (Hu _ Hi ulcr)
      | exact (Hu _ Hi uap) | exact (Hu _ Hi uac) | exact (Hu _ Hi usw)
      | exact (Hu _ Hi uinv) | exact (Hu _ Hi uls)]. }
  assert (Hdown : forall f : fuel,
             down_at (record_states starts) Rs Xs Ss Wks good covered uses_of
               kept reads asks (SimplifyPort.Simplify_expr.simplify_expr f)).
  { apply fuel_strong. intros f IH.
    intros w dacc expr down_to_up n s out s' Hok Hpre Hrun.
    unfold down_pre in Hpre. destruct Hpre as (Hh & Hc & Hpre).
    assert (Hd : forall is_c : FlambdaModel.expr -> Prop,
              is_c (dw_term w) ->
              down_case (record_states starts) Rs Xs Ss Wks Us Ws Is good
                covered uses_of kept reads asks answers_of answers_ok asks_up
                  acc_ok
                is_c ->
              exists s1 dacc1 se,
                ok (record_states starts) s1
                /\ SimplifyStatesSpec.stays (record_states starts) s s1
                /\ down_post (record_states starts) Rs Xs Ss Wks good uses_of
                     kept w s dacc expr s1 dacc1 se
                /\ run (down_to_up dacc1 se) n s1 = Returned out s').
    { intros is_c Hi Hcase.
      exact (Hcase f (conj IH Hup) w dacc expr down_to_up n s out s' Hok
               (conj Hh (conj (conj Hc Hi) Hpre)) Hrun). }
    destruct (eight (dw_term w) Hc)
      as [Hi | [Hi | [Hi | [Hi | [Hi | [Hi | [Hi | Hi]]]]]]];
      [exact (Hd _ Hi dlet) | exact (Hd _ Hi dlc) | exact (Hd _ Hi dlcr)
      | exact (Hd _ Hi dap) | exact (Hd _ Hi dac) | exact (Hd _ Hi dsw)
      | exact (Hd _ Hi dinv) | exact (Hd _ Hi dls)]. }
  intros f. split; [exact (Hdown f) | exact (Hup f)].
Qed.

Theorem down_at_gcalled : down_at_gcalled_statement.
Proof.
  unfold down_at_gcalled_statement, down_at, gcalled.
  intros St Rs Xs Ss Wks good covered uses_of kept reads asks simplify.
  simpl. split.
  - intros H w x y k n s out s' Hok Hpre Hrun.
    apply port_result_returned in Hrun.
    destruct (H w x y k n s out s' Hok Hpre Hrun)
      as (s1 & a & b & H1 & H2 & H3 & H4).
    exists s1, a, b. split; [exact H1 |]. split; [exact H2 |].
    split; [exact H3 |]. apply port_result_returned. exact H4.
  - intros H w x y k n s out s' Hok Hpre Hrun.
    apply (proj2 (port_result_returned _ _ _ _)) in Hrun.
    destruct (H w x y k n s out s' Hok Hpre Hrun)
      as (s1 & a & b & H1 & H2 & H3 & H4).
    exists s1, a, b. split; [exact H1 |]. split; [exact H2 |].
    split; [exact H3 |]. apply port_result_returned. exact H4.
Qed.

Theorem up_at_gcalled : up_at_gcalled_statement.
Proof.
  unfold up_at_gcalled_statement, up_at, gcalled.
  intros St Rs Xs Ss Wks Us Ws Is good answers_of answers_ok covered asks_up
    acc_ok
    rebuild.
  simpl. split.
  - intros H w x y k n s out s' Hok Hpre Hrun.
    apply port_result_returned in Hrun.
    destruct (H w x y k n s out s' Hok Hpre Hrun)
      as (s1 & a & b & H1 & H2 & H3 & H4).
    exists s1, a, b. split; [exact H1 |]. split; [exact H2 |].
    split; [exact H3 |]. apply port_result_returned. exact H4.
  - intros H w x y k n s out s' Hok Hpre Hrun.
    apply (proj2 (port_result_returned _ _ _ _)) in Hrun.
    destruct (H w x y k n s out s' Hok Hpre Hrun)
      as (s1 & a & b & H1 & H2 & H3 & H4).
    exists s1, a, b. split; [exact H1 |]. split; [exact H2 |].
    split; [exact H3 |]. apply port_result_returned. exact H4.
Qed.
