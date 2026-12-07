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


(* The proofs of SimplifyExprUpRelationRwSpec.v. Nothing is assumed in
   this file. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaValueSpec FlambdaSemanticsSpec FlambdaExitWorldSpec
  FlambdaUnusedParamsSpec FlambdaNominalSpec FlambdaContainerTypesSpec
  FlambdaSubkindSpec.
From SimplifyAgainstModel Require Import FlambdaModelExitsSpec
  FlambdaModelExitsProofs FlambdaModelParamsDroppedSpec
  SimplifyExprUpRelationSpec SimplifyExprUpRelationRwSpec.
Import ListNotations.

Lemma lookup_keep_combine (x : variable) (l : env) :
  forall (mask : list bool) (ps : list variable) (vs : list value),
    length mask = length ps -> length vs = length ps ->
    ~ In x (dropped mask ps) ->
    lookup x (combine (keep mask ps) (keep mask vs) ++ l)
    = lookup x (combine ps vs ++ l).
Proof.
  induction mask as [ | b mask IH]; intros ps vs Hm Hv Hd;
    destruct ps as [ | p ps]; destruct vs as [ | v vs];
    try discriminate; try reflexivity.
  cbn in Hm, Hv. injection Hm as Hm. injection Hv as Hv.
  destruct b; cbn [keep combine app lookup].
  - unfold dropped in Hd |- *. cbn in Hd.
    destruct (Pos.eqb x p); [reflexivity | ].
    apply IH; assumption.
  - unfold dropped in Hd. cbn in Hd.
    destruct (Pos.eqb_spec x p) as [-> | Hne].
    + exfalso. apply Hd. left. reflexivity.
    + apply IH; try assumption.
      intro Hin. apply Hd. right. exact Hin.
Qed.

Lemma eval_simples_length (vars : env) :
  forall (args : list simple) (vs : list value),
    eval_simples vars args = Some vs -> length vs = length args.
Proof.
  induction args as [ | a args IH]; intros vs H; cbn in H.
  - injection H as <-. reflexivity.
  - destruct (eval_simple vars a) as [v | ]; [ | discriminate].
    cbn in H. destruct (eval_simples vars args) as [vs' | ] eqn:E;
      [ | discriminate].
    cbn in H. injection H as <-. cbn. f_equal. apply IH. reflexivity.
Qed.

(* The exits of an [Apply_cont] run alone. *)
Lemma apply_cont_exit (ac : apply_cont) (vars : env) (statics : static_env)
    (hp : heap) (rd : read_record) (w : exit_world) :
  exits_world (alone (Apply_cont ac) vars statics hp rd) w ->
  exists vs : list value,
    eval_simples vars (ac_args ac) = Some vs
    /\ w = Exit_world (ac_continuation ac) vs statics hp rd.
Proof.
  intro Hw.
  change (ends (alone (Apply_cont ac) vars statics hp rd) (Leaves w)) in Hw.
  apply apply_cont_alone in Hw.
  destruct (eval_simples vars (ac_args ac)) as [vs | ]; [ | discriminate].
  injection Hw as ->. exists vs. split; reflexivity.
Qed.

Theorem relates_dropped_forwarded : relates_dropped_forwarded_statement.
Proof.
  intros R X U W I handler_of uacc after k mask target good tenv ac_m e'
    Hrel Hk Hrw Hsc Hla Hr.
  set (ps := handler_params (handler_of k)) in *.
  refine (rebuilt_answers_weaker good tenv _ after (Apply_cont ac_m) e' _ Hr).
  intros vars statics hp rd valuation w _ _ _ Hw.
  destruct (apply_cont_exit ac_m vars statics hp rd w Hw) as (vs & Hvs & ->).
  pose proof (eval_simples_length _ _ _ Hvs) as Hlv.
  destruct (Hrel k vars (Exit_world (ac_continuation ac_m) vs statics hp rd)
              Fails (eq_sym Hk))
    as [_ [_ [_ [_ [_ [_ [_ [_ [Hfit Hfree0]]]]]]]]].
  destruct (Hfit mask Hrw) as [Hlp _].
  pose proof (Hfree0 mask target Hrw Hsc) as Hfree.
  assert (Heval :
    eval_simples (combine (keep mask ps) (keep mask vs) ++ vars)
      (ac_args target)
    = eval_simples (combine ps vs ++ vars) (ac_args target)).
  { apply eval_simples_coincide. intros x Hx.
    apply lookup_keep_combine;
      [exact Hlp | rewrite Hlv, Hla; exact Hlp | ].
    intro Hd. apply (Hfree x Hd). unfold var_free_in_simples.
    apply Exists_exists. exists (Var x). split; [exact Hx | reflexivity]. }
  assert (Hrel' : forall o : ending,
             after vars (Exit_world (ac_continuation ac_m) vs statics hp rd) o
             <-> answers_closed
                   (answers_forwarded (cont_of X k) ps target after)
                   vars (Exit_world (ac_continuation ac_m) vs statics hp rd)
                   o).
  { intros o.
    destruct (Hrel k vars (Exit_world (ac_continuation ac_m) vs statics hp rd)
                o (eq_sym Hk))
      as [_ [_ [_ [_ [_ [_ [Hfr _]]]]]]].
    exact (Hfr mask target Hrw Hsc). }
  rewrite Hk in Hrel'.
  unfold answers_closed, answers_forwarded, answers_dropping,
    world_kept in *.
  cbn [exit_cont exit_values exit_statics exit_heap exit_reads] in *.
  rewrite Pos.eqb_refl in *.
  unfold keep_all_or in *.
  rewrite Heval.
  split.
  - intros o Ho. apply (proj2 (Hrel' o)). left. exact Ho.
  - intros [o Ho] Hnf. apply (proj1 (Hrel' o)) in Ho.
    destruct Ho as [Ho | Hfl].
    + exists o. exact Ho.
    + exfalso. apply Hnf. apply (proj2 (Hrel' Fails)). left. exact Hfl.
Qed.

Lemma among_keep (x : variable) :
  forall (mask : list bool) (ps : list variable),
    among x (keep mask ps) = true -> among x ps = true.
Proof.
  induction mask as [ | b mask IH]; intros ps H; destruct ps as [ | p ps];
    try discriminate; cbn in H |- *.
  - destruct b; discriminate.
  - destruct b; cbn in H.
    + apply orb_true_iff in H. apply orb_true_iff.
      destruct H as [H | H]; [left; exact H | right; exact (IH ps H)].
    + apply orb_true_iff. right. exact (IH ps H).
Qed.

Lemma distinct_keep :
  forall (mask : list bool) (ps : list variable),
    distinct ps = true -> distinct (keep mask ps) = true.
Proof.
  induction mask as [ | b mask IH]; intros ps H; destruct ps as [ | p ps];
    try reflexivity; cbn in H |- *.
  - destruct b; reflexivity.
  - apply andb_true_iff in H. destruct H as [Hn Hd].
    destruct b; cbn.
    + apply andb_true_iff. split; [ | exact (IH ps Hd)].
      apply negb_true_iff. apply negb_true_iff in Hn.
      destruct (among p (keep mask ps)) eqn:E; [ | reflexivity].
      rewrite (among_keep p mask ps E) in Hn. discriminate.
    + exact (IH ps Hd).
Qed.

Lemma keep_map' {A B : Type} (g : A -> B) :
  forall (mask : list bool) (l : list A),
    map g (keep mask l) = keep mask (map g l).
Proof.
  induction mask as [ | b mask IH]; intros l; destruct l as [ | a l];
    try reflexivity; cbn.
  - destruct b; reflexivity.
  - destruct b; cbn; [f_equal | ]; apply IH.
Qed.

Lemma kinds_eqb_keep (mask : list bool) (vs : list value)
    (kinds : list flambda_kind) :
  kinds_eqb (map kind_of_value vs) kinds = true ->
  kinds_eqb (map kind_of_value (keep mask vs)) (keep mask kinds) = true.
Proof.
  unfold kinds_eqb. intro H.
  destruct (list_eq_dec kind_eq_dec (map kind_of_value vs) kinds) as [E | _];
    [ | discriminate].
  rewrite keep_map', E.
  destruct (list_eq_dec kind_eq_dec (keep mask kinds) (keep mask kinds))
    as [_ | Hne]; [reflexivity | contradiction].
Qed.

Lemma keep_nil {A : Type} (mask : list bool) : keep mask (@nil A) = [].
Proof. destruct mask as [ | [ | ] mask]; reflexivity. Qed.

Lemma values_of_subkinds_nil (statics : static_env)
    (sks : list param_subkind) :
  values_of_subkinds statics [] sks = true.
Proof. destruct sks; reflexivity. Qed.

Lemma values_of_subkinds_keep (statics : static_env) :
  forall (mask : list bool) (vs : list value) (sks : list param_subkind),
    values_of_subkinds statics vs sks = true ->
    values_of_subkinds statics (keep mask vs) (keep mask sks) = true.
Proof.
  induction mask as [ | b mask IH]; intros vs sks H; [reflexivity | ].
  destruct vs as [ | v vs].
  { rewrite keep_nil. apply values_of_subkinds_nil. }
  destruct sks as [ | sk sks]; [destruct b; reflexivity | ].
  cbn in H. apply andb_true_iff in H. destruct H as [H1 H2].
  destruct b; cbn.
  - apply andb_true_iff. split; [exact H1 | exact (IH vs sks H2)].
  - exact (IH vs sks H2).
Qed.

Lemma bind_params_length (vars : env) :
  forall (ps : list variable) (vs : list value) (b : env),
    bind_params ps vs vars = Some b -> length ps = length vs.
Proof.
  intros ps. revert vars.
  induction ps as [ | p ps IH]; intros vars vs b H; destruct vs as [ | v vs];
    cbn in H; try discriminate; [reflexivity | ].
  cbn. f_equal. exact (IH _ _ _ H).
Qed.

Lemma bind_params_some :
  forall (ps : list variable) (vs : list value) (vars : env),
    length ps = length vs -> exists b, bind_params ps vs vars = Some b.
Proof.
  induction ps as [ | p ps IH]; intros vs vars H; destruct vs as [ | v vs];
    cbn in H |- *; try discriminate.
  - exists vars. reflexivity.
  - injection H as H. exact (IH vs _ H).
Qed.

Lemma keep_length_eq {A B : Type} :
  forall (mask : list bool) (l1 : list A) (l2 : list B),
    length l1 = length l2 -> length (keep mask l1) = length (keep mask l2).
Proof.
  induction mask as [ | b mask IH]; intros l1 l2 H;
    destruct l1 as [ | a l1]; destruct l2 as [ | c l2]; cbn in H |- *;
    try discriminate; try reflexivity; try (destruct b; reflexivity).
  injection H as H. destruct b; cbn; [f_equal | ]; apply IH; exact H.
Qed.

(* The start of the handler with the values that the mask keeps. *)
Lemma handler_start_kept (ps : list variable)
    (metadata metadata' : handler_metadata) (body : expr)
    (mask : list bool) (vars : env) (c : continuation) (vs : list value)
    (statics : static_env) (hp : heap) (rd : read_record) (b : env) :
  metadata_kept (Some mask) metadata metadata' ->
  distinct ps = true ->
  mask_fits (Some mask) ps body ->
  handler_start ps metadata vars (Exit_world c vs statics hp rd) = Some b ->
  exists b' : env,
    handler_start (keep mask ps) metadata' vars
      (Exit_world c (keep mask vs) statics hp rd) = Some b'
    /\ forall y : variable,
         var_free_in_expr y body -> lookup y b = lookup y b'.
Proof.
  intros [Hk Hsk] Hdist [Hlm Hfree] Hb.
  unfold handler_start in Hb |- *. cbn [exit_values exit_statics] in Hb |- *.
  destruct (kinds_eqb (map kind_of_value vs) (hm_params_kinds metadata)
            && values_of_subkinds statics vs (hm_params_subkinds metadata))
    eqn:Hc; [ | discriminate].
  apply andb_true_iff in Hc. destruct Hc as [Hc1 Hc2].
  rewrite Hk, Hsk. cbn [keep_all_or].
  rewrite (kinds_eqb_keep mask vs _ Hc1),
    (values_of_subkinds_keep statics mask vs _ Hc2).
  cbn [andb].
  pose proof (bind_params_length vars ps vs b Hb) as Hl.
  destruct (bind_params_some (keep mask ps) (keep mask vs) vars
              (keep_length_eq mask ps vs Hl)) as [b' Hb'].
  exists b'. split; [exact Hb' | ].
  intros y Hy.
  rewrite (bind_params_lookup ps vs vars b y Hdist Hb),
    (bind_params_lookup (keep mask ps) (keep mask vs) vars b' y
       (distinct_keep mask ps Hdist) Hb').
  symmetry. apply lookup_keep_combine; [exact Hlm | congruence | ].
  intro Hd. exact (Hfree y Hd Hy).
Qed.

Theorem relates_dropped_inlined : relates_dropped_inlined_statement.
Proof.
  intros R X U W I handler_of uacc after k mask handler' metadata' good tenv
    ac_m e' Hrel Hk Hsc Hrw Hinl Hmk Hdist Hla Hr.
  set (ps := handler_params (handler_of k)) in *.
  set (md := handler_metadata_of (handler_of k)) in *.
  set (body := handler_body (handler_of k)) in *.
  refine (rebuilt_answers_weaker good tenv _ after (Apply_cont ac_m) e' _ Hr).
  intros vars statics hp rd valuation w _ _ _ Hw.
  destruct (apply_cont_exit ac_m vars statics hp rd w Hw) as (vs & Hvs & ->).
  destruct (Hrel k vars (Exit_world (ac_continuation ac_m) vs statics hp rd)
              Fails (eq_sym Hk))
    as [_ [_ [_ [_ [_ [_ [_ [_ [Hfit0 _]]]]]]]]].
  pose proof (Hfit0 mask Hrw) as Hfit.
  assert (Hrel' : forall o : ending,
             after vars (Exit_world (ac_continuation ac_m) vs statics hp rd) o
             <-> answers_through (cont_of X k) ps md body after vars
                   (Exit_world (ac_continuation ac_m) vs statics hp rd) o).
  { intros o.
    destruct (Hrel k vars (Exit_world (ac_continuation ac_m) vs statics hp rd)
                o (eq_sym Hk))
      as [_ [_ [_ [_ [_ [_ [_ [Hti _]]]]]]]].
    exact (Hti mask handler' Hsc Hrw Hinl). }
  rewrite Hk in Hrel'.
  unfold answers_through, answers_dropping, world_kept, keep_all_or in *.
  cbn [exit_cont exit_values exit_statics exit_heap exit_reads] in *.
  rewrite Pos.eqb_refl in *.
  destruct (handler_start ps md vars
              (Exit_world (ac_continuation ac_m) vs statics hp rd))
    as [b | ] eqn:Hb.
  - destruct (handler_start_kept ps md metadata' body mask vars
                (ac_continuation ac_m) vs statics hp rd b Hmk Hdist Hfit Hb)
      as (b' & Hb' & Hag).
    rewrite Hb'.
    assert (Hsame : forall o' : ending,
               ends (alone body b statics hp rd) o'
               <-> ends (alone body b' statics hp rd) o')
      by (intros o'; exact (agree_ends body b b' statics hp rd o' Hag)).
    split.
    + intros o Hu. apply (proj2 (Hrel' o)). intros Hn Hc.
      destruct (Hu Hn Hc) as [Hwr | (w' & Hw' & Ha)].
      * left. exact (proj2 (Hsame Fails) Hwr).
      * right. exists w'. split; [exact (proj2 (Hsame (Leaves w')) Hw') | ].
        exact Ha.
    + intros [o Ho] Hnf. exists o. intros Hn Hc.
      destruct (proj1 (Hrel' o) Ho Hn Hc) as [Hwr | (w' & Hw' & Ha)].
      * exfalso. apply Hnf. apply (proj2 (Hrel' Fails)). intros _ _.
        left. exact Hwr.
      * right. exists w'. split; [exact (proj1 (Hsame (Leaves w')) Hw') | ].
        exact Ha.
  - split.
    + intros o _. apply (proj2 (Hrel' o)). intros _ _. exact Logic.I.
    + intros [o Ho] Hnf. exfalso. apply Hnf. apply (proj2 (Hrel' Fails)).
      intros _ _. exact Logic.I.
Qed.
