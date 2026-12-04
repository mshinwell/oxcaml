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


(* The proof of the statement of SimplifyApplyContInlineSpec.v. Nothing
   here needs review but that the theorem has the statement of its name.
   Nothing is assumed in this file: the readings, the groups of contracts
   and the premises of the statement are premises of the theorem. The
   rules of the monad that it uses are in SimplifyApplyContProofs.v. *)

From Stdlib Require Import ZArith List Setoid Bool.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaValueSpec FlambdaSemanticsSpec FlambdaSemanticsLawsProofs
  FlambdaExitWorldSpec FlambdaBindersSpec FlambdaMapSpec FlambdaNominalSpec
  FlambdaUnusedParamsSpec.
From OxCamlFlambda2 Require FlambdaApplySpec.
From OxCamlFlambda2Types Require Import FlambdaTypingEnv FlambdaTypingEnvSpec
  FlambdaTypingEnvRefinementSpec FlambdaTypingEnvRefinementProofs.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Simplify_apply_cont_expr SimplifyPort.Expr_builder.
Require SimplifyPort.env.Downwards_acc SimplifyPort.env.Upwards_acc
  SimplifyPort.env.Upwards_env.
From SimplifyPortAgainstModel Require Import FlambdaPortIntArithInvalidSpec
  FlambdaPortIntArithInvalidProofs SimplifyContractsSpec SimplifyTactics
  SimplifyExprReadingsSpec SimplifyExprContractsSpec
  SimplifyExprUpReadingsSpec SimplifyExprUpContractsSpec
  SimplifyExprInlineReadingsSpec SimplifyExprInlineContractsSpec
  SimplifyApplyContInlineSpec FlambdaModelParamsDroppedSpec
  FlambdaPortIntArithOtherSideResultSpec
  FlambdaModelExitsSpec FlambdaModelExitsProofs SimplifyApplyContProofs.
Import ListNotations.

(* ======================================================================== *)
(* The monad                                                                *)
(* ======================================================================== *)

(* The fold of two lists, one after the other. *)
Lemma if_returns_fold_app {E A : Type} (f : E -> A -> M A) (l1 l2 : list E)
    (a : A) (P Q : A -> Prop) :
  if_returns (fold_of_list f l1 a) P ->
  (forall a' : A, P a' -> if_returns (fold_of_list f l2 a') Q) ->
  if_returns (fold_of_list f (l1 ++ l2) a) Q.
Proof.
  intros H1 H2 n s. specialize (H1 n s). revert a s H1.
  induction l1 as [ | e l1 IH]; intros a s H1.
  - cbn [app]. unfold wp, ends in H1. cbn [fold_of_list] in H1.
    rewrite run_ret in H1. exact (H2 a H1 n s).
  - cbn [app fold_of_list] in *. unfold wp, ends in *. rewrite run_bind in *.
    destruct (run (f e a) n s) as [a' s' | e' s' | ]; [ | exact I | exact I].
    exact (IH a' s' H1).
Qed.

(* What holds of the elements of three lists, place by place. *)
Fixpoint triples_ok {A B C : Type} (P : A -> B -> C -> Prop) (l1 : list A)
    (l2 : list B) (l3 : list C) {struct l1} : Prop :=
  match l1, l2, l3 with
  | [], [], [] => True
  | a :: l1, b :: l2, c :: l3 => P a b c /\ triples_ok P l1 l2 l3
  | _, _, _ => False
  end.

(* What holds of every answer of a call holds of an answer of it. *)
Lemma answer_if_returns {A : Type} (m : M A) (Q : A -> Prop) (a : A) :
  if_returns m Q -> answer_of m a -> Q a.
Proof.
  intros Hm (n & s & s' & Hrun). specialize (Hm n s). unfold wp, ends in Hm.
  rewrite Hrun in Hm. exact Hm.
Qed.

(* The answer of a map of two lists, each element an answer of the
   function at its place: what holds of every answer of the function on
   two elements holds place by place. *)
Lemma triples_of_answers {A B C : Type} (f : A -> B -> M C)
    (P : A -> B -> C -> Prop) :
  forall (l1 : list A) (l2 : list B) (l' : list C),
    length l' = length l1 -> length l' = length l2 ->
    (forall (j : nat) (c : C),
       nth_error l' j = Some c ->
       exists (a : A) (b : B),
         nth_error l1 j = Some a /\ nth_error l2 j = Some b
         /\ answer_of (f a b) c) ->
    (forall (a : A) (b : B), In a l1 -> In b l2 -> if_returns (f a b) (P a b))
    -> triples_ok P l1 l2 l'.
Proof.
  induction l1 as [ | a l1 IH]; intros [ | b l2] [ | c l'] H1 H2 Hnth Hf;
    cbn in H1, H2; try discriminate; cbn.
  - exact I.
  - destruct (Hnth 0 c eq_refl) as (a0 & b0 & Ha0 & Hb0 & Hans).
    cbn in Ha0, Hb0. injection Ha0 as <-. injection Hb0 as <-.
    split.
    + exact (answer_if_returns _ _ _ (Hf a b (or_introl eq_refl)
                                        (or_introl eq_refl)) Hans).
    + apply IH.
      * injection H1 as H1. exact H1.
      * injection H2 as H2. exact H2.
      * intros j c' Hj. exact (Hnth (S j) c' Hj).
      * intros a' b' Ha' Hb'. exact (Hf a' b' (or_intror Ha') (or_intror Hb')).
Qed.

(* ======================================================================== *)
(* The model                                                                *)
(* ======================================================================== *)

Lemma is_own_true (x : variable) (a : simple) :
  is_own x a = true <-> a = Var x.
Proof.
  destruct a as [y | sy | c]; cbn; split; intro H; try discriminate.
  - apply Pos.eqb_eq in H. subst. reflexivity.
  - injection H as ->. apply Pos.eqb_refl.
Qed.

Lemma own_mask_cons (x : variable) (xs : list variable) (a : simple)
    (args : list simple) :
  own_mask (x :: xs) (a :: args) = negb (is_own x a) :: own_mask xs args.
Proof. reflexivity. Qed.

Lemma own_mask_length (xs : list variable) (args : list simple) :
  length xs = length args -> length (own_mask xs args) = length xs.
Proof.
  intros H. unfold own_mask. rewrite length_map, length_combine, H.
  apply Nat.min_id.
Qed.

(* A pair that the mask drops is a parameter and its own variable. *)
Lemma own_mask_dropped (xs : list variable) :
  forall (args : list simple) (x : variable) (a : simple),
    In (x, a) (dropped (own_mask xs args) (combine xs args)) -> a = Var x.
Proof.
  unfold dropped.
  induction xs as [ | y xs IH]; intros [ | b args] x a Hin; cbn in Hin;
    try contradiction.
  destruct (is_own y b) eqn:E; cbn in Hin.
  - destruct Hin as [Heq | Hin]; [ | exact (IH args x a Hin)].
    injection Heq as <- <-. apply is_own_true. exact E.
  - exact (IH args x a Hin).
Qed.

Lemma in_without_one (y x : variable) (l : list variable) :
  In y (without [x] l) <-> In y l /\ y <> x.
Proof.
  unfold without. rewrite filter_In. unfold among. cbn.
  rewrite orb_false_r, negb_true_iff, Pos.eqb_neq. reflexivity.
Qed.

(* ======================================================================== *)
(* The [Let]s of the parameters                                             *)
(* ======================================================================== *)

Section Lets.

Variables (R : readings) (X : expr_readings) (U : up_readings)
  (I : inline_readings).

(* What is kept along the [Let]s made: the term reads as [h], the free
   names of the accumulator read as those of [h], and the accumulator
   is made from [c0] and rebuilds terms. *)
Definition lets_inv (c0 : SimplifyPort.decl.Downwards_acc.t) (h : expr)
    (acc : SimplifyPort.decl.Rebuilt_expr.t * SimplifyPort.decl.Upwards_acc.t)
    : Prop :=
  rebuilt_reads X (fst acc) h
  /\ names_read U
       (SimplifyPort.env.Upwards_acc.name_occurrences (ua_text X (snd acc)))
       (free_variables_of_expr h)
  /\ SimplifyPort.env.Upwards_acc.creation_dacc (ua_text X (snd acc)) = c0
  /\ uacc_rebuilds X I (snd acc).

(* The binding that Simplify's text makes for a parameter of variable
   [v], read as [x], and an argument [s], read as [a]. *)
Definition binding_ok (x : variable) (a : simple)
    (s : SimplifyPort.decl.Simple.t) (v : SimplifyPort.decl.Variable_.t)
    (b : SimplifyPort.decl.Simplified_named.binding_to_place) : Prop :=
  if is_own x a
  then b = SimplifyPort.decl.Simplified_named.Delete_binding
             (Some (SimplifyPort.decl.Flambda.Simple s))
  else
    exists (bv : SimplifyPort.decl.Bound_var.t)
      (sn : SimplifyPort.decl.Simplified_named.t),
      b = SimplifyPort.decl.Simplified_named.Keep_binding
            (SimplifyPort.decl.Bound_pattern.Singleton bv) sn
            (Some (SimplifyPort.decl.Flambda.Simple s))
      /\ bv_var I bv = v
      /\ bv_mode I bv = SimplifyPort.decl.Name_mode.normal
      /\ SimplifyPort.decl.Simplified_named.named sn
         = SimplifyPort.decl.Simplified_named.Simple s
      /\ names_read U (SimplifyPort.decl.Simplified_named.free_names sn)
           (free_variables_of_simple a).

Fixpoint entries_ok (ps : list SimplifyPort.decl.Bound_parameter.t)
    (ss : list SimplifyPort.decl.Simple.t) (xs : list variable)
    (args : list simple)
    (bs : list SimplifyPort.decl.Simplified_named.binding_to_place)
    {struct ps} : Prop :=
  match ps, ss, xs, args, bs with
  | [], [], [], [], [] => True
  | p :: ps, s :: ss, x :: xs, a :: args, b :: bs =>
    var_of I (bp_var I p) = Some x /\ simple_reads R s a
    /\ binding_ok x a s (bp_var I p) b /\ entries_ok ps ss xs args bs
  | _, _, _, _, _ => False
  end.

Definition kinds_of (ps : list SimplifyPort.decl.Bound_parameter.t)
    : list flambda_kind :=
  map (fun p => var_kind I (bp_var I p)) ps.

(* THE FOLD OF THE BINDINGS, from the last: the term is the [Let]s of
   the parameters that the mask keeps around [h]. *)
Lemma fold_lets
    (g : SimplifyPort.decl.Simplified_named.binding_to_place ->
         SimplifyPort.decl.Rebuilt_expr.t * SimplifyPort.decl.Upwards_acc.t ->
         M (SimplifyPort.decl.Rebuilt_expr.t
            * SimplifyPort.decl.Upwards_acc.t))
    (c0 : SimplifyPort.decl.Downwards_acc.t) :
  (forall acc s,
     if_returns
       (g (SimplifyPort.decl.Simplified_named.Delete_binding
             (Some (SimplifyPort.decl.Flambda.Simple s))) acc)
       (fun r => r = acc)) ->
  (forall h acc bv sn s a x,
     lets_inv c0 h acc ->
     var_of I (bv_var I bv) = Some x ->
     bv_mode I bv = SimplifyPort.decl.Name_mode.normal ->
     SimplifyPort.decl.Simplified_named.named sn
     = SimplifyPort.decl.Simplified_named.Simple s ->
     names_read U (SimplifyPort.decl.Simplified_named.free_names sn)
       (free_variables_of_simple a) ->
     simple_reads R s a ->
     if_returns
       (g (SimplifyPort.decl.Simplified_named.Keep_binding
             (SimplifyPort.decl.Bound_pattern.Singleton bv) sn
             (Some (SimplifyPort.decl.Flambda.Simple s))) acc)
       (lets_inv c0 (Let x (var_kind I (bv_var I bv)) (Simple a) h))) ->
  forall ps ss xs args bs,
    entries_ok ps ss xs args bs ->
    forall h acc,
      lets_inv c0 h acc ->
      if_returns (fold_of_list g (rev bs) acc)
        (lets_inv c0
           (FlambdaApplySpec.let_params (keep (own_mask xs args) xs)
              (keep (own_mask xs args) (kinds_of ps))
              (keep (own_mask xs args) args) h)).
Proof.
  intros Hdel Hkeep.
  induction ps as [ | p ps IH];
    intros [ | s ss] [ | x xs] [ | a args] [ | b bs] Hok h acc Hinv;
    cbn in Hok; try contradiction.
  - cbn. m_ret. exact Hinv.
  - destruct Hok as (Hx & Hs & Hb & Hrest). cbn [rev].
    apply (if_returns_fold_app g (rev bs) [b] acc _ _
             (IH ss xs args bs Hrest h acc Hinv)).
    intros acc' Hinv'. cbn [fold_of_list]. rewrite own_mask_cons.
    unfold binding_ok in Hb. destruct (is_own x a) eqn:E; cbn [negb keep].
    + subst b. eapply if_returns_bind; [exact (Hdel acc' s) | ].
      intros r ->. m_ret. exact Hinv'.
    + destruct Hb as (bv & sn & -> & Hv & Hm & Hn & Hnames).
      eapply if_returns_bind.
      * apply (Hkeep _ acc' bv sn s a x Hinv'); try assumption.
        rewrite Hv. exact Hx.
      * intros r Hr. m_ret. unfold kinds_of. cbn [map keep].
        rewrite Hv in Hr. exact Hr.
Qed.

End Lets.

(* The accumulator rebuilds terms where another one made from the same
   accumulator does. *)
Lemma uacc_rebuilds_same (X : expr_readings) (I : inline_readings)
    (u u' : SimplifyPort.decl.Upwards_acc.t) :
  SimplifyPort.env.Upwards_acc.creation_dacc (ua_text X u')
  = SimplifyPort.env.Upwards_acc.creation_dacc (ua_text X u) ->
  uacc_rebuilds X I u -> uacc_rebuilds X I u'.
Proof.
  intros Hc H. unfold uacc_rebuilds,
    SimplifyPort.env.Upwards_acc.are_rebuilding_terms in *.
  rewrite Hc. exact H.
Qed.

(* ONE [Let]: [create_let] of a parameter bound to its argument. *)
Lemma create_let_step (R : readings) (X : expr_readings) (U : up_readings)
    (I : inline_readings) (TM : up_terms R X U) (IT : inline_texts X)
    (IM : inline_terms R X U I) (c0 : SimplifyPort.decl.Downwards_acc.t)
    (h : expr) (re : SimplifyPort.decl.Rebuilt_expr.t)
    (ua : SimplifyPort.decl.Upwards_acc.t)
    (bv : SimplifyPort.decl.Bound_var.t) (s : SimplifyPort.decl.Simple.t)
    (fnd : SimplifyPort.decl.Name_occurrences.t)
    (cmd : SimplifyPort.decl.Cost_metrics.t) (a : simple) (x : variable) :
  lets_inv X U I c0 h (re, ua) ->
  var_of I (bv_var I bv) = Some x ->
  bv_mode I bv = SimplifyPort.decl.Name_mode.normal ->
  names_read U fnd (free_variables_of_simple a) ->
  simple_reads R s a ->
  if_returns
    (SimplifyPort.Expr_builder.create_let ua
       (SimplifyPort.decl.Bound_pattern.Singleton bv)
       (SimplifyPort.decl.Flambda.Simple s) fnd re cmd)
    (lets_inv X U I c0 (Let x (var_kind I (bv_var I bv)) (Simple a) h)).
Proof.
  intros (Hre & Hnames & Hc & Hreb) Hx Hmode Hfnd Hs.
  cbn [fst snd] in Hre, Hnames, Hc, Hreb.
  unfold SimplifyPort.Expr_builder.create_let.
  eapply if_returns_bind; [exact (bound_pattern_name_mode R X U I IM bv) | ].
  intros nm Hnm. rewrite Hnm, Hmode.
  eapply if_returns_bind; [exact (name_mode_normal R X U I IM) | ].
  intros ip ->.
  eapply if_returns_bind;
    [exact (rat_ret _ _ _ (text_ua_name_occurrences X IT ua)) | ].
  intros fnb Hfnb. cbv beta in Hfnb. subst fnb.
  cbn [negb]. m_pure.
  repeat m_assoc.
  eapply if_returns_bind.
  { refine (rat_if_returns _ _ _ _
              (bound_pattern_fold_singleton R X U I IM _ bv _ _) _).
    eapply if_returns_bind; [exact (bound_var_var R X U I IM bv) | ].
    intros v ->.
    exact (names_remove_var R X U I IM _ _ x Hx). }
  intros c1 Hc1. cbv beta in Hc1.
  eapply if_returns_bind; [exact (names_union R X U TM c1 fnd) | ].
  intros c2 Hc2. cbv beta in Hc2.
  repeat m_assoc. m_any cmx.
  eapply if_returns_bind.
  { refine (rat_if_returns _ _ _
              (fun t' =>
                 SimplifyPort.env.Upwards_acc.name_occurrences t' = c2
                 /\ SimplifyPort.env.Upwards_acc.creation_dacc t'
                    = SimplifyPort.env.Upwards_acc.creation_dacc
                        (ua_text X ua))
              (text_ua_add_cost_metrics_and_with_name_occurrences X IT ua
                 cmx c2) _).
    unfold SimplifyPort.env.Upwards_acc
      .add_cost_metrics_and_with_name_occurrences.
    m_any cm'. m_ret. cbn. auto. }
  intros ua1 (Hn1 & Hc1').
  repeat m_assoc. m_any art0. repeat m_assoc. m_any b0.
  eapply (if_returns_bind _ _ (fun u => u = ua1)).
  { destruct b0.
    - m_ret. reflexivity.
    - unfold SimplifyPort.Expr_builder.add_set_of_closures_offsets.
      exact (named_fold_simple R X U I IM _ s ua1 _ _). }
  intros ua2 ->.
  assert (Hreb1 : uacc_rebuilds X I ua1).
  { apply (uacc_rebuilds_same X I ua ua1); [ | exact Hreb].
    rewrite Hc1'. reflexivity. }
  eapply if_returns_bind.
  { exact (rat_if_returns _ _ _ _ (text_ua_are_rebuilding_terms X IT ua1)
             Hreb1). }
  intros art Hart. cbv beta in Hart.
  eapply if_returns_bind;
    [exact (re_create_let R X U I IM art bv s re _ x a h Hart Hx Hs Hre) | ].
  intros re' Hre'. m_ret.
  unfold lets_inv. cbn [fst snd].
  split; [exact Hre' | ].
  split; [ | split; [rewrite Hc1'; exact Hc | exact Hreb1]].
  unfold names_read in *. rewrite Hn1. intros y.
  rewrite Hc2, Hc1, (Hnames y), (Hfnd y). cbn [free_variables_of_expr
    free_variables_of_named]. rewrite in_app_iff, in_without_one. tauto.
Qed.

(* What the map of the text makes of a parameter and an argument, where
   both read. *)
Definition binding_of (R : readings) (U : up_readings) (I : inline_readings)
    (p : SimplifyPort.decl.Bound_parameter.t)
    (s : SimplifyPort.decl.Simple.t)
    (b : SimplifyPort.decl.Simplified_named.binding_to_place) : Prop :=
  match var_of I (bp_var I p), simple_of R s with
  | Some x, Some a => binding_ok U I x a s (bp_var I p) b
  | _, _ => True
  end.

Lemma entries_of (R : readings) (U : up_readings) (I : inline_readings) :
  forall ps ss bs xs args,
    triples_ok (binding_of R U I) ps ss bs ->
    Forall2 (fun p x => var_of I (bp_var I p) = Some x) ps xs ->
    Forall2 (simple_reads R) ss args ->
    entries_ok R U I ps ss xs args bs.
Proof.
  induction ps as [ | p ps IH]; intros [ | s ss] [ | b bs] xs args Ht Hx Hs;
    cbn in Ht; try contradiction.
  - inversion Hx; subst. inversion Hs; subst. exact Logic.I.
  - destruct Ht as [Hb Ht].
    destruct xs as [ | x xs]; [inversion Hx | ].
    destruct args as [ | a args]; [inversion Hs | ].
    assert (Hpx : var_of I (bp_var I p) = Some x) by (inversion Hx; auto).
    assert (Hxs : Forall2 (fun p x => var_of I (bp_var I p) = Some x) ps xs)
      by (inversion Hx; auto).
    assert (Hsa : simple_reads R s a) by (inversion Hs; auto).
    assert (Hss : Forall2 (simple_reads R) ss args) by (inversion Hs; auto).
    cbn. unfold binding_of in Hb. unfold simple_reads in Hsa.
    rewrite Hpx, Hsa in Hb.
    split; [exact Hpx | split; [exact Hsa | split; [exact Hb | ]]].
    exact (IH ss bs xs args Ht Hxs Hss).
Qed.

Lemma inline_core (R : readings) (X : expr_readings) (U : up_readings)
    (I : inline_readings) (A : apply_conts X) (T : up_texts X)
    (TM : up_terms R X U) (IT : inline_texts X) (IM : inline_terms R X U I)
    (CS : create_simple_is_simple) (SE : simple_equal_is_equality R)
    (uacc : SimplifyPort.decl.Upwards_acc.t)
    (bp : SimplifyPort.decl.Bound_parameters.t)
    (re : SimplifyPort.decl.Rebuilt_expr.t)
    (fno : SimplifyPort.decl.Name_occurrences.t)
    (cm : SimplifyPort.decl.Cost_metrics.t)
    (t : SimplifyPort.decl.Apply_cont_expr.t)
    (k3 : SimplifyPort.decl.Continuation.t)
    (args3 : list SimplifyPort.decl.Simple.t)
    (params : list variable) (handler' : expr) (args_m : list simple) :
  ac_parts X t = (k3, args3, None) ->
  Forall2 (simple_reads R) args3 args_m ->
  params_read I bp params ->
  rebuilt_reads X re handler' ->
  names_read U fno (free_variables_of_expr handler') ->
  uacc_rebuilds X I uacc ->
  if_returns
    (SimplifyPort.Simplify_apply_cont_expr.inline_linearly_used_continuation
       uacc bp re fno cm t)
    (fun tr =>
       match tr with
       | T3 e _ no =>
         length params = length args_m
         /\ rebuilt_reads X e
              (FlambdaApplySpec.let_params
                 (keep (own_mask params args_m) params)
                 (keep (own_mask params args_m) (params_kinds I bp))
                 (keep (own_mask params args_m) args_m) handler')
         /\ names_read U no
              (free_variables_of_expr
                 (FlambdaApplySpec.let_params
                    (keep (own_mask params args_m) params)
                    (keep (own_mask params args_m) (params_kinds I bp))
                    (keep (own_mask params args_m) args_m) handler'))
       end).
Proof.
  intros Ht Hargs Hpar Hre Hfno Hreb.
  unfold
    SimplifyPort.Simplify_apply_cont_expr.inline_linearly_used_continuation.
  eapply if_returns_bind;
    [exact (rat_ret _ _ _ (bps_to_list R X U I IM bp)) | ].
  intros ps Hps. cbv beta in Hps. subst ps.
  unfold seq. repeat m_assoc. m_any tr0. m_any u0.
  eapply if_returns_bind; [exact (rat_ret _ _ _ (ac_get_args X A t)) | ].
  intros a3 Ha3. cbv beta in Ha3. rewrite Ht in Ha3. cbn in Ha3. subst a3.
  repeat m_assoc.
  eapply if_returns_bind;
    [exact (list_compare_lengths R X U I IM _ _ (bps_list I bp) args3) | ].
  intros c Hc.
  destruct (c <>? 0%Z) eqn:Ec.
  { apply (if_returns_bind _ _ (fun _ => False)); [ | intros _ []].
    m_any t2. m_any t3. apply if_returns_never. intros n s a s'.
    apply fatal_errorf_args_never_returns. }
  assert (Hlen : length (bps_list I bp) = length args3).
  { apply Hc. unfold int_neq in Ec. apply negb_false_iff, Z.eqb_eq in Ec.
    exact Ec. }
  m_pure.
  eapply (if_returns_bind _ _
            (triples_ok (binding_of R U I) (bps_list I bp) args3)).
  { eapply if_returns_weaken;
      [exact (listlabels_map2 R X U I IM _ _ _ _ _ _) | ].
    intros l' (Hl1 & Hl2 & Hnth).
    apply (triples_of_answers _ _ _ _ _ Hl1 Hl2 Hnth).
    intros p s _ _. unfold binding_of.
    destruct (var_of I (bp_var I p)) as [x | ] eqn:Ex;
      [ | apply if_returns_any; intros; exact Logic.I].
    destruct (simple_of R s) as [a | ] eqn:Ea;
      [ | apply if_returns_any; intros; exact Logic.I].
    change (simple_reads R s a) in Ea.
    apply (if_returns_weaken _ (fun b => binding_ok U I x a s (bp_var I p) b));
      [ | intros b Hb; exact Hb].
    eapply if_returns_bind; [exact (bp_var_and_uid R X U I IM p) | ].
    intros [v uid] Hv. cbn in Hv. subst v.
    eapply if_returns_bind; [exact (CS s) | ].
    intros nmd ->.
    eapply if_returns_bind; [exact (simple_var R X U I IM _ x Ex) | ].
    intros t1 Ht1.
    eapply if_returns_bind;
      [exact (SE s t1 a (Var x) Ea Ht1) | ].
    intros e He. unfold binding_ok.
    destruct e.
    - m_ret. assert (Hown : is_own x a = true).
      { apply is_own_true, He. reflexivity. }
      rewrite Hown. reflexivity.
    - assert (Hown : is_own x a = false).
      { destruct (is_own x a) eqn:E; [ | reflexivity].
        apply is_own_true, He in E. discriminate E. }
      rewrite Hown.
      repeat m_assoc.
      eapply if_returns_bind;
        [exact (bound_var_create R X U I IM _ uid _) | ].
      intros bv (Hbv1 & Hbv2).
      eapply if_returns_bind;
        [exact (bound_pattern_singleton R X U I IM bv) | ].
      intros pt ->.
      repeat m_assoc. m_any ue. m_any mw.
      eapply if_returns_bind;
        [exact (sn_create_simple R X U I IM mw s a Ea) | ].
      intros sn (Hsn1 & Hsn2). m_ret.
      exists bv, sn. auto. }
  intros bs Hbs.
  assert (Hent : entries_ok R U I (bps_list I bp) args3 params args_m bs)
    by exact (entries_of R U I _ _ _ _ _ Hbs Hpar Hargs).
  set (c0 := SimplifyPort.env.Upwards_acc.creation_dacc (ua_text X uacc)).
  repeat m_assoc.
  eapply if_returns_bind.
  { refine (rat_if_returns _ _ _
              (fun t' =>
                 SimplifyPort.env.Upwards_acc.name_occurrences t' = fno
                 /\ SimplifyPort.env.Upwards_acc.creation_dacc t' = c0)
              (text_ua_with_name_occurrences X IT uacc fno) _).
    unfold SimplifyPort.env.Upwards_acc.with_name_occurrences.
    eapply if_returns_bind; [exact (phys_equal_names R X U I IM _ _) | ].
    intros e He. destruct e; m_ret.
    - split; [symmetry; apply He; reflexivity | reflexivity].
    - cbn. split; reflexivity. }
  intros u1 (Hn1 & Hc1).
  eapply if_returns_bind.
  { refine (rat_if_returns _ _ _
              (fun t' =>
                 SimplifyPort.env.Upwards_acc.name_occurrences t' = fno
                 /\ SimplifyPort.env.Upwards_acc.creation_dacc t' = c0)
              (text_ua_with_cost_metrics X IT cm u1) _).
    unfold SimplifyPort.env.Upwards_acc.with_cost_metrics.
    m_ret. cbn. split; assumption. }
  intros u2 (Hn2 & Hc2).
  set (m := own_mask params args_m).
  set (e0 := FlambdaApplySpec.let_params (keep m params)
               (keep m (params_kinds I bp)) (keep m args_m) handler').
  eapply if_returns_bind.
  { refine (rat_if_returns _ _ _ (lets_inv X U I c0 e0)
              (text_eb_make_new_let_bindings X IT u2 bs re) _).
    unfold SimplifyPort.Expr_builder.make_new_let_bindings. cbv zeta.
    eapply if_returns_bind;
      [exact (rat_ret _ _ _ (list_rev R X U I IM _ bs)) | ].
    intros l Hl. cbv beta in Hl. subst l.
    refine (rat_if_returns _ _ _ (lets_inv X U I c0 e0)
              (listlabels_fold_left R X U I IM _ _ _ _ _) _).
    refine (fold_lets R X U I _ c0 _ _ (bps_list I bp) args3 params args_m bs
              Hent handler' (re, u2) _).
    - intros [r0 u0'] s0. cbv beta. m_pure. m_ret. reflexivity.
    - intros h0 [r0 u0'] bv sn s0 a0 x0 Hinv Hx0 Hm0 Hn0 Hnr0 Hs0.
      cbv beta. m_pure.
      destruct sn as [nd cmd fnd]. cbn in Hn0, Hnr0. subst nd.
      m_pure.
      eapply if_returns_bind; [exact (sn_to_named_simple R X U I IM s0) | ].
      intros n0 ->.
      eapply if_returns_bind;
        [exact (create_let_step R X U I TM IT IM c0 h0 r0 u0' bv s0 fnd cmd
                  a0 x0 Hinv Hx0 Hm0 Hnr0 Hs0) | ].
      intros [r1 u1'] Hr1. m_ret. exact Hr1.
    - unfold lets_inv. cbn [fst snd].
      split; [exact Hre | split; [rewrite Hn2; exact Hfno | split]].
      + exact Hc2.
      + apply (uacc_rebuilds_same X I uacc u2); [ | exact Hreb].
        rewrite Hc2. reflexivity. }
  intros [e u3] He3. cbv beta iota.
  destruct He3 as (He3 & Hn3 & _ & _). cbn [fst snd] in He3, Hn3.
  eapply if_returns_bind;
    [exact (rat_ret _ _ _ (text_ua_name_occurrences X IT u3)) | ].
  intros no Hno. cbv beta in Hno. subst no.
  m_any cm3. m_ret.
  split; [ | split; [exact He3 | exact Hn3]].
  unfold params_read in Hpar.
  rewrite <- (Forall2_length Hpar), Hlen. exact (Forall2_length Hargs).
Qed.

(* ======================================================================== *)
(* The theorem                                                              *)
(* ======================================================================== *)

Theorem rebuild_apply_cont_inlined : rebuild_apply_cont_inlined_statement.
Proof.
  intros R X U I C A T TM IT IM CS SE good good' tenv target_env after
    params metadata handler handler' names ac_m ac args id uacc
    after_rebuild Q
    Hdesc Htrap Hspec Hsc Hrw Hinl Hreb Hdist Hcap Hstarts Hstable Hhandler
    Hnames Hafter.
  destruct Hdesc as [Hac (args_m' & Hargs & Hcan)].
  unfold apply_cont_reads in Hac.
  destruct (ac_parts X ac) as [[cont args0] trap] eqn:Hp.
  cbn [fst snd] in Hspec, Hsc, Hrw, Hinl.
  destruct Hac as (Hk & Hargs0 & Htr).
  rewrite Htrap in Htr. destruct trap as [t | ]; [destruct t; contradiction | ].
  destruct Hinl as (bp & hre & fno & hcm & Ecie & Hpar & Hkinds & Hhre & Hfno).
  unfold SimplifyPort.Simplify_apply_cont_expr.rebuild_apply_cont.
  eapply if_returns_bind; [exact (rat_ret _ _ _ (text_ua_uenv X T uacc)) | ].
  intros uenv Hu. cbv beta in Hu. subst uenv.
  repeat m_assoc.
  eapply if_returns_bind;
    [exact (rat_ret _ _ _ (ac_get_continuation X A ac)) | ].
  intros c Hc. cbv beta in Hc. rewrite Hp in Hc. cbn in Hc. subst c.
  eapply if_returns_bind.
  { refine (if_returns_match_exn _ _ _ _ (fun _ => False) _ _ _ _).
    - eapply if_returns_bind;
        [exact (rat_if_returns _ _ _ _ (text_ua_specialization_map X T uacc)
                  (rat_ret _ _ _ (text_da_specialization_map X T _))) | ].
      intros m Hm. cbv beta in Hm. subst m.
      exact (callsite_find_none R X U TM _ cont id Hspec).
    - intros u. apply (if_returns_ret _ (fun p => p = (cont, ac))).
      reflexivity.
    - intros a []. }
  intros p Hp'. cbv beta in Hp'. subst p. cbv beta iota.
  repeat m_assoc. m_any tmp. m_any is_cold.
  eapply if_returns_bind; [exact (ac_update_args R X U TM ac args) | ].
  intros ac1 Hac1. rewrite Hp in Hac1. cbn in Hac1.
  eapply if_returns_bind;
    [exact (rat_if_returns _ _ _ _ (text_ue_find_apply_cont_rewrite X T _ cont)
              (rat_ret _ _ _ (cmap_find_opt X C _ cont _))) | ].
  intros r Hr. cbv beta in Hr. unfold rewrite_of, ue_of in Hrw.
  rewrite Hrw in Hr. subst r.
  repeat m_assoc.
  eapply if_returns_bind;
    [exact (clear_demoted_no_trap R X U TM uacc ac1
              (f_equal snd Hac1)) | ].
  intros ac2 Hac2. rewrite Hac1 in Hac2. cbv iota.
  repeat m_assoc.
  eapply if_returns_bind; [exact (rat_ret _ _ _ (text_ua_uenv X T uacc)) | ].
  intros uenv Hu. cbv beta in Hu. subst uenv.
  eapply if_returns_bind.
  { refine (rat_if_returns _ _ _
              (fun r => r = SimplifyPort.Expr_builder.Apply_cont ac2)
              (text_eb_no_rewrite_apply_cont X T _ ac2) _).
    unfold SimplifyPort.Expr_builder.no_rewrite_apply_cont,
      SimplifyPort.Expr_builder.apply_continuation_shortcuts.
    repeat m_assoc.
    eapply if_returns_bind;
      [exact (rat_ret _ _ _ (ac_import_continuation R X U TM ac2)) | ].
    intros c Hc. cbv beta in Hc. rewrite Hac2 in Hc. cbn in Hc. subst c.
    repeat m_assoc.
    eapply if_returns_bind.
    { refine (rat_if_returns _ _ _ (fun o => o = None)
                (text_ue_find_continuation_shortcut X T _ cont) _).
      unfold SimplifyPort.env.Upwards_env.find_continuation_shortcut.
      eapply if_returns_bind;
        [exact (rat_ret _ _ _ (cmap_find_or_null R X U TM _ cont _)) | ].
      intros o Ho. cbv beta in Ho. unfold shortcut_of, ue_of in Hsc.
      rewrite Hsc in Ho. subst o. cbn. m_ret. reflexivity. }
    intros o Ho. cbv beta in Ho. subst o. cbv iota. m_pure. m_ret.
    reflexivity. }
  intros r Hr. cbv beta in Hr.
  destruct r; cbn in Hr; try discriminate. injection Hr as <-.
  cbv beta iota.
  set (mask := own_mask params args_m').
  set (e0 := FlambdaApplySpec.let_params (keep mask params)
               (keep mask (hm_params_kinds metadata)) (keep mask args_m')
               handler').
  eapply (if_returns_bind _ _
            (fun tr =>
               match tr with
               | T3 re cm no =>
                 rebuilt_reads X re e0
                 /\ rebuilt_under good tenv
                      (answers_through (ac_continuation ac_m) params metadata
                         handler after)
                      (Apply_cont ac_m) e0
                 /\ names_read U no (free_variables_of_expr e0)
               end)).
  { repeat m_assoc.
    eapply if_returns_bind;
      [exact (rat_ret _ _ _ (ac_get_continuation X A t)) | ].
    intros c Hc. cbv beta in Hc. rewrite Hac2 in Hc. cbn in Hc. subst c.
    eapply if_returns_bind.
    { refine (rat_if_returns _ _ _
                (fun c => c = SimplifyPort.decl.Continuation_in_env
                                .Linearly_used_and_inlinable bp hre fno hcm)
                (text_ue_find_continuation X T _ cont) _).
      unfold SimplifyPort.env.Upwards_env.find_continuation.
      refine (if_returns_match_exn _ _ _ _
                (fun c => c = SimplifyPort.decl.Continuation_in_env
                                .Linearly_used_and_inlinable bp hre fno hcm)
                _ _ _ _).
      - exact (rat_ret _ _ _ (cmap_find_found R X U TM _ cont _ _ Ecie)).
      - intros u. apply if_returns_never. intros n s a s'.
        apply fatal_errorf_args_never_returns.
      - intros a Ha. m_ret. exact Ha. }
    intros c Hc. cbv beta in Hc. subst c. cbv iota.
    eapply (if_returns_bind _ _ (fun h => rebuilt_reads X h handler')).
    { destruct is_cold.
      - exact (re_mark_as_cold R X U I IM hre handler' Hhre).
      - m_ret. exact Hhre. }
    intros hre' Hhre'.
    eapply if_returns_weaken.
    { exact (inline_core R X U I A T TM IT IM CS SE uacc bp hre' fno hcm t
               cont args params handler' args_m' Hac2 Hargs Hpar Hhre' Hfno
               Hreb). }
    intros [e1 cm1 no1] (Hlen & He1 & Hn1).
    rewrite Hkinds in He1, Hn1. fold mask in He1, Hn1. fold e0 in He1, Hn1.
    split; [exact He1 | split; [ | exact Hn1]].
    assert (Has : Forall2 (simple_as good tenv) (ac_args ac_m) args_m').
    { clear - Hcan. induction Hcan; constructor;
        [apply simple_as_canonical; assumption | assumption]. }
    destruct ac_m as [k_m a_m t_m]. cbn [ac_continuation ac_args] in *.
    apply (apply_cont_inlined_id_rebuilt good good' tenv target_env after
             k_m params metadata handler handler' a_m args_m' t_m mask
             Hstarts Hstable Hhandler Has Hdist).
    - unfold mask. apply own_mask_length. exact Hlen.
    - intros x a Hin. left. exact (own_mask_dropped params args_m' x a Hin).
    - exact (Hcap args_m' Hargs). }
  intros [re cm no] (Hre & Hreb' & Hno). cbv beta iota.
  repeat m_assoc.
  eapply if_returns_bind.
  { refine (rat_if_returns _ _ _
              (fun t' =>
                 SimplifyPort.env.Upwards_acc.uenv t'
                 = SimplifyPort.env.Upwards_acc.uenv (ua_text X uacc)
                 /\ SimplifyPort.env.Upwards_acc.creation_dacc t'
                    = SimplifyPort.env.Upwards_acc.creation_dacc
                        (ua_text X uacc)
                 /\ forall x : variable,
                      In x (names_of U
                              (SimplifyPort.env.Upwards_acc
                                 .name_occurrences t'))
                      <-> In x (names ++ free_variables_of_expr e0))
              (text_ua_add_free_names X T uacc no) _).
    unfold SimplifyPort.env.Upwards_acc.add_free_names.
    m_with (names_union R X U TM
              (SimplifyPort.env.Upwards_acc.name_occurrences (ua_text X uacc))
              no) as no' Hno'.
    m_ret. cbn. split; [reflexivity | split; [reflexivity | ]].
    unfold uacc_names, names_read in Hnames. unfold names_read in Hno.
    cbv beta in Hno'.
    intros x. rewrite Hno', in_app_iff, (Hnames x), (Hno x). reflexivity. }
  intros uacc1 (Hu1 & Hc1 & Hn1).
  eapply if_returns_bind.
  { refine (rat_if_returns _ _ _
              (fun t' =>
                 SimplifyPort.env.Upwards_acc.uenv t'
                 = SimplifyPort.env.Upwards_acc.uenv (ua_text X uacc1)
                 /\ SimplifyPort.env.Upwards_acc.creation_dacc t'
                    = SimplifyPort.env.Upwards_acc.creation_dacc
                        (ua_text X uacc1)
                 /\ SimplifyPort.env.Upwards_acc.name_occurrences t'
                    = SimplifyPort.env.Upwards_acc.name_occurrences
                        (ua_text X uacc1))
              (text_ua_add_cost_metrics X T cm uacc1) _).
    unfold SimplifyPort.env.Upwards_acc.add_cost_metrics.
    m_any cm'. m_ret. cbn. auto. }
  intros uacc2 (Hu2 & Hc2 & Hn2).
  apply (Hafter re uacc2 e0 Hre Hreb').
  - exists args_m'. split; [exact Hargs | reflexivity].
  - unfold ue_of. rewrite Hu2, Hu1. reflexivity.
  - rewrite Hc2, Hc1. reflexivity.
  - unfold uacc_names, names_read. rewrite Hn2. exact Hn1.
Qed.
