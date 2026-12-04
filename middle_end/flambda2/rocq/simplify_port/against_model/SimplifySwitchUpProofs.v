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


(* The proof of the statement (U) of SimplifySwitchUpSpec.v. Nothing
   here needs review but that the theorem has the statement of its name.
   Nothing is assumed in this file: the readings, the groups of
   contracts and the premises of the statement are premises of the
   theorem.

   THE ORDER. 1. What the texts that an arm reaches answer. 2. The
   state of the fold over the arms. 3. One arm of the fold. 4. Lists,
   readings, the accumulator, and the arms of the model rebuilt.
   5. (U).

   This file follows no file of the compiler. *)

From Stdlib Require Import ZArith List Sorting Lia.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaValueSpec
  FlambdaSemanticsSpec FlambdaSemanticsLawsProofs FlambdaBindersSpec.
From OxCamlFlambda2Types Require Import FlambdaTypingEnv FlambdaTypingEnvSpec
  FlambdaTypingEnvRefinementSpec.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Simplify_switch_expr SimplifyPort.Expr_builder.
Require SimplifyPort.env.Upwards_acc SimplifyPort.env.Upwards_env.
From SimplifyPortAgainstModel Require Import FlambdaPortIntArithInvalidSpec
  FlambdaPortIntArithInvalidProofs SimplifyTactics SimplifyExprReadingsSpec
  SimplifyExprContractsSpec SimplifyExprUpReadingsSpec
  SimplifyExprUpContractsSpec SimplifySwitchReadingsSpec
  SimplifySwitchContractsSpec SimplifySwitchUpContractsSpec
  SimplifySwitchUpSpec FlambdaModelExitsSpec FlambdaModelExitsProofs
  SimplifyApplyContProofs SimplifyApplyContUpProofs SimplifySwitchProofs.
Import ListNotations.

(* ======================================================================== *)
(* Part 1                                                                   *)
(* ======================================================================== *)

(* What a declared function answers, from what its text answers. *)
Lemma runs_related_if_returns {A C : Type} (m : M A) (rel : A -> C -> Prop)
    (text : M C) (Q : C -> Prop) :
  runs_related m rel text -> if_returns text Q ->
  if_returns m (fun a => exists c, rel a c /\ Q c).
Proof.
  intros H HQ n s. specialize (H n s). specialize (HQ n s).
  unfold wp, ends in *.
  destruct (run m n s) as [a s' | e s' | ]; [ | exact I | exact I].
  destruct H as (c & Hc & Hr). rewrite Hc in HQ. exists c. auto.
Qed.

(* [EB.rewrite_switch_arm] of an arm whose continuation has no rewrite
   and no shortcut, and whose use is not specialised: the same
   [Apply_cont]. *)
Lemma rewrite_switch_arm_same (R : readings) (X : expr_readings)
    (S : switch_readings) (U : up_readings) (SU : switch_up_readings) :
  cmaps X -> up_texts X -> up_terms R X U -> switches_up R X S U SU ->
  forall (uacc : SimplifyPort.decl.Upwards_acc.t)
    (ac : SimplifyPort.decl.Apply_cont_expr.t)
    (id : SimplifyPort.decl.Apply_cont_rewrite_id.t)
    (arity : SimplifyPort.decl.Flambda_arity.t_Unarized),
    specialised_to X U uacc (fst (fst (ac_parts X ac))) id = None ->
    rewrite_of X uacc (fst (fst (ac_parts X ac))) = None ->
    shortcut_of X uacc (fst (fst (ac_parts X ac))) = None ->
    if_returns
      (SimplifyPort.decl.Expr_builder.rewrite_switch_arm uacc ac id arity)
      (fun r =>
         exists ac' : SimplifyPort.decl.Apply_cont_expr.t,
           r = SimplifyPort.decl.Expr_builder.Apply_cont_ ac'
           /\ ac_parts X ac' = ac_parts X ac).
Proof.
  intros C T TM SW uacc ac id arity Hspec Hrw Hsc.
  eapply if_returns_weaken.
  { apply (runs_related_if_returns _ _ _
             (fun r_t =>
                exists ac' : SimplifyPort.decl.Apply_cont_expr.t,
                  r_t = SimplifyPort.Expr_builder.Apply_cont___ ac'
                  /\ ac_parts X ac' = ac_parts X ac)
             (text_eb_rewrite_switch_arm R X S U SU SW uacc ac id arity)).
    unfold SimplifyPort.Expr_builder.rewrite_switch_arm,
      SimplifyPort.Expr_builder.rewrite_fixed_arity_continuation0.
    repeat m_assoc.
    eapply if_returns_bind;
      [exact (rat_ret _ _ _ (text_ua_uenv X T uacc)) | ].
    intros uenv Hu. cbv beta in Hu. subst uenv. cbv zeta.
    repeat m_assoc.
    eapply if_returns_bind;
      [exact (rat_ret _ _ _ (ac_import_continuation R X U TM ac)) | ].
    intros c Hc. cbv beta in Hc. subst c.
    eapply if_returns_bind.
    { refine (if_returns_try_with _ _ _
                (fun c => c = fst (fst (ac_parts X ac))) _ _).
      - apply (if_returns_weaken _ (fun _ => False)); [ | intros a []].
        eapply if_returns_bind;
          [exact (rat_if_returns _ _ _ _ (text_ua_specialization_map X T uacc)
                    (rat_ret _ _ _ (text_da_specialization_map X T _))) | ].
        intros m Hm. cbv beta in Hm. subst m.
        exact (callsite_find_none R X U TM _ _ id Hspec).
      - intros u. m_ret. reflexivity. }
    intros c Hc. cbv beta in Hc. subst c.
    repeat m_assoc.
    eapply if_returns_bind;
      [exact (ac_with_continuation R X S U SU SW ac _) | ].
    intros ac2 Hac2. cbv beta in Hac2.
    assert (Hp2 : ac_parts X ac2 = ac_parts X ac).
    { rewrite Hac2. destruct (ac_parts X ac) as [[k a] t]. reflexivity. }
    m_pure. repeat m_assoc.
    eapply if_returns_bind;
      [exact (rat_if_returns _ _ _ _
                (text_ue_find_apply_cont_rewrite X T _ _)
                (rat_ret _ _ _ (cmap_find_opt X C _ _ _))) | ].
    intros r Hr. cbv beta in Hr. unfold rewrite_of, ue_of in Hrw.
    rewrite Hrw in Hr. subst r. cbv iota beta.
    unfold SimplifyPort.Expr_builder.apply_continuation_shortcuts.
    repeat m_assoc.
    eapply if_returns_bind;
      [exact (rat_ret _ _ _ (ac_import_continuation R X U TM ac2)) | ].
    intros c Hc. cbv beta in Hc. rewrite Hp2 in Hc. subst c.
    repeat m_assoc.
    eapply if_returns_bind.
    { refine (rat_if_returns _ _ _ (fun o => o = None)
                (text_ue_find_continuation_shortcut X T _ _) _).
      unfold SimplifyPort.env.Upwards_env.find_continuation_shortcut.
      eapply if_returns_bind;
        [exact (rat_ret _ _ _ (cmap_find_or_null R X U TM _ _ _)) | ].
      intros o Ho. cbv beta in Ho. unfold shortcut_of, ue_of in Hsc.
      rewrite Hsc in Ho. subst o. cbn. m_ret. reflexivity. }
    intros o Ho. cbv beta in Ho. subst o. cbv iota. m_pure. m_pure. m_ret.
    exists ac2. split; [reflexivity | exact Hp2]. }
  intros r (r_t & Hrel & (ac' & -> & Hp')).
  destruct r; cbn in Hrel; try contradiction. subst. exists ac'. auto.
Qed.

(* ======================================================================== *)
(* Part 2                                                                   *)
(* ======================================================================== *)

(* What is known of an answer. *)
Lemma if_returns_of_runs {A : Type} (m : M A) (Q : A -> Prop) :
  (forall n s a s', run m n s = Returned a s' -> Q a) -> if_returns m Q.
Proof.
  intros H n s. unfold wp, ends.
  destruct (run m n s) as [a s' | e s' | ] eqn:E; [ | exact I | exact I].
  exact (H n s a s' E).
Qed.

Lemma returns_answer {A : Type} (m : M A) : if_returns m (answer_of m).
Proof.
  apply if_returns_of_runs. intros n s a s' E. exists n, s, s'. exact E.
Qed.

Lemma answer_if_returns {A : Type} (m : M A) (Q : A -> Prop) (a : A) :
  answer_of m a -> if_returns m Q -> Q a.
Proof.
  intros (n & s & s' & E) H. specialize (H n s). unfold wp, ends in H.
  rewrite E in H. exact H.
Qed.

Lemma answer_bind {A B : Type} (m : M A) (k : A -> M B) (b : B) :
  answer_of (bind m k) b -> exists a, answer_of m a /\ answer_of (k a) b.
Proof.
  intros (n & s & s' & E). rewrite run_bind in E.
  destruct (run m n s) as [a s1 | e s1 | ] eqn:E1; try discriminate.
  exists a. split; [exists n, s, s1; exact E1 | exists n, s1, s'; exact E].
Qed.

Lemma answer_ret {A : Type} (a b : A) : answer_of (ret a) b -> b = a.
Proof.
  intros (n & s & s' & E). rewrite run_ret in E. injection E as ->. reflexivity.
Qed.

Lemma Forall2_nth_error_r {A B : Type} (P : A -> B -> Prop) (l : list A)
    (l' : list B) :
  Forall2 P l l' ->
  forall j y, nth_error l' j = Some y ->
    exists x, nth_error l j = Some x /\ P x y.
Proof.
  induction 1 as [ | x y0 l l' Hxy H IH]; intros j y Hj;
    [destruct j; discriminate | ].
  destruct j as [ | j]; cbn in Hj |- *.
  - injection Hj as <-. exists x. split; [reflexivity | exact Hxy].
  - exact (IH j y Hj).
Qed.

(* A binding added last to what a filter keeps. *)
Lemma filtered_snoc {K A B : Type} (P : K -> A -> option B -> Prop)
    (l : list (K * A)) (l' : list (K * B)) (i : K) (a : A) (o : option B) :
  filtered_as P l l' -> P i a o ->
  filtered_as P (l ++ [(i, a)])
    (l' ++ match o with Some b => [(i, b)] | None => [] end).
Proof.
  induction 1 as [ | i0 a0 b0 l l' Hp Hf IH | i0 a0 l l' Hp Hf IH];
    intros Ho; cbn.
  - destruct o as [b | ]; cbn.
    + constructor; [exact Ho | constructor].
    + constructor; [exact Ho | constructor].
  - constructor; [exact Hp | exact (IH Ho)].
  - constructor; [exact Hp | exact (IH Ho)].
Qed.

Lemma filtered_none {K A B : Type} (P : K -> A -> option B -> Prop)
    (l : list (K * A)) :
  (forall b, In b l -> P (fst b) (snd b) None) -> filtered_as P l [].
Proof.
  induction l as [ | [i a] l IH]; intros H; [constructor | ].
  constructor; [exact (H (i, a) (or_introl eq_refl)) | ].
  apply IH. intros b Hb. exact (H b (or_intror Hb)).
Qed.

(* What [List.filter_map] keeps, by its text. *)
Lemma filter_map_text_runs {A B : Type} (f : A -> M (option B)) :
  forall (l : list A) (n : nat) (s : ocaml_state) (l' : list B) s',
    run (SimplifyPort.contracts.List.filter_map_text f l) n s
    = Returned l' s' ->
    (length l' <= length l)%nat
    /\ (length l' = length l ->
        forall a, In a l -> exists y, answer_of (f a) (Some y))
    /\ (forall y, In y l' -> exists a, In a l /\ answer_of (f a) (Some y)).
Proof.
  induction l as [ | x l IH]; intros n s l' s' E;
    cbn [SimplifyPort.contracts.List.filter_map_text] in E.
  - rewrite run_ret in E. injection E as <- _. cbn.
    split; [lia | split; [intros _ a [] | intros y []]].
  - rewrite run_bind in E.
    destruct (run (f x) n s) as [o s1 | e s1 | ] eqn:Ef; try discriminate.
    destruct o as [v | ].
    + rewrite run_bind in E.
      destruct (run (SimplifyPort.contracts.List.filter_map_text f l) n s1)
        as [l0 s2 | e s2 | ] eqn:E0; try discriminate.
      rewrite run_ret in E. injection E as <- _.
      destruct (IH n s1 l0 s2 E0) as (Hle & Heq & Hfrom).
      cbn [length]. split; [lia | split].
      * intros Hl a [<- | Ha].
        -- exists v. exists n, s, s1. exact Ef.
        -- injection Hl as Hl. exact (Heq Hl a Ha).
      * intros y [<- | Hy].
        -- exists x. split; [left; reflexivity | exists n, s, s1; exact Ef].
        -- destruct (Hfrom y Hy) as (a & Ha & Hans).
           exists a. split; [right; exact Ha | exact Hans].
    + destruct (IH n s1 l' s' E) as (Hle & _ & Hfrom).
      cbn [length]. split; [lia | split].
      * intros Hl. lia.
      * intros y Hy. destruct (Hfrom y Hy) as (a & Ha & Hans).
        exists a. split; [right; exact Ha | exact Hans].
Qed.

Lemma filter_map_facts {A B : Type} :
  lists ->
  forall (f : A -> M (option B)) (l : list A),
    if_returns (SimplifyPort.decl.List.filter_map f l)
      (fun l' =>
         (length l' <= length l)%nat
         /\ (length l' = length l ->
             forall a, In a l -> exists y, answer_of (f a) (Some y))
         /\ (forall y, In y l' ->
               exists a, In a l /\ answer_of (f a) (Some y))).
Proof.
  intros Ls f l. apply if_returns_of_runs. intros n s l' s' E.
  rewrite (list_filter_map Ls A B f l n s) in E.
  exact (filter_map_text_runs f l n s l' s' E).
Qed.

Lemma length_answers {A : Type} :
  lists ->
  forall l : list A,
    if_returns (SimplifyPort.decl.List.length l)
      (fun c => c = Z.of_nat (length l)).
Proof.
  intros Ls l. apply if_returns_of_runs. intros n s c s' E.
  rewrite (SimplifyPort.contracts.List.length_returns_the_length
             (list_length Ls) A l n s) in E.
  injection E as <- _. reflexivity.
Qed.

Lemma data_arm_continuation_action (X : expr_readings)
    (a : SimplifyPort.decl.Simplified_expr.arms_tuple) :
  data_arm_continuation X a = fst (fst (ac_parts X (data_action a))).
Proof. destruct a; reflexivity. Qed.

Lemma stays_not_unreachable (X : expr_readings)
    (uacc : SimplifyPort.decl.Upwards_acc.t)
    (k : SimplifyPort.decl.Continuation.t) :
  stays X uacc k -> unreachable X uacc k -> False.
Proof.
  unfold stays, unreachable. intros (_ & _ & H) (_ & _ & H').
  destruct (cont_in_env X uacc k) as [[] | ]; contradiction.
Qed.

(* What the arms gone through say of the state of the merge. *)
Definition merge_inv (X : expr_readings) (S : switch_readings)
    (uacc : SimplifyPort.decl.Upwards_acc.t)
    (seen : list (SimplifyPort.decl.Target_ocaml_int.t
                  * SimplifyPort.decl.Simplified_expr.arms_tuple))
    (ms : SimplifyPort.Simplify_switch_expr.mergeable_arms) : Prop :=
  match ms with
  | SimplifyPort.Simplify_switch_expr.No_arms =>
    forall b, In b seen -> ~ stays X uacc (data_arm_continuation X (snd b))
  | SimplifyPort.Simplify_switch_expr.Mergeable c args =>
    (exists b, In b seen /\ stays X uacc (data_arm_continuation X (snd b)))
    /\ (forall b, In b seen -> stays X uacc (data_arm_continuation X (snd b))
        -> data_arm_continuation X (snd b) = c)
    /\ exists sl, stays_filtered X uacc seen sl /\ merge_args X S sl args
  | SimplifyPort.Simplify_switch_expr.Not_mergeable =>
    exists b1 b2,
      In b1 seen /\ In b2 seen
      /\ stays X uacc (data_arm_continuation X (snd b1))
      /\ stays X uacc (data_arm_continuation X (snd b2))
      /\ data_arm_continuation X (snd b1) <> data_arm_continuation X (snd b2)
  end.

(* THE STATE OF THE FOLD after the arms [seen]: no new continuation; the
   arms rebuilt are those of [seen] that stay, with the parts of their
   [Apply_cont]s; the state of the merge as [merge_inv]. *)
Definition rebuilt_inv (X : expr_readings) (S : switch_readings)
    (uacc : SimplifyPort.decl.Upwards_acc.t)
    (seen : list (SimplifyPort.decl.Target_ocaml_int.t
                  * SimplifyPort.decl.Simplified_expr.arms_tuple))
    (st : tuple3 (list SimplifyPort.decl.Expr_builder.new_let_cont)
            (SimplifyPort.decl.Target_ocaml_int.Map.t
               SimplifyPort.decl.Switch_arm.t)
            SimplifyPort.Simplify_switch_expr.mergeable_arms) : Prop :=
  match st with
  | T3 nlc m ms =>
    nlc = []
    /\ (forall b', In b' (ti_bindings S _ m) ->
          exists b, In b seen /\ fst b = fst b'
                    /\ stays X uacc (data_arm_continuation X (snd b))
                    /\ ac_parts X (arm_action S (snd b'))
                       = ac_parts X (data_action (snd b)))
    /\ (forall b, In b seen ->
          stays X uacc (data_arm_continuation X (snd b)) ->
          exists b', In b' (ti_bindings S _ m) /\ fst b' = fst b
                     /\ ac_parts X (arm_action S (snd b'))
                        = ac_parts X (data_action (snd b)))
    /\ merge_inv X S uacc seen ms
  end.

Lemma in_seen_last {T : Type} (seen : list T) (e b : T) :
  In b (seen ++ [e]) -> In b seen \/ b = e.
Proof.
  intros H. apply in_app_or in H. destruct H as [H | [H | []]];
    [left; exact H | right; symmetry; exact H].
Qed.

Lemma in_seen_l {T : Type} (seen : list T) (e b : T) :
  In b seen -> In b (seen ++ [e]).
Proof. intros H. apply in_or_app. left. exact H. Qed.

Lemma in_seen_r {T : Type} (seen : list T) (e : T) : In e (seen ++ [e]).
Proof. apply in_or_app. right. left. reflexivity. Qed.

(* An arm that does not stay leaves the state as it is. *)
Lemma inv_skip (X : expr_readings) (S : switch_readings)
    (uacc : SimplifyPort.decl.Upwards_acc.t) seen e nlc m ms :
  rebuilt_inv X S uacc seen (T3 nlc m ms) ->
  ~ stays X uacc (data_arm_continuation X (snd e)) ->
  rebuilt_inv X S uacc (seen ++ [e]) (T3 nlc m ms).
Proof.
  intros (Hnlc & Hfrom & Hto & Hmerge) Hns. cbn.
  split; [exact Hnlc | split; [ | split]].
  - intros b' Hb'. destruct (Hfrom b' Hb') as (b & Hb & H).
    exists b. split; [apply in_seen_l; exact Hb | exact H].
  - intros b Hb Hst. destruct (in_seen_last seen e b Hb) as [Hb' | ->];
      [exact (Hto b Hb' Hst) | contradiction].
  - destruct ms as [ | c args | ]; cbn in Hmerge |- *.
    + intros b Hb. destruct (in_seen_last seen e b Hb) as [Hb' | ->];
        [exact (Hmerge b Hb') | exact Hns].
    + destruct Hmerge as ((b0 & Hb0 & Hs0) & Hall & sl & Hsl & Hma).
      split; [exists b0; split; [apply in_seen_l; exact Hb0 | exact Hs0] | ].
      split.
      * intros b Hb Hst. destruct (in_seen_last seen e b Hb) as [Hb' | ->];
          [exact (Hall b Hb' Hst) | contradiction].
      * exists sl. split; [ | exact Hma].
        destruct e as [i a].
        pose proof (filtered_snoc _ seen sl i a None Hsl
                      (or_intror (conj Hns eq_refl))) as H.
        rewrite app_nil_r in H. exact H.
    + destruct Hmerge as (b1 & b2 & H1 & H2 & H).
      exists b1, b2. split; [apply in_seen_l; exact H1 | ].
      split; [apply in_seen_l; exact H2 | exact H].
Qed.

(* An arm that stays is added last. *)
Lemma inv_add (X : expr_readings) (S : switch_readings)
    (uacc : SimplifyPort.decl.Upwards_acc.t) seen e m m' ms ms'
    (arm' : SimplifyPort.decl.Switch_arm.t) :
  rebuilt_inv X S uacc seen (T3 [] m ms) ->
  stays X uacc (data_arm_continuation X (snd e)) ->
  ti_bindings S _ m' = ti_bindings S _ m ++ [(fst e, arm')] ->
  ac_parts X (arm_action S arm') = ac_parts X (data_action (snd e)) ->
  merge_inv X S uacc (seen ++ [e]) ms' ->
  rebuilt_inv X S uacc (seen ++ [e]) (T3 [] m' ms').
Proof.
  intros (_ & Hfrom & Hto & _) Hst Hm' Hp Hmerge. cbn.
  split; [reflexivity | split; [ | split; [ | exact Hmerge]]].
  - intros b' Hb'. rewrite Hm' in Hb'.
    destruct (in_seen_last _ _ _ Hb') as [Hb | ->].
    + destruct (Hfrom b' Hb) as (b & Hb0 & H).
      exists b. split; [apply in_seen_l; exact Hb0 | exact H].
    + exists e. split; [apply in_seen_r | ].
      split; [reflexivity | split; [exact Hst | exact Hp]].
  - intros b Hb Hst'. rewrite Hm'.
    destruct (in_seen_last seen e b Hb) as [Hb' | ->].
    + destruct (Hto b Hb' Hst') as (b' & Hin & H).
      exists b'. split; [apply in_seen_l; exact Hin | exact H].
    + exists (fst e, arm'). split; [apply in_seen_r | ].
      split; [reflexivity | exact Hp].
Qed.

(* ======================================================================== *)
(* Part 3                                                                   *)
(* ======================================================================== *)

(* ONE ARM OF THE FOLD: [rebuild_arm] keeps [rebuilt_inv]. *)
Lemma rebuild_arm_step (R : readings) (X : expr_readings)
    (S : switch_readings) (U : up_readings) (SU : switch_up_readings) :
  cmaps X -> apply_conts X -> up_texts X -> up_terms R X U ->
  switches R X S -> switches_up R X S U SU ->
  forall (uacc : SimplifyPort.decl.Upwards_acc.t)
    (l : list (SimplifyPort.decl.Target_ocaml_int.t
               * SimplifyPort.decl.Simplified_expr.arms_tuple)),
    StronglySorted
      (fun b1 b2 => (ti_value S (fst b1) < ti_value S (fst b2))%Z) l
    ->
    (forall b, In b l ->
       arm_up_ok X U uacc (snd b)
       /\ snd (ac_parts X (data_action (snd b))) = None) ->
    forall seen e rest st,
      l = seen ++ e :: rest -> rebuilt_inv X S uacc seen st ->
      if_returns
        (SimplifyPort.Simplify_switch_expr.rebuild_arm uacc (fst e) (snd e) st)
        (rebuilt_inv X S uacc (seen ++ [e])).
Proof.
  intros C A T TM SW SWU uacc l Hs Hok seen [i a] rest st El Hinv.
  cbn [fst snd].
  assert (Hin : In (i, a) l).
  { rewrite El. apply in_or_app. right. left. reflexivity. }
  destruct (Hok _ Hin) as [Hup Htrap]. cbn [snd] in Hup, Htrap.
  assert (Hbefore : forall b, In b seen ->
                             (ti_value S (fst b) < ti_value S i)%Z).
  { intros b Hb. rewrite El in Hs.
    exact (sorted_before _ seen (i, a) rest Hs b Hb). }
  destruct a as [action ann id arity env]. cbn [data_action] in Htrap.
  unfold arm_up_ok in Hup. destruct Hup as (Hspec & Hcase & Hhandler).
  destruct st as [nlc m ms].
  pose proof Hinv as Hinv0.
  destruct Hinv as (Hnlc & Hfrom & Hto & Hmerge). subst nlc.
  unfold SimplifyPort.Simplify_switch_expr.rebuild_arm.
  m_pure. m_pure.
  m_with (clear_demoted_no_trap R X U TM uacc action Htrap) as action1 Hp1.
  cbv zeta.
  assert (Hrs : rewrite_of X uacc (fst (fst (ac_parts X action))) = None
                /\ shortcut_of X uacc (fst (fst (ac_parts X action))) = None).
  { destruct Hcase as [(H1 & H2 & _) | (H1 & H2 & _)]; auto. }
  destruct Hrs as [Hrw Hsc].
  rewrite <- Hp1 in Hspec, Hrw, Hsc.
  m_with (rewrite_switch_arm_same R X S U SU C T TM SWU uacc action1 id arity
            Hspec Hrw Hsc)
    as r (ac2 & -> & Hp2).
  rewrite Hp1 in Hspec, Hrw, Hsc. rewrite Hp1 in Hp2.
  cbv iota.
  destruct (cont_in_env X uacc (fst (fst (ac_parts X action)))) as [cie | ]
    eqn:Ecie;
    [ | exfalso; destruct Hcase as [(_ & _ & H) | (_ & _ & H)];
        rewrite Ecie in H; exact H].
  destruct Hcase as [Hst | Hun].
  - (* The arm stays. *)
    pose proof Hst as (_ & _ & Hcie). rewrite Ecie in Hcie.
    eapply if_returns_bind with (R := fun o => o = Some ac2).
    { m_with (rat_ret _ _ _ (ac_get_continuation X A ac2)) as c Hc.
      cbv beta in Hc. rewrite Hp2 in Hc. subst c.
      repeat m_assoc.
      m_with (rat_ret _ _ _ (text_ua_uenv X T uacc)) as u Hu.
      cbv beta in Hu. subst u.
      eapply if_returns_bind.
      { refine (rat_if_returns _ _ _ (fun c => c = cie)
                  (text_ue_find_continuation X T _ _) _).
        unfold SimplifyPort.env.Upwards_env.find_continuation.
        refine (if_returns_match_exn _ _ _ _ (fun c => c = cie) _ _ _ _).
        - exact (rat_ret _ _ _ (cmap_find_found R X U TM _ _ _ cie Ecie)).
        - intros u. apply if_returns_never. intros n s a0 s'.
          apply fatal_errorf_args_never_returns.
        - intros a0 Ha. m_ret. exact Ha. }
      intros c Hc. cbv beta in Hc. subst c.
      destruct cie as [ | o | | | ]; try contradiction; cbv iota;
        m_with (ac_is_goto R X S U SU SWU ac2) as g Hg;
        (destruct g; cbn [negb];
         [ | m_ret; reflexivity]);
        specialize (Hg eq_refl); cbv zeta.
      + destruct o as [handler | ]; cbv iota; [ | m_ret; reflexivity].
        assert (Hargs : snd (fst (ac_parts X action)) = []).
        { rewrite <- Hp2. exact (proj1 Hg). }
        m_with (Hhandler handler eq_refl Hargs) as o' Ho'. cbv beta in Ho'.
        subst o'.
        m_ret. reflexivity.
      + apply if_returns_never. intros n s a0 s'.
        apply fatal_errorf_args_never_returns.
      + m_ret. reflexivity. }
    intros o Ho. subst o. cbv beta iota.
    eapply if_returns_bind with
      (R := fun m' =>
              exists arm',
                ti_bindings S _ m' = ti_bindings S _ m ++ [(i, arm')]
                /\ arm_action S arm' = ac2).
    { eapply if_returns_bind with (R := fun arm' => arm_action S arm' = ac2).
      { cbv beta. apply if_returns_bind_any. intros ann'.
        exact (switch_arm_create R X S U SU SWU ann' ac2). }
      intros arm' Harm.
      assert (Hlt : forall b, In b (ti_bindings S _ m) ->
                      (ti_value S (fst b) < ti_value S i)%Z).
      { intros b Hb. destruct (Hfrom b Hb) as (b0 & Hb0 & Hfst & _).
        rewrite <- Hfst. exact (Hbefore b0 Hb0). }
      m_weaken (ti_add_last R X S SW _ i arm' m Hlt) as m' Hm'.
      exists arm'. split; [exact Hm' | exact Harm]. }
    intros m' (arm' & Hm' & Harm).
    assert (Hpa : ac_parts X (arm_action S arm')
                  = ac_parts X (data_action
                                  (SimplifyPort.decl.Simplified_expr.Arms_tuple
                                     action ann id arity env))).
    { rewrite Harm. exact Hp2. }
    m_with (ac_trap_action R X S U SU SWU ac2) as t Ht.
    rewrite Hp2, Htrap in Ht. subst t.
    m_with (option_is_some R X S U SU SWU SimplifyPort.decl.Trap_action.t None)
      as bq Hbq.
    cbn in Hbq. subst bq. cbv iota.
    pose proof (inv_add X S uacc seen
                  (i, SimplifyPort.decl.Simplified_expr.Arms_tuple action ann
                        id arity env)) as Hadd.
    destruct ms as [ | c args | ].
    + (* No_arms *)
      m_with (rat_ret _ _ _ (ac_get_continuation X A ac2)) as k Hk.
      cbv beta in Hk. rewrite Hp2 in Hk. subst k.
      repeat m_assoc.
      m_with (rat_ret _ _ _ (ac_get_args X A ac2)) as xs Hxs.
      cbv beta in Hxs. rewrite Hp2 in Hxs. subst xs.
      eapply if_returns_bind;
        [apply (list_map_answers R X S U SU SWU) | intros args' Hargs'].
      m_ret.
      apply (Hadd m m' _ _ arm' Hinv0 Hst Hm' Hpa).
      cbn [merge_inv]. split; [ | split].
      * exists (i, SimplifyPort.decl.Simplified_expr.Arms_tuple action ann id
                     arity env).
        split; [apply in_seen_r | exact Hst].
      * intros b Hb Hstb.
        destruct (in_seen_last _ _ _ Hb) as [Hb' | ->];
          [exfalso; exact (Hmerge b Hb' Hstb) | reflexivity].
      * exists [(i, SimplifyPort.decl.Simplified_expr.Arms_tuple action ann id
                      arity env)].
        split.
        -- unfold stays_filtered.
           apply (filtered_snoc _ seen [] i _
                    (Some (SimplifyPort.decl.Simplified_expr.Arms_tuple
                             action ann id arity env))).
           ++ apply filtered_none. intros b Hb.
              right. split; [exact (Hmerge b Hb) | reflexivity].
           ++ left. split; [exact Hst | reflexivity].
        -- split.
           { intros b [<- | []]. cbn [snd data_arm_args data_action].
             exact (Forall2_length Hargs'). }
           intros j m0 Hj.
           destruct (Forall2_nth_error_r _ _ _ Hargs' j m0 Hj)
             as (x & Hx & Hans).
           destruct (answer_bind _ _ _ Hans) as (a & Ha & Hsg).
           rewrite (answer_if_returns _ _ _ Hsg
                      (ti_singleton R X S U SU SWU _ i a)).
           constructor; [ | constructor].
           split; [reflexivity | exists x; split; [exact Hx | exact Ha]].
    + (* Mergeable *)
      m_with (rat_ret _ _ _ (ac_get_continuation X A ac2)) as k Hk.
      cbv beta in Hk. rewrite Hp2 in Hk. subst k.
      m_with (continuation_equal R X S U SU SWU c
                (fst (fst (ac_parts X action)))) as bq Hbq.
      destruct Hmerge as ((b0 & Hb0 & Hs0) & Hall & sl & Hsl & Hma).
      destruct bq; cbn [negb].
      * pose proof (proj1 Hbq eq_refl) as Ec.
        repeat m_assoc.
        m_with (rat_ret _ _ _ (ac_get_args X A ac2)) as xs Hxs.
        cbv beta in Hxs. rewrite Hp2 in Hxs. subst xs.
        eapply if_returns_bind;
          [apply (list_map2_answers R X S U SU SWU) | intros args' Hargs'].
        m_ret.
        apply (Hadd m m' _ _ arm' Hinv0 Hst Hm' Hpa).
        cbn [merge_inv]. split; [ | split].
        -- exists b0. split; [apply in_seen_l; exact Hb0 | exact Hs0].
        -- intros b Hb Hstb.
           destruct (in_seen_last _ _ _ Hb) as [Hb' | ->];
             [exact (Hall b Hb' Hstb) | exact (eq_sym Ec)].
        -- exists (sl ++ [(i, SimplifyPort.decl.Simplified_expr.Arms_tuple
                                action ann id arity env)]).
           split.
           ++ unfold stays_filtered in Hsl |- *.
              apply (filtered_snoc _ seen sl i _
                       (Some (SimplifyPort.decl.Simplified_expr.Arms_tuple
                                action ann id arity env)) Hsl).
              left. split; [exact Hst | reflexivity].
           ++ destruct Hma as [Hlen Hma].
              destruct Hargs' as (Hl1 & Hl2 & Hargs').
              split.
              { intros b Hb. apply in_app_or in Hb.
                destruct Hb as [Hb | [<- | []]].
                - rewrite (Hlen b Hb), Hl1. reflexivity.
                - cbn [snd data_arm_args data_action]. exact (eq_sym Hl2). }
              intros j m1 Hj.
              destruct (Hargs' j m1 Hj) as (m0 & x & Hm0 & Hx & Hans).
              destruct (answer_bind _ _ _ Hans) as (a & Ha & Hadd').
              assert (Hlt : forall b, In b (ti_bindings S _ m0) ->
                              (ti_value S (fst b) < ti_value S i)%Z).
              { intros b Hb. pose proof (Hma j m0 Hm0) as HF.
                destruct (Forall2_in_l _ _ _ HF b Hb)
                  as ([i' a'] & Hb' & Hfst & _).
                cbn [fst] in Hfst. rewrite Hfst.
                destruct (filtered_from _ _ _ Hsl i' a' Hb')
                  as (a0 & Hin0 & _).
                exact (Hbefore (i', a0) Hin0). }
              rewrite (answer_if_returns _ _ _ Hadd'
                         (ti_add_last R X S SW _ i a m0 Hlt)).
              apply Forall2_app; [exact (Hma j m0 Hm0) | ].
              constructor; [ | constructor].
              split; [reflexivity | exists x; split; [exact Hx | exact Ha]].
      * m_ret.
        apply (Hadd m m' _ _ arm' Hinv0 Hst Hm' Hpa).
        cbn [merge_inv].
        exists b0, (i, SimplifyPort.decl.Simplified_expr.Arms_tuple action ann
                         id arity env).
        split; [apply in_seen_l; exact Hb0 | ].
        split; [apply in_seen_r | ].
        split; [exact Hs0 | split; [exact Hst | ]].
        rewrite (Hall b0 Hb0 Hs0). cbn [snd data_arm_continuation].
        intros E. apply (proj2 Hbq) in E. discriminate E.
    + (* Not_mergeable *)
      m_ret.
      apply (Hadd m m' _ _ arm' Hinv0 Hst Hm' Hpa).
      cbn [merge_inv]. destruct Hmerge as (b1 & b2 & H1 & H2 & H).
      exists b1, b2. split; [apply in_seen_l; exact H1 | ].
      split; [apply in_seen_l; exact H2 | exact H].
  - (* The arm is unreachable. *)
    pose proof Hun as (_ & _ & Hcie). rewrite Ecie in Hcie.
    destruct cie as [ | | | | ar]; try contradiction.
    eapply if_returns_bind with (R := fun o => o = None).
    { m_with (rat_ret _ _ _ (ac_get_continuation X A ac2)) as c Hc.
      cbv beta in Hc. rewrite Hp2 in Hc. subst c.
      repeat m_assoc.
      m_with (rat_ret _ _ _ (text_ua_uenv X T uacc)) as u Hu.
      cbv beta in Hu. subst u.
      eapply if_returns_bind.
      { refine (rat_if_returns _ _ _
                  (fun c =>
                     c = SimplifyPort.decl.Continuation_in_env.Invalid ar)
                  (text_ue_find_continuation X T _ _) _).
        unfold SimplifyPort.env.Upwards_env.find_continuation.
        refine (if_returns_match_exn _ _ _ _
                  (fun c =>
                     c = SimplifyPort.decl.Continuation_in_env.Invalid ar)
                  _ _ _ _).
        - exact (rat_ret _ _ _ (cmap_find_found R X U TM _ _ _ _ Ecie)).
        - intros u. apply if_returns_never. intros n s a0 s'.
          apply fatal_errorf_args_never_returns.
        - intros a0 Ha. m_ret. exact Ha. }
      intros c Hc. cbv beta in Hc. subst c. cbv iota. m_ret. reflexivity. }
    intros o Ho. subst o. cbv iota. m_ret.
    apply inv_skip; [exact Hinv0 | ].
    intros Hst. exact (stays_not_unreachable X uacc _ Hst Hun).
Qed.

(* ======================================================================== *)
(* Part 4                                                                   *)
(* ======================================================================== *)

Lemma find_arm_in (d : Z) (arms : list (Z * FlambdaModel.apply_cont))
    (ac : FlambdaModel.apply_cont) :
  FlambdaControlFlowSpec.find_arm d arms = Some ac -> In (d, ac) arms.
Proof.
  induction arms as [ | [d0 ac0] arms IH]; cbn; [discriminate | ].
  destruct (Z.eqb_spec d d0) as [-> | _].
  - intros E. injection E as ->. left. reflexivity.
  - intros H. right. exact (IH H).
Qed.

Lemma find_arm_none (d : Z) (arms : list (Z * FlambdaModel.apply_cont)) :
  (forall ac, ~ In (d, ac) arms) ->
  FlambdaControlFlowSpec.find_arm d arms = None.
Proof.
  induction arms as [ | [d0 ac0] arms IH]; cbn; intros H; [reflexivity | ].
  destruct (Z.eqb_spec d d0) as [-> | _].
  - exfalso. exact (H ac0 (or_introl eq_refl)).
  - apply IH. intros ac Hin. exact (H ac (or_intror Hin)).
Qed.

(* Whether a number is that of an arm kept. *)
Lemma kept_dec (d : Z)
    (kept : list (Z * FlambdaModel.apply_cont
                  * FlambdaTypingEnv.Typing_env.t)) :
  (exists a e, In (d, a, e) kept) \/ (forall a e, ~ In (d, a, e) kept).
Proof.
  induction kept as [ | [[d0 a0] e0] kept IH].
  - right. intros a e [].
  - destruct (Z.eq_dec d d0) as [-> | Hne].
    + left. exists a0, e0. left. reflexivity.
    + destruct IH as [(a & e & H) | H].
      * left. exists a, e. right. exact H.
      * right. intros a e [E | Hin]; [injection E as E _ _; lia | ].
        exact (H a e Hin).
Qed.

(* Two bindings of a list sorted by number, with one number, are one. *)
Lemma sorted_unique {T : Type} (S : switch_readings)
    (l : list (SimplifyPort.decl.Target_ocaml_int.t * T)) :
  StronglySorted
    (fun b1 b2 => (ti_value S (fst b1) < ti_value S (fst b2))%Z) l ->
  forall b1 b2, In b1 l -> In b2 l ->
    ti_value S (fst b1) = ti_value S (fst b2) -> b1 = b2.
Proof.
  induction 1 as [ | x l Hs IH Hall]; intros b1 b2 H1 H2 E; [destruct H1 | ].
  rewrite Forall_forall in Hall.
  destruct H1 as [<- | H1]; destruct H2 as [<- | H2].
  - reflexivity.
  - specialize (Hall b2 H2). lia.
  - specialize (Hall b1 H1). lia.
  - exact (IH b1 b2 H1 H2 E).
Qed.

(* The numbers of a list sorted by number are not repeated. *)
Lemma sorted_nodup {T : Type} (S : switch_readings)
    (l : list (SimplifyPort.decl.Target_ocaml_int.t * T)) :
  StronglySorted
    (fun b1 b2 => (ti_value S (fst b1) < ti_value S (fst b2))%Z) l ->
  NoDup (map (fun b => ti_value S (fst b)) l).
Proof.
  induction 1 as [ | x l Hs IH Hall]; cbn; constructor; [ | exact IH].
  intros Hin. apply in_map_iff in Hin. destruct Hin as (y & Ey & Hy).
  rewrite Forall_forall in Hall. specialize (Hall y Hy). lia.
Qed.

(* A SET HOLDS ONE WITH THE PARTS OF [a]: a member whose [ac_parts] are
   those of [a]. *)
Definition set_has_parts (X : expr_readings) (SU : switch_up_readings)
    (s : SimplifyPort.decl.Apply_cont_expr.Set_.t)
    (a : SimplifyPort.decl.Apply_cont_expr.t) : Prop :=
  exists a', In a' (set_elems SU s) /\ ac_parts X a' = ac_parts X a.

Lemma set_has_parts_kept (X : expr_readings) (SU : switch_up_readings)
    (s s' : SimplifyPort.decl.Apply_cont_expr.Set_.t)
    (a : SimplifyPort.decl.Apply_cont_expr.t) :
  (forall b, In b (set_elems SU s) -> In b (set_elems SU s')) ->
  set_has_parts X SU s a -> set_has_parts X SU s' a.
Proof.
  intros Hk (a' & Ha' & Hp). exists a'. split; [exact (Hk a' Ha') | exact Hp].
Qed.

(* Where every member is [a0], one with the parts of [a] has those of
   [a0]. *)
Lemma set_singleton_parts (X : expr_readings) (SU : switch_up_readings)
    (s : SimplifyPort.decl.Apply_cont_expr.Set_.t)
    (a0 a : SimplifyPort.decl.Apply_cont_expr.t) :
  (forall b, In b (set_elems SU s) -> b = a0) ->
  set_has_parts X SU s a -> ac_parts X a = ac_parts X a0.
Proof.
  intros Ho (a' & Ha' & Hp). rewrite <- Hp, (Ho a' Ha'). reflexivity.
Qed.

Lemma apply_cont_reads_parts (R : readings) (X : expr_readings)
    (a b : SimplifyPort.decl.Apply_cont_expr.t)
    (ac_m : FlambdaModel.apply_cont) :
  ac_parts X a = ac_parts X b ->
  apply_cont_reads R X a ac_m -> apply_cont_reads R X b ac_m.
Proof. unfold apply_cont_reads. intros ->. exact (fun H => H). Qed.

Lemma simples_read_functional (R : readings)
    (args : list SimplifyPort.decl.Simple.t) :
  forall l1 l2,
    Forall2 (simple_reads R) args l1 -> Forall2 (simple_reads R) args l2 ->
    l1 = l2.
Proof.
  induction args as [ | s args IH]; intros l1 l2 H1 H2;
    inversion H1 as [ | ? y1 ? l1' Hy1 Hl1]; subst;
    inversion H2 as [ | ? y2 ? l2' Hy2 Hl2]; subst; [reflexivity | ].
  unfold simple_reads in Hy1, Hy2. rewrite Hy1 in Hy2. injection Hy2 as ->.
  f_equal. exact (IH _ _ Hl1 Hl2).
Qed.

(* Without a trap action, an [Apply_cont] reads as one of the model. *)
Lemma apply_cont_reads_functional (R : readings) (X : expr_readings)
    (a : SimplifyPort.decl.Apply_cont_expr.t)
    (m1 m2 : FlambdaModel.apply_cont) :
  snd (ac_parts X a) = None ->
  apply_cont_reads R X a m1 -> apply_cont_reads R X a m2 -> m1 = m2.
Proof.
  unfold apply_cont_reads. destruct (ac_parts X a) as [[k args] t].
  cbn [snd]. intros ->.
  destruct m1 as [k1 args1 t1], m2 as [k2 args2 t2]; cbn.
  intros (Hk1 & Ha1 & Ht1) (Hk2 & Ha2 & Ht2).
  destruct t1; [contradiction | ]. destruct t2; [contradiction | ].
  rewrite <- Hk1, <- Hk2. rewrite (simples_read_functional R args _ _ Ha1 Ha2).
  reflexivity.
Qed.

Lemma Forall2_of_exists {A B : Type} (P : A -> B -> Prop) (l : list A) :
  (forall x, In x l -> exists y, P x y) -> exists l', Forall2 P l l'.
Proof.
  induction l as [ | x l IH]; intros H; [exists []; constructor | ].
  destruct (H x (or_introl eq_refl)) as (y & Hy).
  destruct IH as (l' & Hl').
  { intros x' Hx'. exact (H x' (or_intror Hx')). }
  exists (y :: l'). constructor; [exact Hy | exact Hl'].
Qed.

(* What an accumulator keeps of another: its upwards environment, its
   creation accumulator and its free names. *)
Definition ua_keeps (X : expr_readings)
    (uacc uacc' : SimplifyPort.decl.Upwards_acc.t) : Prop :=
  SimplifyPort.env.Upwards_acc.uenv (ua_text X uacc')
  = SimplifyPort.env.Upwards_acc.uenv (ua_text X uacc)
  /\ SimplifyPort.env.Upwards_acc.creation_dacc (ua_text X uacc')
     = SimplifyPort.env.Upwards_acc.creation_dacc (ua_text X uacc)
  /\ SimplifyPort.env.Upwards_acc.name_occurrences (ua_text X uacc')
     = SimplifyPort.env.Upwards_acc.name_occurrences (ua_text X uacc).

Lemma notify_removed_keeps (R : readings) (X : expr_readings)
    (S : switch_readings) (U : up_readings) (SU : switch_up_readings) :
  switches_up R X S U SU ->
  forall op uacc,
    if_returns (SimplifyPort.decl.Upwards_acc.notify_removed op uacc)
      (ua_keeps X uacc).
Proof.
  intros SWU op uacc.
  refine (rat_if_returns _ _ _
            (fun t =>
               SimplifyPort.env.Upwards_acc.uenv t
               = SimplifyPort.env.Upwards_acc.uenv (ua_text X uacc)
               /\ SimplifyPort.env.Upwards_acc.creation_dacc t
                  = SimplifyPort.env.Upwards_acc.creation_dacc (ua_text X uacc)
               /\ SimplifyPort.env.Upwards_acc.name_occurrences t
                  = SimplifyPort.env.Upwards_acc.name_occurrences
                      (ua_text X uacc))
            (text_ua_notify_removed R X S U SU SWU op uacc) _).
  unfold SimplifyPort.env.Upwards_acc.notify_removed.
  m_any x. m_ret. cbn. auto.
Qed.

Lemma notify_added_keeps (R : readings) (X : expr_readings)
    (S : switch_readings) (U : up_readings) (SU : switch_up_readings) :
  switches_up R X S U SU ->
  forall cs uacc,
    if_returns (SimplifyPort.decl.Upwards_acc.notify_added cs uacc)
      (ua_keeps X uacc).
Proof.
  intros SWU cs uacc.
  refine (rat_if_returns _ _ _
            (fun t =>
               SimplifyPort.env.Upwards_acc.uenv t
               = SimplifyPort.env.Upwards_acc.uenv (ua_text X uacc)
               /\ SimplifyPort.env.Upwards_acc.creation_dacc t
                  = SimplifyPort.env.Upwards_acc.creation_dacc (ua_text X uacc)
               /\ SimplifyPort.env.Upwards_acc.name_occurrences t
                  = SimplifyPort.env.Upwards_acc.name_occurrences
                      (ua_text X uacc))
            (text_ua_notify_added R X S U SU SWU cs uacc) _).
  unfold SimplifyPort.env.Upwards_acc.notify_added.
  m_any x. m_ret. cbn. auto.
Qed.

(* [UA.add_free_names] adds the names given. *)
Lemma add_free_names_adds (R : readings) (X : expr_readings)
    (U : up_readings) :
  up_texts X -> up_terms R X U ->
  forall uacc no,
    if_returns (SimplifyPort.decl.Upwards_acc.add_free_names uacc no)
      (fun uacc' =>
         SimplifyPort.env.Upwards_acc.uenv (ua_text X uacc')
         = SimplifyPort.env.Upwards_acc.uenv (ua_text X uacc)
         /\ SimplifyPort.env.Upwards_acc.creation_dacc (ua_text X uacc')
            = SimplifyPort.env.Upwards_acc.creation_dacc (ua_text X uacc)
         /\ forall x,
              In x (names_of U (SimplifyPort.env.Upwards_acc.name_occurrences
                                  (ua_text X uacc')))
              <-> In x (names_of U (SimplifyPort.env.Upwards_acc
                                      .name_occurrences (ua_text X uacc)))
                  \/ In x (names_of U no)).
Proof.
  intros T TM uacc no.
  refine (rat_if_returns _ _ _
            (fun t =>
               SimplifyPort.env.Upwards_acc.uenv t
               = SimplifyPort.env.Upwards_acc.uenv (ua_text X uacc)
               /\ SimplifyPort.env.Upwards_acc.creation_dacc t
                  = SimplifyPort.env.Upwards_acc.creation_dacc (ua_text X uacc)
               /\ forall x,
                    In x (names_of U
                            (SimplifyPort.env.Upwards_acc.name_occurrences t))
                    <-> In x (names_of U (SimplifyPort.env.Upwards_acc
                                            .name_occurrences (ua_text X uacc)))
                        \/ In x (names_of U no))
            (text_ua_add_free_names X T uacc no) _).
  unfold SimplifyPort.env.Upwards_acc.add_free_names.
  m_with (names_union R X U TM
            (SimplifyPort.env.Upwards_acc.name_occurrences (ua_text X uacc))
            no) as c Hc.
  m_ret. cbn. split; [reflexivity | split; [reflexivity | exact Hc]].
Qed.

(* An arm of the data kept, read: its [Apply_cont] reads as the model's
   arm with canonical arguments, and has no trap action. *)
Lemma kept_arm_reads (R : readings) (X : expr_readings)
    (S : switch_readings)
    (b : SimplifyPort.decl.Target_ocaml_int.t
         * SimplifyPort.decl.Simplified_expr.arms_tuple)
    (d : Z) (ac : FlambdaModel.apply_cont)
    (tenv_d : FlambdaTypingEnv.Typing_env.t) :
  data_arm_reads R X S b d ac tenv_d ->
  FlambdaModel.ac_trap_action ac = None ->
  ti_value S (fst b) = d
  /\ snd (ac_parts X (data_action (snd b))) = None
  /\ exists ac' : FlambdaModel.apply_cont,
       apply_cont_reads R X (data_action (snd b)) ac'
       /\ cont_of X (data_arm_continuation X (snd b))
          = FlambdaModel.ac_continuation ac
       /\ ac' = FlambdaModel.Apply_cont_expr (FlambdaModel.ac_continuation ac)
                  (FlambdaModel.ac_args ac') (FlambdaModel.ac_trap_action ac)
       /\ Forall2 (FlambdaTypingEnvRefinementSpec.canonical_in_terms tenv_d)
            (FlambdaModel.ac_args ac) (FlambdaModel.ac_args ac').
Proof.
  destruct b as [i [action ann id arity env]].
  unfold data_arm_reads. cbn [fst snd data_action data_arm_continuation].
  intros (Hi & _ & ac' & Hr & Hk & Ht & Hargs) Htr.
  split; [exact Hi | ].
  pose proof Hr as Hr'. unfold apply_cont_reads in Hr'.
  destruct (ac_parts X action) as [[k args] t] eqn:Hp.
  destruct Hr' as (Hk' & _ & Ht'). cbn [fst snd].
  split.
  { rewrite Ht, Htr in Ht'. destruct t as [[] | ]; [contradiction
                                                  | contradiction
                                                  | reflexivity]. }
  exists ac'. split; [exact Hr | ].
  split; [rewrite Hk'; exact Hk | ].
  split; [ | exact Hargs].
  destruct ac' as [k1 a1 t1]. cbn in Hk, Ht |- *. rewrite Hk, Ht.
  reflexivity.
Qed.

(* EACH ARM OF THE MODEL'S [Switch] is not taken, or is rebuilt under the
   environment of its arm to what the rebuilt arms [arms'_m] have at its
   number. *)
Lemma arms_rebuilt (R : readings) (X : expr_readings) (S : switch_readings)
    (U : up_readings)
    (good : FlambdaTypingEnv.Typing_env.t -> FlambdaValueSpec.static_env ->
            FlambdaStateSpec.env -> Prop)
    (tenv : FlambdaTypingEnv.Typing_env.t)
    (after : FlambdaModelExitsSpec.answers) (s_m : FlambdaModel.simple)
    (arms_m : list (Z * FlambdaModel.apply_cont))
    (kept : list (Z * FlambdaModel.apply_cont
                  * FlambdaTypingEnv.Typing_env.t))
    (uacc : SimplifyPort.decl.Upwards_acc.t)
    (l : list (SimplifyPort.decl.Target_ocaml_int.t
               * SimplifyPort.decl.Simplified_expr.arms_tuple))
    (bm : list (SimplifyPort.decl.Target_ocaml_int.t
                * SimplifyPort.decl.Switch_arm.t))
    (arms'_m : list (Z * FlambdaModel.apply_cont)) :
  Forall2
    (fun arm kept_arm =>
       let '(i_m, ac_m, tenv_i) := kept_arm in
       data_arm_reads R X S arm i_m ac_m tenv_i) l kept ->
  StronglySorted
    (fun b1 b2 => (ti_value S (fst b1) < ti_value S (fst b2))%Z) l ->
  StronglySorted
    (fun b1 b2 => (ti_value S (fst b1) < ti_value S (fst b2))%Z) bm ->
  (forall b, In b l ->
     stays X uacc (data_arm_continuation X (snd b))
     \/ unreachable X uacc (data_arm_continuation X (snd b))) ->
  (forall (d : Z) (ac_m : FlambdaModel.apply_cont)
          (tenv_d : FlambdaTypingEnv.Typing_env.t),
     In (d, ac_m, tenv_d) kept ->
     FlambdaControlFlowSpec.find_arm d arms_m = Some ac_m
     /\ FlambdaModelExitsSpec.arm_starts good good tenv s_m d tenv_d) ->
  (forall (d : Z) (ac_m : FlambdaModel.apply_cont),
     FlambdaControlFlowSpec.find_arm d arms_m = Some ac_m ->
     (forall a e, ~ In (d, a, e) kept) ->
     FlambdaModelExitsSpec.arm_not_taken good tenv s_m d) ->
  (forall (d : Z) (ac_m : FlambdaModel.apply_cont),
     In (d, ac_m) arms_m -> FlambdaModel.ac_trap_action ac_m = None) ->
  uacc_answers X uacc after ->
  (forall b', In b' bm ->
     exists b, In b l /\ fst b = fst b'
               /\ stays X uacc (data_arm_continuation X (snd b))
               /\ ac_parts X (arm_action S (snd b'))
                  = ac_parts X (data_action (snd b))) ->
  (forall b, In b l ->
     stays X uacc (data_arm_continuation X (snd b)) ->
     exists b', In b' bm /\ fst b' = fst b
                /\ ac_parts X (arm_action S (snd b'))
                   = ac_parts X (data_action (snd b))) ->
  arms_read R X S bm arms'_m ->
  forall (d : Z) (ac : FlambdaModel.apply_cont),
    FlambdaControlFlowSpec.find_arm d arms_m = Some ac ->
    FlambdaModelExitsSpec.arm_not_taken good tenv s_m d
    \/ exists (good' : FlambdaTypingEnv.Typing_env.t ->
                       FlambdaValueSpec.static_env ->
                       FlambdaStateSpec.env -> Prop)
         (tenv' : FlambdaTypingEnv.Typing_env.t),
         FlambdaModelExitsSpec.arm_starts good good' tenv s_m d tenv'
         /\ FlambdaModelExitsSpec.rebuilt_under good' tenv' after
              (FlambdaModel.Apply_cont ac)
              (FlambdaModelExitsSpec.arm_expr d arms'_m).
Proof.
  intros Hfa Hsl Hsm Hok Hkept Hothers Htraps Hans Hfrom Hto Harms d ac Hfind.
  destruct (kept_dec d kept) as [(a & e & Hin) | Hnone];
    [ | left; exact (Hothers d ac Hfind Hnone)].
  right. destruct (Hkept d a e Hin) as [Hfa_d Hstart].
  rewrite Hfind in Hfa_d. injection Hfa_d as <-.
  exists good, e. split; [exact Hstart | ].
  destruct (Forall2_in_r _ _ _ Hfa _ Hin) as (b & Hb & Hrd).
  cbv beta iota in Hrd.
  destruct (kept_arm_reads R X S b d ac e Hrd
              (Htraps d ac (find_arm_in d arms_m ac Hfind)))
    as (Hi & Htr & ac' & Hr & Hk & Hac' & Hcan).
  destruct (Hok b Hb) as [Hst | Hun].
  - (* The arm stays: it is in the rebuilt arms. *)
    destruct (Hto b Hb Hst) as (b' & Hb' & Hfst & Hp).
    destruct b' as [i' arm']. cbn [fst snd] in Hfst, Hp.
    destruct (arms_read_in R X S bm arms'_m Harms i' arm' Hb')
      as (ac'' & Hin'' & Hr'').
    apply (apply_cont_reads_parts R X _ _ _ Hp) in Hr''.
    rewrite (apply_cont_reads_functional R X _ _ _ Htr Hr'' Hr) in Hin''.
    rewrite Hfst, Hi in Hin''.
    unfold FlambdaModelExitsSpec.arm_expr.
    rewrite (find_arm_of_in R X S bm arms'_m Hsm Harms d ac' Hin'').
    rewrite Hac'.
    apply rebuilt_stays; [exact Hcan | ].
    intros vars w o Hw. rewrite <- Hk in Hw.
    exact (proj1 (Hans _ vars w o Hw) Hst).
  - (* The arm is unreachable: it is not in the rebuilt arms. *)
    unfold FlambdaModelExitsSpec.arm_expr.
    rewrite (find_arm_none d arms'_m).
    + apply rebuilt_unreachable.
      intros vars w o Hw. rewrite <- Hk in Hw.
      exact (proj2 (Hans _ vars w o Hw) Hun).
    + intros x Hx.
      destruct (arms_read_from R X S bm arms'_m Harms d x Hx)
        as (i' & arm' & Hin' & Hi' & _).
      destruct (Hfrom (i', arm') Hin') as (b2 & Hb2 & Hfst2 & Hst2 & _).
      cbn [fst] in Hfst2.
      assert (E : b = b2).
      { apply (sorted_unique S l Hsl b b2 Hb Hb2).
        rewrite Hi, Hfst2, Hi'. reflexivity. }
      subst b2. exact (stays_not_unreachable X uacc _ Hst2 Hun).
Qed.

(* ======================================================================== *)
(* Part 5                                                                   *)
(* ======================================================================== *)

(* What is known of the term and the accumulator that a step answers. *)
Definition rebuilt_post (X : expr_readings) (U : up_readings)
    (uacc : SimplifyPort.decl.Upwards_acc.t)
    (names : list FlambdaModel.variable) (e' : FlambdaModel.expr)
    (p : SimplifyPort.decl.Rebuilt_expr.t * SimplifyPort.decl.Upwards_acc.t)
    : Prop :=
  rebuilt_reads X (fst p) e'
  /\ SimplifyPort.env.Upwards_acc.uenv (ua_text X (snd p))
     = SimplifyPort.env.Upwards_acc.uenv (ua_text X uacc)
  /\ SimplifyPort.env.Upwards_acc.creation_dacc (ua_text X (snd p))
     = SimplifyPort.env.Upwards_acc.creation_dacc (ua_text X uacc)
  /\ uacc_names X U (snd p)
       (names ++ FlambdaBindersSpec.free_variables_of_expr e').

Theorem rebuild_switch_up : rebuild_switch_up_statement.
Proof.
  intros R X S U SU C A Ls T TM SW SWU good tenv after names s_m arms_m data
    uacc after_rebuild Q Hdesc Htraps Harms Hns Hmf Hreb Hans Hnames Hafter.
  destruct Hdesc as (c_m & kept & (Hscr & _ & Hfa) & Hcan & Hkept & Hothers).
  destruct data as [arms cdbg scr sty sh te cse].
  cbn [SimplifyPort.decl.Simplified_expr.arms
       SimplifyPort.decl.Simplified_expr.scrutinee] in Hscr, Hfa, Harms, Hns.
  unfold merge_fails in Hmf.
  cbn [SimplifyPort.decl.Simplified_expr.arms
       SimplifyPort.decl.Simplified_expr.scrutinee
       SimplifyPort.decl.Simplified_expr.condition_dbg
       SimplifyPort.decl.Simplified_expr.typing_env_before_switch] in Hmf.
  set (l := ti_bindings S _ arms) in *.
  assert (Hsl : StronglySorted
                  (fun b1 b2 => (ti_value S (fst b1) < ti_value S (fst b2))%Z)
                  l) by exact (ti_sorted R X S SW _ arms).
  assert (Hok : forall b, In b l ->
                  arm_up_ok X U uacc (snd b)
                  /\ snd (ac_parts X (data_action (snd b))) = None).
  { intros b Hb. split; [exact (Harms b Hb) | ].
    destruct (Forall2_in_l _ _ _ Hfa b Hb) as ([[d ac] e] & Hin & Hrd).
    cbv beta iota in Hrd.
    destruct (Hkept d ac e Hin) as [Hfind _].
    exact (proj1 (proj2 (kept_arm_reads R X S b d ac e Hrd
                           (Htraps d ac (find_arm_in d arms_m ac Hfind))))). }
  assert (Hcase : forall b, In b l ->
                    stays X uacc (data_arm_continuation X (snd b))
                    \/ unreachable X uacc (data_arm_continuation X (snd b))).
  { intros b Hb. pose proof (Harms b Hb) as H.
    destruct b as [i [action ann id arity env]]. cbn in H |- *.
    exact (proj1 (proj2 H)). }
  unfold SimplifyPort.Simplify_switch_expr.rebuild_switch.
  m_pure.
  eapply if_returns_bind; [apply returns_answer | intros mw Hmw].
  eapply if_returns_bind with (R := rebuilt_inv X S uacc l).
  { apply (if_returns_as_run _ _ _
             (fun n s => ti_fold R X S SW _ _ _ _ _ n s)).
    apply fold_bindings_inv.
    - intros seen e rest st El Hinv.
      exact (rebuild_arm_step R X S U SU C A T TM SW SWU uacc l Hsl Hok
               seen e rest st El Hinv).
    - cbn. split; [reflexivity | split; [ | split]].
      + intros b'. rewrite (ti_empty R X S SW). intros [].
      + intros b [].
      + intros b []. }
  intros [nlc m ms] (-> & Hfrom & Hto & Hmerge). cbv beta iota.
  m_with (ti_cardinal R X S SW _ m) as n Hn.
  cbv beta in Hn. subst n.
  eapply if_returns_bind with
    (R := fun o : option (SimplifyPort.decl.Continuation.t
                          * list SimplifyPort.Simplify_switch_expr
                                   .mergeable_argument) => o = None).
  { destruct ms as [ | c args | ]; cbv iota;
      [m_ret; reflexivity | | m_ret; reflexivity].
    (* Mergeable: the merge fails. *)
    destruct Hmerge as ((b0 & Hb0 & Hs0) & Hall & sl & Hsls & Hma).
    assert (Hsl_ne : sl <> []).
    { destruct b0 as [i0 a0].
      destruct (filtered_in _ _ _ Hsls i0 a0 Hb0)
        as [[(_ & E') | (Hn & _)] | (a' & Ha' & _)];
        [discriminate E' | contradiction | ].
      intros E'. rewrite E' in Ha'. destruct Ha'. }
    assert (Hsl_c : forall b, In b sl -> data_arm_continuation X (snd b) = c).
    { intros [i1 a1] Hb1.
      destruct (filtered_from _ _ _ Hsls i1 a1 Hb1)
        as (a0 & Hin0 & [(Hst0 & E') | (_ & E')]); [ | discriminate E'].
      injection E' as <-. exact (Hall _ Hin0 Hst0). }
    m_with (length_answers Ls args) as na Hna. cbv beta in Hna. subst na.
    repeat m_assoc.
    eapply if_returns_bind; [apply returns_answer | intros r Hr].
    eapply if_returns_bind;
      [apply (filter_map_facts Ls) | intros margs (Hle & Heq & Hfrm)].
    eapply if_returns_bind;
      [apply (list_compare_length_with R X S U SU SWU) | intros cmp Hcmp].
    unfold and_then.
    destruct (cmp =? 0)%Z eqn:Ec; [ | m_pure; m_ret; reflexivity].
    apply Z.eqb_eq in Ec. specialize (Hcmp Ec). apply Nat2Z.inj in Hcmp.
    eapply if_returns_bind;
      [apply (list_for_all R X S U SU SWU) | intros bq Hbq].
    destruct bq; [ | m_ret; reflexivity].
    exfalso. specialize (Hbq eq_refl).
    pose proof (Hmf sl args mw r Hsls Hsl_ne
                  (fun b1 b2 H1 H2 =>
                     eq_trans (Hsl_c b1 H1) (eq_sym (Hsl_c b2 H2)))
                  Hma Hmw Hr) as Hmf'.
    cbv zeta in Hmf'.
    destruct Hmf' as [(arg & Harg & Hnone) | (Hlt3 & Hne0 & Hall3)].
    - destruct (Heq Hcmp arg Harg) as (y & Hy).
      pose proof (answer_if_returns _ _ _ Hy Hnone) as E'. discriminate E'.
    - destruct margs as [ | y margs'].
      { destruct args; [exact (Hne0 eq_refl) | discriminate Hcmp]. }
      destruct (Hfrm y (or_introl eq_refl)) as (arg & Harg & Hy).
      pose proof (answer_if_returns _ _ _ Hy (Hall3 arg Harg)) as Hk.
      cbv beta iota in Hk.
      pose proof (Hbq y (or_introl eq_refl)) as Htrue.
      assert (Hlen : (length (ti_bindings S _ m) <= length sl)%nat).
      { rewrite <- (length_map (fun b => ti_value S (fst b))
                      (ti_bindings S _ m)),
                <- (length_map (fun b => ti_value S (fst b)) sl).
        apply NoDup_incl_length.
        - exact (sorted_nodup S _ (ti_sorted R X S SW _ m)).
        - intros v Hv. apply in_map_iff in Hv.
          destruct Hv as (b' & <- & Hb').
          destruct (Hfrom b' Hb') as ([i a] & Hb & Hfst & Hst & _).
          destruct (filtered_in _ _ _ Hsls i a Hb)
            as [[(_ & E') | (Hns' & _)] | (a' & Ha' & _)];
            [discriminate E' | contradiction | ].
          apply in_map_iff. exists (i, a'). split; [ | exact Ha'].
          cbn [fst] in Hfst |- *. rewrite Hfst. reflexivity. }
      destruct y; try contradiction;
        unfold SimplifyPort.Simplify_switch_expr.enough_arms in Htrue;
        apply answer_ret in Htrue; unfold i3 in Htrue;
        symmetry in Htrue; apply Z.geb_le in Htrue; lia. }
  intros o Ho. subst o. cbv beta iota.
  destruct (Z.of_nat (length (ti_bindings S _ m)) <? 1)%Z eqn:E.
  (* No arm rebuilt: [Invalid]. *)
  - cbv iota.
    assert (Em : ti_bindings S _ m = []).
    { apply Z.ltb_lt in E.
      destruct (ti_bindings S _ m); [reflexivity | cbn in E; lia]. }
    eapply if_returns_bind with
      (R := fun p => rebuilt_reads X (fst p) FlambdaModel.Invalid
                     /\ ua_keeps X uacc (snd p)).
    { m_with (notify_removed_keeps R X S U SU SWU
                SimplifyPort.decl.Removed_operations.branch uacc) as u Hu.
      m_with (re_create_invalid R X U TM
                SimplifyPort.decl.Flambda.Invalid.Zero_switch_arms) as re Hre.
      m_ret. split; [exact Hre | exact Hu]. }
    intros [re u] (Hre & Hu1 & Hu2 & Hu3). cbv beta iota.
    cbn [fst snd] in Hre, Hu1, Hu2, Hu3.
    m_with (eb_bind_let_conts_nil R X S U SU SWU u re) as p Hp.
    cbv beta in Hp. subst p. cbv beta iota.
    apply (Hafter re u FlambdaModel.Invalid Hre).
    + refine (switch_rebuilt_one good tenv after s_m arms_m
                FlambdaModel.Invalid _).
      intros d ac Hfind.
      assert (Har : arms_read R X S (ti_bindings S _ m) []).
      { rewrite Em. constructor. }
      exact (arms_rebuilt R X S U good tenv after s_m arms_m kept uacc l
               (ti_bindings S _ m) [] Hfa Hsl (ti_sorted R X S SW _ m) Hcase
               Hkept Hothers Htraps Hans Hfrom Hto Har d ac Hfind).
    + unfold ue_of. rewrite Hu1. reflexivity.
    + exact Hu2.
    + unfold uacc_names, names_read in *. rewrite Hu3.
      cbn [FlambdaBindersSpec.free_variables_of_expr]. rewrite app_nil_r.
      exact Hnames.
  (* Arms rebuilt: a [Switch]. *)
  - cbv zeta beta iota.
    destruct Hns as [Hallun | (b1 & b2 & H1 & H2 & S1 & S2 & Hne)].
    { exfalso. apply Z.ltb_ge in E.
      destruct (ti_bindings S _ m) as [ | b' bm] eqn:Em; [cbn in E; lia | ].
      destruct (Hfrom b' (or_introl eq_refl)) as (b & Hb & _ & Hst & _).
      exact (stays_not_unreachable X uacc _ Hst (Hallun b Hb)). }
    destruct (Hto b1 H1 S1) as (b1' & Hb1' & _ & Hp1).
    destruct (Hto b2 H2 S2) as (b2' & Hb2' & _ & Hp2).
    assert (Hne' : ac_parts X (arm_action S (snd b1'))
                   <> ac_parts X (arm_action S (snd b2'))).
    { rewrite Hp1, Hp2. exact Hne. }
    destruct (Forall2_of_exists
                (fun b' x =>
                   ti_value S (fst b') = fst x
                   /\ apply_cont_reads R X (arm_action S (snd b')) (snd x))
                (ti_bindings S _ m)) as (arms'_m & Har).
    { intros b' Hb'. destruct (Hfrom b' Hb') as (b & Hb & _ & _ & Hp).
      destruct (Forall2_in_l _ _ _ Hfa b Hb) as ([[d ac] e] & Hin & Hrd).
      cbv beta iota in Hrd.
      destruct (Hkept d ac e Hin) as [Hfind _].
      destruct (kept_arm_reads R X S b d ac e Hrd
                  (Htraps d ac (find_arm_in _ _ _ Hfind)))
        as (_ & _ & ac' & Hr & _).
      exists (ti_value S (fst b'), ac'). split; [reflexivity | ].
      exact (apply_cont_reads_parts R X _ _ _ (eq_sym Hp) Hr). }
    change (arms_read R X S (ti_bindings S _ m) arms'_m) in Har.
    m_assoc.
    eapply if_returns_bind with
      (R := rebuilt_post X U uacc names (FlambdaModel.Switch c_m arms'_m)).
    { refine (rat_if_returns _ _ _
                (rebuilt_post X U uacc names (FlambdaModel.Switch c_m arms'_m))
                (text_eb_create_switch R X S U SU SWU uacc cdbg scr m) _).
      unfold SimplifyPort.Expr_builder.create_switch.
      m_with (ti_cardinal R X S SW _ m) as n Hn. cbv beta in Hn. subst n.
      rewrite E. cbv zeta iota.
      m_with (ti_get_singleton R X S SW _ m) as gs Hgs.
      destruct gs as [b | ]; cbv iota.
      { exfalso. rewrite Hgs in Hb1', Hb2'.
        destruct Hb1' as [<- | []]. destruct Hb2' as [<- | []].
        exact (Hne' eq_refl). }
      eapply if_returns_bind with
        (R := fun s => forall b', In b' (ti_bindings S _ m) ->
                         set_has_parts X SU s (arm_action S (snd b'))).
      { apply (if_returns_as_run _ _ _
                 (fun n s => ti_fold R X S SW _ _ _ _ _ n s)).
        apply (fold_bindings_inv _
                 (fun seen s =>
                    forall b', In b' seen ->
                      set_has_parts X SU s (arm_action S (snd b')))).
        - intros seen e rest s0 El Hinv.
          m_with (arm_get_action R X S SW (snd e)) as ac Hac.
          cbv beta in Hac. subst ac.
          m_weaken (ac_set_add R X S U SU SWU (arm_action S (snd e)) s0)
            as s1 Hs1.
          intros b' Hb'.
          destruct (in_seen_last _ _ _ Hb') as [Hb | ->];
            [exact (set_has_parts_kept X SU s0 s1 _ (proj1 Hs1) (Hinv b' Hb))
            | exact (proj2 (proj2 Hs1))].
        - intros b' []. }
      intros s Hs.
      m_with (ac_set_get_singleton R X S U SU SWU s) as o Ho.
      destruct o as [a0 | ]; cbv iota.
      { exfalso. apply Hne'.
        rewrite (set_singleton_parts X SU s a0 _ Ho (Hs b1' Hb1')),
          (set_singleton_parts X SU s a0 _ Ho (Hs b2' Hb2')).
        reflexivity. }
      m_with (switch_create R X S U SU SWU cdbg scr m) as sw Hsw.
      assert (Hswr : switch_reads R X S sw c_m arms'_m).
      { unfold switch_reads. rewrite Hsw. split; [exact Hscr | exact Har]. }
      repeat m_assoc.
      m_with (switch_free_names R X S U SU SWU sw c_m arms'_m Hswr) as no Hno.
      repeat m_assoc.
      m_with (add_free_names_adds R X U T TM uacc no)
        as u1 (Hu1a & Hu1b & Hu1c).
      repeat m_assoc.
      m_any size.
      repeat m_assoc.
      m_with (notify_added_keeps R X S U SU SWU size u1)
        as u2 (Hu2a & Hu2b & Hu2c).
      repeat m_assoc.
      m_any is_cold.
      assert (Hreb2 :
                if_returns
                  (SimplifyPort.env.Upwards_acc.are_rebuilding_terms
                     (ua_text X u2))
                  (fun art =>
                     if_returns
                       (SimplifyPort.decl.Are_rebuilding_terms.do_rebuild_terms
                          art)
                       (fun b => b = true))).
      { unfold rebuilds_terms in Hreb.
        unfold SimplifyPort.env.Upwards_acc.are_rebuilding_terms in Hreb |- *.
        rewrite Hu2b, Hu1b. exact Hreb. }
      m_with (rat_if_returns _ _ _ _
                (text_ua_are_rebuilding_terms R X S U SU SWU u2) Hreb2)
        as art Hart.
      cbv beta in Hart.
      m_with (re_create_switch R X S U SU SWU art is_cold sw c_m arms'_m Hart
                Hswr) as re Hre.
      m_ret. unfold rebuilt_post. cbn [fst snd]. split; [exact Hre | ].
      split; [rewrite Hu2a; exact Hu1a | ].
      split; [rewrite Hu2b; exact Hu1b | ].
      unfold uacc_names, names_read in *. intros x.
      rewrite Hu2c, Hu1c, in_app_iff, (Hnames x), (Hno x). reflexivity. }
    intros [re u] (Hre & Hu1 & Hu2 & Hu3). cbv beta iota.
    cbn [fst snd] in Hre, Hu1, Hu2, Hu3.
    unfold seq. m_assoc. m_any v. m_pure.
    m_with (eb_bind_let_conts_nil R X S U SU SWU u re) as p Hp.
    cbv beta in Hp. subst p. cbv beta iota.
    apply (Hafter re u (FlambdaModel.Switch c_m arms'_m) Hre).
    + refine (switch_rebuilt good tenv after s_m c_m arms_m arms'_m
                (simple_as_canonical good tenv s_m c_m Hcan) _).
      intros d ac Hfind.
      exact (arms_rebuilt R X S U good tenv after s_m arms_m kept uacc l
               (ti_bindings S _ m) arms'_m Hfa Hsl (ti_sorted R X S SW _ m)
               Hcase Hkept Hothers Htraps Hans Hfrom Hto Har d ac Hfind).
    + unfold ue_of. rewrite Hu1. reflexivity.
    + exact Hu2.
    + exact Hu3.
Qed.

(* ======================================================================== *)
(* Part 6                                                                   *)
(* ======================================================================== *)

Theorem arms_not_merged_covered : arms_not_merged_covered_statement.
Proof.
  intros X S uacc data Hnm. unfold arms_not_merged in Hnm.
  split.
  - destruct Hnm as [Hall | (a1 & a2 & H1 & H2 & S1 & S2 & Hne)];
      [left; exact Hall | right].
    exists a1, a2. split; [exact H1 | split; [exact H2 | ]].
    split; [exact S1 | split; [exact S2 | ]].
    intros E. apply Hne. rewrite !data_arm_continuation_action, E.
    reflexivity.
  - intros sl args mw r Hsls Hne Hsame.
    exfalso. destruct sl as [ | [i a] sl]; [exact (Hne eq_refl) | ].
    unfold stays_filtered in Hsls.
    destruct (filtered_from _ _ _ Hsls i a (or_introl eq_refl))
      as (a0 & Hin0 & [(Hst0 & E') | (_ & E')]); [ | discriminate E'].
    injection E' as <-.
    destruct Hnm as [Hall | (a1 & a2 & H1 & H2 & S1 & S2 & Hne')].
    + exact (stays_not_unreachable X uacc _ Hst0 (Hall _ Hin0)).
    + apply Hne'.
      assert (Hin : forall b, In b
                      (ti_bindings S _
                         (SimplifyPort.decl.Simplified_expr.arms data)) ->
                    stays X uacc (data_arm_continuation X (snd b)) ->
                    exists b', In b' ((i, a) :: sl)
                               /\ snd b' = snd b).
      { intros [i' a'] Hb Hst.
        destruct (filtered_in _ _ _ Hsls i' a' Hb)
          as [[(_ & E2) | (Hn & _)] | (a'' & Ha'' & [(_ & E2) | (_ & E2)])];
          [discriminate E2 | contradiction | | discriminate E2].
        injection E2 as E3. subst.
        eexists. split; [exact Ha'' | reflexivity]. }
      destruct (Hin a1 H1 S1) as (b1 & Hb1 & E1).
      destruct (Hin a2 H2 S2) as (b2 & Hb2 & E2).
      rewrite <- E1, <- E2. exact (Hsame b1 b2 Hb1 Hb2).
Qed.
