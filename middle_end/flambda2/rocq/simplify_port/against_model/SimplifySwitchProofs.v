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


(* The proof of the statement (D) of SimplifySwitchSpec.v. Nothing here
   needs review but that the theorem has the statement of its name.
   Nothing is assumed in this file: the readings, the groups of
   contracts and the premises of the statement are premises of the
   theorem.

   THE ORDER. 1. The texts of the accumulator and of the environment
   that the [Switch] uses: what each keeps. 2. Lists: what
   [filtered_as] keeps, and the arms of the model by number. 3. One
   arm: the meet, read through the fields of the group [environments].
   4. What holds of the fold after some arms. 5. One arm of the fold.
   6. (D): one arm left, or the fold.

   This file follows no file of the compiler. *)

(* ======================================================================== *)
(* Part 1                                                                   *)
(* ======================================================================== *)

From Stdlib Require Import ZArith List Sorting Lia.
From OxCamlFlambda2 Require FlambdaModel FlambdaKindModel FlambdaValueSpec
  FlambdaSemanticsSpec.
From OxCamlFlambda2Types Require FlambdaTypeGrammar FlambdaTypingEnv
  FlambdaTypingEnvSpec FlambdaBindingTime.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Simplify_switch_expr.
Require SimplifyPort.env.Downwards_acc SimplifyPort.env.Downwards_env
  SimplifyPort.env.Continuation_uses_env.
From SimplifyPort.decl Require Are_lifting_conts Continuation_use_kind
  Flambda_arity Flow.
From SimplifyPortAgainstModel Require Import FlambdaPortIntArithInvalidSpec
  FlambdaPortIntArithInvalidProofs SimplifyTactics SimplifyReadingsSpec
  SimplifyExprReadingsSpec SimplifyExprContractsSpec SimplifyApplyContSpec
  SimplifyApplyContProofs SimplifySwitchReadingsSpec
  SimplifySwitchContractsSpec.
Import ListNotations.

(* The denv of the text of an accumulator. *)
Definition da_denv (X : expr_readings) (dacc : DA.t)
    : SimplifyPort.decl.Downwards_env.t :=
  SimplifyPort.env.Downwards_acc.denv (da_text X dacc).

(* An accumulator whose text has a denv whose environment reads. *)
Lemma accumulator_reads_of_text (R : readings) (X : expr_readings) :
  texts X ->
  forall (dacc : DA.t) (tenv : FlambdaTypingEnv.Typing_env.t),
    env_reads R (denv_typing_env X (da_denv X dacc)) tenv ->
    accumulator_reads R dacc tenv.
Proof.
  intros T dacc tenv H n s. unfold wp, ends.
  destruct (rat_ret_returns _ _ _ n s (text_da_denv X T dacc))
    as (d & Hrun & Hd). rewrite Hrun. cbv beta in Hd. subst d.
  intros n' s'. unfold wp, ends.
  destruct (rat_ret_returns _ _ _ n' s' (text_de_typing_env X T
         (SimplifyPort.env.Downwards_acc.denv (da_text X dacc))))
    as (te & Hrun' & Hte). rewrite Hrun'. cbv beta in Hte. subst te.
  exact H.
Qed.

(* The arities that the uses of an accumulator record. *)
Definition arities (X : expr_readings) (dacc : DA.t)
    : SimplifyPort.decl.Continuation.Map.t
        SimplifyPort.decl.Flambda_arity.t_Unarized :=
  SimplifyPort.env.Continuation_uses_env.continuation_arities (cue_of X dacc).

Lemma uses_read_same (R : readings) (X : expr_readings) (dacc dacc' : DA.t)
    (k : SimplifyPort.decl.Continuation.t)
    (uses : list (FlambdaTypingEnv.Typing_env.t * list FlambdaModel.simple)) :
  cue_of X dacc' = cue_of X dacc ->
  uses_read R X dacc k uses -> uses_read R X dacc' k uses.
Proof. intros E. unfold uses_read. rewrite E. exact (fun H => H). Qed.

Lemma arity_recorded_same (X : expr_readings) (dacc dacc' : DA.t)
    (k : SimplifyPort.decl.Continuation.t) kinds :
  arities X dacc' = arities X dacc ->
  arity_recorded X dacc k kinds -> arity_recorded X dacc' k kinds.
Proof.
  intros E. unfold arity_recorded. unfold arities in E. rewrite E.
  exact (fun H => H).
Qed.

(* [DA.with_denv]: the uses kept, the denv given. *)
Lemma da_with_denv_text (R : readings) (X : expr_readings)
    (S : switch_readings) :
  switches R X S ->
  forall (dacc : DA.t) (denv : SimplifyPort.decl.Downwards_env.t),
    if_returns (SimplifyPort.decl.Downwards_acc.with_denv dacc denv)
      (fun d => cue_of X d = cue_of X dacc /\ da_denv X d = denv).
Proof.
  intros W dacc denv.
  refine (rat_if_returns _ _ _
            (fun t =>
               cue_text X (SimplifyPort.env.Downwards_acc.continuation_uses_env
                             t)
               = cue_of X dacc
               /\ SimplifyPort.env.Downwards_acc.denv t = denv)
            (text_da_with_denv R X S W dacc denv) _).
  unfold SimplifyPort.env.Downwards_acc.with_denv. m_ret.
  split; reflexivity.
Qed.

(* [DE.with_typing_env]: the typing environment given. *)
Lemma de_with_typing_env_text (X : expr_readings) :
  texts X ->
  forall (denv : SimplifyPort.decl.Downwards_env.t)
    (te : SimplifyPort.decl.Flambda2_types.Typing_env.t),
    if_returns (SimplifyPort.decl.Downwards_env.with_typing_env denv te)
      (fun d => denv_typing_env X d = te).
Proof.
  intros T denv te.
  refine (rat_if_returns _ _ _
            (fun t => SimplifyPort.env.Downwards_env.typing_env t = te)
            (text_de_with_typing_env X T denv te) _).
  unfold SimplifyPort.env.Downwards_env.with_typing_env. m_ret.
  reflexivity.
Qed.

(* [DE.mark_as_cold] keeps the typing environment. *)
Lemma de_mark_as_cold_text (R : readings) (X : expr_readings)
    (S : switch_readings) :
  switches R X S ->
  forall denv : SimplifyPort.decl.Downwards_env.t,
    if_returns (SimplifyPort.decl.Downwards_env.mark_as_cold denv)
      (fun d => denv_typing_env X d = denv_typing_env X denv).
Proof.
  intros W denv.
  refine (rat_if_returns _ _ _
            (fun t =>
               SimplifyPort.env.Downwards_env.typing_env t
               = denv_typing_env X denv)
            (text_de_mark_as_cold R X S W denv) _).
  unfold SimplifyPort.env.Downwards_env.mark_as_cold.
  match goal with |- if_returns (if ?c then _ else _) _ => destruct c end;
    m_ret; reflexivity.
Qed.

(* [DA.map_flow_acc] keeps the uses. *)
Lemma da_map_flow_acc_cue (X : expr_readings) :
  texts X ->
  forall (dacc : DA.t)
    (f : SimplifyPort.decl.Flow.Acc.t -> M SimplifyPort.decl.Flow.Acc.t),
    if_returns (SimplifyPort.decl.Downwards_acc.map_flow_acc dacc f)
      (fun d => cue_of X d = cue_of X dacc).
Proof.
  intros T dacc f.
  refine (rat_if_returns _ _ _
            (fun t =>
               cue_text X (SimplifyPort.env.Downwards_acc.continuation_uses_env
                             t)
               = cue_of X dacc)
            (text_da_map_flow_acc X T dacc f) _).
  unfold SimplifyPort.env.Downwards_acc.map_flow_acc. m_any acc. m_ret.
  reflexivity.
Qed.

(* The three steps of a specialisation keep the uses. *)
Lemma da_decrease_cue (R : readings) (X : expr_readings)
    (S : switch_readings) :
  switches R X S ->
  forall (dacc : DA.t) (cost : int),
    if_returns
      (SimplifyPort.decl.Downwards_acc.decrease_continuation_lifting_budget
         dacc cost)
      (fun d => cue_of X d = cue_of X dacc).
Proof.
  intros W dacc cost.
  refine (rat_if_returns _ _ _
            (fun t =>
               cue_text X (SimplifyPort.env.Downwards_acc.continuation_uses_env
                             t)
               = cue_of X dacc)
            (text_da_decrease_continuation_lifting_budget R X S W dacc cost)
            _).
  unfold SimplifyPort.env.Downwards_acc.decrease_continuation_lifting_budget.
  match goal with |- if_returns (if ?c then _ else _) _ => destruct c end;
    [m_ret; reflexivity | ].
  unfold SimplifyPort.env.Downwards_acc.with_continuation_lifting_budget.
  m_ret. reflexivity.
Qed.

Lemma da_with_are_lifting_conts_cue (R : readings) (X : expr_readings)
    (S : switch_readings) :
  switches R X S ->
  forall (dacc : DA.t) (a : SimplifyPort.decl.Are_lifting_conts.t),
    if_returns
      (SimplifyPort.decl.Downwards_acc.with_are_lifting_conts dacc a)
      (fun d => cue_of X d = cue_of X dacc).
Proof.
  intros W dacc a.
  refine (rat_if_returns _ _ _
            (fun t =>
               cue_text X (SimplifyPort.env.Downwards_acc.continuation_uses_env
                             t)
               = cue_of X dacc)
            (text_da_with_are_lifting_conts R X S W dacc a) _).
  unfold SimplifyPort.env.Downwards_acc.with_are_lifting_conts. m_ret.
  reflexivity.
Qed.

Lemma da_add_continuation_to_specialize_cue (R : readings)
    (X : expr_readings) (S : switch_readings) :
  switches R X S ->
  forall (dacc : DA.t) (k : SimplifyPort.decl.Continuation.t),
    if_returns
      (SimplifyPort.decl.Downwards_acc.add_continuation_to_specialize dacc k)
      (fun d => cue_of X d = cue_of X dacc).
Proof.
  intros W dacc k.
  refine (rat_if_returns _ _ _
            (fun t =>
               cue_text X (SimplifyPort.env.Downwards_acc.continuation_uses_env
                             t)
               = cue_of X dacc)
            (text_da_add_continuation_to_specialize R X S W dacc k) _).
  unfold SimplifyPort.env.Downwards_acc.add_continuation_to_specialize.
  m_any s. m_ret. reflexivity.
Qed.

(* [DA.record_continuation_use] keeps the arities. *)
Lemma da_record_arities (X : expr_readings) :
  texts X ->
  forall (dacc : DA.t) (cont : SimplifyPort.decl.Continuation.t)
    (kind : SimplifyPort.decl.Continuation_use_kind.t)
    (denv : SimplifyPort.decl.Downwards_env.t)
    (tys : list SimplifyPort.decl.Flambda2_types.t),
    if_returns
      (SimplifyPort.decl.Downwards_acc.record_continuation_use dacc cont kind
         denv tys)
      (fun p => arities X (fst p) = arities X dacc).
Proof.
  intros T dacc cont kind denv tys.
  refine (rat_if_returns _ _ _
            (fun p =>
               SimplifyPort.env.Continuation_uses_env.continuation_arities
                 (cue_text X
                    (SimplifyPort.env.Downwards_acc.continuation_uses_env
                       (fst p)))
               = arities X dacc)
            (text_da_record_continuation_use X T dacc cont kind denv tys) _).
  unfold SimplifyPort.env.Downwards_acc.record_continuation_use.
  eapply if_returns_bind.
  { refine (rat_if_returns _ _ _
              (fun p =>
                 SimplifyPort.env.Continuation_uses_env.continuation_arities
                   (fst p)
                 = arities X dacc)
              (text_cue_record_continuation_use X T _ cont kind denv tys) _).
    unfold SimplifyPort.env.Continuation_uses_env.record_continuation_use.
    m_any id.
    eapply if_returns_bind; [ | intros t' Ht'; m_ret; exact Ht'].
    unfold SimplifyPort.env.Continuation_uses_env.add_continuation_use.
    m_any arity. m_any p. destruct p as [a e]. m_any use. m_any cu.
    m_ret. reflexivity. }
  intros [cue id] Hcue. cbn [fst snd] in Hcue.
  unfold SimplifyPort.env.Downwards_acc.with_continuation_uses_env.
  m_pure. m_ret. exact Hcue.
Qed.

(* The texts of the records that these steps answer. *)
Lemma da_with_denv_record (R : readings) (X : expr_readings)
    (S : switch_readings) :
  switches R X S ->
  forall (dacc : DA.t) (denv : SimplifyPort.decl.Downwards_env.t),
    if_returns (SimplifyPort.decl.Downwards_acc.with_denv dacc denv)
      (fun d =>
         da_text X d
         = SimplifyPort.env.Downwards_acc.update_denv (da_text X dacc) denv).
Proof.
  intros W dacc denv.
  refine (rat_if_returns _ _ _
            (fun t =>
               t = SimplifyPort.env.Downwards_acc.update_denv (da_text X dacc)
                     denv)
            (text_da_with_denv R X S W dacc denv) _).
  unfold SimplifyPort.env.Downwards_acc.with_denv. m_ret. reflexivity.
Qed.

Lemma de_with_typing_env_record (X : expr_readings) :
  texts X ->
  forall (denv : SimplifyPort.decl.Downwards_env.t)
    (te : SimplifyPort.decl.Flambda2_types.Typing_env.t),
    if_returns (SimplifyPort.decl.Downwards_env.with_typing_env denv te)
      (fun d =>
         de_text X d
         = SimplifyPort.env.Downwards_env.update_typing_env (de_text X denv)
             te).
Proof.
  intros T denv te.
  refine (rat_if_returns _ _ _
            (fun t =>
               t = SimplifyPort.env.Downwards_env.update_typing_env
                     (de_text X denv) te)
            (text_de_with_typing_env X T denv te) _).
  unfold SimplifyPort.env.Downwards_env.with_typing_env. m_ret.
  reflexivity.
Qed.

Lemma da_record_record (X : expr_readings) :
  texts X ->
  forall (dacc : DA.t) (cont : SimplifyPort.decl.Continuation.t)
    (kind : SimplifyPort.decl.Continuation_use_kind.t)
    (denv : SimplifyPort.decl.Downwards_env.t)
    (tys : list SimplifyPort.decl.Flambda2_types.t),
    if_returns
      (SimplifyPort.decl.Downwards_acc.record_continuation_use dacc cont kind
         denv tys)
      (fun p =>
         exists cue : SimplifyPort.decl.Continuation_uses_env.t,
           da_text X (fst p)
           = SimplifyPort.env.Downwards_acc.update_continuation_uses_env
               (da_text X dacc) cue).
Proof.
  intros T dacc cont kind denv tys.
  refine (rat_if_returns _ _ _
            (fun p =>
               exists cue : SimplifyPort.decl.Continuation_uses_env.t,
                 fst p
                 = SimplifyPort.env.Downwards_acc.update_continuation_uses_env
                     (da_text X dacc) cue)
            (text_da_record_continuation_use X T dacc cont kind denv tys) _).
  unfold SimplifyPort.env.Downwards_acc.record_continuation_use.
  m_any p. destruct p as [cue id].
  unfold SimplifyPort.env.Downwards_acc.with_continuation_uses_env.
  m_pure. m_ret. exists cue. reflexivity.
Qed.

Lemma da_map_flow_acc_record (X : expr_readings) :
  texts X ->
  forall (dacc : DA.t)
    (f : SimplifyPort.decl.Flow.Acc.t -> M SimplifyPort.decl.Flow.Acc.t),
    if_returns (SimplifyPort.decl.Downwards_acc.map_flow_acc dacc f)
      (fun d =>
         exists fa : SimplifyPort.decl.Flow.Acc.t,
           da_text X d
           = SimplifyPort.env.Downwards_acc.update_flow_acc (da_text X dacc)
               fa).
Proof.
  intros T dacc f.
  refine (rat_if_returns _ _ _
            (fun t =>
               exists fa : SimplifyPort.decl.Flow.Acc.t,
                 t = SimplifyPort.env.Downwards_acc.update_flow_acc
                       (da_text X dacc) fa)
            (text_da_map_flow_acc X T dacc f) _).
  unfold SimplifyPort.env.Downwards_acc.map_flow_acc. m_any fa. m_ret.
  exists fa. reflexivity.
Qed.

(* ======================================================================== *)
(* Part 2                                                                   *)
(* ======================================================================== *)

(* The induction on [filtered_as]. *)
Scheme filtered_as_ind := Induction for filtered_as Sort Prop.

(* What [filtered_as] keeps and drops. *)
Lemma filtered_in {K A B : Type} (P : K -> A -> option B -> Prop)
    (l : list (K * A)) (l' : list (K * B)) :
  filtered_as P l l' ->
  forall (i : K) (a : A),
    In (i, a) l -> P i a None \/ exists b, In (i, b) l' /\ P i a (Some b).
Proof.
  induction 1 as [ | i a b l l' Hp Hf IH | i a l l' Hp Hf IH];
    intros i0 a0 Hin; [destruct Hin | | ].
  - destruct Hin as [E | Hin].
    + injection E as <- <-. right. exists b. split; [left; reflexivity | ].
      exact Hp.
    + destruct (IH i0 a0 Hin) as [H | (b' & Hb' & H)]; [left; exact H | ].
      right. exists b'. split; [right; exact Hb' | exact H].
  - destruct Hin as [E | Hin].
    + injection E as <- <-. left. exact Hp.
    + exact (IH i0 a0 Hin).
Qed.

Lemma filtered_from {K A B : Type} (P : K -> A -> option B -> Prop)
    (l : list (K * A)) (l' : list (K * B)) :
  filtered_as P l l' ->
  forall (i : K) (b : B),
    In (i, b) l' -> exists a, In (i, a) l /\ P i a (Some b).
Proof.
  induction 1 as [ | i a b l l' Hp Hf IH | i a l l' Hp Hf IH];
    intros i0 b0 Hin; [destruct Hin | | ].
  - destruct Hin as [E | Hin].
    + injection E as <- <-. exists a. split; [left; reflexivity | exact Hp].
    + destruct (IH i0 b0 Hin) as (a' & Ha' & H).
      exists a'. split; [right; exact Ha' | exact H].
  - destruct (IH i0 b0 Hin) as (a' & Ha' & H).
    exists a'. split; [right; exact Ha' | exact H].
Qed.

Lemma filtered_sorted {K A B : Type} (P : K -> A -> option B -> Prop)
    (lt : K -> K -> Prop) (l : list (K * A)) (l' : list (K * B)) :
  filtered_as P l l' ->
  StronglySorted (fun b1 b2 => lt (fst b1) (fst b2)) l ->
  StronglySorted (fun b1 b2 => lt (fst b1) (fst b2)) l'.
Proof.
  induction 1 as [ | i a b l l' Hp Hf IH | i a l l' Hp Hf IH]; intros Hs.
  - constructor.
  - inversion Hs as [ | ? ? Hs' Hall]; subst. constructor; [exact (IH Hs') | ].
    apply Forall_forall. intros [i' b'] Hin.
    destruct (filtered_from P l l' Hf i' b' Hin) as (a' & Ha' & _).
    rewrite Forall_forall in Hall. exact (Hall (i', a') Ha').
  - inversion Hs as [ | ? ? Hs' Hall]; subst. exact (IH Hs').
Qed.

Lemma sorted_before {T : Type} (rel : T -> T -> Prop) (seen : list T)
    (e : T) (rest : list T) :
  StronglySorted rel (seen ++ e :: rest) -> forall x, In x seen -> rel x e.
Proof.
  induction seen as [ | y seen IH]; cbn; intros Hs x Hx; [destruct Hx | ].
  inversion Hs as [ | ? ? Hs' Hall]; subst.
  destruct Hx as [<- | Hx]; [ | exact (IH Hs' x Hx)].
  rewrite Forall_forall in Hall. apply Hall. apply in_or_app. right.
  left. reflexivity.
Qed.

Lemma Forall2_in_l {A B : Type} (P : A -> B -> Prop) (l1 : list A)
    (l2 : list B) :
  Forall2 P l1 l2 -> forall x, In x l1 -> exists y, In y l2 /\ P x y.
Proof.
  induction 1 as [ | x y l1 l2 Hxy H IH]; intros x0 Hin; [destruct Hin | ].
  destruct Hin as [<- | Hin]; [exists y; split; [left; reflexivity | exact Hxy]
                             | ].
  destruct (IH x0 Hin) as (y0 & Hy0 & H0). exists y0.
  split; [right; exact Hy0 | exact H0].
Qed.

Lemma Forall2_in_r {A B : Type} (P : A -> B -> Prop) (l1 : list A)
    (l2 : list B) :
  Forall2 P l1 l2 -> forall y, In y l2 -> exists x, In x l1 /\ P x y.
Proof.
  induction 1 as [ | x y l1 l2 Hxy H IH]; intros y0 Hin; [destruct Hin | ].
  destruct Hin as [<- | Hin]; [exists x; split; [left; reflexivity | exact Hxy]
                             | ].
  destruct (IH y0 Hin) as (x0 & Hx0 & H0). exists x0.
  split; [right; exact Hx0 | exact H0].
Qed.

(* The arms of the compiler and of the model, by number. *)
Lemma arms_read_in (R : readings) (X : expr_readings) (S : switch_readings)
    (l : list (SimplifyPort.decl.Target_ocaml_int.t
               * SimplifyPort.decl.Switch_arm.t))
    (arms_m : list (Z * FlambdaModel.apply_cont)) :
  arms_read R X S l arms_m ->
  forall i a,
    In (i, a) l ->
    exists ac_m, In (ti_value S i, ac_m) arms_m
                 /\ apply_cont_reads R X (arm_action S a) ac_m.
Proof.
  unfold arms_read.
  induction 1 as [ | [i0 a0] [d0 ac0] l arms_m [Hd Hac] H IH];
    intros i a Hin; [destruct Hin | ].
  cbn [fst snd] in Hd, Hac. destruct Hin as [E | Hin].
  - injection E as <- <-. exists ac0. rewrite Hd.
    split; [left; reflexivity | exact Hac].
  - destruct (IH i a Hin) as (ac_m & Hin_m & Hr).
    exists ac_m. split; [right; exact Hin_m | exact Hr].
Qed.

Lemma arms_read_from (R : readings) (X : expr_readings) (S : switch_readings)
    (l : list (SimplifyPort.decl.Target_ocaml_int.t
               * SimplifyPort.decl.Switch_arm.t))
    (arms_m : list (Z * FlambdaModel.apply_cont)) :
  arms_read R X S l arms_m ->
  forall d ac,
    In (d, ac) arms_m ->
    exists i a, In (i, a) l /\ ti_value S i = d
                /\ apply_cont_reads R X (arm_action S a) ac.
Proof.
  unfold arms_read.
  induction 1 as [ | [i0 a0] [d0 ac0] l arms_m [Hd Hac] H IH];
    intros d ac Hin; [destruct Hin | ].
  cbn [fst snd] in Hd, Hac. destruct Hin as [E | Hin].
  - injection E as <- <-. exists i0, a0.
    split; [left; reflexivity | split; [exact Hd | exact Hac]].
  - destruct (IH d ac Hin) as (i & a & Hin' & Hi & Hr).
    exists i, a. split; [right; exact Hin' | split; [exact Hi | exact Hr]].
Qed.

Lemma find_arm_of_in (R : readings) (X : expr_readings) (S : switch_readings)
    (l : list (SimplifyPort.decl.Target_ocaml_int.t
               * SimplifyPort.decl.Switch_arm.t))
    (arms_m : list (Z * FlambdaModel.apply_cont)) :
  StronglySorted
    (fun b1 b2 => (ti_value S (fst b1) < ti_value S (fst b2))%Z) l
  ->
  arms_read R X S l arms_m ->
  forall d ac, In (d, ac) arms_m ->
    FlambdaSemanticsSpec.find_arm d arms_m = Some ac.
Proof.
  intros Hs H. revert Hs.
  induction H as [ | [i0 a0] [d0 ac0] l arms_m [Hd Hac] H IH];
    intros Hs d ac Hin; [destruct Hin | ].
  cbn [fst snd] in Hd, Hac.
  inversion Hs as [ | ? ? Hs' Hall]; subst. cbn [FlambdaSemanticsSpec.find_arm].
  destruct Hin as [E | Hin].
  - injection E as <- <-. rewrite Z.eqb_refl. reflexivity.
  - destruct (arms_read_from R X S l arms_m H d ac Hin)
      as (i & a & Hin' & Hi & _).
    rewrite Forall_forall in Hall. specialize (Hall (i, a) Hin').
    cbn [fst] in Hall.
    destruct (Z.eqb_spec d (ti_value S i0)) as [E | _]; [lia | ].
    exact (IH Hs' d ac Hin).
Qed.

(* ======================================================================== *)
(* Part 3                                                                   *)
(* ======================================================================== *)

From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaValueSpec FlambdaSemanticsSpec FlambdaClosuresSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaBindingTime FlambdaTypingEnv
  FlambdaTypingEnvSpec FlambdaTypingEnvKindedSpec FlambdaMeetSpec
  FlambdaSimplifySwitchProofs.
From SimplifyPortAgainstModel Require Import FlambdaModelExitsSpec
  FlambdaModelSwitchArmSpec FlambdaModelSwitchArmProofs
  SimplifyTypingEnvContractsSpec SimplifySwitchSpec.

Lemma alias_tags_nil (k : flambda_kind) (s : simple) :
  tag_names (alias_type_of k s) = [].
Proof. destruct k as [| [] | |]; reflexivity. Qed.

Lemma no_tag_names_tags (valuation : env) (t : flambda_type) :
  tag_names t = [] -> type_tags_of_blocks valuation t.
Proof. intros E x w Hin. rewrite E in Hin. destruct Hin. Qed.

Lemma mem_normal_none_var (tenv : Typing_env.t) (x : variable) :
  Typing_env.mem (Some Name_mode.normal) tenv (Name_var x) = true ->
  Typing_env.mem None tenv (Name_var x) = true.
Proof.
  unfold Typing_env.mem.
  match goal with
  | |- (match ?l with _ => _ end) = true -> _ =>
    destruct l as [[ty bt] | ]; [reflexivity | discriminate]
  end.
Qed.

(* THE MEET OF ONE ARM, read through the fields of the group
   [environments]: bottom, the arm is not taken; an environment, it is
   where a run of the arm starts, and the same simples may occur in
   terms. *)
Lemma arm_meet (R : readings)
    (name_of : SimplifyPort.decl.Name.t -> option name)
    (subkind_of :
       SimplifyPort.decl.Flambda_kind.With_subkind.t ->
       option (flambda_kind * param_subkind))
    (good : Typing_env.t -> static_env -> env -> Prop) :
  environments R name_of subkind_of ->
  good_meet_valued good -> good_kept_by_meets good ->
  forall (te : T.Typing_env.t) (ty sty : T.t) (tenv : Typing_env.t)
    (s_m c_m : simple) (ty_m : flambda_type) (d : Z),
    env_reads R te tenv ->
    typing_env_fits tenv ->
    no_extensions tenv ->
    Typing_env.mem_simple (Some Name_mode.normal) tenv s_m = true ->
    simple_of_kind tenv s_m (Naked_number Kind_naked_immediate) ->
    Typing_env.type_simple_in_term_exn tenv (Some Name_mode.normal) s_m
    = Some (Some (ty_m, c_m)) ->
    type_reads R ty ty_m ->
    type_reads R sty (this_naked_immediate d) ->
    if_returns (T.meet te ty sty)
      (fun r =>
         match r with
         | SimplifyPort.decl.Or_bottom.Bottom =>
           arm_not_taken good tenv s_m d
         | SimplifyPort.decl.Or_bottom.Ok (_, env_d) =>
           exists tenv_d : Typing_env.t,
             env_reads R env_d tenv_d
             /\ arm_starts good good tenv s_m d tenv_d
             /\ (forall s : simple,
                   Typing_env.mem_simple (Some Name_mode.normal) tenv_d s
                   = Typing_env.mem_simple (Some Name_mode.normal) tenv s)
             /\ typing_env_fits tenv_d
         end).
Proof.
  intros E Hval Hkeep te ty sty tenv s_m c_m ty_m d Hte Hfits Hnoext Hmem
    Hkind Htsit Hty Hsty.
  assert (Hasked : meet_asked R te ty sty tenv ty_m (this_naked_immediate d)).
  { refine (conj Hte (conj Hty (conj Hsty _))).
    exact (switch_arm_meet_inputs tenv s_m c_m ty_m d Hfits Hmem Hkind
             Htsit). }
  destruct (type_simple_in_term_exn_answer tenv _ s_m c_m ty_m Htsit)
    as (k & nm & mm & _ & Ety & _).
  assert (Htags : forall valuation : env,
            type_tags_of_blocks valuation ty_m
            /\ type_tags_of_blocks valuation (this_naked_immediate d)).
  { intros valuation. split; apply no_tag_names_tags;
      [rewrite Ety; apply alias_tags_nil | reflexivity]. }
  pose proof (if_returns_conj _ _ _
                (meet_answer_reads R name_of subkind_of E _ _ _ _ _ _ Hasked)
                (if_returns_conj _ _ _
                   (meet_ok R name_of subkind_of E _ _ _ _ _ _ Hasked)
                   (if_returns_conj _ _ _
                      (meet_bottom R name_of subkind_of E _ _ _ _ _ _ Hasked)
                      (if_returns_conj _ _ _
                         (meet_terms R name_of subkind_of E _ _ _ _ _ _
                            Hasked)
                         (meet_kept R name_of subkind_of E _ _ _ _ _ _
                            Hasked)))))
    as Hall.
  assert (Heq1 : equation_names_with_kinds ty_m = [])
    by (rewrite Ety; destruct k as [| [] | |]; reflexivity).
  assert (Heq2 : equation_names_with_kinds (this_naked_immediate d) = [])
    by reflexivity.
  assert (Hone : one_constant ty_m \/ one_constant (this_naked_immediate d))
    by (right; eexists; reflexivity).
  eapply if_returns_weaken; [exact Hall | ].
  intros r (Hreads & Hok & Hbot & Hterms & Hkept).
  destruct r as [[ty' env_d] | ].
  - destruct (Hreads ty' env_d eq_refl) as ((t & Ht) & (tenv' & Henv')).
    pose proof (Hterms ty' env_d tenv' t eq_refl Henv' Ht) as Hmem'.
    destruct (Hkept ty' env_d tenv' t eq_refl Henv' Ht Hnoext Heq1 Heq2 Hone)
      as (Hkenv & _ & _).
    exists tenv'. split; [exact Henv' | ].
    split; [ | split; [exact Hmem' | exact (proj1 Hkenv)]].
    intros statics vars valuation Hstart Heval.
    pose proof Hstart as (Hb & Hsat & Hag & Hg).
    destruct (Hval _ _ _ Hg) as (Hv & Htb).
    destruct (switch_arm_value good tenv s_m c_m ty_m statics vars valuation
                d Hmem Htsit Hstart Heval) as (H1 & H2).
    destruct (Hok ty' env_d tenv' t eq_refl Henv' Ht statics valuation _
                (conj Hv (conj Hsat (conj Htb (Htags valuation)))) H1 H2)
      as (valuation' & Hext & Hsat' & _ & Htb' & _).
    assert (Hscope : forall x : variable,
              in_scope_in_terms tenv' x -> in_scope_in_terms tenv x).
    { intros x Hx. unfold in_scope_in_terms in *.
      specialize (Hmem' (Var x)). unfold Typing_env.mem_simple in Hmem'.
      rewrite <- Hmem'. exact Hx. }
    exists valuation'.
    split; [intros x Hx; exact (Hb x (Hscope x Hx)) | ].
    split; [exact Hsat' | ].
    split.
    + intros x Hx. pose proof (Hscope x Hx) as Hx0.
      rewrite (Hext x (mem_normal_none_var tenv x Hx0)).
      exact (Hag x Hx0).
    + exact (Hkeep tenv tenv' statics valuation valuation' Hkenv Hmem' Hext
               Hsat' Htb' Hg).
  - intros statics vars valuation Hstart Heval.
    pose proof Hstart as (Hb & Hsat & Hag & Hg).
    destruct (Hval _ _ _ Hg) as (Hv & Htb).
    destruct (switch_arm_value good tenv s_m c_m ty_m statics vars valuation
                d Hmem Htsit Hstart Heval) as (H1 & H2).
    exact (Hbot eq_refl statics valuation _
             (conj Hv (conj Hsat (conj Htb (Htags valuation))))
             (conj H1 H2)).
Qed.

(* ======================================================================== *)
(* Part 4                                                                   *)
(* ======================================================================== *)

From SimplifyPortAgainstModel Require Import SimplifyApplyContProofs
  FlambdaModelExitsProofs.

(* The fold of a list of bindings: what holds of the start and is kept by
   each call holds of what is returned. *)
Lemma fold_bindings_inv {K A B : Type} (f : K -> A -> B -> M B)
    (inv : list (K * A) -> B -> Prop) (l : list (K * A)) :
  (forall (seen : list (K * A)) (e : K * A) (rest : list (K * A)) (b : B),
     l = seen ++ e :: rest -> inv seen b ->
     if_returns (f (fst e) (snd e) b) (inv (seen ++ [e]))) ->
  forall b : B, inv [] b -> if_returns (fold_bindings f l b) (inv l).
Proof.
  intros Hstep b Hb.
  assert (H : forall (rest seen : list (K * A)) (b : B),
             l = seen ++ rest -> inv seen b ->
             if_returns (fold_bindings f rest b) (inv l)).
  { induction rest as [ | [i a] rest IH]; intros seen b0 El Hinv;
      cbn [fold_bindings].
    - m_ret. rewrite app_nil_r in El. rewrite El. exact Hinv.
    - eapply if_returns_bind;
        [exact (Hstep seen (i, a) rest b0 El Hinv) | ].
      intros b' Hb'. apply (IH (seen ++ [(i, a)]) b'); [ | exact Hb'].
      rewrite El, <- app_assoc. reflexivity. }
  exact (H l [] b eq_refl Hb).
Qed.

(* What the function of [filter_map] answers of an arm: none where the
   arm is not taken; the arm and an environment where a run of it
   starts, under which the same simples may occur in terms, which fits
   and of which the run asks what the arm's [Apply_cont] needs. *)
Definition arm_kept (R : readings) (X : expr_readings) (S : switch_readings)
    (good : good_type) (tenv : Typing_env.t) (s_m : simple) (dacc0 : DA.t)
    (metadata_of : SimplifyPort.decl.Continuation.t -> handler_metadata)
    (i : SimplifyPort.decl.Target_ocaml_int.t)
    (a : SimplifyPort.decl.Switch_arm.t)
    (o : option (SimplifyPort.decl.Switch_arm.t * T.Typing_env.t)) : Prop :=
  match o with
  | None => arm_not_taken good tenv s_m (ti_value S i)
  | Some p =>
    fst p = a
    /\ exists tenv_d : Typing_env.t,
         env_reads R (snd p) tenv_d
         /\ arm_starts good good tenv s_m (ti_value S i) tenv_d
         /\ (forall s : simple,
               Typing_env.mem_simple (Some Name_mode.normal) tenv_d s
               = Typing_env.mem_simple (Some Name_mode.normal) tenv s)
         /\ typing_env_fits tenv_d
         /\ arm_answer_ok R X S dacc0 metadata_of a (snd p)
  end.

(* An arm of the model that is not the one kept is not taken. *)
Lemma others_not_taken (R : readings) (X : expr_readings)
    (S : switch_readings) (good : good_type) (tenv : Typing_env.t)
    (s_m : simple) (dacc0 : DA.t)
    (metadata_of : SimplifyPort.decl.Continuation.t -> handler_metadata)
    (l : list (SimplifyPort.decl.Target_ocaml_int.t
               * SimplifyPort.decl.Switch_arm.t))
    (arms_m : list (Z * apply_cont)) (i : SimplifyPort.decl.Target_ocaml_int.t)
    (b : SimplifyPort.decl.Switch_arm.t * T.Typing_env.t) :
  arms_read R X S l arms_m ->
  filtered_as (arm_kept R X S good tenv s_m dacc0 metadata_of) l [(i, b)] ->
  forall (d : Z) (ac : apply_cont),
    find_arm d arms_m = Some ac -> d <> ti_value S i ->
    arm_not_taken good tenv s_m d.
Proof.
  intros Harms Hf d ac Hfind Hne.
  destruct (arms_read_from R X S l arms_m Harms d ac
              (FlambdaSemanticsProofs.find_arm_in d arms_m ac Hfind))
    as (i' & a' & Hin & Hi & _).
  destruct (filtered_in _ l _ Hf i' a' Hin) as [H | (b' & Hb' & _)].
  - rewrite <- Hi. exact H.
  - destruct Hb' as [E | []]. injection E as E1 _.
    rewrite E1, Hi in Hne. destruct (Hne eq_refl).
Qed.

(* An arm of the data and the arm of the model that it is. *)
Definition arm_kept_data (S : switch_readings) (good : good_type)
    (tenv : Typing_env.t) (s_m : simple) (arms_m : list (Z * apply_cont))
    (e : SimplifyPort.decl.Target_ocaml_int.t
         * (SimplifyPort.decl.Switch_arm.t * T.Typing_env.t))
    (kb : Z * apply_cont * Typing_env.t) : Prop :=
  fst (fst kb) = ti_value S (fst e)
  /\ find_arm (fst (fst kb)) arms_m = Some (snd (fst kb))
  /\ arm_starts good good tenv s_m (fst (fst kb)) (snd kb).

(* What holds after the arms [seen]: the data of each read as an arm
   kept; the numbers are theirs; the arities are the first ones; and
   the uses are the old ones and new ones by which the exits of each
   arm kept are shown. *)
Definition switch_inv (R : readings) (X : expr_readings)
    (S : switch_readings) (good : good_type) (tenv : Typing_env.t)
    (s_m : simple) (arms_m : list (Z * apply_cont))
    (old : SimplifyPort.decl.Continuation.t ->
           list (Typing_env.t * list simple))
    (metadata_of : SimplifyPort.decl.Continuation.t -> handler_metadata)
    (dacc0 : DA.t)
    (seen : list (SimplifyPort.decl.Target_ocaml_int.t
                  * (SimplifyPort.decl.Switch_arm.t * T.Typing_env.t)))
    (p : SimplifyPort.decl.Target_ocaml_int.Map.t
           SimplifyPort.decl.Simplified_expr.arms_tuple * DA.t) : Prop :=
  exists (kept : list (Z * apply_cont * Typing_env.t))
    (newf : SimplifyPort.decl.Continuation.t ->
            list (Typing_env.t * list simple)),
    Forall2
      (fun b kb => data_arm_reads R X S b (fst (fst kb)) (snd (fst kb))
                     (snd kb))
      (ti_bindings S _ (fst p)) kept
    /\ Forall2 (arm_kept_data S good tenv s_m arms_m) seen kept
    /\ map fst (ti_bindings S _ (fst p)) = map fst seen
    /\ arities X (snd p) = arities X dacc0
    /\ (exists (cue : SimplifyPort.decl.Continuation_uses_env.t)
         (fa : SimplifyPort.decl.Flow.Acc.t),
         da_text X (snd p)
         = SimplifyPort.env.Downwards_acc.update_flow_acc
             (SimplifyPort.env.Downwards_acc.update_continuation_uses_env
                (da_text X dacc0) cue)
             fa)
    /\ forall k : SimplifyPort.decl.Continuation.t,
         uses_read R X (snd p) k (newf k ++ old k)
         /\ forall kb, In kb kept ->
              exits_shown good (snd kb) (Apply_cont (snd (fst kb)))
                (cont_of X k) (metadata_of k) (newf k).

(* ======================================================================== *)
(* Part 5                                                                   *)
(* ======================================================================== *)

(* ONE ARM OF THE FOLD: [simplify_arm] on an arm kept keeps
   [switch_inv]. *)
Lemma simplify_arm_step (R : readings) (X : expr_readings)
    (S : switch_readings) (good : good_type) (tenv : Typing_env.t)
    (s_m : simple) (arms_m : list (Z * apply_cont))
    (old : SimplifyPort.decl.Continuation.t ->
           list (Typing_env.t * list simple))
    (metadata_of : SimplifyPort.decl.Continuation.t -> handler_metadata)
    (dacc0 : DA.t)
    (l : list (SimplifyPort.decl.Target_ocaml_int.t
               * SimplifyPort.decl.Switch_arm.t))
    (l' : list (SimplifyPort.decl.Target_ocaml_int.t
                * (SimplifyPort.decl.Switch_arm.t * T.Typing_env.t))) :
  forall name_of : SimplifyPort.decl.Name.t -> option name,
  texts X -> cmaps X -> apply_conts X -> accumulator R -> simples R ->
  library -> switches R X S -> environments R name_of (subkind_of X) ->
  good_meet_valued good -> good_kept_by_meets good ->
  arms_read R X S l arms_m ->
  StronglySorted
    (fun b1 b2 => (ti_value S (fst b1) < ti_value S (fst b2))%Z) l ->
  filtered_as (arm_kept R X S good tenv s_m dacc0 metadata_of) l l' ->
  StronglySorted
    (fun b1 b2 => (ti_value S (fst b1) < ti_value S (fst b2))%Z) l' ->
  (forall (d : Z) (ac_m : apply_cont),
     In (d, ac_m) arms_m ->
     Forall
       (fun arg_m =>
          Typing_env.mem_simple (Some Name_mode.normal) tenv arg_m = true)
       (ac_args ac_m)) ->
  (forall arm,
     In arm l ->
     arity_recorded_as X dacc0 (arm_continuation X S (snd arm))
       (metadata_of (arm_continuation X S (snd arm)))) ->
  forall seen e rest p,
    l' = seen ++ e :: rest ->
    switch_inv R X S good tenv s_m arms_m old metadata_of dacc0 seen p ->
    if_returns
      (SimplifyPort.Simplify_switch_expr.simplify_arm (fst e) (snd e) p)
      (switch_inv R X S good tenv s_m arms_m old metadata_of dacc0
         (seen ++ [e])).
Proof.
  intros name_of T C A AC SM L W E Hval Hkept Harms Hsorted Hf Hsorted'
    Hargs Harity seen e rest p Heq
    (kept & newf & Hdata & Hkd & Hkeys & Har & (cue0 & fa0 & Hdt) & Huses).
  destruct e as [i [arm env]]. destruct p as [arms_c dacc_c].
  cbn [fst snd] in *.
  assert (Hin' : In (i, (arm, env)) l')
    by (rewrite Heq; apply in_or_app; right; left; reflexivity).
  destruct (filtered_from _ l l' Hf i (arm, env) Hin')
    as (a & Hin & Ea & tenv_d & Henv & Hstarts & Hmemd & Hfits_d & Hw & Hak
        & Hfmk).
  cbn [fst snd] in Ea, Henv, Hw, Hak, Hfmk. subst a.
  destruct (arms_read_in R X S l arms_m Harms i arm Hin)
    as (ac_m & Hin_m & Hac).
  pose proof (Hak tenv_d ac_m Henv Hac) as Hks.
  pose proof (find_arm_of_in R X S l arms_m Hsorted Harms _ _ Hin_m)
    as Hfind.
  destruct (Harity (i, arm) Hin) as (kinds & Hkinds & Hmk & Hms).
  unfold arm_continuation in Hkinds, Hmk, Hms, Hks.
  cbn [snd] in Hkinds, Hmk, Hms.
  assert (Hmem_d :
            Forall
              (fun arg_m =>
                 Typing_env.mem_simple (Some Name_mode.normal) tenv_d arg_m
                 = true)
              (ac_args ac_m)).
  { eapply Forall_impl; [ | exact (Hargs _ _ Hin_m)].
    intros x Hx. rewrite Hmemd. exact Hx. }
  unfold apply_cont_reads in Hac.
  destruct (ac_parts X (arm_action S arm)) as [[cont args0] trap]
    eqn:Hparts.
  destruct Hac as (Hk & Hargs0 & Htrap).
  cbn [fst snd] in Hkinds, Hmk, Hms, Hks, Hfmk.
  assert (Hkinds_c : arity_recorded X dacc_c cont kinds)
    by exact (arity_recorded_same X dacc0 dacc_c cont kinds Har Hkinds).
  pose proof Hkinds_c as (arity0 & Hfind0 & _).
  unfold SimplifyPort.Simplify_switch_expr.simplify_arm.
  m_pure. m_pure.
  m_with (arm_get_action R X S W arm) as ac Hac0. cbv beta in Hac0.
  subst ac.
  m_any annotations.
  eapply if_returns_bind.
  { eapply if_returns_bind;
      [exact (rat_ret _ _ _ (text_da_denv X T dacc_c)) | ].
    intros d0 Hd0. cbv beta in Hd0. subst d0.
    exact (if_returns_conj _ _ _ (de_with_typing_env_text X T _ env)
             (de_with_typing_env_record X T _ env)). }
  intros denv1 (Hdenv1 & Hdt1).
  eapply if_returns_bind;
    [exact (rat_ret _ _ _ (ac_get_args X A (arm_action S arm))) | ].
  intros a0 Ha0. cbv beta in Ha0. rewrite Hparts in Ha0. cbn in Ha0.
  subst a0.
  m_any use_kind.
  eapply if_returns_bind.
  { eapply if_returns_bind;
      [exact (if_returns_conj _ _ _ (da_with_denv_text R X S W dacc_c denv1)
                (da_with_denv_record R X S W dacc_c denv1)) | ].
    intros dacc_u ((Hcu & Hdu) & Hdut).
    assert (Haccu : accumulator_reads R dacc_u tenv_d).
    { apply (accumulator_reads_of_text R X T). rewrite Hdu, Hdenv1.
      exact Henv. }
    unfold da_denv in Hdu.
    assert (Haru :
              SimplifyPort.env.Continuation_uses_env.continuation_arities
                (cue_of X dacc_u)
              = SimplifyPort.env.Continuation_uses_env.continuation_arities
                  (cue_of X dacc0))
      by (rewrite Hcu; exact Har).
    assert (Hra : run_accumulator X dacc0 dacc_u env).
    { exists denv1, cue0, fa0.
      split; [rewrite Hdt1, Hdt; reflexivity | ].
      split; [ | rewrite Hdut, Hdt; reflexivity].
      unfold arities in Har. rewrite <- Har. unfold cue_of. rewrite Hdt.
      reflexivity. }
    pose proof (Hfmk dacc_u Hra arity0
                  ltac:(rewrite Hcu, Hparts; exact Hfind0))
      as Hsub.
    rewrite Hdu, Hdenv1, Hparts in Hsub. cbn [fst snd] in Hsub.
    exact (if_returns_conj _ _ _
             (simplify_simples_read R X T AC SM dacc_u tenv_d args0 _ _ Haccu
                Hargs0 Hmem_d Hks)
             Hsub). }
  intros [args tys] ((args_m' & Hargs' & Hcan & Htys & Hfk & Hmemc) & Hsub).
  cbn in Hargs', Htys, Hfk, Hsub. cbv beta iota.
  apply (if_returns_bind _ _
           (fun d => denv_typing_env X d = denv_typing_env X denv1)).
  { m_any cold. destruct cold;
      [exact (de_mark_as_cold_text R X S W denv1) | m_ret; reflexivity]. }
  intros denv2 Hdenv2.
  assert (Hte2 : env_reads R (denv_typing_env X denv2) tenv_d)
    by (rewrite Hdenv2, Hdenv1; exact Henv).
  assert (Hw2 :
            if_returns (T.Typing_env.machine_width (denv_typing_env X denv2))
              (fun w =>
                 w = SimplifyPort.decl.Target_system.Machine_width
                       .mk_Sixty_four))
    by (rewrite Hdenv2, Hdenv1; exact Hw).
  rewrite Hmk in Hfk.
  assert (Hmk2 :
            forall arity : SimplifyPort.decl.Flambda_arity.t_Unarized,
              cmap_find X _
                (SimplifyPort.env.Continuation_uses_env.continuation_arities
                   (cue_of X dacc_c)) cont
              = Some arity ->
              if_returns
                (SimplifyPort.decl.Flambda_arity.unarized_components arity)
                (fun kss =>
                   subkind_meets_keep R (denv_typing_env X denv2) tys kss)).
  { intros arity Hfa. rewrite Hfind0 in Hfa. injection Hfa as <-.
    rewrite Hdenv2, Hdenv1. exact Hsub. }
  eapply if_returns_bind.
  { eapply if_returns_bind;
      [exact (rat_ret _ _ _ (ac_get_continuation X A (arm_action S arm))) | ].
    intros k0 Hk0. cbv beta in Hk0. rewrite Hparts in Hk0. cbn in Hk0.
    subst k0.
    exact (if_returns_conj _ _ _
             (da_record_continuation_use R X name_of good T C L E Hval Hkept
                dacc_c cont use_kind denv2 tys tenv_d args_m' kinds Hte2 Hw2
                Hfits_d Htys Hfk Hmemc Hkinds_c Hmk2)
             (if_returns_conj _ _ _
                (da_record_arities X T dacc_c cont use_kind denv2 tys)
                (da_record_record X T dacc_c cont use_kind denv2 tys))). }
  intros [dacc1 id]
    ((Helse & cu' & u & tenv_u & Hhere & Huses1 & Hu & Hchain) & Har1
     & (cue1 & Hd1)).
  cbn [fst snd] in *. cbv beta iota.
  m_any arity.
  m_with (ac_update_args R X S W (arm_action S arm) args) as ac1 Hac1.
  cbv beta in Hac1. rewrite Hparts in Hac1. cbn in Hac1.
  m_any dbg. m_any dbg2.
  m_with (ac_with_debuginfo X A ac1 dbg2) as ac2 Hac2. cbv beta in Hac2.
  eapply if_returns_bind.
  { m_any c. m_any f.
    exact (if_returns_conj _ _ _ (da_map_flow_acc_cue X T dacc1 f)
             (da_map_flow_acc_record X T dacc1 f)). }
  intros dacc2 (Hcue2 & (fa2 & Hd2)).
  assert (Hlast :
            forall b,
              In b (ti_bindings S _ arms_c) ->
              (ti_value S (fst b) < ti_value S i)%Z).
  { intros b Hb.
    assert (Hfb : In (fst b) (map fst seen))
      by (rewrite <- Hkeys; apply in_map; exact Hb).
    apply in_map_iff in Hfb as (x & Ex & Hx).
    rewrite Heq in Hsorted'.
    pose proof (sorted_before _ seen (i, (arm, env)) rest Hsorted' x Hx)
      as Hlt.
    cbn [fst] in Hlt. rewrite <- Ex. exact Hlt. }
  m_with (ti_add_last R X S W _ i
            (SimplifyPort.decl.Simplified_expr.Arms_tuple ac2 annotations id
               arity env)
            arms_c Hlast)
    as arms2 Harms2.
  cbv beta in Harms2. m_ret.
  assert (Hcuses2 : cuses X dacc2 = cuses X dacc1)
    by (unfold cuses; rewrite Hcue2; reflexivity).
  assert (Helse2 : forall k', k' <> cont ->
            cmap_find X _ (cuses X dacc2) k'
            = cmap_find X _ (cuses X dacc_c) k')
    by (intros k' Hk'; rewrite Hcuses2; exact (Helse k' Hk')).
  assert (Hhere2 : cmap_find X _ (cuses X dacc2) cont = Some cu')
    by (rewrite Hcuses2; exact Hhere).
  pose (newf' := fun k =>
                   if cont_eq_dec X C k cont
                   then (tenv_u, args_m') :: newf k
                   else newf k).
  exists (kept ++ [(ti_value S i, ac_m, tenv_d)]), newf'.
  cbn [fst snd].
  split.
  { rewrite Harms2. apply Forall2_app; [exact Hdata | ].
    constructor; [ | constructor].
    unfold data_arm_reads. cbn [fst snd].
    split; [reflexivity | split; [exact Henv | ]].
    exists (Apply_cont_expr (ac_continuation ac_m) args_m'
              (ac_trap_action ac_m)).
    split; [ | split; [reflexivity | split; [reflexivity | exact Hcan]]].
    unfold apply_cont_reads. rewrite Hac2, Hac1. cbn.
    split; [exact Hk | split; [exact Hargs' | exact Htrap]]. }
  split.
  { apply Forall2_app; [exact Hkd | ]. constructor; [ | constructor].
    unfold arm_kept_data. cbn [fst snd].
    split; [reflexivity | split; [exact Hfind | exact Hstarts]]. }
  split.
  { rewrite Harms2, !map_app, Hkeys. reflexivity. }
  split.
  { unfold arities. rewrite Hcue2. exact (eq_trans Har1 Har). }
  split.
  { exists cue1, fa2. rewrite Hd2, Hd1, Hdt. reflexivity. }
  intros k.
  destruct (uses_after R X C dacc_c dacc2 cont cu' u (tenv_u, args_m')
              (fun k => newf k ++ old k) Helse2 Hhere2 Huses1 Hu
              (fun k => proj1 (Huses k)) k)
    as (new' & Hnew' & Hne & Heq').
  unfold newf'. destruct (cont_eq_dec X C k cont) as [-> | Hkne].
  - rewrite (Heq' eq_refl) in Hnew'. split; [exact Hnew' | ].
    intros kb Hkb. apply in_app_or in Hkb as [Hkb | [Ekb | []]].
    + apply (exits_shown_included good _ _ _ _ (newf cont));
        [intros use Hu0; right; exact Hu0 | ].
      exact (proj2 (Huses cont) kb Hkb).
    + subst kb. cbn [fst snd].
      apply (exits_shown_included good _ _ _ _ [(tenv_u, args_m')]);
        [intros use [<- | []]; left; reflexivity | ].
      rewrite Hk.
      exact (apply_cont_recorded_use_shown good tenv_d tenv_u ac_m args_m'
               kinds _ Hcan Hchain Hmk Hms).
  - rewrite (Hne Hkne) in Hnew'. split; [exact Hnew' | ].
    intros kb Hkb. apply in_app_or in Hkb as [Hkb | [Ekb | []]].
    + exact (proj2 (Huses k) kb Hkb).
    + subst kb. cbn [fst snd].
      apply (exits_shown_included good _ _ _ _ []); [intros use [] | ].
      apply apply_cont_exits_shown_other. rewrite <- Hk.
      intros E'. apply Hkne. exact (cont_of_injective X C _ _ E').
Qed.

(* ======================================================================== *)
(* Part 6                                                                   *)
(* ======================================================================== *)

From SimplifyPortAgainstModel Require Import SimplifySimpleProofs.

Theorem simplify_switch_down : simplify_switch_down_statement.
Proof.
  intros R X S T C A SI AC SM L W name_of E good Hval Hkept Q dacc sw s_m
    arms_m tenv old metadata_of down_to_up Hacc Hfits Hnoext Hsw Hmem Hkind
    Hargs Hold Harity Hrun Hdown.
  unfold switch_reads in Hsw.
  destruct (switch_parts S sw) as [scr arms_map] eqn:Hparts.
  destruct Hsw as (Hscr & Harms).
  cbn [snd] in Harity.
  pose proof (ti_sorted R X S W _ arms_map) as Hsorted.
  unfold SimplifyPort.Simplify_switch_expr.simplify_switch.
  m_with (sw_get_scrutinee R X S W sw) as scr0 Hscr0. cbv beta in Hscr0.
  rewrite Hparts in Hscr0. cbn in Hscr0. subst scr0.
  unfold arms_run_ok in Hrun. rewrite Hparts in Hrun. cbn [fst snd] in Hrun.
  eapply if_returns_bind.
  { exact (if_returns_conj _ _ _
             (rat_if_returns _ _ _ _
                (text_simplify_simple R X S W dacc scr
                   SimplifyPort.decl.Name_mode.normal)
                (simplify_simple_right R AC SM dacc scr
                   SimplifyPort.decl.Name_mode.normal tenv s_m Hacc Hscr
                   (mem_normal_mem_none tenv s_m Hmem)))
             Hrun). }
  intros [sty scr'] ((ty_m & c_m & Hsty & Hscr' & Htsit & Hnorm) & Hrun1).
  cbn [fst snd] in *.
  destruct (Hnorm eq_refl Hmem) as (_ & Hcan).
  rewrite (normal_is_normal R SM) in Htsit. cbn [name_mode_of] in Htsit.
  cbv beta iota zeta.
  m_with (if_returns_conj _ _ _ (typing_env_of_accumulator R AC dacc tenv Hacc)
            Hrun1)
    as te (Hte & Hrun2).
  repeat m_assoc.
  m_with (sw_get_arms R X S W sw) as am Ham. cbv beta in Ham.
  rewrite Hparts in Ham. cbn in Ham. subst am.
  eapply if_returns_bind.
  { apply (ti_filter_map R X S W _ _ _ arms_map
             (arm_kept R X S good tenv s_m dacc metadata_of)).
    intros i a Hin.
    m_with (if_returns_conj _ _ _ (type_this_naked_immediate R X S W i)
              (Hrun2 (i, a) Hin))
      as shape (Hshape & Hrun3).
    eapply if_returns_bind;
      [exact (if_returns_conj _ _ _
                (arm_meet R name_of (subkind_of X) good E Hval Hkept te sty
                   shape tenv s_m c_m ty_m (ti_value S i) Hte Hfits Hnoext
                   Hmem Hkind Htsit Hsty Hshape)
                Hrun3) | ].
    intros r (Hr & Hr3). destruct r as [[mty env] | ]; m_ret; cbn.
    - split; [reflexivity | ].
      destruct Hr as (tenv_d & Henv & Hst & Hmd & Hfd).
      exists tenv_d. cbn [snd] in Hr3. auto.
    - exact Hr. }
  intros arms' Hfilt. cbv beta in Hfilt.
  m_with (ti_get_singleton R X S W _ arms') as g Hg.
  destruct g as [[i [arm env]] | ]; cbv beta iota in Hg.
  - (* ONE ARM LEFT: the [Apply_cont] of that arm. *)
    rewrite Hg in Hfilt.
    destruct (filtered_from _ _ _ Hfilt i (arm, env) (or_introl eq_refl))
      as (a & Hin & Ea & tenv_d & Henv & Hstarts & Hmemd & Hfits_d & Hw & Hak
          & Hfmk).
    cbn [fst snd] in Ea, Henv, Hw, Hak, Hfmk. subst a.
    destruct (arms_read_in R X S _ _ Harms i arm Hin)
      as (ac_m & Hin_m & Hac).
    pose proof (find_arm_of_in R X S _ _ Hsorted Harms _ _ Hin_m) as Hfind.
    pose proof (others_not_taken R X S good tenv s_m dacc metadata_of _ arms_m
                  i (arm, env) Harms Hfilt) as Hothers.
    eapply if_returns_bind.
    { eapply if_returns_bind;
        [exact (rat_ret _ _ _ (text_da_denv X T dacc)) | ].
      intros d0 Hd0. cbv beta in Hd0. subst d0.
      exact (if_returns_conj _ _ _ (de_with_typing_env_text X T _ env)
               (de_with_typing_env_record X T _ env)). }
    intros denv1 (Hdenv1 & Hdt1).
    eapply if_returns_bind;
      [exact (if_returns_conj _ _ _ (da_with_denv_text R X S W dacc denv1)
                (da_with_denv_record R X S W dacc denv1)) | ].
    intros dacc1 ((Hcue1 & Hdd1) & Hd1t).
    m_with (arm_get_action R X S W arm) as ac0 Hac0. cbv beta in Hac0.
    subst ac0.
    refine (rat_if_returns _ (fun p => p) _ Q
              (text_simplify_apply_cont R X S W dacc1 _ _) _).
    apply (simplify_apply_cont_down R X name_of T C A SI AC SM L E good Hval
             Hkept Q dacc1 (arm_action S arm) ac_m tenv_d old metadata_of).
    + apply (accumulator_reads_of_text R X T). rewrite Hdd1, Hdenv1.
      exact Henv.
    + unfold use_width_is_64.
      change (SimplifyPort.env.Downwards_acc.denv (da_text X dacc1))
        with (da_denv X dacc1).
      rewrite Hdd1, Hdenv1. exact Hw.
    + exact Hfits_d.
    + exact Hac.
    + eapply Forall_impl; [ | exact (Hargs _ _ Hin_m)].
      intros x Hx. rewrite Hmemd. exact Hx.
    + intros k. exact (uses_read_same R X dacc dacc1 k (old k) Hcue1
                         (Hold k)).
    + destruct (Harity (i, arm) Hin) as (kinds & Hkinds & Hmk & Hms).
      exists kinds.
      split; [ | split; [exact Hmk | exact Hms]].
      apply (arity_recorded_same X dacc dacc1); [ | exact Hkinds].
      unfold arities. rewrite Hcue1. reflexivity.
    + exact (Hak tenv_d ac_m Henv Hac).
    + apply Hfmk.
      exists denv1,
        (SimplifyPort.env.Downwards_acc.continuation_uses_env
           (da_text X dacc)),
        (SimplifyPort.env.Downwards_acc.flow_acc (da_text X dacc)).
      split; [exact Hdt1 | split; [reflexivity | ]].
      rewrite Hd1t. destruct (da_text X dacc); reflexivity.
    + intros dacc' se Huses Hdata. cbv beta.
      m_with (se_notify_removed R X S W
                SimplifyPort.decl.Removed_operations.branch se)
        as se2 Hse2.
      apply Hdown.
      * intros k. destruct (Huses k) as (new & Hnew & Hex).
        exists new. split; [exact Hnew | ].
        apply switch_exits_shown. intros d' ac' Hfind'.
        destruct (Z.eq_dec d' (ti_value S i)) as [-> | Hne].
        -- right. rewrite Hfind in Hfind'. injection Hfind' as <-.
           exists tenv_d, new.
           split; [exact Hstarts | split; [exact Hex | auto]].
        -- left. exact (Hothers d' ac' Hfind' Hne).
      * right. exists (ti_value S i), ac_m, tenv_d.
        split; [exact Hfind | split; [exact Hstarts | split]].
        -- intros d' ac' Hfind' Hne. exact (Hothers d' ac' Hfind' Hne).
        -- destruct Hdata as (ac' & args & id & Hsimp & Hdesc).
           exists ac', args, id. split; [ | exact Hdesc].
           destruct Hsimp as (sac & removed & is_cold & Hp & Hsac).
           cbv beta in Hse2. rewrite Hp in Hse2. cbv beta iota in Hse2.
           destruct Hse2 as (removed' & Hp2).
           exists sac, removed', is_cold. exact (conj Hp2 Hsac).
  - (* SEVERAL ARMS, OR NONE: the fold of [simplify_arm]. *)
    pose proof (filtered_sorted _ (fun i j => (ti_value S i < ti_value S j)%Z)
                  _ _ Hfilt Hsorted) as Hsorted'.
    eapply if_returns_bind.
    { eapply if_returns_as_run; [intros n s; apply (ti_fold R X S W) | ].
      apply (fold_bindings_inv _
               (switch_inv R X S good tenv s_m arms_m old metadata_of dacc)).
      - intros seen e rest p Heq Hinv.
        exact (simplify_arm_step R X S good tenv s_m arms_m old metadata_of
                 dacc _ _ name_of T C A AC SM L W E Hval Hkept Harms Hsorted
                 Hfilt Hsorted' Hargs Harity seen e rest p Heq Hinv).
      - exists [], (fun _ => []). cbn [fst snd]. rewrite (ti_empty R X S W).
        split; [constructor | split; [constructor | split; [reflexivity | ]]].
        split; [reflexivity | ].
        split.
        { exists (SimplifyPort.env.Downwards_acc.continuation_uses_env
                    (da_text X dacc)),
            (SimplifyPort.env.Downwards_acc.flow_acc (da_text X dacc)).
          destruct (da_text X dacc); reflexivity. }
        intros k. split; [exact (Hold k) | ].
        intros kb []. }
    intros [arms_f dacc_f]
      (kept & newf & Hdata & Hkd & Hkeys & _ & _ & Huses_f).
    cbn [fst snd] in *. cbv beta iota.
    apply (if_returns_bind _ _ (fun d => cue_of X d = cue_of X dacc_f)).
    { m_any c.
      match goal with |- if_returns (if ?b then _ else _) _ => destruct b end;
        [m_ret; reflexivity | ].
      m_any fn. m_any f3. exact (da_map_flow_acc_cue X T dacc_f f3). }
    intros dacc3 Hcue3.
    m_any condition_dbg.
    apply (if_returns_bind _ _ (fun d => cue_of X d = cue_of X dacc3)).
    { m_any r.
      destruct r as [ | | | | | | | | | | | | kc cost];
        try (m_ret; reflexivity).
      m_with (da_decrease_cue R X S W dacc3 cost) as d1 H1.
      eapply if_returns_bind.
      { m_any lift. exact (da_with_are_lifting_conts_cue R X S W d1 lift). }
      intros d2 H2.
      m_with (da_add_continuation_to_specialize_cue R X S W d2 kc) as d3 H3.
      m_ret. rewrite H3, H2. exact H1. }
    intros dacc4 Hcue4.
    m_any shareable.
    m_with (typing_env_of_accumulator R AC dacc tenv Hacc) as te0 Hte0.
    m_any cse.
    m_with (se_simplified_switch R X S W arms_f condition_dbg scr' sty
              shareable te0 cse)
      as se Hse.
    assert (Hcue_f : cue_of X dacc4 = cue_of X dacc_f)
      by (rewrite Hcue4; exact Hcue3).
    assert (Hkept_of :
              forall (d : Z) (ac : apply_cont),
                find_arm d arms_m = Some ac ->
                arm_not_taken good tenv s_m d
                \/ exists tenv_d : Typing_env.t,
                     In (d, ac, tenv_d) kept
                     /\ arm_starts good good tenv s_m d tenv_d).
    { intros d ac Hfind'.
      destruct (arms_read_from R X S _ _ Harms d ac
                  (FlambdaSemanticsProofs.find_arm_in d arms_m ac Hfind'))
        as (i' & a' & Hin' & Hi' & _).
      destruct (filtered_in _ _ _ Hfilt i' a' Hin')
        as [Hnone | (b & Hinb & _)].
      - left. rewrite <- Hi'. exact Hnone.
      - right.
        destruct (Forall2_in_l _ _ _ Hkd (i', b) Hinb)
          as ([[d0 ac0] tenv0] & Hinkb & Hd0 & Hfind0 & Hstarts0).
        cbn [fst snd] in Hd0, Hfind0, Hstarts0. subst d0.
        rewrite Hi' in Hfind0, Hstarts0. rewrite Hfind' in Hfind0.
        injection Hfind0 as <-. rewrite Hi' in Hinkb.
        exists tenv0. split; [exact Hinkb | exact Hstarts0]. }
    apply Hdown.
    + intros k. exists (newf k).
      split; [exact (uses_read_same R X dacc_f dacc4 k _ Hcue_f
                       (proj1 (Huses_f k))) | ].
      apply switch_exits_shown. intros d ac Hfind'.
      destruct (Hkept_of d ac Hfind') as [Hnot | (tenv_d & Hinkb & Hst)];
        [left; exact Hnot | right].
      exists tenv_d, (newf k).
      split; [exact Hst | split; [ | auto]].
      exact (proj2 (Huses_f k) _ Hinkb).
    + left. eexists. exists c_m, kept.
      split; [exact Hse | ].
      split.
      { unfold switch_data_reads. cbn.
        split; [exact Hscr' | split; [exact Hte0 | ]].
        eapply Forall2_impl; [ | exact Hdata].
        intros b [[d ac] tenv_d] H. exact H. }
      split; [exact Hcan | ].
      split.
      * intros d ac tenv_d Hin.
        destruct (Forall2_in_r _ _ _ Hkd _ Hin)
          as (e & _ & Hd & Hfind0 & Hstarts0).
        cbn [fst snd] in Hd, Hfind0, Hstarts0.
        split; [exact Hfind0 | exact Hstarts0].
      * intros d ac Hfind' Hnot.
        destruct (Hkept_of d ac Hfind') as [H | (tenv_d & Hinkb & _)];
          [exact H | ].
        destruct (Hnot ac tenv_d Hinkb).
Qed.
