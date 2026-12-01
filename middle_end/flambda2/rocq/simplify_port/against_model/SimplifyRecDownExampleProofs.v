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



(* THE PROOFS of the statements of SimplifyRecDownExampleSpec.v.

   The way down keeps the uses: by induction on the fuel, the way
   down and a Let together, by cases on the term; the loop of a
   recursive Let_cont by the lemma of the loop. The loop: by
   induction on its fuel; at a turn the handler taken is the one that
   the group answers for its continuation, because the test of the
   loop reads a handler by its continuation only; at the end the
   test of the loop answered none for each handler of the group. The
   environment of a handler: [handler_env] of the model computes to
   it, and the two lemmas of the model about [handler_env] give the
   rest. The entries: the rule of the model
   (FlambdaModelEntriesProofs.entries_admit_shown).

   This file follows no file of the compiler. *)

From Stdlib Require Import ZArith String List Lia.
Require SimplifyPort.Port_monad.
From SimplifyPortAgainstModel Require Import SimplifyMachineSpec
  SimplifyExprInductionSpec SimplifyExprCorrectExampleSpec
  SimplifyExprCorrectExampleProofs.
(* The names of the model, last. *)
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaMapSpec FlambdaValueSpec FlambdaHeapSpec FlambdaSemanticsSpec
  FlambdaExitWorldSpec FlambdaBindersSpec FlambdaRangeSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaBindingTime FlambdaTypingEnv
  FlambdaTypingEnvSpec FlambdaTypingEnvInvariantSpec
  FlambdaSimplifyHandlersSpec.
From OxCamlFlambda2Types Require FlambdaSimplifyCodeEnvSpec
  FlambdaSimplifyClosuresUnionProofs.
From SimplifyPortAgainstModel Require Import FlambdaModelExitsSpec
  FlambdaModelJoinExitsSpec FlambdaModelEntriesSpec.
From SimplifyPortAgainstModel Require FlambdaModelJoinExitsProofs
  FlambdaModelEntriesProofs.
From SimplifyPortAgainstModel Require Import SimplifyRecDownExampleSpec.
Import ListNotations.

#[local] Abbreviation fuel := Port_monad.fuel.
#[local] Abbreviation Out := Port_monad.Out.
#[local] Abbreviation More := Port_monad.More.
#[local] Abbreviation simplifier :=
  (ix_dacc -> ix_expr -> ix_d2u -> ix_comp (ix_simplified * ix_dacc)).

(* ======================================================================== *)
(* 1. The uses grow                                                         *)
(* ======================================================================== *)

Lemma rx_grows_refl (d : ix_dacc) : rx_grows d d.
Proof. unfold rx_grows. exists []. reflexivity. Qed.

Lemma rx_grows_trans (d1 d2 d3 : ix_dacc) :
  rx_grows d1 d2 -> rx_grows d2 d3 -> rx_grows d1 d3.
Proof.
  unfold rx_grows. intros [n1 H1] [n2 H2]. exists (n2 ++ n1).
  rewrite H2, H1. apply app_assoc.
Qed.

(* An accumulator with another environment has the same uses. *)
Lemma rx_grows_from_with_tenv (t : IXE.t) (d d' : ix_dacc) :
  rx_grows (ix_with_tenv t d) d' -> rx_grows d d'.
Proof. intros H. exact H. Qed.

Lemma rx_grows_to_with_tenv (t : IXE.t) (d d' : ix_dacc) :
  rx_grows d d' -> rx_grows d (ix_with_tenv t d').
Proof. intros H. exact H. Qed.

Lemma rx_grows_use (d : ix_dacc) (u : continuation * nat * ix_use_args) :
  rx_grows d (Ix_da (ix_da_tenv d) (u :: ix_da_uses d) (ix_da_flow d)).
Proof. unfold rx_grows. exists [u]. reflexivity. Qed.

(* A run that returns ends at a counter that is not below. *)
Lemma rx_mono_returned (A : Type) (m : ix_comp A) (n c : nat) (a : A)
    (c' : nat) :
  ix_mono m -> m n c = GReturned a c' -> c <= c'.
Proof. intros Hm H. pose proof (Hm n c) as H0. rewrite H in H0. exact H0. Qed.

(* To keep the uses, said of the runs. *)
Definition rx_run_keeps (simp : simplifier) : Prop :=
  forall (dacc : ix_dacc) (e : ix_expr) (k : ix_d2u) (n c : nat)
    (out : ix_simplified * ix_dacc) (c' : nat),
    simp dacc e k n c = GReturned out c' ->
    exists (c1 : nat) (dacc1 : ix_dacc) (se : ix_simplified),
      c <= c1 /\ rx_grows dacc dacc1 /\ k dacc1 se n c1 = GReturned out c'.

Lemma rx_keeps_of_run (simp : simplifier) :
  rx_run_keeps simp -> rx_keeps_uses simp.
Proof.
  intros H w dacc e k n c out c' _ _ Hrun.
  destruct (H dacc e k n c out c' Hrun) as (c1 & dacc1 & se & Hle & Hg & Hk).
  exists c1, dacc1, se. split; [exact I |]. split; [exact Hle |].
  split; [exact Hg | exact Hk].
Qed.

Lemma rx_run_of_keeps (simp : simplifier) :
  rx_keeps_uses simp -> rx_run_keeps simp.
Proof.
  intros H dacc e k n c out c' Hrun.
  destruct (H tt dacc e k n c out c' I I Hrun)
    as (c1 & dacc1 & se & _ & Hle & Hg & Hk).
  exists c1, dacc1, se. split; [exact Hle |]. split; [exact Hg | exact Hk].
Qed.

Lemma rx_record_arms_grows (arms : list (Z * ix_apply_cont)) :
  forall (dacc : ix_dacc) (n c : nat) (p : ix_dacc * list nat) (c' : nat),
    ix_record_arms dacc arms n c = GReturned p c' -> rx_grows dacc (fst p).
Proof.
  induction arms as [| arm rest IH]; intros dacc n c p c' H.
  - cbn [ix_record_arms] in H. unfold ix_ret in H.
    injection H as Hp Hc. subst p. cbn [fst]. apply rx_grows_refl.
  - cbn [ix_record_arms] in H.
    destruct (ix_bind_returned _ _ _ _ _ _ _ _ H) as (p1 & c1 & H1 & H2).
    destruct (ix_record_use_returned _ _ _ _ _ _ _ H1) as [Hp1 Hc1].
    subst p1 c1.
    destruct (ix_bind_returned _ _ _ _ _ _ _ _ H2) as (q & c2 & H3 & H4).
    cbn [fst snd] in H3, H4. unfold ix_ret in H4.
    injection H4 as Hp Hc. subst p c'. cbn [fst].
    exact
      (rx_grows_trans _ _ _ (rx_grows_use dacc _) (IH _ _ _ _ _ H3)).
Qed.

(* What a Let defines is simplified to an accumulator that has the
   uses of the one given. *)
Lemma rx_named_uses (dacc : ix_dacc) (x : variable) (named : ix_named)
    (sfb : ix_function_body_simplifier) (n c : nat) (r : ix_named_result)
    (c' : nat) :
  ix_simplify_named dacc x named sfb n c = GReturned r c' ->
  ix_da_uses (ix_nr_dacc r) = ix_da_uses dacc.
Proof.
  destruct named as [s | code]; unfold ix_simplify_named; intros H.
  - destruct (ix_bind_returned _ _ _ _ _ _ _ _ H) as (s' & c1 & H1 & H2).
    destruct (ix_bind_returned _ _ _ _ _ _ _ _ H2) as (tenv & c2 & H3 & H4).
    unfold ix_ret in H4. cbv beta in H4. injection H4 as Hr Hc. subst r.
    reflexivity.
  - destruct (ix_bind_returned _ _ _ _ _ _ _ _ H) as (p & c1 & H1 & H2).
    unfold ix_ret in H2. cbv beta in H2. injection H2 as Hr Hc. subst r.
    reflexivity.
Qed.

(* ======================================================================== *)
(* 2. The loop                                                              *)
(* ======================================================================== *)

(* The handler that the test of the loop answers is the one that the
   group answers for its continuation: the test reads a handler by
   its continuation only. *)
Lemma rx_find_first (done : list continuation)
    (uses : list (continuation * nat * ix_use_args))
    (handlers : list (continuation * variable * ix_expr))
    (h : continuation * variable * ix_expr) :
  find (ix_handler_to_simplify done uses) handlers = Some h ->
  rx_first handlers (fst (fst h)) = Some h.
Proof.
  unfold rx_first.
  induction handlers as [| a rest IH]; intros H.
  - cbn [find] in H. discriminate H.
  - cbn [find] in H |- *.
    destruct (ix_handler_to_simplify done uses a) eqn:Ea.
    + injection H as H'. subst h. rewrite Pos.eqb_refl. reflexivity.
    + destruct (Pos.eqb (fst (fst a)) (fst (fst h))) eqn:Ek.
      * apply Pos.eqb_eq in Ek.
        destruct (find_some _ _ H) as [_ Hh].
        unfold ix_handler_to_simplify in Ea, Hh.
        rewrite Ek in Ea. rewrite Ea in Hh. discriminate Hh.
      * exact (IH H).
Qed.

Lemma rx_loop_returned (simp : simplifier) (tenv : IXE.t)
    (handlers : list (continuation * variable * ix_expr)) (k : ix_d2u)
    (se_body : ix_simplified) (n : nat) (out : ix_simplified * ix_dacc)
    (c' : nat) :
  rx_run_keeps simp ->
  forall (fu : fuel) (done : list continuation)
    (simplified : list (continuation * variable * ix_simplified))
    (dacc : ix_dacc) (c : nat),
    done = rx_conts simplified ->
    ix_rec_loop simp tenv handlers k se_body fu done simplified dacc n c
    = GReturned out c' ->
    exists (c1 : nat) (dacc_end : ix_dacc)
      (more : list (continuation * variable * ix_simplified)),
      c <= c1
      /\ k (ix_with_tenv tenv dacc_end)
           (ix_add_let_cont_rec (rev (more ++ simplified)) se_body) n c1
         = GReturned out c'
      /\ rx_loop_end handlers simplified more dacc dacc_end.
Proof.
  intros Hs fu.
  induction fu as [| fu IH] using ix_fuel_ind;
    intros done simplified dacc c Hdone Hrun.
  - rewrite ix_rec_loop_out in Hrun. discriminate Hrun.
  - cbn [ix_rec_loop] in Hrun.
    destruct (find (ix_handler_to_simplify done (ix_da_uses dacc)) handlers)
      as [h |] eqn:E.
    + destruct (Hs _ _ _ _ _ _ _ Hrun)
        as (c2 & dacc2 & se_h & Hle2 & Hg2 & Hk2).
      cbv beta in Hk2.
      assert
        (Hdone2 :
           fst (fst h) :: done = rx_conts ((fst h, se_h) :: simplified)).
      { rewrite Hdone. reflexivity. }
      destruct (IH _ _ _ _ Hdone2 Hk2)
        as (c3 & dacc3 & more & Hle3 & Hk3 & Hend).
      unfold rx_loop_end in Hend. destruct Hend as (Hg3 & Hno & Hfirst).
      exists c3, dacc3, (more ++ [(fst h, se_h)]).
      unfold rx_loop_end. rewrite <- app_assoc. cbn [app].
      split; [exact (Nat.le_trans _ _ _ Hle2 Hle3) |].
      split; [exact Hk3 |].
      split;
        [exact
           (rx_grows_trans _ _ _ (rx_grows_from_with_tenv _ _ _ Hg2) Hg3) |].
      split; [exact Hno |].
      intros entry Hin. apply in_app_or in Hin. destruct Hin as [Hin | Hin].
      * exact (Hfirst entry Hin).
      * cbn [In] in Hin.
        destruct Hin as [Hin | Hin]; [| exact (False_ind _ Hin)].
        subst entry. exists (snd h).
        exact
          (eq_trans (rx_find_first _ _ _ _ E)
             (f_equal Some (surjective_pairing h))).
    + exists c, dacc, []. unfold rx_loop_end. cbn [app].
      split; [exact (le_n c) |]. split; [exact Hrun |].
      split; [apply rx_grows_refl |].
      split; [| intros entry Hin; exact (False_ind _ Hin)].
      intros h Hin Hnot. rewrite <- Hdone in Hnot.
      pose proof (find_none _ _ E h Hin) as Hf.
      unfold ix_handler_to_simplify in Hf.
      destruct (existsb (Pos.eqb (fst (fst h))) done) eqn:Ex.
      * apply existsb_exists in Ex. destruct Ex as (k1 & Hk1 & Heq).
        apply Pos.eqb_eq in Heq. subst k1. exfalso. exact (Hnot Hk1).
      * cbn [negb andb] in Hf.
        destruct (ix_uses_of (fst (fst h)) (ix_da_uses dacc)) as [| u us];
          [reflexivity | discriminate Hf].
Qed.

Theorem example_rec_loop_correct : example_rec_loop_correct_statement.
Proof.
  intros simp tenv handlers k se_body fu simplified dacc n c out c' Hkeeps
    Hrun.
  exact
    (rx_loop_returned simp tenv handlers k se_body n out c'
       (rx_run_of_keeps simp Hkeeps) fu (rx_conts simplified) simplified
       dacc c eq_refl Hrun).
Qed.

(* ======================================================================== *)
(* 3. The way down keeps the uses                                           *)
(* ======================================================================== *)

Definition rx_let_keeps (f : fuel) : Prop :=
  forall (dacc : ix_dacc) (le : ix_let) (k : ix_d2u) (n c : nat)
    (out : ix_simplified * ix_dacc) (c' : nat),
    ix_simplify_let f dacc le k n c = GReturned out c' ->
    exists (c1 : nat) (dacc1 : ix_dacc) (se : ix_simplified),
      c <= c1 /\ rx_grows dacc dacc1 /\ k dacc1 se n c1 = GReturned out c'.

Lemma rx_keeps_simp :
  forall f : fuel, rx_run_keeps (ix_simplify_expr f) /\ rx_let_keeps f.
Proof.
  induction f as [| f [IHe IHl]] using ix_fuel_ind.
  - split.
    + intros dacc e k n c out c' Hrun.
      change (GOut_of_fuel = GReturned out c') in Hrun. discriminate Hrun.
    + intros dacc le k n c out c' Hrun.
      change (GOut_of_fuel = GReturned out c') in Hrun. discriminate Hrun.
  - split.
    + intros dacc e k n c out c' Hrun.
      destruct e as [x s body | x code body | k0 p handler body | ac
                    | scrutinee arms | message | callee args kr ke
                    | handlers body | sym fields body].
      * exact (IHl dacc (Ix_le x (Ix_named_simple s) body) k n c out c' Hrun).
      * exact
          (IHl dacc (Ix_le x (Ix_named_function code) body) k n c out c'
             Hrun).
      * change
          (ix_simplify_let_cont (ix_simplify_expr f) dacc k0 p handler body k
             n c
           = GReturned out c')
          in Hrun.
        unfold ix_simplify_let_cont in Hrun.
        destruct (IHe _ _ _ _ _ _ _ Hrun)
          as (c1 & d1 & se1 & Hle1 & Hg1 & Hk1).
        cbv beta in Hk1.
        destruct (ix_uses_of k0 (ix_da_uses d1)) as [| use uses].
        -- exists c1, (ix_with_tenv (ix_da_tenv dacc) d1),
             (ix_add_no_handler k0 se1).
           split; [exact Hle1 |].
           split; [exact (rx_grows_to_with_tenv _ _ _ Hg1) | exact Hk1].
        -- destruct (ix_one_use (use :: uses)) as [a |].
           ++ destruct (ix_bind_returned _ _ _ _ _ _ _ _ Hk1)
                as (tenv & c2 & H2 & H3).
              destruct (ix_of_option_returned _ _ _ _ _ _ H2) as [_ Hc2].
              subst c2.
              destruct (IHe _ _ _ _ _ _ _ H3)
                as (c3 & d3 & se3 & Hle3 & Hg3 & Hk3).
              cbv beta in Hk3.
              exists c3, (ix_with_tenv (ix_da_tenv dacc) d3),
                (ix_add_let_cont_inlined k0 p se3 se1).
              split; [exact (Nat.le_trans _ _ _ Hle1 Hle3) |].
              split; [| exact Hk3].
              exact
                (rx_grows_to_with_tenv _ _ _
                   (rx_grows_trans _ _ _ Hg1
                      (rx_grows_from_with_tenv _ _ _ Hg3))).
           ++ destruct (ix_bind_returned _ _ _ _ _ _ _ _ Hk1)
                as (tenv & c2 & H2 & H3).
              destruct (ix_of_option_returned _ _ _ _ _ _ H2) as [_ Hc2].
              subst c2.
              destruct (IHe _ _ _ _ _ _ _ H3)
                as (c3 & d3 & se3 & Hle3 & Hg3 & Hk3).
              cbv beta in Hk3.
              exists c3, (ix_with_tenv (ix_da_tenv dacc) d3),
                (ix_add_let_cont k0 p se3 se1).
              split; [exact (Nat.le_trans _ _ _ Hle1 Hle3) |].
              split; [| exact Hk3].
              exact
                (rx_grows_to_with_tenv _ _ _
                   (rx_grows_trans _ _ _ Hg1
                      (rx_grows_from_with_tenv _ _ _ Hg3))).
      * change (ix_simplify_apply_cont dacc ac k n c = GReturned out c')
          in Hrun.
        unfold ix_simplify_apply_cont in Hrun.
        destruct (ix_bind_returned _ _ _ _ _ _ _ _ Hrun)
          as (args & c1 & H1 & H2).
        destruct (ix_of_option_returned _ _ _ _ _ _ H1) as [_ Hc1]. subst c1.
        destruct (ix_bind_returned _ _ _ _ _ _ _ _ H2) as (q & c2 & H3 & H4).
        destruct (ix_record_use_returned _ _ _ _ _ _ _ H3) as [Hq Hc2].
        subst q c2.
        exists (S c),
          (Ix_da (ix_da_tenv dacc)
             ((ix_ac_k ac, c, Ix_use_simples args) :: ix_da_uses dacc)
             (ix_da_flow dacc)),
          (Ix_se Ix_chain_end
             (Ix_term_apply_cont (Ix_ac (ix_ac_k ac) args) c)).
        split; [exact (le_S _ _ (le_n c)) |].
        split; [apply rx_grows_use | exact H4].
      * change (ix_simplify_switch dacc scrutinee arms k n c = GReturned out c')
          in Hrun.
        unfold ix_simplify_switch in Hrun.
        destruct (ix_bind_returned _ _ _ _ _ _ _ _ Hrun)
          as (s' & c1 & H1 & H2).
        destruct (ix_of_option_returned _ _ _ _ _ _ H1) as [_ Hc1]. subst c1.
        destruct (ix_bind_returned _ _ _ _ _ _ _ _ H2) as (q & c2 & H3 & H4).
        exists c2, (fst q),
          (Ix_se Ix_chain_end (Ix_term_switch s' arms (snd q))).
        split;
          [exact (proj1 (ix_record_arms_returned arms dacc n c q c2 H3)) |].
        split; [exact (rx_record_arms_grows arms dacc n c q c2 H3) | exact H4].
      * exists c, dacc, (Ix_se Ix_chain_end (Ix_term_invalid message)).
        split; [exact (le_n c) |].
        split; [apply rx_grows_refl | exact Hrun].
      * change
          (ix_simplify_apply (ix_simplify_expr f) (ix_rebuild_expr f) dacc
             callee args kr ke k n c
           = GReturned out c')
          in Hrun.
        unfold ix_simplify_apply in Hrun.
        destruct (ix_bind_returned _ _ _ _ _ _ _ _ Hrun)
          as (callee' & c1 & H1 & H2).
        destruct (ix_of_option_returned _ _ _ _ _ _ H1) as [_ Hc1]. subst c1.
        destruct (ix_bind_returned _ _ _ _ _ _ _ _ H2)
          as (args' & c2 & H3 & H4).
        destruct (ix_of_option_returned _ _ _ _ _ _ H3) as [_ Hc2]. subst c2.
        destruct (ix_bind_returned _ _ _ _ _ _ _ _ H4)
          as (q1 & c3 & H5 & H6).
        destruct (ix_record_use_returned _ _ _ _ _ _ _ H5) as [Hq1 Hc3].
        subst q1 c3.
        destruct (ix_bind_returned _ _ _ _ _ _ _ _ H6)
          as (q2 & c4 & H7 & H8).
        destruct (ix_record_use_returned _ _ _ _ _ _ _ H7) as [Hq2 Hc4].
        subst q2 c4.
        exists (S (S c)),
          (Ix_da (ix_da_tenv dacc)
             ((ke, S c, Ix_use_results)
              :: (kr, c, Ix_use_results) :: ix_da_uses dacc)
             (ix_da_flow dacc)),
          (Ix_se Ix_chain_end
             (Ix_term_apply callee' args' kr ke c (S c))).
        split; [exact (le_S _ _ (le_S _ _ (le_n c))) |].
        split; [| exact H8].
        unfold rx_grows.
        exists [(ke, S c, Ix_use_results); (kr, c, Ix_use_results)].
        reflexivity.
      * change
          (ix_simplify_let_cont_rec (ix_simplify_expr f) dacc handlers body k
             n c
           = GReturned out c')
          in Hrun.
        unfold ix_simplify_let_cont_rec in Hrun.
        destruct (ix_bind_returned _ _ _ _ _ _ _ _ Hrun)
          as (fu & c0 & H0 & H1).
        unfold ix_get_fuel in H0. injection H0 as Hfu Hc0. subst fu.
        subst c0.
        destruct (IHe _ _ _ _ _ _ _ H1)
          as (c1 & d1 & se1 & Hle1 & Hg1 & Hk1).
        cbv beta in Hk1.
        destruct
          (rx_loop_returned (ix_simplify_expr f) (ix_da_tenv dacc) handlers k
             se1 n out c' IHe (ix_fuel n) [] [] d1 c1 eq_refl Hk1)
          as (c3 & d3 & more & Hle3 & Hk3 & Hend).
        unfold rx_loop_end in Hend. destruct Hend as (Hg3 & _).
        exists c3, (ix_with_tenv (ix_da_tenv dacc) d3),
          (ix_add_let_cont_rec (rev (more ++ [])) se1).
        split; [exact (Nat.le_trans _ _ _ Hle1 Hle3) |].
        split; [| exact Hk3].
        exact (rx_grows_to_with_tenv _ _ _ (rx_grows_trans _ _ _ Hg1 Hg3)).
      * change
          (ix_simplify_let_static (ix_simplify_expr f) dacc sym fields body k
             n c
           = GReturned out c')
          in Hrun.
        unfold ix_simplify_let_static in Hrun.
        destruct (ix_bind_returned _ _ _ _ _ _ _ _ Hrun)
          as (fields' & c0 & H0 & H1).
        destruct (ix_of_option_returned _ _ _ _ _ _ H0) as [_ Hc0]. subst c0.
        destruct (IHe _ _ _ _ _ _ _ H1)
          as (c1 & d1 & se1 & Hle1 & Hg1 & Hk1).
        cbv beta in Hk1.
        exists c1, d1, (ix_add_let_static sym fields' se1).
        split; [exact Hle1 |].
        split; [exact (rx_grows_from_with_tenv _ _ _ Hg1) | exact Hk1].
    + intros dacc le k n c out c' Hrun.
      change
        (ix_simplify_let0 (ix_simplify_expr f) (ix_simplify_function_body f)
           dacc le k (ix_le_var le) (ix_le_body le) n (S c)
         = GReturned out c')
        in Hrun.
      unfold ix_simplify_let0 in Hrun.
      destruct (ix_bind_returned _ _ _ _ _ _ _ _ Hrun) as (r & c1 & H1 & H2).
      pose proof (rx_named_uses _ _ _ _ _ _ _ _ H1) as Hu.
      pose proof
        (rx_mono_returned _ _ _ _ _ _
           (ix_mono_named (ix_simplify_function_body f) dacc (ix_le_var le)
              (ix_le_named le) (proj1 (proj2 (ix_mono_simp f))))
           H1)
        as Hm.
      destruct (ix_bind_returned _ _ _ _ _ _ _ _ H2) as (id & c2 & H3 & H4).
      unfold ix_fresh in H3. cbv beta in H3. injection H3 as Hid Hc2.
      subst id c2.
      destruct (ix_bind_returned _ _ _ _ _ _ _ _ H4) as (d & c3 & H5 & H6).
      pose proof
        (eq_trans
           (eq_sym (ix_map_flow_acc_run (ix_nr_dacc r) r c1 n (S c1))) H5)
        as Hd.
      injection Hd as Hd' Hc3. subst d c3.
      destruct (IHe _ _ _ _ _ _ _ H6) as (c4 & d4 & se4 & Hle4 & Hg4 & Hk4).
      exists c4, d4,
        (Ix_se (ix_place (ix_nr_bindings r) c1 (ix_se_chain se4))
           (ix_se_terminator se4)).
      split; [lia |]. split; [| exact Hk4].
      unfold rx_grows in Hg4 |- *. destruct Hg4 as [new Hn]. exists new.
      exact (eq_trans Hn (f_equal (app new) Hu)).
Qed.

Theorem example_simplify_expr_keeps_uses : example_simplify_expr_keeps_uses_statement.
Proof. intros f. exact (rx_keeps_of_run _ (proj1 (rx_keeps_simp f))). Qed.

Theorem example_let_cont_recursive_down_loop_correct : example_let_cont_recursive_down_loop_correct_statement.
Proof.
  intros f dacc handlers body k n c out c' Hrun.
  destruct f as [| f];
    [change (GOut_of_fuel = GReturned out c') in Hrun; discriminate Hrun |].
  change
    (ix_simplify_let_cont_rec (ix_simplify_expr f) dacc handlers body k n c
     = GReturned out c')
    in Hrun.
  unfold ix_simplify_let_cont_rec in Hrun.
  destruct (ix_bind_returned _ _ _ _ _ _ _ _ Hrun) as (fu & c0 & H0 & H1).
  unfold ix_get_fuel in H0. injection H0 as Hfu Hc0. subst fu. subst c0.
  destruct (proj1 (rx_keeps_simp f) _ _ _ _ _ _ _ H1)
    as (c1 & d1 & se1 & Hle1 & Hg1 & Hk1).
  cbv beta in Hk1.
  destruct
    (rx_loop_returned (ix_simplify_expr f) (ix_da_tenv dacc) handlers k se1 n
       out c' (proj1 (rx_keeps_simp f)) (ix_fuel n) [] [] d1 c1 eq_refl Hk1)
    as (c3 & d3 & more & Hle3 & Hk3 & Hend).
  unfold rx_loop_end in Hend. destruct Hend as (Hg3 & Hno & Hfirst).
  rewrite app_nil_r in Hk3, Hno.
  exists c3, d3, more, se1.
  split; [exact (Nat.le_trans _ _ _ Hle1 Hle3) |]. split; [exact Hk3 |].
  unfold rx_loop_end. rewrite app_nil_r.
  split; [exact (rx_grows_trans _ _ _ Hg1 Hg3) |].
  split; [exact Hno | exact Hfirst].
Qed.

(* ======================================================================== *)
(* 4. The environment of a handler                                          *)
(* ======================================================================== *)

Theorem example_rec_handler_environment_source_shown : example_rec_handler_environment_source_shown_statement.
Proof.
  intros tenv p metadata Hwf Hp Hkinds.
  assert (He : handler_env tenv [p] metadata = Some (ix_add_unknown tenv p)).
  { unfold handler_env. cbv zeta. rewrite Hkinds.
    change
      (FlambdaSimplifyCodeEnvSpec.define_variables_checked tenv
         [(p, FlambdaKindModel.Value)]
       = Some (ix_add_unknown tenv p)).
    cbn [FlambdaSimplifyCodeEnvSpec.define_variables_checked].
    rewrite Hwf, Hp. reflexivity. }
  split; [exact He |]. split.
  - exact
      (FlambdaModelJoinExitsProofs.handler_env_source_shown tenv [p] metadata
         _ He).
  - intros x Hx.
    exact
      (FlambdaSimplifyClosuresUnionProofs.handler_env_keeps_scope tenv _ [p]
         metadata x He Hx).
Qed.

(* ======================================================================== *)
(* 5. The entries of the group                                              *)
(* ======================================================================== *)

(* A handler that the model's group answers for a continuation reads
   the handler that the machine's group answers for it. *)
Lemma rx_reads_lookup (handlers : list (continuation * variable * ix_expr))
    (handlers_m : list (continuation * continuation_handler)) :
  rx_group_reads handlers handlers_m ->
  forall (k : continuation) (params : list variable)
    (metadata : handler_metadata) (handler : expr),
    lookup k handlers_m = Some (Handler params metadata handler) ->
    exists h : continuation * variable * ix_expr,
      rx_first handlers k = Some h
      /\ params = [snd (fst h)]
      /\ hm_params_kinds metadata = [FlambdaKindModel.Value].
Proof.
  intros Hreads. unfold rx_group_reads in Hreads.
  induction Hreads as [| h h_m rest rest_m Hone Hrest IH];
    intros k params metadata handler Hlook.
  - cbn [lookup] in Hlook. discriminate Hlook.
  - destruct h_m as [k_m handler_m]. unfold rx_handler_reads in Hone.
    destruct Hone as [Hk (md & term & Hh & Hkinds)].
    cbn [fst snd] in Hk, Hh. subst k_m handler_m.
    cbn [lookup] in Hlook. unfold rx_first. cbn [find].
    rewrite (Pos.eqb_sym (fst (fst h)) k).
    destruct (Pos.eqb k (fst (fst h))) eqn:Ek.
    + injection Hlook as Hp Hm Ht. subst params metadata handler.
      exists h. split; [reflexivity |]. split; [reflexivity | exact Hkinds].
    + exact (IH k params metadata handler Hlook).
Qed.

Lemma rx_target_some (tenv : IXE.t)
    (handlers : list (continuation * variable * ix_expr))
    (taken : list continuation) (k : continuation) (target_env : Typing_env.t)
    (h : continuation * variable * ix_expr) :
  rx_first handlers k = Some h ->
  rx_target tenv handlers taken k = Some target_env ->
  In k taken /\ target_env = ix_add_unknown tenv (snd (fst h)).
Proof.
  intros Hfind. unfold rx_target. rewrite Hfind.
  destruct (existsb (Pos.eqb k) taken) eqn:Ex; cbv beta iota; intros H;
    [| discriminate H].
  injection H as H'. subst target_env. split; [| reflexivity].
  apply existsb_exists in Ex. destruct Ex as (k1 & Hin & Heq).
  apply Pos.eqb_eq in Heq. subst k1. exact Hin.
Qed.

Lemma rx_target_none (tenv : IXE.t)
    (handlers : list (continuation * variable * ix_expr))
    (taken : list continuation) (k : continuation)
    (h : continuation * variable * ix_expr) :
  rx_first handlers k = Some h ->
  rx_target tenv handlers taken k = None -> ~ In k taken.
Proof.
  intros Hfind. unfold rx_target. rewrite Hfind.
  destruct (existsb (Pos.eqb k) taken) eqn:Ex; cbv beta iota; intros H;
    [discriminate H |].
  intros Hin.
  assert (Ht : existsb (Pos.eqb k) taken = true).
  { apply existsb_exists. exists k. split; [exact Hin | apply Pos.eqb_refl]. }
  rewrite Ht in Ex. discriminate Ex.
Qed.

Theorem example_rec_loop_entries_admit : example_rec_loop_entries_admit_statement.
Proof.
  intros good tenv handlers handlers_m body_m taken uses uses_of_body
    uses_of_handler Hreads Hwf Hfresh Hloop Hcover Hgood Hbody Hhandlers.
  apply
    (FlambdaModelEntriesProofs.entries_admit_shown good tenv
       (rx_target tenv handlers taken) handlers_m body_m uses_of_body
       uses_of_handler Hwf).
  - intros k params metadata handler target_env Hlook Htarget.
    pose proof (Hgood k params metadata handler target_env Hlook Htarget)
      as Hg.
    destruct
      (rx_reads_lookup handlers handlers_m Hreads k params metadata handler
         Hlook)
      as (h & Hfind & Hparams & Hkinds).
    destruct (rx_target_some tenv handlers taken k target_env h Hfind Htarget)
      as [Htaken Henv].
    unfold rx_first in Hfind.
    destruct (find_some _ _ Hfind) as [Hin Hkey]. cbv beta in Hkey.
    apply Pos.eqb_eq in Hkey.
    assert (Hp : Typing_env.mem None tenv (Name_var (snd (fst h))) = false).
    { apply (Hfresh h Hin). rewrite Hkey. exact Htaken. }
    destruct
      (example_rec_handler_environment_source_shown tenv (snd (fst h))
         metadata Hwf Hp Hkinds)
      as (_ & Hsrc & Hscope).
    subst params target_env.
    split.
    + intros x Hx. cbn [In] in Hx.
      destruct Hx as [Hx | Hx]; [| exact (False_ind _ Hx)].
      subst x. exact Hp.
    + split; [exact Hscope |]. split; [exact Hsrc | exact Hg].
  - exact Hbody.
  - exact Hhandlers.
  - intros k params metadata handler Hlook Hnone.
    destruct
      (rx_reads_lookup handlers handlers_m Hreads k params metadata handler
         Hlook)
      as (h & Hfind & _ & _).
    pose proof (rx_target_none tenv handlers taken k h Hfind Hnone) as Hnot.
    unfold rx_first in Hfind.
    destruct (find_some _ _ Hfind) as [Hin Hkey]. cbv beta in Hkey.
    apply Pos.eqb_eq in Hkey.
    assert (Hno : ix_uses_of k uses = []).
    { rewrite <- Hkey. apply (Hloop h Hin). rewrite Hkey. exact Hnot. }
    destruct (Hcover k Hno) as [Hb Hh]. split; [exact Hb |].
    intros k_from params_from metadata_from handler_from target_from _ _.
    exact (Hh k_from).
Qed.

(* ======================================================================== *)
(* 6. Two runs                                                              *)
(* ======================================================================== *)

Theorem example_rec_loop_outer_use_takes_handler : example_rec_loop_outer_use_takes_handler_statement.
Proof. split; vm_compute; reflexivity. Qed.
