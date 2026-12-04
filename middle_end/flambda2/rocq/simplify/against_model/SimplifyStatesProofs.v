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


(* The proofs of the statements of SimplifyStatesSpec.v. Nothing is
   assumed: the laws of [stays] are a premise where a proof needs them,
   and what is held of a pair is so by computation.

   This file follows no file of the compiler. *)

From OxCamlFlambda2 Require FlambdaModel.
From SimplifyPort Require Import Port_monad Kit_laws.
From SimplifyPortAgainstModel Require Import FlambdaPortIntArithInvalidSpec
  SimplifyReadingsSpec SimplifyExprContractsSpec SimplifyMachineSpec
  SimplifyMachineProofs
  SimplifyCodesSpec SimplifyCodesDecl SimplifyStatesSpec.

(* Two conditions on the end of one run hold together. *)
Lemma wp_conj {A : Type} (m : M A) (Q1 Q2 : A -> ocaml_state -> Prop)
    (E1 E2 : exn -> ocaml_state -> Prop) (n : nat) (s : ocaml_state) :
  wp m Q1 E1 n s -> wp m Q2 E2 n s ->
  wp m (fun a s' => Q1 a s' /\ Q2 a s') (fun e s' => E1 e s' /\ E2 e s')
    n s.
Proof. unfold wp. destruct (run m n s); simpl; auto. Qed.

Theorem if_returns_ok_bind : if_returns_ok_bind_statement.
Proof.
  intros St cx ca B x m k R Q Hkeeps Hm Hk n s Hok Hx.
  apply wp_bind.
  pose proof (wp_conj m _ _ _ _ n s (Hkeeps n s Hok Hx) (Hm n s Hok Hx))
    as H.
  eapply wp_weaken; [exact H | | intros e s' _; exact I].
  intros a s' [[Hok' [Ha [Hgrows _]]] HR].
  apply (Hk s a n s' HR Hok').
  exact (conj (Hgrows cx x Hx) Ha).
Qed.

Theorem if_returns_ok_bind_free : if_returns_ok_bind_free_statement.
Proof.
  intros St cx ca B x m k R Q Hkeeps Hm Hk.
  apply (if_returns_ok_bind St cx ca B x m k (fun _ a _ => R a)
           (fun _ b _ => Q b) Hkeeps Hm).
  intros s a n s' HR Hok' Hxa. exact (Hk a HR n s' Hok' Hxa).
Qed.

Theorem if_returns_gives_ok : if_returns_gives_ok_statement.
Proof. intros St cx A x m Q H n s _ _. exact (H n s). Qed.

Theorem grows_refl : grows_refl_statement.
Proof. intros St s c v H. exact H. Qed.

Theorem grows_trans : grows_trans_statement.
Proof. intros St s1 s2 s3 H12 H23 c v H. apply H23, H12, H. Qed.

Theorem reads_at_grows : reads_at_grows_statement.
Proof.
  intros Id D Mo t descr_reads s s' i m Hg [d [Hd Hr]].
  exists d. split; [apply Hg; exact Hd | exact Hr].
Qed.

Theorem call_keeps_bind : call_keeps_bind_statement.
Proof.
  intros St cx ca cb x m k L Hm Hk n s Hok Hx.
  apply wp_bind.
  eapply wp_weaken;
    [exact (Hm n s Hok Hx) | | intros e s' H; exact H].
  intros a s' [Hok' [Ha [Hg Hst]]].
  assert (Hxa : held St s' (x, a)) by exact (conj (Hg cx x Hx) Ha).
  eapply wp_weaken; [exact (Hk a n s' Hok' Hxa) | | ].
  - intros b s'' [Hok'' [Hb [Hg' Hst']]].
    split; [exact Hok'' | split; [exact Hb | split ]].
    + intros c v Hv. apply Hg', Hg, Hv.
    + exact (stays_trans St L s s' s'' Hst Hst').
  - intros e s'' [Hok'' [He [Hg' Hst']]].
    split; [exact Hok'' | split; [exact He | split ]].
    + intros c v Hv. apply Hg', Hg, Hv.
    + exact (stays_trans St L s s' s'' Hst Hst').
Qed.

Theorem reads_at_stays : reads_at_stays_statement.
Proof.
  intros St Id D Mo t descr_reads s s' i m Hv Hst Hr.
  exact (reads_at_grows Id D Mo t descr_reads s s' i m (Hv s s' Hst) Hr).
Qed.

Theorem if_returns_okp_bind : if_returns_okp_bind_statement.
Proof.
  intros St P cx ca B x m k R Q Hkeeps Hm Hk n s Hok HP Hx.
  apply wp_bind.
  pose proof (wp_conj m _ _ _ _ n s (Hkeeps n s Hok Hx) (Hm n s Hok HP Hx))
    as H.
  eapply wp_weaken; [exact H | | intros e s' _; exact I].
  intros a s' [[Hok' [Ha [Hgrows Hstays]]] HR].
  apply (Hk s a n s' Hok HP Hx HR Hok'); [ | exact Hgrows | exact Hstays].
  exact (conj (Hgrows cx x Hx) Ha).
Qed.

Theorem later_ok_later : later_ok_later_statement.
Proof.
  intros St s0 s1 cx A x m Q L H01 H n s Hok H1 Hx.
  exact (H n s Hok (stays_trans St L s0 s1 s H01 H1) Hx).
Qed.

Theorem if_returns_ok_gives_later : if_returns_ok_gives_later_statement.
Proof. intros St s0 cx A x m Q H n s Hok _ Hx. exact (H n s Hok Hx). Qed.

Theorem if_returns_ok_gives_okp : if_returns_ok_gives_okp_statement.
Proof. intros St P cx A x m Q H n s Hok _ Hx. exact (H n s Hok Hx). Qed.

Theorem creates_fresh_reads : creates_fresh_reads_statement.
Proof.
  intros St cx ci D Mo t descr_reads x m d mo [_ Hc] Hr n s Hok Hx.
  eapply wp_weaken; [exact (Hc n s Hok Hx) | | intros e s' H; exact H].
  intros i s' [Hnew [Hd _]]. split; [exact Hnew | ].
  exists d. split; [exact Hd | exact Hr].
Qed.

Theorem table_reads_const : table_reads_const_statement.
Proof.
  intros St Rs tc cr s v d c C Hok Hv Hd Hc.
  apply (proj2 (const_reads_by_table St Rs tc cr C s v c Hok Hv)).
  exists d. split; [exact Hd | exact Hc].
Qed.

Theorem interns_reads_const : interns_reads_const_statement.
Proof.
  intros St Rs tc cr cx x m d c C [Hk Hi] Hc n s Hok Hx.
  pose proof (wp_conj m _ _ _ _ n s (Hk n s Hok Hx) (Hi n s Hok Hx)) as H.
  eapply wp_weaken; [exact H | | intros e s' _; exact I].
  intros v s' [[Hok' [Hv _]] [Hd _]].
  exact (table_reads_const St Rs tc cr s' v d c C Hok' Hv Hd Hc).
Qed.

Theorem port_if_returns_ok_iff : port_if_returns_ok_iff_statement.
Proof.
  intros St cx A x m Q Q' HQ. split; intros H n s Hok Hx.
  - apply (proj1 (port_wp A m _ _ n s)).
    eapply wp_weaken; [exact (H n s Hok Hx) | | intros; exact I].
    intros a s' Ha. exact (proj1 (HQ s a s') Ha).
  - pose proof (proj2 (port_wp A m _ _ n s) (H n s Hok Hx)) as H'.
    eapply wp_weaken; [exact H' | | intros; exact I].
    intros a s' Ha. exact (proj2 (HQ s a s') Ha).
Qed.

Theorem port_if_returns_okp_iff : port_if_returns_okp_iff_statement.
Proof.
  intros St P cx A x m Q Q' HQ. split; intros H n s Hok HP Hx.
  - apply (proj1 (port_wp A m _ _ n s)).
    eapply wp_weaken; [exact (H n s Hok HP Hx) | | intros; exact I].
    intros a s' Ha. exact (proj1 (HQ s a s') Ha).
  - pose proof (proj2 (port_wp A m _ _ n s) (H n s Hok HP Hx)) as H'.
    eapply wp_weaken; [exact H' | | intros; exact I].
    intros a s' Ha. exact (proj2 (HQ s a s') Ha).
Qed.

Theorem port_later_ok_iff : port_later_ok_iff_statement.
Proof.
  intros St s0 cx A x m Q Q' HQ.
  exact (port_if_returns_okp_iff St (fun s => stays St s0 s) cx A x m Q Q'
           HQ).
Qed.

Theorem port_later_answers_iff : port_later_answers_iff_statement.
Proof.
  intros St s0 cx A x m Q Q' HQ. split; intros H n s Hok Hst Hx.
  - apply (proj1 (port_wp A m _ _ n s)).
    eapply wp_weaken; [exact (H n s Hok Hst Hx) | | intros e s' F; exact F].
    intros a s' Ha. exact (proj1 (HQ s a s') Ha).
  - pose proof (proj2 (port_wp A m _ _ n s) (H n s Hok Hst Hx)) as H'.
    eapply wp_weaken; [exact H' | | intros e s' F; exact F].
    intros a s' Ha. exact (proj2 (HQ s a s') Ha).
Qed.

Theorem port_later_same_iff : port_later_same_iff_statement.
Proof.
  intros St s0 cx A x m P. split; intros H n s Hok Hst Hx.
  - apply (proj1 (port_wp A m _ _ n s)).
    eapply wp_weaken; [exact (H n s Hok Hst Hx) | | intros; exact I].
    intros a s' Ha. exact Ha.
  - pose proof (proj2 (port_wp A m _ _ n s) (H n s Hok Hst Hx)) as H'.
    eapply wp_weaken; [exact H' | | intros; exact I].
    intros a s' Ha. exact Ha.
Qed.

Theorem port_down_rest_ok_iff : port_down_rest_ok_iff_statement.
Proof.
  intros St cd ca R handed f Q s0. split; intros H s1 n d a Hok Hst Hh Hd.
  - exact (proj1 (port_wp _ (f d a) _ _ n s1) (H s1 n d a Hok Hst Hh Hd)).
  - exact (proj2 (port_wp _ (f d a) _ _ n s1) (H s1 n d a Hok Hst Hh Hd)).
Qed.

Theorem port_call_keeps_iff : port_call_keeps_iff_statement.
Proof.
  intros St cx ca x m. split; intros H n s Hok Hx.
  - exact (proj1 (port_wp _ m _ _ n s) (H n s Hok Hx)).
  - exact (proj2 (port_wp _ m _ _ n s) (H n s Hok Hx)).
Qed.

Theorem empty_okp : empty_okp_statement.
Proof. intros P cx A x m Q n s Hok. destruct Hok. Qed.

Theorem trivial_held : trivial_held_statement.
Proof.
  intro c.
  induction c as [ | | | | | | a IHa b IHb | a IHa | a IHa
                  | a IHa b IHb c IHc | a IHa b IHb c IHc d IHd
                  | a IHa b IHb c IHc d IHd e IHe
                  | a IHa b IHb c IHc d IHd e IHe f IHf | o | o a IHa];
    intros s v; cbn; try exact I.
  - exact (conj (IHa s (fst v)) (IHb s (snd v))).
  - induction v as [ | x l IHl]; cbn; [exact I | ].
    exact (conj (IHa s x) IHl).
  - destruct v as [x | ]; [exact (IHa s x) | exact I].
  - unfold held_at, cheld in *. destruct v; cbn; repeat split; auto.
  - unfold held_at, cheld in *. destruct v; cbn; repeat split; auto.
  - unfold held_at, cheld in *. destruct v; cbn; repeat split; auto.
  - unfold held_at, cheld in *. destruct v; cbn; repeat split; auto.
Qed.

Theorem trivial_stays_laws : trivial_stays_laws_statement.
Proof. split; intros; exact I. Qed.

Theorem trivial_call_keeps : trivial_call_keeps_statement.
Proof.
  intros cx ca x m n s _ _. apply wp_any.
  - intros a s'. split; [exact I | ].
    split; [exact (trivial_held ca s' a) | ].
    split; [intros c v _; exact (trivial_held c s' v) | exact I].
  - intros e s'. split; [exact I | ].
    split; [exact I | ].
    split; [intros c v _; exact (trivial_held c s' v) | exact I].
Qed.

Theorem trivial_readings_follow : trivial_readings_follow_statement.
Proof. intro R. split; cbn; intros; try reflexivity; tauto. Qed.

Theorem readings_follow_type_env : readings_follow_type_env_statement.
Proof.
  intros St Rs [F1 F2 F3 F4 F5]. constructor; [exact F2 | exact F3].
Qed.

Theorem okp_trivial_gives : okp_trivial_gives_statement.
Proof.
  intros cx A x m Q H n s.
  exact (H n s I I (trivial_held cx s x)).
Qed.

(* ======================================================================== *)
(* THE WALK                                                                 *)
(* ======================================================================== *)

(* ONE STEP: a call that keeps, from a state with [ok] that holds its
   input, where what it returns has [R]; the rest from the state after,
   which has [ok], holds the answer, holds what the state before held
   and comes after it. (Of any codes found for [Y] and [A]: the proof
   uses no law of what is held.) *)
Lemma wp_step (St : states) {Y A B : Type} {CY : dcoded Y} {CA : dcoded A}
    (y : Y) (m : M A) (k : A -> M B) (R : A -> ocaml_state -> Prop)
    (Q : B -> ocaml_state -> Prop) (n : nat) (s : ocaml_state) :
  call_keeps St y m -> ok St s -> held St s y -> wp m R any_exn n s ->
  (forall (a : A) (s' : ocaml_state),
     R a s' -> ok St s' -> held St s' a -> grows St s s' -> stays St s s' ->
     wp (k a) Q any_exn n s') ->
  wp (bind m k) Q any_exn n s.
Proof.
  intros Hk Hok Hy Hm Hrest. apply wp_bind.
  pose proof (wp_conj m _ _ _ _ n s (Hk n s Hok Hy) Hm) as H.
  eapply wp_weaken; [exact H | | intros e s' _; exact I].
  intros a s' [[Hok' [Ha [Hg Hst]]] HR]. exact (Hrest a s' HR Hok' Ha Hg Hst).
Qed.

(* THE LAST STEP: the same, of a call that ends the walk. *)
Lemma wp_end (St : states) {Y A : Type} {CY : dcoded Y} {CA : dcoded A}
    (y : Y) (m : M A) (R Q : A -> ocaml_state -> Prop) (n : nat)
    (s : ocaml_state) :
  call_keeps St y m -> ok St s -> held St s y -> wp m R any_exn n s ->
  (forall (a : A) (s' : ocaml_state),
     R a s' -> ok St s' -> held St s' a -> grows St s s' -> stays St s s' ->
     Q a s') ->
  wp m Q any_exn n s.
Proof.
  intros Hk Hok Hy Hm Hrest.
  pose proof (wp_conj m _ _ _ _ n s (Hk n s Hok Hy) Hm) as H.
  eapply wp_weaken; [exact H | | intros e s' _; exact I].
  intros a s' [[Hok' [Ha [Hg Hst]]] HR]. exact (Hrest a s' HR Hok' Ha Hg Hst).
Qed.

(* A step of which only that it keeps is used. *)
Lemma wp_true {A : Type} (m : M A) (n : nat) (s : ocaml_state) :
  wp m (fun _ _ => True) any_exn n s.
Proof. apply wp_any; intros; exact I. Qed.

(* [bind] is associative under [wp]. *)
Lemma wp_bind_assoc {A B C : Type} (m : M A) (f : A -> M B)
    (k : B -> M C) (Q : C -> ocaml_state -> Prop)
    (E : exn -> ocaml_state -> Prop) (n : nat) (s : ocaml_state) :
  wp (bind m (fun a => bind (f a) k)) Q E n s -> wp (bind (bind m f) k) Q E n s.
Proof.
  unfold wp. rewrite !run_bind.
  destruct (run m n s); simpl; try rewrite run_bind; auto.
Qed.

(* What a state holds, a later state that grows from it holds. *)
Lemma held_later (St : states) {A : Type} {C : dcoded A} (s s' : ocaml_state)
    (v : A) :
  held St s v -> grows St s s' -> held St s' v.
Proof.
  intros H G. exact (G (@code_of _ _ _ _ A C) (@into _ _ _ _ A C v) H).
Qed.

(* WHAT IS HELD OF A PAIR, AN OPTION AND A LIST, at their codes: by
   computation. *)
Lemma held_pair_at (St : states) (ca cb : dcode) (s : ocaml_state)
    (a : dEl ca) (b : dEl cb) :
  held St s (a, b) <-> held St s a /\ held St s b.
Proof. reflexivity. Qed.

Lemma held_some_at (St : states) (ca : dcode) (s : ocaml_state)
    (a : dEl ca) :
  held St s (Some a) <-> held St s a.
Proof. reflexivity. Qed.

Lemma held_cons_at (St : states) (ca : dcode) (s : ocaml_state)
    (a : dEl ca) (l : list (dEl ca)) :
  held St s (a :: l) <-> held St s a /\ held St s l.
Proof. reflexivity. Qed.

(* THE READINGS CARRIED ALONG THE WALK, both ways, for a value held at
   the earlier state. *)
Lemma simple_reads_later (St : states) (Rs : ocaml_state -> readings)
    (F : readings_follow St Rs) (s s' : ocaml_state)
    (v : SimplifyPort.decl.Simple.t) (m : FlambdaModel.simple) :
  simple_reads (Rs s) v m -> stays St s s' -> held St s v ->
  simple_reads (Rs s') v m.
Proof.
  intros H Hst Hv. unfold simple_reads.
  rewrite (simple_follows St Rs F s s' v Hst Hv). exact H.
Qed.

Lemma simple_reads_earlier (St : states) (Rs : ocaml_state -> readings)
    (F : readings_follow St Rs) (s s' : ocaml_state)
    (v : SimplifyPort.decl.Simple.t) (m : FlambdaModel.simple) :
  simple_reads (Rs s') v m -> stays St s s' -> held St s v ->
  simple_reads (Rs s) v m.
Proof.
  intros H Hst Hv. unfold simple_reads.
  rewrite <- (simple_follows St Rs F s s' v Hst Hv). exact H.
Qed.

Lemma type_reads_later (St : states) (Rs : ocaml_state -> readings)
    (F : readings_follow St Rs) (s s' : ocaml_state)
    (t : SimplifyPort.decl.Flambda2_types.t)
    (m : OxCamlFlambda2Types.FlambdaTypeGrammar.flambda_type) :
  type_reads (Rs s) t m -> stays St s s' -> held St s t ->
  type_reads (Rs s') t m.
Proof.
  intros H Hst Hv. unfold type_reads.
  rewrite (type_follows St Rs F s s' t Hst Hv). exact H.
Qed.

Lemma type_reads_earlier (St : states) (Rs : ocaml_state -> readings)
    (F : readings_follow St Rs) (s s' : ocaml_state)
    (t : SimplifyPort.decl.Flambda2_types.t)
    (m : OxCamlFlambda2Types.FlambdaTypeGrammar.flambda_type) :
  type_reads (Rs s') t m -> stays St s s' -> held St s t ->
  type_reads (Rs s) t m.
Proof.
  intros H Hst Hv. unfold type_reads.
  rewrite <- (type_follows St Rs F s s' t Hst Hv). exact H.
Qed.

Lemma env_reads_later (St : states) (Rs : ocaml_state -> readings)
    (F : readings_follow St Rs) (s s' : ocaml_state)
    (te : SimplifyPort.decl.Flambda2_types.Typing_env.t)
    (tenv : OxCamlFlambda2Types.FlambdaTypingEnv.Typing_env.t) :
  env_reads (Rs s) te tenv -> stays St s s' -> held St s te ->
  env_reads (Rs s') te tenv.
Proof.
  intros H Hst Hv. exact (proj2 (env_follows St Rs F s s' te tenv Hst Hv) H).
Qed.

Lemma env_reads_earlier (St : states) (Rs : ocaml_state -> readings)
    (F : readings_follow St Rs) (s s' : ocaml_state)
    (te : SimplifyPort.decl.Flambda2_types.Typing_env.t)
    (tenv : OxCamlFlambda2Types.FlambdaTypingEnv.Typing_env.t) :
  env_reads (Rs s') te tenv -> stays St s s' -> held St s te ->
  env_reads (Rs s) te tenv.
Proof.
  intros H Hst Hv. exact (proj1 (env_follows St Rs F s s' te tenv Hst Hv) H).
Qed.

Lemma variable_later (St : states) (Rs : ocaml_state -> readings)
    (F : readings_follow St Rs) (s s' : ocaml_state)
    (dacc : SimplifyPort.decl.Downwards_acc.t)
    (x : SimplifyPort.decl.Bound_var.t)
    (o : option SimplifyPort.decl.Flambda2_types.t) :
  type_of_variable (Rs s) dacc x = o -> stays St s s' -> held St s (dacc, x)
  -> type_of_variable (Rs s') dacc x = o.
Proof.
  intros H Hst Hv. rewrite (variable_follows St Rs F s s' dacc x Hst Hv).
  exact H.
Qed.

(* THE TACTICS. [L] is a proof of [stays_laws St], [F] of
   [readings_follow St Rs]. They search the context for the facts that
   the steps of the walk leave: [stays] and [grows] of each step, and
   what each state holds. The codes of a pair, an option or a list are
   found from the types of their parts. *)

(* [stays St a b], by the chain of the steps from [a]. *)
Ltac stays_chain L :=
  match goal with
  | |- stays ?St ?a ?a => exact (stays_refl St L a)
  | H : stays ?St ?a ?b |- stays ?St ?a ?b => exact H
  | H : stays ?St ?a ?b |- stays ?St ?a ?c =>
      apply (stays_trans St L a b c H); stays_chain L
  end.

(* [grows St a b], the same. *)
Ltac grows_chain :=
  match goal with
  | |- grows ?St ?a ?a => exact (grows_refl St a)
  | H : grows ?St ?a ?b |- grows ?St ?a ?b => exact H
  | H : grows ?St ?a ?b |- grows ?St ?a ?c =>
      apply (grows_trans St a b c H); grows_chain
  end.

(* Split each fact [held] of a pair in the context. *)
Ltac held_split L :=
  repeat match goal with
  | H : held ?St ?s (?a, ?b) |- _ =>
      let ta := type of a in let tb := type of b in
      let ca := decl_code ta in let cb := decl_code tb in
      apply (proj1 (held_pair_at St ca cb s a b)) in H; destruct H
  end.

(* [held St s v]: by the laws, then by a fact of [v] at an earlier state
   that [s] grows from, then by computation (a literal, whose type may
   be written [dEl] of its code). *)
Ltac held_solve L :=
  match goal with
  | |- held ?St ?s (?a, ?b) =>
      let ta := type of a in let tb := type of b in
      let ca := decl_code ta in let cb := decl_code tb in
      apply (proj2 (held_pair_at St ca cb s a b)); split; held_solve L
  | |- held ?St ?s (Some ?a) =>
      let ta := type of a in let ca := decl_code ta in
      apply (proj2 (held_some_at St ca s a)); held_solve L
  | |- held ?St ?s (?a :: ?l) =>
      let ta := type of a in let ca := decl_code ta in
      apply (proj2 (held_cons_at St ca s a l)); split; held_solve L
  | |- held ?St ?s None => exact I
  | |- held ?St ?s nil => exact I
  | |- held ?St ?s tt => exact I
  | |- @held ?St bool _ ?s _ => exact I
  | |- held ?St ?s true => exact I
  | |- held ?St ?s false => exact I
  | H : held ?St ?s ?v |- held ?St ?s ?v => exact H
  | H : held ?St ?s0 ?v |- held ?St ?s ?v =>
      apply (held_later St s0 s v H); grows_chain
  | |- held _ _ _ => exact I
  end.

(* The facts left to a step: what the state holds, and, of a claim in
   the form of a call after another ([later_ok]), that the state comes
   after the state that the claim names. *)
Ltac walk_side L :=
  first [ assumption | held_solve L | (cbv beta; stays_chain L) ].

(* ONE STEP of the walk, by [K] (the call keeps) and nothing known of
   the answer; or by [K] and the claim [C] (of the form
   [if_returns_ok]). Then [intros] of the answer, the state after and
   (with a claim) what the claim says. *)
Ltac walk_assoc :=
  repeat match goal with
  | |- wp (bind (bind _ _) _) _ _ _ _ => apply wp_bind_assoc
  end.

Tactic Notation "walk" constr(L) open_constr(K) "as" ident(a) ident(s') :=
  walk_assoc;
  eapply (wp_step _ _ _ _ _ _ _ _ K);
  [ walk_side L | walk_side L | apply wp_true | ];
  intros a s' _ ? ? ? ?.

Tactic Notation "walk" constr(L) open_constr(K) "with" open_constr(C)
    "as" ident(a) ident(s') ident(H) :=
  walk_assoc;
  eapply (wp_step _ _ _ _ _ _ _ _ K);
  [ walk_side L | walk_side L | eapply C; walk_side L | ];
  intros a s' H ? ? ? ?; cbv beta in H.

(* THE LAST STEP, by [K] and the claim [C]. *)
Tactic Notation "walk_end" constr(L) open_constr(K) "with" open_constr(C)
    "as" ident(a) ident(s') ident(H) :=
  eapply (wp_end _ _ _ _ _ _ _ K);
  [ walk_side L | walk_side L | eapply C; walk_side L | ];
  intros a s' H ? ? ? ?; cbv beta in H.

(* A READING AT AN EARLIER STATE, CARRIED to the state of the goal. *)
Ltac carry F L H :=
  first
    [ apply (simple_reads_later _ _ F _ _ _ _ H)
    | apply (type_reads_later _ _ F _ _ _ _ H)
    | apply (env_reads_later _ _ F _ _ _ _ H)
    | apply (variable_later _ _ F _ _ _ _ _ H) ];
  [ stays_chain L | held_solve L ].

(* ======================================================================== *)
(* THE WALK, MORE                                                           *)
(* ======================================================================== *)

(* Two facts of one run. *)
Lemma wp_and {A : Type} (m : M A) (Q1 Q2 : A -> ocaml_state -> Prop)
    (n : nat) (s : ocaml_state) :
  wp m Q1 any_exn n s -> wp m Q2 any_exn n s ->
  wp m (fun a s' => Q1 a s' /\ Q2 a s') any_exn n s.
Proof. unfold wp, any_exn. destruct (run m n s); simpl; auto. Qed.

(* ONE STEP WITH TWO FACTS of what the call returns. *)
Lemma wp_step2 (St : states) {Y A B : Type} {CY : dcoded Y} {CA : dcoded A}
    (y : Y) (m : M A) (k : A -> M B) (R1 R2 : A -> ocaml_state -> Prop)
    (Q : B -> ocaml_state -> Prop) (n : nat) (s : ocaml_state) :
  call_keeps St y m -> ok St s -> held St s y ->
  wp m R1 any_exn n s -> wp m R2 any_exn n s ->
  (forall (a : A) (s' : ocaml_state),
     R1 a s' -> R2 a s' -> ok St s' -> held St s' a -> grows St s s' ->
     stays St s s' -> wp (k a) Q any_exn n s') ->
  wp (bind m k) Q any_exn n s.
Proof.
  intros Hk Hok Hy H1 H2 Hrest.
  apply (wp_step St y m k (fun a s' => R1 a s' /\ R2 a s') Q n s Hk Hok Hy
           (wp_and m R1 R2 n s H1 H2)).
  intros a s' [Ha1 Ha2]. exact (Hrest a s' Ha1 Ha2).
Qed.

Tactic Notation "walk2" constr(L) open_constr(K) "with" open_constr(C1)
    "and" open_constr(C2) "as" ident(a) ident(s') ident(H1) ident(H2) :=
  walk_assoc;
  eapply (wp_step2 _ _ _ _ _ _ _ _ _ K);
  [ walk_side L | walk_side L | eapply C1; walk_side L
  | eapply C2; walk_side L | ];
  intros a s' H1 H2 ? ? ? ?; cbv beta in H1, H2.

(* A STEP WHOSE EXCEPTION IS CAUGHT: the raise side goes to [E]. An
   exception is held at every state ([held St s' e] is True); nothing
   is said of its payload. *)
Lemma wp_step_e (St : states) {Y A B : Type} {CY : dcoded Y}
    {CA : dcoded A} (y : Y) (m : M A) (k : A -> M B)
    (R : A -> ocaml_state -> Prop) (Q : B -> ocaml_state -> Prop)
    (E : exn -> ocaml_state -> Prop) (n : nat) (s : ocaml_state) :
  call_keeps St y m -> ok St s -> held St s y -> wp m R any_exn n s ->
  (forall (a : A) (s' : ocaml_state),
     R a s' -> ok St s' -> held St s' a -> grows St s s' -> stays St s s' ->
     wp (k a) Q E n s') ->
  (forall (e : exn) (s' : ocaml_state),
     ok St s' -> held St s' e -> grows St s s' -> stays St s s' -> E e s') ->
  wp (bind m k) Q E n s.
Proof.
  intros Hk Hok Hy Hm Hrest Hexn. apply wp_bind.
  pose proof (wp_conj m _ _ _ _ n s (Hk n s Hok Hy) Hm) as H.
  eapply wp_weaken; [exact H | | ].
  - intros a s' [[Hok' [Ha [Hg Hst]]] HR]. exact (Hrest a s' HR Hok' Ha Hg Hst).
  - intros e s' [[Hok' [He [Hg Hst]]] _]. exact (Hexn e s' Hok' He Hg Hst).
Qed.

(* THE LAST STEP, the same. *)
Lemma wp_end_e (St : states) {Y A : Type} {CY : dcoded Y} {CA : dcoded A}
    (y : Y) (m : M A) (R Q : A -> ocaml_state -> Prop)
    (E : exn -> ocaml_state -> Prop) (n : nat) (s : ocaml_state) :
  call_keeps St y m -> ok St s -> held St s y -> wp m R any_exn n s ->
  (forall (a : A) (s' : ocaml_state),
     R a s' -> ok St s' -> held St s' a -> grows St s s' -> stays St s s' ->
     Q a s') ->
  (forall (e : exn) (s' : ocaml_state),
     ok St s' -> held St s' e -> grows St s s' -> stays St s s' -> E e s') ->
  wp m Q E n s.
Proof.
  intros Hk Hok Hy Hm Hrest Hexn.
  pose proof (wp_conj m _ _ _ _ n s (Hk n s Hok Hy) Hm) as H.
  eapply wp_weaken; [exact H | | ].
  - intros a s' [[Hok' [Ha [Hg Hst]]] HR]. exact (Hrest a s' HR Hok' Ha Hg Hst).
  - intros e s' [[Hok' [He [Hg Hst]]] _]. exact (Hexn e s' Hok' He Hg Hst).
Qed.

(* A DECLARED CALL THAT RUNS AS ITS TEXT, at one state. *)
Lemma via_text_wp {A C : Type} (m : M A) (read : A -> C) (text : M C)
    (Q' : C -> ocaml_state -> Prop) (n : nat) (s : ocaml_state) :
  runs_as_text m read text -> wp text Q' any_exn n s ->
  wp m (fun a s' => Q' (read a) s') any_exn n s.
Proof.
  intros H HQ. specialize (H n s). unfold wp, ends in *.
  rewrite <- H in HQ. rewrite run_bind in HQ.
  destruct (run m n s) as [a s' | e s' | ]; [ | exact I | exact I].
  rewrite run_ret in HQ. exact HQ.
Qed.

(* THE FRAME OF A CALL: a call that keeps from the states that hold its
   input keeps from those that hold more (at the codes of the frame and
   of the input). *)
Lemma call_keeps_frame (St : states) (cw cy : dcode) {A : Type}
    {CA : dcoded A} (w : dEl cw) (y : dEl cy) (m : M A) :
  call_keeps St y m -> call_keeps St (w, y) m.
Proof.
  intros H n s Hok [_ Hy]. exact (H n s Hok Hy).
Qed.

(* A READING CARRIED TO A NAMED STATE, as a new hypothesis (where the
   type of the term is not known, as under a conjunction). *)
Tactic Notation "carry_to" constr(F) constr(L) constr(H) constr(s')
    "as" ident(H') :=
  lazymatch type of H with
  | simple_reads (?Rs _) ?v ?m =>
      assert (H' : simple_reads (Rs s') v m) by carry F L H
  | type_reads (?Rs _) ?v ?m =>
      assert (H' : type_reads (Rs s') v m) by carry F L H
  | env_reads (?Rs _) ?te ?tenv =>
      assert (H' : env_reads (Rs s') te tenv) by carry F L H
  | type_of_variable (?Rs _) ?d ?x = ?o =>
      assert (H' : type_of_variable (Rs s') d x = o) by carry F L H
  end.
