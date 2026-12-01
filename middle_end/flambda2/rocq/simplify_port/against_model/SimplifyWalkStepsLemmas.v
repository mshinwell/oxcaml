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

(* Steps of the walk through a text, of the monad: a pure call, a call
   that runs as the return of a value, a fold of a list, an assertion,
   the three ways of [bind]; and what [kept] of contracts/List.v keeps.
   Nothing here needs review: no statement of a unit is here. *)

From Stdlib Require Import ZArith Bool List Lia.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Simplify_binary_primitive.
Require SimplifyPort.env.Downwards_acc SimplifyPort.env.Downwards_env.
From SimplifyPort.decl Require Bound_var Debuginfo Downwards_acc
  Downwards_env Flambda Flambda2_types Flambda_kind Flambda_primitive
  Number_adjuncts Or_invalid Reg_width_const Simple Simplified_named
  Simplify_primitive_result Target_system.
From SimplifyPort.contracts Require List.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaPrimitiveSpec.
From OxCamlFlambda2 Require FlambdaPrimitiveModel.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar FlambdaTypingEnv
  FlambdaMeetSpec FlambdaProvers FlambdaProversSpec FlambdaTypingEnvSpec
  FlambdaSimplifyArithSpec FlambdaSimplifyArithProofs.
From SimplifyPortAgainstModel Require Import FlambdaModelPrimitiveRunsSpec
  FlambdaModelPrimitiveRunsProofs FlambdaModelIntArithOtherPrimitiveSpec
  FlambdaModelIntArithOtherPrimitiveProofs FlambdaModelArgumentFitsSpec
  FlambdaModelArgumentFitsProofs FlambdaModelArgumentInTermsSpec
  FlambdaModelArgumentInTermsProofs FlambdaModelIntArithKindsSpec
  FlambdaModelIntArithKindsProofs SimplifyMachineSpec SimplifyMachineProofs
  SimplifyCodesSpec SimplifyCodesDecl SimplifyStatesSpec SimplifyStatesProofs
  SimplifyReachedSpec SimplifyReachedProofs SimplifyDeclCallsSpec
  SimplifyTextValuesSpec SimplifyTextCallsSpec SimplifyListTactics
  SimplifyHeldLawsSpec SimplifyHeldLawsProofs SimplifyApplyContProofs
  SimplifyValueTextsStatesSpec SimplifyValueTextsStatesProofs
  SimplifyBinaryIntArithKindsCorrectSpec.
From SimplifyPortAgainstModel Require Import SimplifyExprContractsSpec
  FlambdaPortIntArithTableSpec FlambdaPortIntArithInvalidSpec.
Import ListNotations.

Local Open Scope Z_scope.

Module DAt := SimplifyPort.env.Downwards_acc.
Module DEt := SimplifyPort.env.Downwards_env.

(* ======================================================================== *)
(* 1. Of the monad                                                          *)
(* ======================================================================== *)

(* A pure call, of every state. *)
Lemma pure_wp {A : Type} (m : M A) (P : A -> Prop) (n : nat)
    (s : ocaml_state) :
  pure_if_returns m P -> wp m (fun a s' => P a /\ s' = s) any_exn n s.
Proof.
  intros H. eapply wp_weaken; [ exact (H n s) | | ].
  - intros a s' Ha. exact Ha.
  - intros e s' [].
Qed.

(* A STEP BY A PURE CALL: the rest from the same state. *)
Lemma wp_pure_step {A B : Type} (m : M A) (k : A -> M B) (P : A -> Prop)
    (Q : B -> ocaml_state -> Prop) (n : nat) (s : ocaml_state) :
  pure_if_returns m P ->
  (forall a : A, P a -> wp (k a) Q any_exn n s) ->
  wp (bind m k) Q any_exn n s.
Proof.
  intros Hm Hk. apply wp_bind.
  eapply wp_weaken; [ exact (pure_wp m P n s Hm) | | ].
  - intros a s' [Ha ->]. exact (Hk a Ha).
  - intros e s' _. exact I.
Qed.

(* THE LAST STEP BY A PURE CALL. *)
Lemma wp_pure_end {A : Type} (m : M A) (P : A -> Prop)
    (Q : A -> ocaml_state -> Prop) (n : nat) (s : ocaml_state) :
  pure_if_returns m P -> (forall a : A, P a -> Q a s) -> wp m Q any_exn n s.
Proof.
  intros Hm Hk.
  eapply wp_weaken; [ exact (pure_wp m P n s Hm) | | ].
  - intros a s' [Ha ->]. exact (Hk a Ha).
  - intros e s' _. exact I.
Qed.

(* A step of which nothing is known: the rest from every state. *)
Lemma wp_any_step {A B : Type} (m : M A) (k : A -> M B)
    (Q : B -> ocaml_state -> Prop) (n : nat) (s : ocaml_state) :
  (forall (a : A) (s' : ocaml_state), wp (k a) Q any_exn n s') ->
  wp (bind m k) Q any_exn n s.
Proof.
  intros Hk. apply wp_bind. apply wp_any; [ exact Hk | intros; exact I ].
Qed.

(* Two computations that run alike have the same [wp] after [bind]. *)
Lemma wp_bind_runs_alike {A B : Type} (m m' : M A) (k : A -> M B)
    (Q : B -> ocaml_state -> Prop) (n : nat) (s : ocaml_state) :
  run m n s = run m' n s ->
  wp (bind m' k) Q any_exn n s -> wp (bind m k) Q any_exn n s.
Proof.
  intros E H. unfold wp in *. rewrite run_bind in *. rewrite E. exact H.
Qed.

(* A run that returned at the same state, then the rest. *)
Lemma wp_bind_returned' {A B : Type} (m : M A) (k : A -> M B)
    (Q : B -> ocaml_state -> Prop) (n : nat) (s : ocaml_state) (a : A) :
  run m n s = Returned a s -> wp (k a) Q any_exn n s ->
  wp (bind m k) Q any_exn n s.
Proof. intros E H. unfold wp in *. rewrite run_bind, E. exact H. Qed.

(* THE FOLD OF A LIST, by an invariant over what is left of the list. *)
Lemma wp_fold_of_list {E A B : Type} (f : E -> A -> M A) (k : A -> M B)
    (P : A -> ocaml_state -> list E -> Prop) (Q : B -> ocaml_state -> Prop)
    (n : nat) :
  (forall (e : E) (a : A) (s : ocaml_state) (rest : list E),
     P a s (e :: rest) ->
     wp (f e a) (fun a' s' => P a' s' rest) any_exn n s) ->
  (forall (a : A) (s : ocaml_state), P a s [] -> wp (k a) Q any_exn n s) ->
  forall (l : list E) (a : A) (s : ocaml_state),
    P a s l -> wp (bind (fold_of_list f l a) k) Q any_exn n s.
Proof.
  intros Hstep Hend l. induction l as [ | e l IH ]; intros a s HP.
  - cbn [fold_of_list]. apply wp_bind. apply wp_ret. exact (Hend a s HP).
  - cbn [fold_of_list]. apply wp_bind_assoc. apply wp_bind.
    eapply wp_weaken; [ exact (Hstep e a s l HP) | | intros; exact I ].
    intros a' s' HP'. exact (IH a' s' HP').
Qed.


(* [bind] is associative under [wp], the other way. *)
Lemma wp_bind_assoc_rev {A B C : Type} (m : M A) (f : A -> M B)
    (k : B -> M C) (Q : C -> ocaml_state -> Prop)
    (E : exn -> ocaml_state -> Prop) (n : nat) (s : ocaml_state) :
  wp (bind (bind m f) k) Q E n s -> wp (bind m (fun a => bind (f a) k)) Q E n s.
Proof.
  unfold wp. rewrite !run_bind.
  destruct (run m n s); simpl; try rewrite run_bind; auto.
Qed.

(* A call that runs as the return of a value: it answers the value at
   the same state. *)
Lemma rat_wp {A C : Type} (m : M A) (read : A -> C) (c : C) (n : nat)
    (s : ocaml_state) :
  runs_as_text m read (ret c) ->
  wp m (fun a s' => read a = c /\ s' = s) any_exn n s.
Proof.
  intros H. specialize (H n s). unfold wp.
  rewrite run_bind, run_ret in H.
  destruct (run m n s) as [a s' | e s' | ]; try discriminate; simpl.
  rewrite run_ret in H. injection H as <- <-. split; reflexivity.
Qed.

(* A pure call: of every state it raises nothing. *)
Lemma pure_bind {A B : Type} (m : M A) (k : A -> M B) (P : A -> Prop)
    (Q : B -> Prop) :
  pure_if_returns m P -> (forall a : A, P a -> pure_if_returns (k a) Q) ->
  pure_if_returns (bind m k) Q.
Proof.
  intros Hm Hk n s. apply wp_bind.
  eapply wp_weaken; [ exact (Hm n s) | | intros e s' [] ].
  intros a s' [Ha ->]. exact (Hk a Ha n s).
Qed.

Lemma pure_ret {A : Type} (a : A) (Q : A -> Prop) :
  Q a -> pure_if_returns (ret a) Q.
Proof. intros H n s. apply wp_ret. split; [ exact H | reflexivity ]. Qed.

Lemma pure_weaken {A : Type} (m : M A) (P Q : A -> Prop) :
  pure_if_returns m P -> (forall a : A, P a -> Q a) -> pure_if_returns m Q.
Proof.
  intros Hm H n s. eapply wp_weaken; [ exact (Hm n s) | | intros e s' [] ].
  intros a s' [Ha ->]. split; [ exact (H a Ha) | reflexivity ].
Qed.

(* A list each element of which is held is held (at its code). *)
Lemma held_of_all (St : states) (ca : dcode) (s : ocaml_state)
    (l : list (dEl ca)) :
  (forall a : dEl ca, In a l -> held St s a) -> held St s l.
Proof.
  induction l as [ | a l IH ]; intros H; [ exact I | ].
  apply (proj2 (held_cons_at St ca s a l)). split.
  - exact (H a (or_introl eq_refl)).
  - apply IH. intros b Hb. exact (H b (or_intror Hb)).
Qed.

(* What [kept] keeps: the values of the elements it keeps, and as many
   as the list only where it keeps every element. *)
Lemma kept_in {A B : Type} (g : A -> option B) (l : list A) (b : B) :
  In b (SimplifyPort.contracts.List.kept g l)
  <-> exists a : A, In a l /\ g a = Some b.
Proof.
  induction l as [ | a l IH ]; cbn [SimplifyPort.contracts.List.kept].
  - split; [ intros [] | intros (a & [] & _) ].
  - destruct (g a) as [b' | ] eqn:Hg.
    + cbn [In]. rewrite IH. split.
      * intros [<- | (a' & Ha' & Hg')];
          [ exists a; split; [ left; reflexivity | exact Hg ]
          | exists a'; split; [ right; exact Ha' | exact Hg' ] ].
      * intros (a' & [<- | Ha'] & Hg');
          [ left; rewrite Hg in Hg'; injection Hg' as ->; reflexivity
          | right; exists a'; split; [ exact Ha' | exact Hg' ] ].
    + rewrite IH. split.
      * intros (a' & Ha' & Hg'). exists a'. split; [ right; exact Ha' | ].
        exact Hg'.
      * intros (a' & [<- | Ha'] & Hg');
          [ rewrite Hg in Hg'; discriminate Hg'
          | exists a'; split; [ exact Ha' | exact Hg' ] ].
Qed.

Lemma kept_length {A B : Type} (g : A -> option B) (l : list A) :
  Datatypes.length (SimplifyPort.contracts.List.kept g l)
  = Datatypes.length l ->
  forall a : A, In a l -> exists b : B, g a = Some b.
Proof.
  assert (Hle : forall l' : list A,
    (Datatypes.length (SimplifyPort.contracts.List.kept g l')
     <= Datatypes.length l')%nat).
  { induction l' as [ | a l' IH ]; cbn [SimplifyPort.contracts.List.kept];
      [ apply le_n | destruct (g a); cbn; lia ]. }
  induction l as [ | a l IH ]; cbn [SimplifyPort.contracts.List.kept];
    intros Hlen a' Ha'; [ destruct Ha' | ].
  destruct (g a) as [b | ] eqn:Hg.
  - cbn in Hlen. injection Hlen as Hlen.
    destruct Ha' as [<- | Ha']; [ exists b; exact Hg | exact (IH Hlen a' Ha') ].
  - exfalso. cbn in Hlen. specialize (Hle l). lia.
Qed.

(* A step with a named postcondition. *)
Lemma wp_bind_post {A B : Type} (m : M A) (k : A -> M B)
    (R : A -> ocaml_state -> Prop) (Q : B -> ocaml_state -> Prop) (n : nat)
    (s : ocaml_state) :
  wp m R any_exn n s ->
  (forall (a : A) (s' : ocaml_state), R a s' -> wp (k a) Q any_exn n s') ->
  wp (bind m k) Q any_exn n s.
Proof.
  intros Hm Hk. apply wp_bind.
  eapply wp_weaken; [ exact Hm | exact Hk | intros; exact I ].
Qed.

(* A fact under a premise. *)
Lemma wp_under {A : Type} (P : Prop) (m : M A)
    (R : A -> ocaml_state -> Prop) (n : nat) (s : ocaml_state) :
  (P -> wp m R any_exn n s) -> wp m (fun a s' => P -> R a s') any_exn n s.
Proof. unfold wp, any_exn. destruct (run m n s); simpl; auto. Qed.

(* Three steps, the inner two taken together. *)
Lemma wp_assoc3 {A B C D : Type} (m : M A) (f : A -> M B) (g : B -> M C)
    (k : C -> M D) (Q : D -> ocaml_state -> Prop)
    (E : exn -> ocaml_state -> Prop) (n : nat) (s : ocaml_state) :
  wp (bind (bind m f) (fun b => bind (g b) k)) Q E n s ->
  wp (bind m (fun a => bind (bind (f a) g) k)) Q E n s.
Proof.
  unfold wp. rewrite !run_bind.
  destruct (run m n s) as [a s1 | e s1 | ]; cbv beta iota;
    try exact (fun h => h).
  rewrite !run_bind.
  destruct (run (f a) n s1) as [b s2 | e s2 | ]; cbv beta iota;
    try exact (fun h => h).
  all: try (rewrite run_bind; exact (fun h => h)).
Qed.

(* An assertion: the rest where it holds. *)
Lemma wp_bind_assert {B : Type} (b : bool) (k : unit -> M B)
    (Q : B -> ocaml_state -> Prop) (n : nat) (s : ocaml_state) :
  (b = true -> wp (k tt) Q any_exn n s) ->
  wp (bind (assert_ b) k) Q any_exn n s.
Proof.
  intros H. destruct b.
  - apply wp_bind. apply wp_ret. exact (H eq_refl).
  - unfold wp. rewrite run_bind. unfold assert_.
    unfold raise_exn. cbn. exact I.
Qed.

(* A pure call that keeps: its answer is held at the same state. *)
Lemma wp_pure_keeps {X A B : Type} {CX : dcoded X} {CA : dcoded A}
    (St : states) (x : X) (m : M A) (P : A -> Prop) (k : A -> M B)
    (Q : B -> ocaml_state -> Prop) (n : nat) (s : ocaml_state) :
  call_keeps St x m -> pure_if_returns m P -> ok St s -> held St s x ->
  (forall a : A, P a -> held St s a -> wp (k a) Q any_exn n s) ->
  wp (bind m k) Q any_exn n s.
Proof.
  intros Hk Hp Hok Hx Hrest. apply wp_bind.
  pose proof (wp_conj m _ _ _ _ n s (Hk n s Hok Hx) (Hp n s)) as H.
  eapply wp_weaken; [ exact H | | intros; exact I ].
  intros a s' [[_ [Ha _]] [HP ->]]. exact (Hrest a HP Ha).
Qed.
