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

(* The proofs of SimplifyUnaryArithKnownStatesSpec.v. THE WALK steps
   through the text of the tagged instance once, in the branch of
   [Known_result]: each call of the list keeps the states (the lemmas
   [keeps_...]); the map keeps by the premise [map_keeps], its function
   by its place in the list; the assertion by [wp_assert_step]; the
   operation is taken apart (two cases, the same walk). The nest is
   taken level by level, each at the state where the call before ended.
   The type answered by [these_unboxed] is read at the state after it,
   which is the state of the call of [DA.add_variable]; the reading of
   the typing environment of the text of the accumulator is the start's
   at that state; the freedom of the variable is carried there by
   [kl_variable_follows]; the type of the variable returned is carried
   to the state after [SPR.create] by [kl_variable_follows],
   [kl_type_follows] and [kl_variable_type_held].

   This file follows no file of the compiler. *)

(* THE PART FROM HERE TO THE NEXT LINE OF EQUALS SIGNS WAS A FILE OF ITS
   OWN before it was put in this file (its head comment, the
   files that it requires, and its text): the equivalences and the
   givings of the premises. *)

(* The equivalences and the givings of SimplifyUnaryArithKnownStatesSpec.v:
   each premise of the unit over a machine, at the machine of the text,
   is its form of the states (field by field; a field of one call by
   [port_if_returns_ok_iff], a nest by [port_later_ok_iff] level by
   level, the keeping of the map by [port_call_keeps_iff] at both of
   its calls); the larger groups give the laws and the claims (one
   way).

   This file follows no file of the compiler. *)

From Stdlib Require Import ZArith List.
From SimplifyPort Require Import Port_monad Kit_laws.
From SimplifyPortAgainstModel Require Import SimplifyMachineSpec
  SimplifyCodesSpec SimplifyCodesDecl SimplifyStatesSpec SimplifyStatesProofs
  SimplifyStateLawsSpec SimplifyMakersStatesSpec
  SimplifyDefinitionsStatesSpec SimplifyUnaryArithKnownStatesSpec.

Theorem port_known_answered_iff : port_known_answered_iff_statement.
Proof.
  intros St A prover dacc arg_ty s0. apply iff_sym.
  unfold port_known_answered_calls, ganswered_with, known_answered_calls.
  pose (c1 := dcode_of DA.t).
  apply (port_later_ok_iff St s0 c1 _ dacc). intros _ te s1.
  pose (c2 := dcode_of (T.Typing_env.t * T.t)).
  exact
    (port_later_ok_iff St s1 c2 _ (te, arg_ty) _ _ _
       (fun _ _ _ => iff_refl _)).
Qed.

Theorem port_known_start_iff : port_known_start_iff_statement.
Proof.
  intros St Rs Xs dacc arg_ty x tenv s.
  unfold port_known_start, gknown_start, known_start.
  split; intros (H1 & H2 & H3 & H4);
    (split; [exact H1 | split; [exact H2 | split; [exact H3 | ]]]).
  - exact (proj1 (port_known_answered_iff St _ NT.unboxed_prover dacc arg_ty
                    s) H4).
  - exact (proj2 (port_known_answered_iff St _ NT.unboxed_prover dacc arg_ty
                    s) H4).
Qed.

Theorem port_map_keeps_iff : port_map_keeps_iff_statement.
Proof.
  intros St. unfold port_map_keeps, gmap_keeps, map_keeps.
  pose (cn := dcode_of Num.t). pose (cs := dcode_of Num.Set_.t).
  split; intros H g set Hg.
  - apply (proj2 (port_call_keeps_iff St cs cs set (NT.Num.Set_.map g set))).
    apply H. intro a.
    exact (proj1 (port_call_keeps_iff St cn cn a (g a)) (Hg a)).
  - apply (proj1 (port_call_keeps_iff St cs cs set (NT.Num.Set_.map g set))).
    apply H. intro a.
    exact (proj2 (port_call_keeps_iff St cn cn a (g a)) (Hg a)).
Qed.

Theorem port_known_laws_iff : port_known_laws_iff_statement.
Proof.
  intros St Rs. unfold port_known_laws.
  split; intros [H1 H2 H3]; constructor;
    [exact H1 | exact H2 | exact H3 | exact H1 | exact H2 | exact H3].
Qed.

Theorem port_known_claims_iff : port_known_claims_iff_statement.
Proof.
  intros St Rs Xs. unfold port_known_claims.
  pose (c_res := dcode_of (Named.t * bool * DA.t)).
  pose (c_set := dcode_of Num.Set_.t).
  pose (c_var := dcode_of (DA.t * Bound_var.t * T.t)).
  split; intros [H1 H2 H3 H4 H5]; constructor.
  - intros term b dacc.
    exact (proj2 (port_if_returns_ok_iff St c_res _ (term, b, dacc) _ _ _
                    (fun _ _ _ => iff_refl _)) (H1 term b dacc)).
  - intros term b dacc.
    exact (proj2 (port_if_returns_ok_iff St c_res _ (term, b, dacc) _ _ _
                    (fun _ _ _ => iff_refl _)) (H2 term b dacc)).
  - intro set.
    exact (proj2 (port_if_returns_ok_iff St c_set _ set _ _ _
                    (fun _ _ _ => iff_refl _)) (H3 set)).
  - intros dacc x ty tenv ty_m.
    exact (proj2 (port_if_returns_ok_iff St c_var _ (dacc, x, ty) _ _ _
                    (fun _ _ _ => iff_refl _)) (H4 dacc x ty tenv ty_m)).
  - intros dacc x ty tenv ty_m c.
    exact (proj2 (port_if_returns_ok_iff St c_var _ (dacc, x, ty) _ _ _
                    (fun _ _ _ => iff_refl _)) (H5 dacc x ty tenv ty_m c)).
  - intros term b dacc.
    exact (proj1 (port_if_returns_ok_iff St c_res _ (term, b, dacc) _ _ _
                    (fun _ _ _ => iff_refl _)) (H1 term b dacc)).
  - intros term b dacc.
    exact (proj1 (port_if_returns_ok_iff St c_res _ (term, b, dacc) _ _ _
                    (fun _ _ _ => iff_refl _)) (H2 term b dacc)).
  - intro set.
    exact (proj1 (port_if_returns_ok_iff St c_set _ set _ _ _
                    (fun _ _ _ => iff_refl _)) (H3 set)).
  - intros dacc x ty tenv ty_m.
    exact (proj1 (port_if_returns_ok_iff St c_var _ (dacc, x, ty) _ _ _
                    (fun _ _ _ => iff_refl _)) (H4 dacc x ty tenv ty_m)).
  - intros dacc x ty tenv ty_m c.
    exact (proj1 (port_if_returns_ok_iff St c_var _ (dacc, x, ty) _ _ _
                    (fun _ _ _ => iff_refl _)) (H5 dacc x ty tenv ty_m c)).
Qed.

Theorem state_laws_give_known_laws : state_laws_give_known_laws_statement.
Proof.
  intros St Rs tc cr N tn nr [Fw _ _ _ _ _ _ _ _ _].
  constructor;
    [ exact (variable_follows St Rs Fw) | exact (type_follows St Rs Fw)
    | exact (variable_type_held St Rs Fw) ].
Qed.

Theorem groups_give_known_claims : groups_give_known_claims_statement.
Proof.
  intros St Rs Xs HMk HF.
  constructor;
    [ exact (make_result_ok _ _ _ HMk) | exact (flag_of_create_ok _ HF)
    | exact (type_these_ok _ _ _ HMk) | exact (make_variable_ok _ _ _ HMk)
    | exact (make_variable_of_one_constant_ok _ _ _ HMk) ].
Qed.

(* ====================================================================== *)
(* THE PART FROM HERE TO THE END IS THIS FILE AS IT WAS BEFORE THE PART
   ABOVE WAS PUT IN IT. *)

From Stdlib Require Import ZArith List.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Simplify_unary_primitive.
From SimplifyPortAgainstModel Require Import SimplifyMachineSpec
  SimplifyCodesSpec SimplifyCodesDecl SimplifyStatesSpec SimplifyStatesProofs
  SimplifyReachedSpec SimplifyReachedProofs SimplifyDeclCallsSpec
  SimplifyTextCallsSpec SimplifyListTactics SimplifyStateLawsSpec
  SimplifyHeldLawsRecordSpec SimplifyHeldLawsRecordProofs
  SimplifyUnaryArithBindsStatesProofs SimplifyMakersStatesSpec
  SimplifyDefinitionsStatesSpec SimplifyUnaryArithKnownStatesSpec.

(* ======================================================================== *)
(* 1. The calls of the walk are in the list of record                       *)
(* ======================================================================== *)

Section The_calls.

  Context (starts : run_start -> Prop).

  #[local] Abbreviation St := (record_states starts).

  Lemma keeps_known_prover (te : T.Typing_env.t) (ty : T.t) :
    call_keeps St (te, ty) (NT.unboxed_prover te ty).
  Proof.
    keeps_by (mk_call _ _ (fun p => NT.unboxed_prover (F p) (S p))) (te, ty)
      using (in_list calls_Number_adjuncts).
  Qed.

  Lemma keeps_is_empty (set : Num.Set_.t) :
    call_keeps St set (NT.Num.Set_.is_empty set).
  Proof.
    keeps_by (mk_call _ _ (fun p => NT.Num.Set_.is_empty p)) set
      using (in_list calls_Number_adjuncts).
  Qed.

  Lemma keeps_swap (a : Num.t) :
    call_keeps St a (NT.Num.swap_byte_endianness a).
  Proof.
    keeps_by (mk_call _ _ (fun p => NT.Num.swap_byte_endianness p)) a
      using (in_list calls_Number_adjuncts).
  Qed.

  Lemma keeps_not (a : Num.t) : call_keeps St a (NT.Num.not_ a).
  Proof.
    keeps_by (mk_call _ _ (fun p => NT.Num.not_ p)) a
      using (in_list calls_Number_adjuncts).
  Qed.

  Lemma keeps_these (set : Num.Set_.t) :
    call_keeps St set (NT.these_unboxed set).
  Proof.
    keeps_by (mk_call _ _ (fun p => NT.these_unboxed p)) set
      using (in_list calls_Number_adjuncts).
  Qed.

  Lemma keeps_add_variable (dacc : DA.t) (x : Bound_var.t) (ty : T.t) :
    call_keeps St (dacc, x, ty) (DA.add_variable dacc x ty).
  Proof.
    keeps_by
      (mk_call _ _ (fun p => DA.add_variable (F (F p)) (S (F p)) (S p)))
      (dacc, x, ty) using (in_list calls_Downwards_acc).
  Qed.

  Lemma keeps_create (term : Named.t) (b : bool) (dacc : DA.t) :
    call_keeps St (term, b, dacc) (SPR.create term b dacc).
  Proof.
    keeps_by (mk_call _ _ (fun p => SPR.create (F (F p)) (S (F p)) (S p)))
      (term, b, dacc) using (in_list calls_Simplify_primitive_result).
  Qed.

End The_calls.

(* ======================================================================== *)
(* 2. Steps of the walk                                                     *)
(* ======================================================================== *)

(* An assertion, then the rest: the rest where the assertion holds. *)
Lemma wp_assert_step {B : Type} (b : bool) (k : unit -> M B)
    (Q : B -> ocaml_state -> Prop) (n : nat) (s : ocaml_state) :
  (b = true -> wp (k tt) Q any_exn n s) ->
  wp (bind (assert_ b) k) Q any_exn n s.
Proof. intro H. destruct b; [exact (H eq_refl) | exact I]. Qed.

(* A claim of every [c], as one claim. *)
Lemma if_returns_ok_forall (St : states) {X A C : Type} {CX : dcoded X}
    (x : X) (m : M A) (Q : C -> ocaml_state -> A -> ocaml_state -> Prop) :
  (forall c : C, if_returns_ok St x m (Q c)) ->
  if_returns_ok St x m (fun s a s' => forall c : C, Q c s a s').
Proof.
  intros H n s Hok Hx. unfold wp, any_exn.
  pose proof (fun c => H c n s Hok Hx) as Hc. unfold wp, any_exn in Hc.
  destruct (run m n s); simpl in *; try exact I.
  intro c. exact (Hc c).
Qed.

(* ======================================================================== *)
(* 3. The companion                                                         *)
(* ======================================================================== *)

Theorem unary_arith_known_keeps : unary_arith_known_keeps_statement.
Proof.
  intros starts MK op dacc term arg arg_ty x n s0 Hok0 Hnest Hheld.
  pose proof (Lr starts) as L.
  held_split L.
  unfold known_answered_calls in Hnest.
  unfold U.Unary_int_arith_tagged_immediate.simplify,
    U.Unary_int_arith.simplify.
  walk L (keeps_da_typing_env starts dacc) with Hnest as te s1 Hte.
  walk L (keeps_known_prover starts te arg_ty) with Hte as answer s2 Ha.
  destruct answer as [ints | | ]; unfold is_known_result in Ha;
    try contradiction.
  match goal with
  | H : held _ s2 (T.Known_result ints) |- _ =>
      pose proof (known_set_held starts (dcode_of Num.Set_.t) s2 ints
                    ltac:(assumption) H) as Hints
  end.
  cbv beta iota. unfold seq. walk_assoc.
  walk L (keeps_is_empty starts ints) as b s3.
  apply wp_assert_step. intros _. cbv beta zeta.
  destruct op.
  - pose proof (MK _ ints (keeps_swap starts)) as Km.
    walk L Km as possible s4;
    walk L (keeps_these starts possible) as ty s5;
    walk L (keeps_add_variable starts dacc x ty) as dacc' s6;
    eapply (wp_end _ _ _ _ _ _ _ (keeps_create starts term true dacc'));
    [ walk_side L | walk_side L | apply wp_true | ];
    let r := fresh "r" in let s7 := fresh "s7" in
    let Hok7 := fresh "Hok7" in let Hh7 := fresh "Hh7" in
    intros r s7 _ Hok7 Hh7 ? ?;
    (split; [exact Hok7 | split; [grows_chain | split;
      [stays_chain L | exact Hh7]]]).
  - pose proof (MK _ ints (keeps_not starts)) as Km.
    walk L Km as possible s4;
    walk L (keeps_these starts possible) as ty s5;
    walk L (keeps_add_variable starts dacc x ty) as dacc' s6;
    eapply (wp_end _ _ _ _ _ _ _ (keeps_create starts term true dacc'));
    [ walk_side L | walk_side L | apply wp_true | ];
    let r := fresh "r" in let s7 := fresh "s7" in
    let Hok7 := fresh "Hok7" in let Hh7 := fresh "Hh7" in
    intros r s7 _ Hok7 Hh7 ? ?;
    (split; [exact Hok7 | split; [grows_chain | split;
      [stays_chain L | exact Hh7]]]).
Qed.

(* ======================================================================== *)
(* 4. The statement                                                         *)
(* ======================================================================== *)

Theorem unary_arith_known_tagged_states : unary_arith_known_tagged_states_statement.
Proof.
  intros starts Rs Xs KL KC MK op dacc term arg arg_ty x tenv n s0 Hok0
    Hstart Hheld.
  destruct Hstart as (Hbot & Hnone & Henv & Hnest).
  pose proof (Lr starts) as L.
  held_split L.
  unfold known_answered_calls in Hnest.
  unfold U.Unary_int_arith_tagged_immediate.simplify,
    U.Unary_int_arith.simplify.
  walk L (keeps_da_typing_env starts dacc) with Hnest as te s1 Hte.
  walk L (keeps_known_prover starts te arg_ty) with Hte as answer s2 Ha.
  destruct answer as [ints | | ]; unfold is_known_result in Ha;
    try contradiction.
  match goal with
  | H : held _ s2 (T.Known_result ints) |- _ =>
      pose proof (known_set_held starts (dcode_of Num.Set_.t) s2 ints
                    ltac:(assumption) H) as Hints
  end.
  cbv beta iota. unfold seq. walk_assoc.
  walk L (keeps_is_empty starts ints) as b s3.
  apply wp_assert_step. intros _. cbv beta zeta.
  destruct op.
  - pose proof (MK _ ints (keeps_swap starts)) as Km.
    walk L Km as possible s4;
    walk L (keeps_these starts possible) with (kc_these _ _ _ KC possible)
      as ty s5 Hty;
    set (ty_m := FlambdaTypeGrammar.these_tagged_immediates
                   (map (value_of (Rs s5)) (contents_of (Rs s5) possible)))
      in Hty;
    assert (Henv5 : env_reads (Rs s5) (accumulator_typing_env (Xs s5) dacc)
                      tenv)
      by (apply Henv; [assumption | stays_chain L | held_solve L]);
    assert (Hnone5 : type_of_variable (Rs s5) dacc x = None)
      by (rewrite (kl_variable_follows _ _ KL s0 s5 dacc x
                     ltac:(stays_chain L) ltac:(held_solve L));
          exact Hnone);
    walk2 L (keeps_add_variable starts dacc x ty)
      with (kc_variable _ _ _ KC dacc x ty tenv ty_m)
      and (if_returns_ok_forall _ _ _ _
             (fun c => kc_variable_one _ _ _ KC dacc x ty tenv ty_m c))
      as dacc' s6 Hv Hv1;
    eapply (wp_end _ _ _ _ _ _ _ (keeps_create starts term true dacc'));
    [ walk_side L | walk_side L
    | apply wp_and;
      [ eapply (kc_result _ _ _ KC term true dacc'); walk_side L
      | eapply (kc_flag _ _ _ KC term true dacc'); walk_side L ]
    | ];
    intros r s7 [Hr Hf] Hok7 Hh7 Hg7 Hst7;
    exists dacc', possible, s5;
    (split; [exact Hr | split; [exact Hf | split; [stays_chain L
      | split; [stays_chain L | split; [held_solve L | ]]]]]);
    cbv zeta; fold ty_m;
    intro Halias;
    (assert (Carry : forall ty' : T.t,
               type_of_variable (Rs s6) dacc' x = Some ty' ->
               type_of_variable (Rs s7) dacc' x = Some ty'
               /\ forall tm, type_reads (Rs s6) ty' tm ->
                             type_reads (Rs s7) ty' tm)
     by (intros ty' Htov;
         assert (Hty' : held (record_states starts) s6 ty')
           by exact (kl_variable_type_held _ _ KL s6 dacc' x ty'
                       ltac:(assumption) ltac:(held_solve L) Htov);
         split;
         [ rewrite (kl_variable_follows _ _ KL s6 s7 dacc' x
                      ltac:(stays_chain L) ltac:(held_solve L));
           exact Htov
         | intros tm Htm; unfold type_reads;
           rewrite (kl_type_follows _ _ KL s6 s7 ty' ltac:(stays_chain L)
                      Hty');
           exact Htm ]));
    split;
    [ intro Hs;
      destruct (Hv Henv5 Hbot Hnone5 Hty Halias Hs) as (ty' & Htov & Htyr);
      exists ty'; destruct (Carry ty' Htov) as [C1 C2];
      exact (conj C1 (C2 _ Htyr))
    | intros c Hs;
      destruct (Hv1 c Henv5 Hbot Hnone5 Hty Halias Hs)
        as (ty' & Htov & Htyr);
      exists ty'; destruct (Carry ty' Htov) as [C1 C2];
      exact (conj C1 (C2 _ Htyr)) ].
  - pose proof (MK _ ints (keeps_not starts)) as Km.
    walk L Km as possible s4;
    walk L (keeps_these starts possible) with (kc_these _ _ _ KC possible)
      as ty s5 Hty;
    set (ty_m := FlambdaTypeGrammar.these_tagged_immediates
                   (map (value_of (Rs s5)) (contents_of (Rs s5) possible)))
      in Hty;
    assert (Henv5 : env_reads (Rs s5) (accumulator_typing_env (Xs s5) dacc)
                      tenv)
      by (apply Henv; [assumption | stays_chain L | held_solve L]);
    assert (Hnone5 : type_of_variable (Rs s5) dacc x = None)
      by (rewrite (kl_variable_follows _ _ KL s0 s5 dacc x
                     ltac:(stays_chain L) ltac:(held_solve L));
          exact Hnone);
    walk2 L (keeps_add_variable starts dacc x ty)
      with (kc_variable _ _ _ KC dacc x ty tenv ty_m)
      and (if_returns_ok_forall _ _ _ _
             (fun c => kc_variable_one _ _ _ KC dacc x ty tenv ty_m c))
      as dacc' s6 Hv Hv1;
    eapply (wp_end _ _ _ _ _ _ _ (keeps_create starts term true dacc'));
    [ walk_side L | walk_side L
    | apply wp_and;
      [ eapply (kc_result _ _ _ KC term true dacc'); walk_side L
      | eapply (kc_flag _ _ _ KC term true dacc'); walk_side L ]
    | ];
    intros r s7 [Hr Hf] Hok7 Hh7 Hg7 Hst7;
    exists dacc', possible, s5;
    (split; [exact Hr | split; [exact Hf | split; [stays_chain L
      | split; [stays_chain L | split; [held_solve L | ]]]]]);
    cbv zeta; fold ty_m;
    intro Halias;
    (assert (Carry : forall ty' : T.t,
               type_of_variable (Rs s6) dacc' x = Some ty' ->
               type_of_variable (Rs s7) dacc' x = Some ty'
               /\ forall tm, type_reads (Rs s6) ty' tm ->
                             type_reads (Rs s7) ty' tm)
     by (intros ty' Htov;
         assert (Hty' : held (record_states starts) s6 ty')
           by exact (kl_variable_type_held _ _ KL s6 dacc' x ty'
                       ltac:(assumption) ltac:(held_solve L) Htov);
         split;
         [ rewrite (kl_variable_follows _ _ KL s6 s7 dacc' x
                      ltac:(stays_chain L) ltac:(held_solve L));
           exact Htov
         | intros tm Htm; unfold type_reads;
           rewrite (kl_type_follows _ _ KL s6 s7 ty' ltac:(stays_chain L)
                      Hty');
           exact Htm ]));
    split;
    [ intro Hs;
      destruct (Hv Henv5 Hbot Hnone5 Hty Halias Hs) as (ty' & Htov & Htyr);
      exists ty'; destruct (Carry ty' Htov) as [C1 C2];
      exact (conj C1 (C2 _ Htyr))
    | intros c Hs;
      destruct (Hv1 c Henv5 Hbot Hnone5 Hty Halias Hs)
        as (ty' & Htov & Htyr);
      exists ty'; destruct (Carry ty' Htov) as [C1 C2];
      exact (conj C1 (C2 _ Htyr)) ].
Qed.
