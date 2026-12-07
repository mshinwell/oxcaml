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

(* Lemmas about the free names and the checks of FlambdaBindersSpec.v,
   and the proofs of its statements. Nothing here needs review. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaCode
  FlambdaContainerTypesSpec
  FlambdaContainerTypesProofs FlambdaBindersSpec.
Import ListNotations.

(* [all_among] is the test, here. FlambdaContainerTypesProofs.v proves its
   statement
   under the same name; that is [all_among_iff]. *)
#[local] Abbreviation all_among := FlambdaContainerTypesSpec.all_among.

Lemma all_among_iff (names allowed : list positive) :
  all_among names allowed = true
  <-> (∀ name : positive,
        among name names = true -> among name allowed = true).
Proof. exact (FlambdaContainerTypesProofs.all_among names allowed). Qed.

(* ======================================================================== *)
(* Sets of names                                                            *)
(* ======================================================================== *)

Lemma all_among_app (names names' allowed : list positive) :
  all_among (names ++ names') allowed
  = all_among names allowed && all_among names' allowed.
Proof. apply forallb_app. Qed.

(* What is left of [names] without [bound] is allowed when [names] is
   allowed or bound. *)
Lemma all_among_without (bound names allowed : list positive) :
  all_among (without bound names) allowed
  = all_among names (bound ++ allowed).
Proof.
  induction names as [ | name names IH]; simpl; [ reflexivity | ].
  rewrite among_app.
  destruct (among name bound); simpl; rewrite IH; reflexivity.
Qed.

Lemma all_among_flat_map {A : Type} (f : A -> list positive) (l : list A)
    (allowed : list positive) :
  all_among (flat_map f l) allowed = true
  <-> ∀ a : A, a ∈ l -> all_among (f a) allowed = true.
Proof.
  induction l as [ | a l IH]; simpl.
  - split; [ intros _ a [] | reflexivity ].
  - rewrite all_among_app, andb_true_iff, IH. split.
    + intros [Ha Hl] a' [<- | Hin]; [ exact Ha | exact (Hl a' Hin) ].
    + intros Hall. split; [ apply Hall; left; reflexivity | ].
      intros a' Hin. apply Hall. right. exact Hin.
Qed.

Lemma all_among_mono (names allowed allowed' : list positive) :
  (∀ name : positive,
    among name allowed = true -> among name allowed' = true) ->
  all_among names allowed = true -> all_among names allowed' = true.
Proof.
  intros Hallowed Hnames.
  pose proof (proj1 (all_among_iff names allowed) Hnames) as Hall.
  apply all_among_iff. intros name Hname.
  exact (Hallowed name (Hall name Hname)).
Qed.

(* A name of a list that is allowed is allowed. *)
Lemma all_among_among (names allowed : list positive) (name : positive) :
  all_among names allowed = true -> among name names = true ->
  among name allowed = true.
Proof.
  intros Hnames. exact (proj1 (all_among_iff names allowed) Hnames name).
Qed.

(* Nothing is left of [names] without [bound] when all of them are
   bound. *)
Lemma without_empty (bound names : list positive) :
  Keyed.is_empty (without bound names) = all_among names bound.
Proof.
  induction names as [ | name names IH]; simpl; [ reflexivity | ].
  destruct (among name bound); simpl; [ exact IH | reflexivity ].
Qed.

Lemma is_empty_nil {A : Type} (l : list A) :
  Keyed.is_empty l = true -> l = [].
Proof. destruct l; [ reflexivity | discriminate ]. Qed.

Lemma among_rev (name : positive) (names : list positive) :
  among name (rev names) = among name names.
Proof.
  destruct (among name names) eqn:Hname.
  - apply among_In, in_rev. rewrite rev_involutive. apply among_In, Hname.
  - destruct (among name (rev names)) eqn:Hrev; [ | reflexivity ].
    apply among_In, in_rev, among_In in Hrev. congruence.
Qed.

(* ======================================================================== *)
(* The free names of each construct                                         *)
(* ======================================================================== *)

Lemma names_among_let (vs : list variable) (ks : list continuation)
    (x : variable) (kind : flambda_kind) (defining_expr : named)
    (body : expr) :
  names_among vs ks (Let x kind defining_expr body) = true ->
  all_among (free_variables_of_named defining_expr) vs = true
  ∧ names_among (x :: vs) ks body = true.
Proof.
  unfold names_among. simpl.
  rewrite all_among_app, all_among_without, !andb_true_iff. simpl. tauto.
Qed.

Lemma names_among_let_static (vs : list variable) (ks : list continuation)
    (bindings : list static_binding) (body : expr) :
  names_among vs ks (Let_static bindings body) = true ->
  names_among vs ks body = true.
Proof.
  unfold names_among. simpl. rewrite !all_among_app, !andb_true_iff. tauto.
Qed.

Lemma names_among_let_cont (vs : list variable) (ks : list continuation)
    (k : continuation) (h : continuation_handler) (body : expr) :
  names_among vs ks (Let_cont_non_recursive k h body) = true ->
  handler_names_among vs ks h = true ∧ names_among vs (k :: ks) body = true.
Proof.
  unfold names_among, handler_names_among. simpl.
  rewrite !all_among_app, all_among_without, !andb_true_iff. simpl. tauto.
Qed.

Lemma names_among_let_cont_recursive (vs : list variable)
    (ks : list continuation)
    (handlers : list (continuation * continuation_handler)) (body : expr) :
  names_among vs ks (Let_cont_recursive handlers body) = true ->
  Forall
    (fun binding =>
       handler_names_among vs (map fst handlers ++ ks) (snd binding) = true)
    handlers
  ∧ names_among vs (map fst handlers ++ ks) body = true.
Proof.
  unfold names_among, handler_names_among. simpl.
  rewrite all_among_without, !all_among_app, !andb_true_iff.
  rewrite !all_among_flat_map.
  intros [[Hvars Hbody_vars] [Hconts Hbody_conts]].
  split; [ | split; assumption ].
  apply Forall_forall. intros [k h] Hin.
  pose proof (Hvars (k, h) Hin) as Hh_vars.
  pose proof (Hconts (k, h) Hin) as Hh_conts. simpl in *.
  apply andb_true_iff. split; [ exact Hh_vars | exact Hh_conts ].
Qed.

Lemma handler_names_among_handler (vs : list variable)
    (ks : list continuation) (params : list variable)
    (metadata : handler_metadata) (handler : expr) :
  handler_names_among vs ks (Handler params metadata handler)
  = names_among (params ++ vs) ks handler.
Proof.
  unfold names_among, handler_names_among. simpl.
  rewrite all_among_without. reflexivity.
Qed.

Lemma names_among_apply (vs : list variable) (ks : list continuation)
    (ap : apply_expr) :
  names_among vs ks (Apply ap) = true ->
  among (ap_continuation ap) ks = true
  ∧ among (ap_exn_continuation ap) ks = true.
Proof.
  unfold names_among. simpl. rewrite !andb_true_iff. tauto.
Qed.

Lemma names_among_apply_cont (vs : list variable) (ks : list continuation)
    (ac : apply_cont) :
  names_among vs ks (Apply_cont ac) = true ->
  among (ac_continuation ac) ks = true.
Proof.
  unfold names_among. simpl. rewrite !andb_true_iff. tauto.
Qed.

(* An arm of a [Switch] uses names of the [Switch]. *)
Lemma names_among_switch_arm (vs : list variable) (ks : list continuation)
    (scrutinee : simple) (arms : list (Z * apply_cont)) (i : Z)
    (ac : apply_cont) :
  names_among vs ks (Switch scrutinee arms) = true ->
  (i, ac) ∈ arms ->
  names_among vs ks (Apply_cont ac) = true.
Proof.
  unfold names_among.
  cbn [free_variables_of_expr free_continuations_of_expr].
  rewrite all_among_app, !andb_true_iff.
  intros [[_ Hvars] Hconts] Hin. split.
  - exact (proj1 (all_among_flat_map _ arms vs) Hvars (i, ac) Hin).
  - exact (proj1 (all_among_flat_map _ arms ks) Hconts (i, ac) Hin).
Qed.

(* More names may be allowed. *)
Lemma names_among_mono (vs vs' : list variable) (ks ks' : list continuation)
    (e : expr) :
  (∀ x : variable, among x vs = true -> among x vs' = true) ->
  (∀ k : continuation, among k ks = true -> among k ks' = true) ->
  names_among vs ks e = true -> names_among vs' ks' e = true.
Proof.
  intros Hvs Hks. unfold names_among. rewrite !andb_true_iff.
  intros [Hvars Hconts].
  split; eapply all_among_mono; eassumption.
Qed.

Lemma handler_names_among_mono (vs vs' : list variable)
    (ks ks' : list continuation) (h : continuation_handler) :
  (∀ x : variable, among x vs = true -> among x vs' = true) ->
  (∀ k : continuation, among k ks = true -> among k ks' = true) ->
  handler_names_among vs ks h = true -> handler_names_among vs' ks' h = true.
Proof.
  intros Hvs Hks. unfold handler_names_among. rewrite !andb_true_iff.
  intros [Hvars Hconts].
  split; eapply all_among_mono; eassumption.
Qed.

(* ======================================================================== *)
(* The statements                                                           *)
(* ======================================================================== *)

(* The variables that a call of code binds: its parameters, with
   [my_closure] in front where the code says that it is used. *)
Lemma code_bound_variables_eq (params : list variable)
    (my_closure : variable) (ret exn : continuation)
    (metadata : code_metadata) (body : expr) :
  code_bound_variables (Code params my_closure ret exn metadata body)
  = if cm_is_my_closure_used metadata then my_closure :: params else params.
Proof.
  unfold code_bound_variables, my_closure_bound.
  cbn [code_is_my_closure_used code_my_closure code_params].
  destruct (cm_is_my_closure_used metadata); reflexivity.
Qed.

(* The name that [my_closure_bound] binds does not depend on what it
   is bound to. *)
Lemma my_closure_bound_names {A B : Type} (used : bool)
    (my_closure : variable) (a : A) (b : B) :
  map fst (my_closure_bound used my_closure a)
  = map fst (my_closure_bound used my_closure b).
Proof. destruct used; reflexivity. Qed.

(* They are among [my_closure] and the parameters. *)
Lemma code_bound_variables_among (c : code) (x : variable) :
  among x (code_bound_variables c) = true ->
  among x (code_my_closure c :: code_params c) = true.
Proof.
  destruct c as [params my_closure ret exn metadata body].
  rewrite code_bound_variables_eq. cbn [code_my_closure code_params].
  destruct (cm_is_my_closure_used metadata); [ intros H; exact H | ].
  intros H. unfold among in *. cbn [existsb]. rewrite H.
  apply orb_true_r.
Qed.

(* Nothing is left of names without [bound'] where nothing is left of
   them without [bound] and [bound'] has every name of [bound]. *)
Lemma without_more_nil (bound bound' names : list positive) :
  (∀ name : positive, among name bound = true -> among name bound' = true) ->
  Keyed.is_empty (without bound names) = true ->
  without bound' names = [].
Proof.
  intros Hmore Hempty. apply is_empty_nil.
  rewrite without_empty in Hempty |- *.
  exact (all_among_mono names bound bound' Hmore Hempty).
Qed.

Theorem closed_code : closed_code_statement.
Proof.
  intros [params my_closure ret exn metadata body]. unfold names_among.
  cbn [code_is_closed code_body code_return_continuation
       code_exn_continuation free_continuations_of_code].
  rewrite !without_empty, !andb_true_iff. tauto.
Qed.

(* Closed code, with the variables that may be free in the body
   written out. *)
Lemma code_is_closed_bound (params : list variable) (my_closure : variable)
    (ret exn : continuation) (metadata : code_metadata) (body : expr) :
  code_is_closed (Code params my_closure ret exn metadata body)
  = Keyed.is_empty
      (without
         (if cm_is_my_closure_used metadata then my_closure :: params
          else params)
         (free_variables_of_expr body))
    && Keyed.is_empty
         (without [ret; exn] (free_continuations_of_expr body))
    && code_closed body.
Proof.
  cbn [code_is_closed free_continuations_of_code].
  rewrite code_bound_variables_eq. reflexivity.
Qed.

Lemma code_is_closed_no_free_names (c : code) :
  code_is_closed c = true ->
  free_variables_of_code c = [] ∧ free_continuations_of_code c = [].
Proof.
  destruct c as [params my_closure ret exn metadata body].
  cbn [code_is_closed free_variables_of_code].
  rewrite !andb_true_iff. intros [[Hvars Hconts] _].
  split; [ | apply is_empty_nil; exact Hconts ].
  refine (without_more_nil _ _ _ _ Hvars).
  exact
    (code_bound_variables_among
       (Code params my_closure ret exn metadata body)).
Qed.

Theorem closed_code_free_names : closed_code_free_names_statement.
Proof.
  intros bindings. induction bindings as [ | binding bindings IH]; simpl.
  - intros _. split; reflexivity.
  - rewrite andb_true_iff. intros [Hbinding Hbindings].
    destruct (IH Hbindings) as [-> ->].
    destruct binding as [id c | id | s const]; simpl;
      [ | split; reflexivity | split; reflexivity ].
    destruct (code_is_closed_no_free_names c Hbinding) as [-> ->].
    split; reflexivity.
Qed.

Theorem unit_free_names : unit_free_names_statement.
Proof.
  intros unit_return unit_exn e. unfold names_in_scope, names_among.
  rewrite andb_true_iff, !all_among_iff. split.
  - intros [Hvars Hconts]. split.
    + intros x. destruct (among x (free_variables_of_expr e)) eqn:Hx;
        [ | reflexivity ].
      apply Hvars in Hx. discriminate.
    + intros k Hk. apply Hconts, among_In in Hk.
      destruct Hk as [<- | [<- | []]]; [ left | right ]; reflexivity.
  - intros [Hvars Hconts]. split.
    + intros x Hx. rewrite Hvars in Hx. discriminate.
    + intros k Hk. apply among_In.
      destruct (Hconts k Hk) as [-> | ->];
        [ left | right; left ]; reflexivity.
Qed.
