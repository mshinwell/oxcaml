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



(* Proofs of the statements of
   FlambdaTypingEnvObservationsNotDeterminedSpec.v. Nothing here needs
   review.

   Every environment of the statements is a closed term, so each part
   is proved by computation: a part that is at every name is split by
   the name, far enough for the computation to answer. *)

From Stdlib Require Import ZArith List Bool Lia Permutation.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec FlambdaNominalSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaBindingTime FlambdaCodeAgeRelation FlambdaEnvAliases
  FlambdaEnvAliasesSpec FlambdaTypingEnv FlambdaTypingEnvInvariantSpec
  FlambdaTypeWellFormedSpec FlambdaTypingEnvKindedSpec FlambdaEnvRenameSpec
  FlambdaMeetEnv FlambdaMeet FlambdaMeetSpec FlambdaJoinEnv FlambdaJoinMeet
  FlambdaJoinTypesExamplesSpec FlambdaJoinMeetExamplesSpec
  FlambdaTypingEnvObservationsSpec
  FlambdaTypingEnvObservationsNotDeterminedSpec.
Import ListNotations.

(* ======================================================================== *)
(* Tactics                                                                  *)
(* ======================================================================== *)

(* The observations as a goal of eighteen parts, or as a hypothesis. *)
Ltac obs_goal :=
  unfold same_observations, same_observations_on; cbv zeta;
  repeat refine (conj _ _).

Ltac obs_hyp H :=
  unfold same_observations, same_observations_on in H; cbv zeta in H.

(* A goal about closed terms, closed by computation. *)
Ltac close_by_computation :=
  first [ (vm_compute; reflexivity) | (vm_compute; exact I)
        | (intros; vm_compute; reflexivity) | (intros; vm_compute; exact I)
        | (vm_compute; apply Permutation_refl) ].

(* A goal at every name: the name is split until the computation
   answers. *)
Ltac by_name :=
  let n := fresh "n" in
  intros n; try intros _;
  destruct n as [v | s];
  [ repeat first [ close_by_computation | destruct v as [v | v | ] ]
  | repeat first [ close_by_computation | destruct s as [s | s | ] ] ].

Ltac obs_by_computation :=
  obs_goal; first [ close_by_computation | by_name ].

(* [levels_agree] of a closed environment. *)
Ltac levels_agree_by_computation :=
  let n := fresh "n" in
  let ty := fresh "ty" in
  let Hl := fresh "Hl" in
  intros n ty Hl;
  destruct n as [v | s];
  [ repeat first [ (vm_compute in Hl; discriminate Hl)
                 | destruct v as [v | v | ] ]
  | repeat first [ (vm_compute in Hl; discriminate Hl)
                 | destruct s as [s | s | ] ] ];
  vm_compute in Hl; injection Hl as <-; eexists; reflexivity.

(* A goal about every entry of the map from names to types of a closed
   environment: each entry is found, and [k] closes the goal at it. *)
Ltac by_entry k :=
  let n := fresh "n" in
  let ty := fresh "ty" in
  let b := fresh "b" in
  let Hl := fresh "Hl" in
  intros n ty b Hl;
  destruct n as [v | s];
  [ repeat first [ (vm_compute in Hl; discriminate Hl)
                 | destruct v as [v | v | ] ]
  | repeat first [ (vm_compute in Hl; discriminate Hl)
                 | destruct s as [s | s | ] ] ];
  vm_compute in Hl; injection Hl as <- <-; k.

Ltac aliases_in_type :=
  let s := fresh "s" in
  let kd := fresh "kd" in
  let Hin := fresh "Hin" in
  intros s kd Hin; vm_compute in Hin;
  repeat (destruct Hin as [Hin | Hin];
          [ injection Hin as <- <-; eexists; reflexivity | ]);
  contradiction.

(* ======================================================================== *)
(* Kinds                                                                    *)
(* ======================================================================== *)

Lemma not_determined_kind_of_bottom (k : flambda_kind) : kind (bottom k) = k.
Proof. destruct k as [ | nk | | ]; [ | destruct nk | | ]; reflexivity. Qed.

(* [Typing_env.find] at a kind is [Typing_env.find] at no kind, kept if
   the type answered is of that kind. *)
Lemma not_determined_find_at_kind (t : Typing_env.t) (n : name)
    (k : flambda_kind) :
  Typing_env.find t n (Some k)
  = match Typing_env.find t n None with
    | Some ty => if kind_eqb k (kind ty) then Some ty else None
    | None => None
    end.
Proof.
  unfold Typing_env.find, Typing_env.find_with_binding_time_and_mode'.
  destruct (Keyed.lookup name_eqb n (Typing_env.names_to_types t))
    as [[ty b] | ].
  - unfold Typing_env.check_optional_kind_matches. cbn.
    destruct (Typing_env.is_bottom t); cbn;
      [ rewrite not_determined_kind_of_bottom | ];
      destruct (kind_eqb k (kind ty)); reflexivity.
  - destruct n as [v | s]; [ reflexivity | ].
    unfold Typing_env.check_optional_kind_matches. cbn.
    destruct (among s (Typing_env.defined_symbols t)); cbn;
      [ destruct (kind_eqb k Value) | ]; reflexivity.
Qed.

Lemma not_determined_kind_eqb_true (k k' : flambda_kind) :
  kind_eqb k k' = true -> k = k'.
Proof.
  unfold kind_eqb. destruct (kind_eq_dec k k'); [ auto | discriminate ].
Qed.

(* A simple of two kinds in an environment is of one kind. *)
Lemma simple_of_kind_unique (t : Typing_env.t) (e : simple)
    (k k' : flambda_kind) :
  simple_of_kind t e k -> simple_of_kind t e k' -> k = k'.
Proof.
  destruct e as [x | m | c]; cbn.
  - intros (ty & Hty) (ty' & Hty').
    rewrite not_determined_find_at_kind in Hty, Hty'.
    destruct (Typing_env.find t (Name_var x) None) as [u | ];
      try discriminate Hty.
    destruct (kind_eqb k (kind u)) eqn:E; try discriminate Hty.
    destruct (kind_eqb k' (kind u)) eqn:E'; try discriminate Hty'.
    apply not_determined_kind_eqb_true in E, E'. congruence.
  - intros (ty & Hty) (ty' & Hty').
    rewrite not_determined_find_at_kind in Hty, Hty'.
    destruct (Typing_env.find t (Name_symbol m) None) as [u | ];
      try discriminate Hty.
    destruct (kind_eqb k (kind u)) eqn:E; try discriminate Hty.
    destruct (kind_eqb k' (kind u)) eqn:E'; try discriminate Hty'.
    apply not_determined_kind_eqb_true in E, E'. congruence.
  - intros <- <-. reflexivity.
Qed.

(* [typing_env_fits] of a closed environment whose invariant is [inv]. *)
Ltac fits_by_computation inv :=
  split; [ exact inv | ];
  split; [ by_entry ltac:(vm_compute; reflexivity) | ];
  split;
  [ split; [ by_entry aliases_in_type | split ];
    [ let e := fresh "e" in
      let e' := fresh "e'" in
      let k := fresh "k" in
      let k' := fresh "k'" in
      let Ha := fresh "Ha" in
      let He := fresh "He" in
      let He' := fresh "He'" in
      intros e e' k k' Ha He He';
      assert (Ee : e = e')
        by (unfold aliased, canonical_element_of in Ha;
            destruct e as [x | m | c], e' as [x' | m' | c'];
            vm_compute in Ha; exact Ha);
      subst e'; exact (simple_of_kind_unique _ e k k' He He')
    | let s := fresh "s" in
      let ty := fresh "ty" in
      let b := fresh "b" in
      let Hl := fresh "Hl" in
      intros s ty b Hl; vm_compute in Hl; discriminate Hl ]
  | split;
    [ by_entry ltac:(let n' := fresh "n'" in
                     let kd := fresh "kd" in
                     let Hin := fresh "Hin" in
                     intros n' kd Hin; vm_compute in Hin; contradiction)
    | intros _; by_entry ltac:(vm_compute; reflexivity) ] ].

(* ======================================================================== *)
(* An equation under another, and the scope                                 *)
(* ======================================================================== *)

(* After [Typing_env.increment_scope], or [Typing_env.closure_env], the
   earlier levels have the current level before at their head: the same
   observations afterwards give the same current levels before. *)
Lemma increment_scope_same_current_level (P : name -> Prop)
    (t1 t2 : Typing_env.t) :
  same_observations_on P (Typing_env.increment_scope t1)
    (Typing_env.increment_scope t2) ->
  Typing_env.current_level t1 = Typing_env.current_level t2.
Proof.
  intros H. obs_hyp H.
  destruct H as (_ & _ & _ & _ & _ & _ & _ & _ & H9 & _).
  cbn in H9. injection H9 as Hcur _. exact Hcur.
Qed.

Lemma closure_env_same_current_level (P : name -> Prop)
    (t1 t2 : Typing_env.t) :
  same_observations_on P (Typing_env.closure_env t1)
    (Typing_env.closure_env t2) ->
  Typing_env.current_level t1 = Typing_env.current_level t2.
Proof.
  intros H. obs_hyp H.
  destruct H as (_ & _ & _ & _ & _ & _ & _ & _ & H9 & _).
  cbn in H9. injection H9 as Hcur _. exact Hcur.
Qed.

(* [levels_agree] of an environment whose only equation, in every
   level, is [any_non_null_value] for the symbol 1, which is also its
   entry. *)
Lemma levels_agree_of_symbol_1_non_null (t : Typing_env.t) :
  (∀ n : name,
     n <> Name_symbol 1%positive ->
     Keyed.lookup name_eqb n (all_equations t) = None) ->
  Keyed.lookup name_eqb (Name_symbol 1%positive) (all_equations t)
  = Some any_non_null_value ->
  Keyed.lookup name_eqb (Name_symbol 1%positive) (Typing_env.names_to_types t)
  = Some (any_non_null_value, Binding_time.With_name_mode.symbols) ->
  levels_agree t.
Proof.
  intros Hother H1 Hn n ty Hl.
  destruct (name_eqb n (Name_symbol 1%positive)) eqn:E.
  - destruct n as [v | [s | s | ]]; try discriminate E.
    rewrite H1 in Hl. injection Hl as <-.
    exists Binding_time.With_name_mode.symbols. exact Hn.
  - rewrite Hother in Hl; [ discriminate Hl | ].
    intros ->. discriminate E.
Qed.

Lemma non_null_env_invariant (t : Typing_env.t) :
  t = twice_non_null_env ∨ t = once_non_null_env ->
  typing_env_invariant t.
Proof.
  intros [-> | ->]; (split; [ vm_compute; reflexivity | ]);
    (apply levels_agree_of_symbol_1_non_null;
     [ | reflexivity | reflexivity ]);
    intros [v | [s | s | ]] Hn; try reflexivity;
    exfalso; apply Hn; reflexivity.
Qed.

(* The only entry of each environment is that of the symbol 1. *)
Lemma non_null_entries (t : Typing_env.t) (n : name) (ty : flambda_type)
    (b : Binding_time.With_name_mode.t) :
  t = twice_non_null_env ∨ t = once_non_null_env ->
  Keyed.lookup name_eqb n (Typing_env.names_to_types t) = Some (ty, b) ->
  n = Name_symbol 1%positive
  ∧ ty = any_non_null_value
  ∧ b = Binding_time.With_name_mode.symbols.
Proof.
  intros [-> | ->] Hl;
    destruct n as [v | [s | s | ]]; vm_compute in Hl; try discriminate Hl;
    injection Hl as <- <-; exact (conj eq_refl (conj eq_refl eq_refl)).
Qed.

Lemma non_null_env_fits (t : Typing_env.t) :
  t = twice_non_null_env ∨ t = once_non_null_env -> typing_env_fits t.
Proof.
  intros Ht.
  assert (Hnb : no_bottom_types t).
  { intros _ n ty b Hl.
    destruct (non_null_entries t n ty b Ht Hl) as (_ & -> & _).
    vm_compute. reflexivity. }
  split; [ exact (non_null_env_invariant t Ht) | ].
  split; [ | split; [ | split ] ].
  - intros n ty b Hl.
    destruct (non_null_entries t n ty b Ht Hl) as (_ & -> & _).
    vm_compute. reflexivity.
  - split; [ | split ].
    + intros n ty b Hl.
      destruct (non_null_entries t n ty b Ht Hl) as (_ & -> & _).
      intros s k Hin. vm_compute in Hin. contradiction.
    + intros e e' k k' Haliased He He'.
      assert (Ee : e = e').
      { destruct Ht as [-> | ->];
          unfold aliased, canonical_element_of in Haliased;
          destruct e as [x | m | c], e' as [x' | m' | c'];
          vm_compute in Haliased; exact Haliased. }
      subst e'. exact (simple_of_kind_unique t e k k' He He').
    + intros s ty b Hl.
      destruct (non_null_entries t _ ty b Ht Hl) as (_ & -> & _).
      reflexivity.
  - intros n ty b Hl.
    destruct (non_null_entries t n ty b Ht Hl) as (_ & -> & _).
    intros n' k Hin. vm_compute in Hin. contradiction.
  - exact Hnb.
Qed.

Theorem hidden_equation_and_scope : hidden_equation_and_scope_statement.
Proof.
  assert (Hcurrent :
    Typing_env.current_level twice_non_null_env
    <> Typing_env.current_level once_non_null_env).
  { intros H.
    apply (f_equal (fun l =>
             length
               (Typing_env_level.equations (Typing_env.One_level.level l))))
      in H.
    vm_compute in H. discriminate H. }
  split; [ apply non_null_env_fits; left; reflexivity | ].
  split; [ apply non_null_env_fits; right; reflexivity | ].
  split; [ vm_compute; reflexivity | ].
  split; [ vm_compute; reflexivity | ].
  split.
  - obs_goal.
    all: try first [ reflexivity | apply Permutation_refl
                   | intros [v | [s | s | ]] _; reflexivity
                   | intros [v | [s | s | ]] _ k; reflexivity
                   | intros [v | [s | s | ]]; reflexivity
                   | intros k; reflexivity ].
  - split.
    + intros P H.
      exact (Hcurrent (increment_scope_same_current_level P _ _ H)).
    + intros P H.
      exact (Hcurrent (closure_env_same_current_level P _ _ H)).
Qed.

(* ======================================================================== *)
(* The order of two equations, and the join                                 *)
(* ======================================================================== *)

Lemma order_pair_source_invariant : typing_env_invariant order_pair_source_env.
Proof. split; [ vm_compute; reflexivity | ]. levels_agree_by_computation. Qed.

Lemma use_pq_12_invariant :
  typing_env_invariant (use_pq 1%positive 2%positive).
Proof. split; [ vm_compute; reflexivity | ]. levels_agree_by_computation. Qed.

Lemma use_qp_12_invariant :
  typing_env_invariant (use_qp 1%positive 2%positive).
Proof. split; [ vm_compute; reflexivity | ]. levels_agree_by_computation. Qed.

Lemma use_pq_21_invariant :
  typing_env_invariant (use_pq 2%positive 1%positive).
Proof. split; [ vm_compute; reflexivity | ]. levels_agree_by_computation. Qed.

(* The meet environment that the join answers, or a default where it
   answers none. *)
Definition join_answer (envs : list Typing_env.t) : Meet_env.t :=
  match join_of envs with
  | Some answer => answer
  | None => Meet_env.create Typing_env.create
  end.

Theorem join_order_not_determined : join_order_not_determined_statement.
Proof.
  split; [ fits_by_computation order_pair_source_invariant | ].
  split; [ fits_by_computation use_pq_12_invariant | ].
  split; [ fits_by_computation use_qp_12_invariant | ].
  split; [ fits_by_computation use_pq_21_invariant | ].
  split; [ vm_compute; reflexivity | ].
  split; [ vm_compute; reflexivity | ].
  split; [ vm_compute; reflexivity | ].
  split; [ obs_by_computation | ].
  exists (join_answer [use_pq 1%positive 2%positive;
                       use_pq 2%positive 1%positive]),
    (join_answer [use_qp 1%positive 2%positive;
                  use_pq 2%positive 1%positive]).
  split; [ vm_compute; reflexivity | ].
  split; [ vm_compute; reflexivity | ].
  split; [ | split ].
  - (* The equations of the current level differ at the variable 3. *)
    intros P H. obs_hyp H.
    destruct H as (_ & _ & _ & _ & _ & _ & _ & _ & _ & H10 & _).
    specialize (H10 (Name_var 3%positive)). vm_compute in H10.
    discriminate H10.
  - by_name.
  - (* The binding times of the current level differ at 7. *)
    intros P H. obs_hyp H.
    destruct H as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & H12 & _).
    specialize (H12 7%Z). vm_compute in H12. discriminate H12.
Qed.

(* ======================================================================== *)
(* The entry of a defined symbol                                            *)
(* ======================================================================== *)

Theorem entry_of_defined_symbol_not_determined
    : entry_of_defined_symbol_not_determined_statement.
Proof.
  split; [ split; [ vm_compute; reflexivity | ];
           intros n ty Hl; vm_compute in Hl; discriminate Hl | ].
  split; [ split; [ vm_compute; reflexivity | ];
           intros n ty Hl; vm_compute in Hl; discriminate Hl | ].
  split; [ obs_by_computation | ].
  split; [ reflexivity | discriminate ].
Qed.
