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


(* The proofs of the statement of SimplifyLetRebuildSpec.v. Nothing
   here needs review but that the theorem has the statement of its
   name. Nothing is assumed in this file: the claims are premises of
   the theorem, as the statement has them.

   HOW. The goal of the run form (where the run of [rebuild_let] returns
   [out] at [s'], [out] and [s'] are what a run of [after_rebuild]
   returns, at the same fuel of the run, from a state with [ok] that the
   state at which [rebuild_let] is called stays to (that state or one
   after it), on a rebuilt term and an accumulator of which the
   statement holds; it does not say that [rebuild_let] called
   [after_rebuild]) is turned into a condition on the end of
   the run ([wp], [run_by_wp]); at the end, [wp_returns_to] gives back
   the run of [after_rebuild] that the statement names. The text is
   then walked one call at a time, as the landed walks of the states of
   record walk it (SimplifyNamedReachProofs.v): each call of the list
   of record keeps the states (the lemmas [k_...] of section 1), and
   what is known of its answer is a claim of the statement. A call that
   takes a function ([List.map], the folds, [exists_all_bound_vars],
   [ListLabels.fold_left], [make_new_let_bindings], [create_let]) is
   walked through its text. Where the text branches on an answer of
   which nothing is known (the comparison of the modes, the effects of
   the defining expression, the depth, whether the variable is visible,
   whether terms are rebuilt), the rest is proved once for every answer
   and each branch meets it; a branch that ends in a fatal error or a
   failed assertion asks nothing ([never], [wp_raise_bind]).

   THE REWRITE OF THE DEBUGGING INFORMATION. Before the walk of the
   binding, where a rewrite is recorded for the variable of a primitive,
   the primitive is made again with it ([named_create_prim],
   [sn_create_prim]): the binding that goes on is of a term that reads
   as [d'] with the names of [d'], as the one before. That no term that
   reads is an end of a region or a primitive of the heap is
   [end_region_read] and [reads_no_heap] (a [Simple], or a unary or
   binary primitive of the model).

   THE TWO ENDS. The list of the bindings that [List.map] answers has
   one binding: the same binding (kept for its effects, at the normal
   mode), the binding at the normal mode that [with_name_mode] answers
   (the variable is used), or its deletion (the variable is not used,
   so not among the names of the body, and the defining expression has
   at most generative effects, so changes no heap). The unboxing
   rewrites no [Let] ([acc_text_ok]), so [make_new_let_bindings] gets
   that list. A kept binding is rebuilt by [create_let]: the names are
   those of the body without the variable, with those of the defining
   expression; a deleted one leaves the body and the names, and changes
   the cost metrics only. *)

From Stdlib Require Import ZArith List String.
From OxCamlFlambda2 Require Import FlambdaModel.
From OxCamlFlambda2 Require FlambdaBindersSpec FlambdaHeapSpec.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Simplify_let_expr SimplifyPort.Expr_builder
  SimplifyPort.env.Upwards_acc.
From SimplifyPort.decl Require Bound_pattern Bound_var Closure_info
  Cost_metrics Downwards_acc Downwards_env Flambda Flambda_primitive
  Flow_types Lifted_constant Lifted_constant_state List ListLabels
  Name_mode Name_occurrences Named_rewrite_id Rebuilt_expr
  Are_rebuilding_terms Removed_operations Simple Simplified_expr
  Simplified_named Simplify_common Simplify_let_expr Upwards_acc Variable_
  Debuginfo Target_system Upwards_env.
From SimplifyPortAgainstModel Require Import SimplifyMachineSpec
  SimplifyCodesSpec SimplifyCodesDecl SimplifyStatesSpec
  SimplifyStatesProofs SimplifyReachedSpec SimplifyReachedProofs
  SimplifyDeclCallsSpec SimplifyTextValuesSpec SimplifyTextCallsSpec
  SimplifyListTactics SimplifyNamedReachProofs SimplifyResultBindsSpec
  SimplifyReadingsSpec SimplifyLetRebuildSpec.
From SimplifyPortAgainstModel Require SimplifyUnaryContractsSpec
  SimplifyUnaryKindsContractsSpec.
Import ListNotations.

Module UAd := SimplifyPort.decl.Upwards_acc.
Module NOd := SimplifyPort.decl.Name_occurrences.
Module NMd := SimplifyPort.decl.Name_mode.
Module Vd := SimplifyPort.decl.Variable_.
Module FPd := SimplifyPort.decl.Flambda_primitive.
Module Fd := SimplifyPort.decl.Flambda.
Module ROd := SimplifyPort.decl.Removed_operations.
Module CMd := SimplifyPort.decl.Cost_metrics.
Module ARTd := SimplifyPort.decl.Are_rebuilding_terms.
Module REd := SimplifyPort.decl.Rebuilt_expr.
Module UEd := SimplifyPort.decl.Upwards_env.

(* ======================================================================== *)
(* 1. Of the monad                                                          *)
(* ======================================================================== *)

Lemma run_by_wp {A : Type} (m : M A) (n : nat) (s : ocaml_state) (a : A)
    (s' : ocaml_state) (P : Prop) :
  wp m (fun a0 s0 => a0 = a -> s0 = s' -> P) any_exn n s ->
  run m n s = Returned a s' -> P.
Proof.
  intros H E. unfold wp, Kit_laws.ends in H. rewrite E in H.
  exact (H eq_refl eq_refl).
Qed.

(* A declared function that runs as its text, read as itself. *)
Lemma runs_as_itself {A : Type} (m text : M A) (n : nat) (s : ocaml_state) :
  runs_as_text m (fun a => a) text -> run m n s = run text n s.
Proof.
  intros H. rewrite <- (H n s). rewrite run_bind.
  destruct (run m n s); [rewrite run_ret | | ]; reflexivity.
Qed.

(* The same under a [bind]. *)
Lemma wp_bind_runs {A B : Type} (m m' : M A) (k : A -> M B)
    (Q : B -> ocaml_state -> Prop) (n : nat) (s : ocaml_state) :
  run m n s = run m' n s ->
  wp (bind m' k) Q any_exn n s -> wp (bind m k) Q any_exn n s.
Proof.
  intros E H. unfold wp in *. rewrite run_bind in *. rewrite E. exact H.
Qed.

Lemma wp_runs {A : Type} (m m' : M A) (Q : A -> ocaml_state -> Prop)
    (n : nat) (s : ocaml_state) :
  run m n s = run m' n s -> wp m' Q any_exn n s -> wp m Q any_exn n s.
Proof. intros E H. unfold wp in *. rewrite E. exact H. Qed.

(* What a text answers, a declared function that runs as it answers,
   read. *)
Lemma text_answers {A C : Type} (m : M A) (read : A -> C) (text : M C)
    (n : nat) (s : ocaml_state) (a : A) (s' : ocaml_state) :
  runs_as_text m read text -> run m n s = Returned a s' ->
  run text n s = Returned (read a) s'.
Proof.
  intros H E. rewrite <- (H n s). rewrite run_bind, E, run_ret.
  reflexivity.
Qed.

(* Two conditions on one end. *)
Lemma wp_both {A : Type} (m : M A) (Q1 Q2 : A -> ocaml_state -> Prop)
    (n : nat) (s : ocaml_state) :
  wp m Q1 any_exn n s -> wp m Q2 any_exn n s ->
  wp m (fun a s' => Q1 a s' /\ Q2 a s') any_exn n s.
Proof. unfold wp. destruct (run m n s); simpl; auto. Qed.

(* What [if_returns] says, on one end. *)
Lemma wp_of_if_returns {A : Type} (m : M A) (P : A -> Prop) (n : nat)
    (s : ocaml_state) :
  if_returns m P -> wp m (fun a _ => P a) any_exn n s.
Proof. intros H. exact (H n s). Qed.

(* A run that never returns, then the rest. *)
Lemma wp_bind_never {A B : Type} (m : M A) (k : A -> M B)
    (Q : B -> ocaml_state -> Prop) (n : nat) (s : ocaml_state) :
  wp m (fun _ _ => False) any_exn n s -> wp (bind m k) Q any_exn n s.
Proof.
  unfold wp. rewrite run_bind. destruct (run m n s); simpl; tauto.
Qed.

(* A run, then the rest, by what the run ends with. *)
Lemma wp_post {A B : Type} (m : M A) (k : A -> M B)
    (P : A -> ocaml_state -> Prop) (Q : B -> ocaml_state -> Prop) (n : nat)
    (s : ocaml_state) :
  wp m P any_exn n s ->
  (forall (a : A) (s' : ocaml_state), P a s' -> wp (k a) Q any_exn n s') ->
  wp (bind m k) Q any_exn n s.
Proof.
  intros H1 H2. apply wp_bind.
  eapply wp_weaken; [exact H1 | exact H2 | intros; exact I].
Qed.

(* A declared function that runs as a value answers it. *)
Lemma wp_text_ret {A : Type} (m : M A) (a : A) (n : nat) (s : ocaml_state) :
  runs_as_text m (fun x => x) (ret a) -> wp m (fun b _ => b = a) any_exn n s.
Proof.
  intros H. apply (wp_runs _ _ _ _ _ (runs_as_itself _ _ n s H)).
  apply wp_ret. reflexivity.
Qed.

(* A raise, then the rest: nothing is asked. *)
Lemma wp_raise_bind {A B : Type} (e : exn) (k : A -> M B)
    (Q : B -> ocaml_state -> Prop) (n : nat) (s : ocaml_state) :
  wp (bind (raise_exn e) k) Q any_exn n s.
Proof. unfold wp. rewrite run_bind. exact I. Qed.

(* The end of the walk: what holds where the run returns [out] at
   [s']. *)
Lemma wp_returns_to {A : Type} (m : M A) (out : A) (s' : ocaml_state)
    (P : Prop) (n : nat) (s : ocaml_state) :
  (run m n s = Returned out s' -> P) ->
  wp m (fun a0 s0 => a0 = out -> s0 = s' -> P) any_exn n s.
Proof.
  intros H. unfold wp. revert H.
  destruct (run m n s) as [a s0 | e s0 | ] eqn:E; cbn [Kit_laws.ends].
  - intros H -> ->. exact (H eq_refl).
  - intros _. exact I.
  - intros _. exact I.
Qed.

(* A run that ends in a fatal error, after calls of which nothing is
   known. *)
Ltac never :=
  repeat (cbv beta iota; try unfold seq; walk_assoc;
          first [ apply wp_fatal_bind
                | apply wp_never_returns;
                  [ intros ? ?; apply fatal_errorf_args_never_returns
                  | intros; exact I ]
                | apply wp_bind; apply wp_any;
                  [ intros ? ? | intros; exact I ] ]).

(* The head of a list that a state holds, and the value of an option. *)
Ltac held_uncons H :=
  match type of H with
  | held ?St ?s (?a :: ?l) =>
    let ta := type of a in let ca := decl_code ta in
    apply (proj1 (held_cons_at St ca s a l)) in H; destruct H as [H _]
  end.

Ltac held_unsome H :=
  match type of H with
  | held ?St ?s (Some ?a) =>
    let ta := type of a in let ca := decl_code ta in
    apply (proj1 (held_some_at St ca s a)) in H
  end.

(* [held] of a value that a value of the list makes or takes apart. *)
Ltac held_by c x P L :=
  match goal with
  | |- held ?St ?s ?v =>
    let tx := type of x in let tv := type of v in
    let cx := decl_code tx in let cv := decl_code tv in
    let Hk := fresh "Hk" in
    assert (Hk : call_keeps St x (ret v)) by (keeps_by c x using (in_values P));
    apply (held_by_ret_call St cx cv x v s Hk); [assumption | held_solve L]
  end.

Section The_walk.

  Context (starts : run_start -> Prop).

  #[local] Abbreviation St := (record_states starts).

  Lemma walk_Lr : stays_laws St.
  Proof.
    exact
      (reached_stays_laws list_of_record (simplify_start starts)
         (simplify_seed starts)).
  Qed.

  Lemma k_in_or_out (ci : SimplifyPort.decl.Closure_info.t) :
    call_keeps St ci (SimplifyPort.decl.Closure_info.in_or_out_of_closure ci).
  Proof.
    keeps_by
      (mk_call _ _
         (fun p => SimplifyPort.decl.Closure_info.in_or_out_of_closure p))
      ci using (in_list calls_Closure_info).
  Qed.

  Lemma k_lcs_is_empty (c : SimplifyPort.decl.Lifted_constant_state.t) :
    call_keeps St c (SimplifyPort.decl.Lifted_constant_state.is_empty c).
  Proof.
    keeps_by
      (mk_call _ _
         (fun p => SimplifyPort.decl.Lifted_constant_state.is_empty p))
      c using (in_list calls_Lifted_constant_state).
  Qed.

  Lemma k_no_lifted (u : SimplifyPort.decl.Upwards_acc.t) :
    call_keeps St u (SimplifyPort.decl.Upwards_acc.no_lifted_constants u).
  Proof.
    keeps_by
      (mk_call _ _
         (fun p => SimplifyPort.decl.Upwards_acc.no_lifted_constants p))
      u using (in_list calls_Upwards_acc).
  Qed.

  Lemma k_notify (r : SimplifyPort.decl.Removed_operations.t)
      (u : SimplifyPort.decl.Upwards_acc.t) :
    call_keeps St (r, u) (SimplifyPort.decl.Upwards_acc.notify_removed r u).
  Proof.
    keeps_by
      (mk_call _ _
         (fun p => SimplifyPort.decl.Upwards_acc.notify_removed (F p) (S p)))
      (r, u) using (in_list calls_Upwards_acc).
  Qed.

  Lemma held_lcs_empty (s : ocaml_state) :
    SimplifyStatesSpec.ok St s ->
    held St s SimplifyPort.decl.Lifted_constant_state.empty.
  Proof.
    intros Hok.
    assert
      (Hk : call_keeps St tt
              (ret SimplifyPort.decl.Lifted_constant_state.empty)).
    { keeps_by
        (mk_call _ _
           (fun _ : unit => ret SimplifyPort.decl.Lifted_constant_state.empty))
        tt using (in_values values_Lifted_constant_state). }
    exact
      (held_by_ret_call St (dcode_of unit)
         (dcode_of SimplifyPort.decl.Lifted_constant_state.t) tt _ s Hk Hok I).
  Qed.

  Lemma k_singleton_opt (p : SimplifyPort.decl.Bound_pattern.t) :
    call_keeps St p (SimplifyPort.decl.Bound_pattern.must_be_singleton_opt p).
  Proof.
    keeps_by
      (mk_call _ _
         (fun q => SimplifyPort.decl.Bound_pattern.must_be_singleton_opt q))
      p using (in_list calls_Bound_pattern).
  Qed.

  Lemma k_bv_var (bv : SimplifyPort.decl.Bound_var.t) :
    call_keeps St bv (SimplifyPort.decl.Bound_var.var bv).
  Proof.
    keeps_by (mk_call _ _ (fun q => SimplifyPort.decl.Bound_var.var q)) bv
      using (in_list calls_Bound_var).
  Qed.

  Lemma k_simple_var (v : SimplifyPort.decl.Variable_.t) :
    call_keeps St v (SimplifyPort.decl.Simple.var v).
  Proof.
    keeps_by (mk_call _ _ (fun q => SimplifyPort.decl.Simple.var q)) v
      using (in_list calls_Simple).
  Qed.

  Lemma k_creation_dacc (u : SimplifyPort.decl.Upwards_acc.t) :
    call_keeps St u (SimplifyPort.decl.Upwards_acc.creation_dacc u).
  Proof.
    keeps_by
      (mk_call _ _ (fun q => SimplifyPort.decl.Upwards_acc.creation_dacc q))
      u using (in_list calls_Upwards_acc).
  Qed.

  Lemma k_find_dbg (d : SimplifyPort.decl.Downwards_acc.t)
      (sv : SimplifyPort.decl.Simple.t) :
    call_keeps St (d, sv)
      (SimplifyPort.decl.Downwards_acc.find_debuginfo_rewrite d sv).
  Proof.
    keeps_by
      (mk_call _ _
         (fun q =>
            SimplifyPort.decl.Downwards_acc.find_debuginfo_rewrite (F q)
              (S q)))
      (d, sv) using (in_list calls_Downwards_acc).
  Qed.

  Lemma k_gen (q : UAd.t) : call_keeps St q (UAd.generate_phantom_lets q).
  Proof.
    keeps_by (mk_call _ _ (fun p => UAd.generate_phantom_lets p)) q
      using (in_list calls_Upwards_acc).
  Qed.

  Lemma k_name_occ (q : UAd.t) : call_keeps St q (UAd.name_occurrences q).
  Proof.
    keeps_by (mk_call _ _ (fun p => UAd.name_occurrences p)) q
      using (in_list calls_Upwards_acc).
  Qed.

  Lemma k_art (q : UAd.t) : call_keeps St q (UAd.are_rebuilding_terms q).
  Proof.
    keeps_by (mk_call _ _ (fun p => UAd.are_rebuilding_terms p)) q
      using (in_list calls_Upwards_acc).
  Qed.

  Lemma k_mur (q : UAd.t) : call_keeps St q (UAd.mutable_unboxing_result q).
  Proof.
    keeps_by (mk_call _ _ (fun p => UAd.mutable_unboxing_result p)) q
      using (in_list calls_Upwards_acc).
  Qed.

  Lemma k_greatest (a : NOd.t) (b : Vd.t) :
    call_keeps St (a, b) (NOd.greatest_name_mode_var a b).
  Proof.
    keeps_by (mk_call _ _ (fun p => NOd.greatest_name_mode_var (F p) (S p)))
      (a, b)
      using (in_list calls_Name_occurrences).
  Qed.

  Lemma k_remove_var (a : NOd.t) (b : Vd.t) :
    call_keeps St (a, b) (NOd.remove_var a b).
  Proof.
    keeps_by (mk_call _ _ (fun p => NOd.remove_var (F p) (S p))) (a, b)
      using (in_list calls_Name_occurrences).
  Qed.

  Lemma k_union (a : NOd.t) (b : NOd.t) :
    call_keeps St (a, b) (NOd.union a b).
  Proof.
    keeps_by (mk_call _ _ (fun p => NOd.union (F p) (S p))) (a, b)
      using (in_list calls_Name_occurrences).
  Qed.

  Lemma k_pattern_mode (q : BPd.t) : call_keeps St q (BPd.name_mode q).
  Proof.
    keeps_by (mk_call _ _ (fun p => BPd.name_mode p)) q
      using (in_list calls_Bound_pattern).
  Qed.

  Lemma k_with_mode (a : BPd.t) (b : NMd.t) :
    call_keeps St (a, b) (BPd.with_name_mode a b).
  Proof.
    keeps_by (mk_call _ _ (fun p => BPd.with_name_mode (F p) (S p))) (a, b)
      using (in_list calls_Bound_pattern).
  Qed.

  Lemma k_present (q : NMd.t) : call_keeps St q (NMd.Or_absent.present q).
  Proof.
    keeps_by (mk_call _ _ (fun p => NMd.Or_absent.present p)) q
      using (in_list calls_Name_mode).
  Qed.

  Lemma k_compare (a : NMd.Or_absent.t) (b : NMd.Or_absent.t) :
    call_keeps St (a, b) (NMd.Or_absent.compare_partial_order a b).
  Proof.
    keeps_by
      (mk_call _ _
         (fun p => NMd.Or_absent.compare_partial_order (F p) (S p)))
      (a, b)
      using (in_list calls_Name_mode).
  Qed.

  Lemma k_is_present (q : NMd.Or_absent.t) :
    call_keeps St q (NMd.Or_absent.is_present q).
  Proof.
    keeps_by (mk_call _ _ (fun p => NMd.Or_absent.is_present p)) q
      using (in_list calls_Name_mode).
  Qed.

  Lemma k_is_normal (q : NMd.t) : call_keeps St q (NMd.is_normal q).
  Proof.
    keeps_by (mk_call _ _ (fun p => NMd.is_normal p)) q
      using (in_list calls_Name_mode).
  Qed.

  Lemma k_is_phantom (q : NMd.t) : call_keeps St q (NMd.is_phantom q).
  Proof.
    keeps_by (mk_call _ _ (fun p => NMd.is_phantom p)) q
      using (in_list calls_Name_mode).
  Qed.

  Lemma k_can_be (q : NMd.t) : call_keeps St q (NMd.can_be_in_terms q).
  Proof.
    keeps_by (mk_call _ _ (fun p => NMd.can_be_in_terms p)) q
      using (in_list calls_Name_mode).
  Qed.

  Lemma k_to_named (q : SNd.simplified_named) :
    call_keeps St q (SNd.to_named q).
  Proof.
    keeps_by (mk_call _ _ (fun p => SNd.to_named p)) q
      using (in_list calls_Simplified_named).
  Qed.

  Lemma k_end_region (q : FPd.t) : call_keeps St q (FPd.is_end_region q).
  Proof.
    keeps_by (mk_call _ _ (fun p => FPd.is_end_region p)) q
      using (in_list calls_Flambda_primitive).
  Qed.

  Lemma k_generative (q : Fd.Named.t) :
    call_keeps St q (Fd.Named.at_most_generative_effects q).
  Proof.
    keeps_by (mk_call _ _ (fun p => Fd.Named.at_most_generative_effects p)) q
      using (in_list calls_Flambda).
  Qed.

  Lemma k_user_visible (q : Vd.t) : call_keeps St q (Vd.user_visible q).
  Proof.
    keeps_by (mk_call _ _ (fun p => Vd.user_visible p)) q
      using (in_list calls_Variable_).
  Qed.

  Lemma k_removed_prim (q : FPd.t) : call_keeps St q (ROd.prim q).
  Proof.
    keeps_by (mk_call _ _ (fun p => ROd.prim p)) q
      using (in_list calls_Removed_operations).
  Qed.

  Lemma k_increase (a : bool) (b : CMd.t) :
    call_keeps St (a, b) (CMd.increase_due_to_let_expr a b).
  Proof.
    keeps_by (mk_call _ _ (fun p => CMd.increase_due_to_let_expr (F p) (S p)))
      (a, b)
      using (in_list calls_Cost_metrics).
  Qed.

  Lemma k_dnrt (q : ARTd.t) : call_keeps St q (ARTd.do_not_rebuild_terms q).
  Proof.
    keeps_by (mk_call _ _ (fun p => ARTd.do_not_rebuild_terms p)) q
      using (in_list calls_Are_rebuilding_terms).
  Qed.

  Lemma k_uenv (q : UAd.t) : call_keeps St q (UAd.uenv q).
  Proof.
    keeps_by (mk_call _ _ (fun p => UAd.uenv p)) q
      using (in_list calls_Upwards_acc).
  Qed.

  Lemma k_machine_width (q : UEd.t) :
    call_keeps St q (UEd.machine_width q).
  Proof.
    keeps_by (mk_call _ _ (fun p => UEd.machine_width p)) q
      using (in_list calls_Upwards_env).
  Qed.

  Lemma k_create_prim (a : FPd.t) (b : SimplifyPort.decl.Debuginfo.t) :
    call_keeps St (a, b) (Fd.Named.create_prim a b).
  Proof.
    keeps_by (mk_call _ _ (fun p => Fd.Named.create_prim (F p) (S p)))
      (a, b) using (in_list calls_Flambda).
  Qed.

  Lemma k_sn_create (a : SimplifyPort.decl.Target_system.Machine_width.t)
      (b : Fd.Named.t) :
    call_keeps St (a, b) (SNd.create a b).
  Proof.
    keeps_by (mk_call _ _ (fun p => SNd.create (F p) (S p))) (a, b)
      using (in_list calls_Simplified_named).
  Qed.

  Lemma k_add_cm (u : UAd.t) (cm : CMd.t) (no : NOd.t) :
    call_keeps St (u, cm, no)
      (UAd.add_cost_metrics_and_with_name_occurrences u cm no).
  Proof.
    keeps_by
      (mk_call _ _
         (fun p =>
            UAd.add_cost_metrics_and_with_name_occurrences (F (F p))
              (S (F p)) (S p)))
      (u, cm, no) using (in_list calls_Upwards_acc).
  Qed.

  Lemma k_re_create_let (art : ARTd.t) (p : BPd.t) (nm : Fd.Named.t)
      (body : REd.t) (fn : NOd.t) :
    call_keeps St (art, p, nm, body, fn) (REd.create_let art p nm body fn).
  Proof.
    keeps_by
      (mk_call _ _
         (fun q =>
            REd.create_let (F (F (F (F q)))) (S (F (F (F q)))) (S (F (F q)))
              (S (F q)) (S q)))
      (art, p, nm, body, fn) using (in_list calls_Rebuilt_expr).
  Qed.

End The_walk.

(* ======================================================================== *)
(* 2. Of the accumulator                                                    *)
(* ======================================================================== *)

(* An accumulator whose text has no lifted constant has none. *)
Lemma no_lifted_true (R : readings) (X : expr_readings) (U : up_readings)
    (I : inline_readings) (u : SimplifyPort.decl.Upwards_acc.t) (n : nat)
    (s : ocaml_state) :
  let_rebuild_claims R X U I -> acc_text_ok X u ->
  wp (SimplifyPort.decl.Upwards_acc.no_lifted_constants u)
    (fun b _ => b = true) any_exn n s.
Proof.
  intros HC [Hl _].
  apply (wp_runs _ _ _ _ _
           (runs_as_itself _ _ n s (text_ua_no_lifted_constants _ _ _ _ HC u))).
  unfold UAt.no_lifted_constants. rewrite Hl.
  exact (lcs_is_empty_empty _ _ _ _ HC n s).
Qed.

(* What [UA.notify_removed] answers changes the cost metrics of the
   text only. *)
Lemma notify_text (R : readings) (X : expr_readings) (U : up_readings)
    (I : inline_readings) (r : SimplifyPort.decl.Removed_operations.t)
    (u u' : SimplifyPort.decl.Upwards_acc.t) (n : nat) (s s' : ocaml_state) :
  let_rebuild_claims R X U I ->
  run (SimplifyPort.decl.Upwards_acc.notify_removed r u) n s
  = Returned u' s' ->
  exists cm : SimplifyPort.decl.Cost_metrics.t,
    ua_text X u' = UAt.update_cost_metrics (ua_text X u) cm.
Proof.
  intros HC E.
  pose proof (text_answers _ _ _ n s u' s'
                (text_ua_notify_removed _ _ _ _ HC r u) E) as T.
  unfold UAt.notify_removed in T. rewrite run_bind in T.
  destruct (run (SimplifyPort.decl.Cost_metrics.notify_removed r
                   (UAt.cost_metrics (ua_text X u))) n s)
    as [cm s1 | | ]; [ | discriminate | discriminate].
  rewrite run_ret in T. injection T as T _. exists cm. symmetry. exact T.
Qed.

(* A term that reads is no primitive of the heap. *)
Ltac no_heap H :=
  repeat
    (cbn in H;
     first
       [ contradiction
       | match type of H with
         | context [match ?x with _ => _ end] => destruct x
         | @ex _ _ => destruct H as [? H]
         | _ /\ _ => destruct H as [_ H]
         | _ = _ => rewrite H; reflexivity
         end ]).

Lemma reads_no_heap (R : readings) (snn : SNd.simplified_named)
    (d' : FlambdaModel.named) :
  result_term_reads R snn d' -> FlambdaHeapLawsSpec.named_changes_heap d' = false.
Proof.
  destruct snn as [sv | prim dbg | ? ? | ?]; cbn [result_term_reads];
    try contradiction.
  - intros (sm & _ & ->). reflexivity.
  - intros [H | [H | [H | H]]];
      unfold primitive_reads, SimplifyUnaryContractsSpec.unary_primitive_reads,
        SimplifyUnaryKindsContractsSpec.kinds_primitive_reads in H;
      no_heap H.
Qed.

(* What the defining expression of a kept term that reads is: no end of
   a region, and, where it has at most generative effects, no change of
   the heap. *)
Lemma kept_named_facts (R : readings) (X : expr_readings) (U : up_readings)
    (I : inline_readings) (snn : SNd.simplified_named)
    (d' : FlambdaModel.named) (nm : Fd.Named.t) (n : nat)
    (s s' : ocaml_state) :
  let_rebuild_claims R X U I -> inline_terms R X U I ->
  result_term_reads R snn d' ->
  run (SNd.to_named snn) n s = Returned nm s' ->
  match nm with
  | Fd.Prim prim _ =>
    if_returns (FPd.is_end_region prim) (fun o => o = None)
  | _ => True
  end
  /\ if_returns (Fd.Named.at_most_generative_effects nm)
       (fun b => b = true -> FlambdaHeapLawsSpec.named_changes_heap d' = false).
Proof.
  intros HC HIM Hrd E.
  pose proof (reads_no_heap R snn d' Hrd) as Hh.
  split.
  2: { intros n0 s0.
       apply wp_any; [intros a _ _; exact Hh | intros; exact Logic.I]. }
  destruct snn as [sv | prim dbg | ? ? | ?]; cbn [result_term_reads] in Hrd;
    try contradiction.
  - pose proof (sn_to_named_simple _ _ _ _ HIM sv n s) as W.
    unfold wp, Kit_laws.ends in W. rewrite E in W. subst nm. exact Logic.I.
  - pose proof (sn_to_named_prim _ _ _ _ HC prim dbg n s) as W.
    unfold wp, Kit_laws.ends in W. rewrite E in W. subst nm.
    exact (end_region_read _ _ _ _ HC prim dbg d' Hrd).
Qed.

(* What [UA.add_cost_metrics_and_with_name_occurrences] answers has the
   name occurrences given, and new cost metrics. *)
Lemma add_text (X : expr_readings) (u u' : UAd.t) (cm : CMd.t)
    (no : NOd.t) (n : nat) (s s' : ocaml_state) :
  inline_texts X ->
  run (UAd.add_cost_metrics_and_with_name_occurrences u cm no) n s
  = Returned u' s' ->
  exists cm' : CMd.t,
    ua_text X u' = UAt.update_cost_metrics_name_occurrences (ua_text X u) cm'
                     no.
Proof.
  intros HT E.
  pose proof
    (text_answers _ _ _ n s u' s'
       (text_ua_add_cost_metrics_and_with_name_occurrences _ HT u cm no) E)
    as T.
  unfold UAt.add_cost_metrics_and_with_name_occurrences in T.
  rewrite run_bind in T.
  match type of T with
  | context [run ?m n s] =>
    destruct (run m n s) as [c s1 | | ]; [ | discriminate | discriminate]
  end.
  rewrite run_ret in T. injection T as T _. exists c. symmetry. exact T.
Qed.

Theorem rebuild_let_one_binding : rebuild_let_one_binding_statement.
Proof.
  intros starts R X U I HC HIT HIM sde xb sn original x d' re_b e_b uacc ar
    n s out s' Hok Hheld Hbind Hlcs Hx Hmode Hrd Hfn Hacc Hph Hart Hgm Hre
    Hrun.
  refine (run_by_wp _ n s out s' _ _ Hrun). clear Hrun.
  apply (wp_runs _ _ _ _ _
           (runs_as_itself _ _ n s (text_rebuild_let _ _ _ _ HC _ uacc ar))).
  pose proof (walk_Lr starts) as L.
  held_split L.
  assert (Hci : held (record_states starts) s (SEd.closure_info sde))
    by (held_by
          (mk_call _ _ (fun r : SEd.simplified_defining_expr => ret
             (SEd.closure_info r)))
          sde values_Simplified_expr L).
  assert (Hrm : held (record_states starts) s (SEd.removed_operations sde))
    by (held_by
          (mk_call _ _ (fun r : SEd.simplified_defining_expr => ret
             (SEd.removed_operations r)))
          sde values_Simplified_expr L).
  assert (Hbs : held (record_states starts) s (SEd.bindings_to_place sde))
    by (held_by
          (mk_call _ _ (fun r : SEd.simplified_defining_expr => ret
             (SEd.bindings_to_place r)))
          sde values_Simplified_expr L).
  destruct sde as [bs removed lcs top ci rid].
  cbn [SEd.bindings_to_place SEd.lifted_constants_from_defining_expr
       SEd.closure_info SEd.removed_operations] in Hbind, Hlcs, Hci, Hrm, Hbs.
  subst bs lcs.
  unfold SimplifyPort.Simplify_let_expr.rebuild_let. cbv beta iota zeta.
  (* The lifted constants of the defining expression: none. *)
  go L (k_in_or_out starts ci) as io s1.
  match goal with
  | |- wp (bind _ ?k) ?Q _ _ _ =>
    assert (Hk1 : wp (k SimplifyPort.decl.Lifted_constant_state.empty) Q
                    any_exn n s1);
      [ | destruct io; cbv iota;
          [ apply wp_ret_bind; exact Hk1
          | apply (wp_bind_runs _ _ _ _ _ _
                     (runs_as_itself _ _ n s1
                        (lcs_fold_empty _ _ _ _ HC _ _ _)));
            apply wp_ret_bind; exact Hk1 ] ]
  end.
  cbv beta.
  assert (He1 : held (record_states starts) s1
                  SimplifyPort.decl.Lifted_constant_state.empty)
    by (apply held_lcs_empty; assumption).
  go L (k_lcs_is_empty starts SimplifyPort.decl.Lifted_constant_state.empty)
    with (wp_of_if_returns _ _ _ _ (lcs_is_empty_empty _ _ _ _ HC))
    as b1 s2 Hb1.
  subst b1. unfold and_then. cbv iota.
  go L (k_no_lifted starts uacc) with (no_lifted_true R X U I uacc n _ HC Hacc)
    as b2 s3 Hb2.
  subst b2. cbn [orb]. cbv iota. apply wp_ret_bind. cbv beta.
  (* [put_bindings_around_body]. *)
  go L (k_notify starts removed uacc) with (wp_self _ _ _) as u2 s4 Hu2.
  destruct (notify_text R X U I removed uacc u2 n s3 s4 HC Hu2) as [cm2 Hu2t].
  walk_assoc.
  apply (wp_bind_runs _ _ _ _ _ _
           (runs_as_itself _ _ n s4 (text_list_map _ _ _ _ HC _ _ _ _))).
  cbn [list_map_text]. walk_assoc.
  destruct sn as [snn cm fns]. cbn [SNd.named SNd.free_names] in *.
  (* What the binding holds. *)
  held_uncons Hbs.
  assert (Hparts :
            held (record_states starts) s (Some (BPd.Singleton xb,
                             {| SNd.named := snn; SNd.cost_metrics := cm;
                                SNd.free_names := fns |}, original)))
    by (held_by
          (mk_call _ _
             (fun r : SNd.binding_to_place =>
                ret (match r with
                     | SNd.Keep_binding x1 x2 x3 => Some (x1, x2, x3)
                     | _ => None
                     end)))
          (SNd.Keep_binding (BPd.Singleton xb)
             {| SNd.named := snn; SNd.cost_metrics := cm;
                SNd.free_names := fns |} original)
          values_Simplified_named L).
  held_unsome Hparts. held_split L.
  rename H18 into Hxbp, H20 into Hsn0, H19 into Horig.
  assert (Hsnn : held (record_states starts) s snn)
    by (held_by (mk_call _ _ (fun r : SNd.t => ret (SNd.named r)))
          {| SNd.named := snn; SNd.cost_metrics := cm;
             SNd.free_names := fns |} values_Simplified_named L).
  assert (Hcm : held (record_states starts) s cm)
    by (held_by (mk_call _ _ (fun r : SNd.t => ret (SNd.cost_metrics r)))
          {| SNd.named := snn; SNd.cost_metrics := cm;
             SNd.free_names := fns |} values_Simplified_named L).
  assert (Hfns : held (record_states starts) s fns)
    by (held_by (mk_call _ _ (fun r : SNd.t => ret (SNd.free_names r)))
          {| SNd.named := snn; SNd.cost_metrics := cm;
             SNd.free_names := fns |} values_Simplified_named L).
  assert (Hxb : held (record_states starts) s (Some xb))
    by (held_by
          (mk_call _ _
             (fun r : BPd.t =>
                ret (match r with
                     | BPd.Singleton x1 => Some x1
                     | _ => None
                     end)))
          (BPd.Singleton xb) values_Bound_pattern L).
  held_unsome Hxb.
  (* The rewrite of the debugging information, if any: a binding of the
     same variable to a term that reads as [d'], with its names. *)
  apply (wp_post _ _
           (fun a s5 =>
              exists (snn1 : SNd.simplified_named) (cm1 : CMd.t)
                (fns1 : NOd.t),
                a = SNd.Keep_binding (BPd.Singleton xb)
                      {| SNd.named := snn1; SNd.cost_metrics := cm1;
                         SNd.free_names := fns1 |} original
                /\ held (record_states starts) s5 snn1
                /\ held (record_states starts) s5 cm1
                /\ held (record_states starts) s5 fns1
                /\ result_term_reads R snn1 d'
                /\ names_read U fns1
                     (FlambdaBindersSpec.free_variables_of_named d')
                /\ ok (record_states starts) s5
                /\ grows (record_states starts) s4 s5
                /\ SimplifyStatesSpec.stays (record_states starts) s4 s5)).
  { destruct snn as [sv | prim dbg0 | ? ? | ?];
      [ | | cbn in Hrd; contradiction | cbn in Hrd; contradiction].
    - apply wp_ret. exists (SNd.Simple sv), cm, fns.
      split; [reflexivity | ].
      split; [held_solve L | split; [held_solve L | split; [held_solve L | ]]].
      split; [exact Hrd | split; [exact Hfn | ]].
      split; [assumption | split; [grows_chain | stays_chain L]].
    - assert (Hpd : held (record_states starts) s (Some (prim, dbg0)))
        by (held_by
              (mk_call _ _
                 (fun r : SNd.simplified_named =>
                    ret (match r with
                         | SNd.Prim x1 x2 => Some (x1, x2)
                         | _ => None
                         end)))
              (SNd.Prim prim dbg0) values_Simplified_named L).
      held_unsome Hpd. held_split L.
      go L (k_singleton_opt starts (BPd.Singleton xb))
        with (wp_of_if_returns _ _ _ _ (singleton_opt _ _ _ _ HC xb))
        as o s5 Ho.
      subst o. cbv iota.
      go L (k_bv_var starts xb)
        with (wp_of_if_returns _ _ _ _ (bound_var_var _ _ _ _ HIM xb))
        as v s6 Hv.
      subst v.
      go L (k_simple_var starts (bv_var I xb)) as sv s7.
      go L (k_creation_dacc starts u2) as dc s8.
      go L (k_find_dbg starts dc sv) as o s9.
      destruct o as [dbg | ]; cbv iota.
      + (* A rewrite: the primitive again, with the new information. *)
        match goal with
        | Hh : held _ s9 (Some dbg) |- _ => held_unsome Hh
        end.
        walk_assoc.
        go L (k_uenv starts u2) as ue s10.
        go L (k_machine_width starts ue) as mw s11.
        go L (k_create_prim starts prim dbg)
          with (wp_of_if_returns _ _ _ _
                  (named_create_prim _ _ _ _ HC prim dbg))
          as nm s12 Hnm12.
        subst nm.
        go L (k_sn_create starts mw (Fd.Prim prim dbg))
          with (wp_of_if_returns _ _ _ _
                  (sn_create_prim _ _ _ _ HC mw prim dbg d' Hrd))
          as r s13 Hr13.
        destruct Hr13 as [Hrn Hrf].
        apply wp_ret.
        destruct r as [snn1 cm1 fns1].
        cbn [SNd.named SNd.free_names] in Hrn, Hrf.
        assert (H1n : held (record_states starts) s13 snn1)
          by (held_by (mk_call _ _ (fun r : SNd.t => ret (SNd.named r)))
                {| SNd.named := snn1; SNd.cost_metrics := cm1;
                   SNd.free_names := fns1 |} values_Simplified_named L).
        assert (H1c : held (record_states starts) s13 cm1)
          by (held_by
                (mk_call _ _ (fun r : SNd.t => ret (SNd.cost_metrics r)))
                {| SNd.named := snn1; SNd.cost_metrics := cm1;
                   SNd.free_names := fns1 |} values_Simplified_named L).
        assert (H1f : held (record_states starts) s13 fns1)
          by (held_by
                (mk_call _ _ (fun r : SNd.t => ret (SNd.free_names r)))
                {| SNd.named := snn1; SNd.cost_metrics := cm1;
                   SNd.free_names := fns1 |} values_Simplified_named L).
        exists snn1, cm1, fns1.
        split; [reflexivity | ].
        split; [exact H1n | split; [exact H1c | split; [exact H1f | ]]].
        split; [rewrite Hrn; exact Hrd | split; [exact Hrf | ]].
        split; [assumption | split; [grows_chain | stays_chain L]].
      + apply wp_ret. exists (SNd.Prim prim dbg0), cm, fns.
        split; [reflexivity | ].
        split;
          [held_solve L | split; [held_solve L | split; [held_solve L | ]]].
        split; [exact Hrd | split; [exact Hfn | ]].
        split; [assumption | split; [grows_chain | stays_chain L]]. }
  intros b s5
    (snn1 & cm1 & fns1 & Hb & Hsnn1 & Hcm1 & Hfns1 & Hrd1 & Hfn1 & Hok5 & Hg5
     & Hs5).
  subst b.
  skip_ret. skip_ret.
  (* The flag of the phantom [Let]s and the names of the body. *)
  assert (Hph2 : if_returns (UAt.generate_phantom_lets (ua_text X u2))
                   (fun b => b = false))
    by (rewrite Hu2t; exact Hph).
  go L (k_gen starts u2)
    with (wp_runs _ _ _ _ _
            (runs_as_itself _ _ n s5
               (text_ua_generate_phantom_lets _ _ _ _ HC u2))
            (wp_of_if_returns _ _ _ _ Hph2))
    as gpl s6 Hgpl.
  subst gpl.
  go L (k_name_occ starts u2)
    with (wp_text_ret _ _ _ _ (text_ua_name_occurrences _ HIT u2))
    as fn s7 Hfn7.
  subst fn.
  assert (Efn : UAt.name_occurrences (ua_text X u2)
                = UAt.name_occurrences (ua_text X uacc))
    by (rewrite Hu2t; reflexivity).
  rewrite Efn in *.
  (* The [List.map] of the bindings: one. *)
  walk_assoc.
  apply (wp_bind_runs _ _ _ _ _ _
           (runs_as_itself _ _ n s7 (text_list_map _ _ _ _ HC _ _ _ _))).
  cbn [list_map_text]. apply wp_bind_assoc.
  apply (wp_post _ _
           (fun b2 s8 =>
              ok (record_states starts) s8
              /\ grows (record_states starts) s7 s8
              /\ SimplifyStatesSpec.stays (record_states starts) s7 s8
              /\ ((exists xb' : SimplifyPort.decl.Bound_var.t,
                     b2 = SNd.Keep_binding (BPd.Singleton xb')
                            {| SNd.named := snn1; SNd.cost_metrics := cm1;
                               SNd.free_names := fns1 |} original
                     /\ held (record_states starts) s8 (BPd.Singleton xb')
                     /\ bv_var I xb' = bv_var I xb
                     /\ bv_mode I xb' = NMd.normal)
                  \/ (b2 = SNd.Delete_binding original
                      /\ ~ In x (names_of U
                                   (UAt.name_occurrences (ua_text X uacc)))
                      /\ FlambdaHeapLawsSpec.named_changes_heap d' = false)))).
  { cbn [SNd.named SNd.cost_metrics SNd.free_names]. walk_assoc.
    go L (k_bv_var starts xb)
      with (wp_of_if_returns _ _ _ _ (bound_var_var _ _ _ _ HIM xb))
      as v s8 Hv.
    subst v.
    go L (k_greatest starts (UAt.name_occurrences (ua_text X uacc))
            (bv_var I xb))
      with (wp_both _ _ _ _ _ (wp_of_if_returns _ _ _ _ Hgm)
              (wp_of_if_returns _ _ _ _ (greatest_mode _ _ _ _ HC _ _ _ Hx)))
      as gm s9 Hgm9.
    destruct Hgm9 as [Hgm9 Hgma].
    go L (k_pattern_mode starts (BPd.Singleton xb))
      with (wp_of_if_returns _ _ _ _ (bound_pattern_name_mode _ _ _ _ HIM xb))
      as dm s10 Hdm.
    rewrite Hmode in Hdm. subst dm.
    go L (k_present starts NMd.normal) as pm s11.
    go L (k_compare starts gm pm) as c s12.
    match goal with
    | |- wp (bind _ ?k) ?Q _ _ _ =>
      assert (Hmm : forall b : bool, wp (k b) Q any_exn n s12);
        [ | destruct c; exact (wp_ret_bind _ _ _ _ _ _ (Hmm _)) ]
    end.
    intros mm. cbv beta.
    go L (k_to_named starts snn1) with (wp_self _ _ _) as nm s13 Hnm13.
    destruct (kept_named_facts R X U I snn1 d' nm n s12 s13 HC HIM Hrd1 Hnm13)
      as [Hreg Hgen].
    destruct mm.
    { never. }
    cbv iota. unfold seq. apply wp_ret_bind. cbv beta.
    (* No end of a region. *)
    match goal with
    | |- wp (bind _ ?k) ?Q _ _ _ =>
      assert (Her : forall s' : ocaml_state,
                 ok (record_states starts) s' ->
                 grows (record_states starts) s13 s' ->
                 SimplifyStatesSpec.stays (record_states starts) s13 s' ->
                 wp (k None) Q any_exn n s')
    end.
    2: { destruct nm as [sv1 | p1 d1 | sc1 am1 | scg1 | ri1];
         cbv iota in Hreg |- *;
         try (apply wp_ret_bind; apply Her;
              [assumption | grows_chain | stays_chain L]).
         assert (Hp1 : held (record_states starts) s13 (Some (p1, d1)))
           by (held_by
                 (mk_call _ _
                    (fun r : Fd.named =>
                       ret (match r with
                            | Fd.Prim x1 x2 => Some (x1, x2)
                            | _ => None
                            end)))
                 (Fd.Prim p1 d1) values_Flambda L).
         held_unsome Hp1. held_split L.
         go L (k_end_region starts p1) with (wp_of_if_returns _ _ _ _ Hreg)
           as o s14 Ho.
         subst o. apply Her; [assumption | grows_chain | stays_chain L]. }
    intros s14 Hok14 Hg14 Hs14. cbv beta iota. apply wp_ret_bind.
    cbv beta iota. unfold or_else, negb. cbv beta iota.
    go L (k_generative starts nm) with (wp_self _ _ _) as g s15 Hg15.
    assert (Hgv : g = true -> FlambdaHeapLawsSpec.named_changes_heap d' = false).
    { pose proof (Hgen n s14) as Hx1. unfold wp, Kit_laws.ends in Hx1.
      rewrite Hg15 in Hx1. exact Hx1. }
    skip_ret.
    destruct g; cbv iota.
    - (* At most generative effects: the binding may go. *)
      match goal with
      | |- wp (bind _ ?k) ?Q _ _ _ =>
        assert (Hd : forall b : bool, wp (k b) Q any_exn n s15);
          [ | destruct nm; exact (wp_ret_bind _ _ _ _ _ _ (Hd _)) ]
      end.
      intros isd. cbv beta.
      go L (k_is_present starts gm)
        with (wp_of_if_returns _ _ _ _ (or_absent_is_present _ _ _ _ HC gm))
        as hu s16 Hhu.
      match goal with
      | |- wp (bind _ ?k) ?Q _ _ _ =>
        assert (Hc : forall (cp : bool) (s' : ocaml_state),
                   ok (record_states starts) s' ->
                   grows (record_states starts) s16 s' ->
                   SimplifyStatesSpec.stays (record_states starts) s16 s' ->
                   wp (k cp) Q any_exn n s')
      end.
      2: { destruct isd; cbv iota.
           - apply wp_ret_bind.
             apply (Hc false); [assumption | grows_chain | stays_chain L].
           - apply (wp_bind_runs _ _ _ _ _ _
                      (runs_as_itself _ _ n s16
                         (exists_singleton _ _ _ _ HC xb _))).
             cbv beta. walk_assoc.
             go L (k_bv_var starts xb) as v s17.
             go L (k_user_visible starts v) as cp s18.
             apply (Hc cp); [assumption | grows_chain | stays_chain L]. }
      intros cp s17 Hok17 Hg17 Hs17. cbv beta iota. apply wp_ret_bind.
      cbv beta.
      destruct hu; cbn [orb andb]; cbv iota.
      + (* Used: kept at the normal mode. *)
        assert (Ep : gm = NMd.Or_absent.Present NMd.normal).
        { destruct Hgm9 as [E | E]; [ | exact E].
          exfalso. exact (proj1 Hhu eq_refl E). }
        subst gm. cbv iota. apply wp_ret_bind. cbv beta.
        unfold seq. walk_assoc.
        go L (k_can_be starts NMd.normal) as cb s18.
        destruct cb; unfold assert_; cbv iota; [ | apply wp_raise_bind].
        apply wp_ret_bind. cbv beta.
        go L (k_with_mode starts (BPd.Singleton xb) NMd.normal)
          with (wp_of_if_returns _ _ _ _ (with_normal_mode _ _ _ _ HC xb))
          as p s19 Hp.
        destruct Hp as [xb' [-> [Hv' Hm']]].
        apply wp_ret.
        split; [assumption | split; [grows_chain | split; [stays_chain L | ]]].
        left. exists xb'.
        split; [reflexivity | split; [assumption | split; assumption]].
      + (* Unused: dropped. *)
        apply wp_ret.
        split; [assumption | split; [grows_chain | split; [stays_chain L | ]]].
        right. split; [reflexivity | split; [ | exact (Hgv eq_refl)]].
        apply (proj1 Hgma). destruct gm as [ | m]; [reflexivity | ].
        exfalso.
        assert (F : false = true) by (apply (proj2 Hhu); discriminate).
        discriminate F.
    - (* More than generative effects: kept. *)
      unfold seq. walk_assoc.
      go L (k_is_normal starts NMd.normal) as bn s16.
      destruct bn; cbv iota; [ | never].
      apply wp_ret_bind. apply wp_ret.
      split; [assumption | split; [grows_chain | split; [stays_chain L | ]]].
      left. exists xb.
      split; [reflexivity | ].
      split; [held_solve L | split; [reflexivity | exact Hmode]]. }
  intros b2 s8 [Hok8 [Hg8 [Hs8 Hb2]]].
  skip_ret. skip_ret.
  (* The unboxing rewrites no [Let]. *)
  walk_assoc.
  go L (k_mur starts u2)
    with (wp_text_ret _ _ _ _ (text_ua_mutable_unboxing_result _ _ _ _ HC u2))
    as r s9 Hr.
  assert (Elr : SimplifyPort.decl.Flow_types.Mutable_unboxing_result
                  .let_rewrites r
                = SimplifyPort.decl.Named_rewrite_id.Map.empty).
  { destruct Hacc as [_ Hlr]. rewrite Hr, Hu2t. exact Hlr. }
  destruct r as [dub epa lr].
  assert (Elr' : lr = SimplifyPort.decl.Named_rewrite_id.Map.empty)
    by exact Elr.
  subst lr. cbv iota. walk_assoc.
  apply wp_bind. apply wp_match_exn. cbv beta.
  unfold wp at 1. rewrite (map_find_empty _ _ _ _ HC _ rid n s9).
  cbn [Kit_laws.ends]. unfold handled. rewrite exn_match_make.
  cbv beta iota. apply wp_ret. cbv beta iota.
  (* [EB.make_new_let_bindings] of the one binding. *)
  apply (wp_bind_runs _ _ _ _ _ _
           (runs_as_itself _ _ n s9
              (text_eb_make_new_let_bindings _ HIT u2 [b2] re_b))).
  unfold SimplifyPort.Expr_builder.make_new_let_bindings. cbv beta zeta.
  walk_assoc.
  apply (wp_bind_runs _ _ _ _ _ _
           (runs_as_itself _ _ n s9 (list_rev _ _ _ _ HIM _ [b2]))).
  apply wp_ret_bind. cbn [rev app]. cbv beta.
  apply (wp_bind_runs _ _ _ _ _ _
           (runs_as_itself _ _ n s9
              (listlabels_fold_left _ _ _ _ HIM _ _ _ _ _))).
  cbn [fold_of_list]. cbv beta. walk_assoc. apply wp_ret_bind.
  cbv beta iota.
  destruct Hb2 as [[xb' [-> [Hxh [Hv' Hm']]]] | [-> [Hnx Hheap]]];
    cbv beta iota.
  - (* Kept: [create_let]. *)
    assert (Hxb' : held (record_states starts) s8 (Some xb'))
      by (held_by
            (mk_call _ _
               (fun r : BPd.t =>
                  ret (match r with
                       | BPd.Singleton x1 => Some x1
                       | _ => None
                       end)))
            (BPd.Singleton xb') values_Bound_pattern L).
    held_unsome Hxb'.
    repeat (cbv beta iota; walk_assoc; apply wp_ret_bind). cbv beta iota.
    go L (k_to_named starts snn1) with (wp_self _ _ _) as nm2 s10 Hnm2.
    assert (Hans : answer_of (SNd.to_named snn1) nm2)
      by (exists n, s9, s10; exact Hnm2).
    cbv iota. unfold SimplifyPort.Expr_builder.create_let. walk_assoc.
    go L (k_pattern_mode starts (BPd.Singleton xb'))
      with (wp_of_if_returns _ _ _ _ (bound_pattern_name_mode _ _ _ _ HIM xb'))
      as dm s11 Hdm.
    rewrite Hm' in Hdm. subst dm.
    go L (k_is_phantom starts NMd.normal)
      with (wp_of_if_returns _ _ _ _ (name_mode_normal _ _ _ _ HIM))
      as ip s12 Hip.
    subst ip.
    go L (k_name_occ starts u2)
      with (wp_text_ret _ _ _ _ (text_ua_name_occurrences _ HIT u2))
      as fn s13 Hfn13.
    subst fn. rewrite Efn in *.
    cbn [negb].
    repeat (cbv beta iota; walk_assoc; apply wp_ret_bind). cbv beta iota.
    apply (wp_bind_runs _ _ _ _ _ _
             (runs_as_itself _ _ n s13
                (bound_pattern_fold_singleton _ _ _ _ HIM _ xb' _ _))).
    cbv beta. walk_assoc.
    go L (k_bv_var starts xb')
      with (wp_of_if_returns _ _ _ _ (bound_var_var _ _ _ _ HIM xb'))
      as v s14 Hv.
    subst v.
    assert (Hx' : var_of I (bv_var I xb') = Some x) by (rewrite Hv'; exact Hx).
    go L (k_remove_var starts (UAt.name_occurrences (ua_text X uacc))
            (bv_var I xb'))
      with (wp_of_if_returns _ _ _ _ (names_remove_var _ _ _ _ HIM _ _ _ Hx'))
      as w s15 Hw.
    go L (k_union starts w fns1)
      with (wp_of_if_returns _ _ _ _ (names_union _ _ _ _ HC w fns1))
      as fnl s16 Hfnl.
    go L (k_increase starts false cm1) as cm3 s17.
    go L (k_add_cm starts u2 cm3 fnl) with (wp_self _ _ _) as u3 s18 Hu3.
    destruct (add_text X u2 u3 cm3 fnl n s17 s18 HIT Hu3) as [cm4 Hu3t].
    assert (Hart3 : if_returns (UAt.are_rebuilding_terms (ua_text X u3))
                      (art_rebuilds I))
      by (rewrite Hu3t, Hu2t; exact Hart).
    go L (k_art starts u3)
      with (wp_runs _ _ _ _ _
              (runs_as_itself _ _ n s18
                 (text_ua_are_rebuilding_terms _ HIT u3))
              (wp_of_if_returns _ _ _ _ Hart3))
      as art s19 Hart19.
    go L (k_dnrt starts art) as dn s20.
    match goal with
    | |- wp (bind _ ?k) ?Q _ _ _ =>
      assert (Hr3 : forall s' : ocaml_state,
                 ok (record_states starts) s' ->
                 grows (record_states starts) s20 s' ->
                 SimplifyStatesSpec.stays (record_states starts) s20 s' ->
                 wp (k u3) Q any_exn n s')
    end.
    2: { destruct dn; cbv iota.
         - apply wp_ret_bind.
           apply Hr3; [assumption | grows_chain | stays_chain L].
         - unfold SimplifyPort.Expr_builder.add_set_of_closures_offsets.
           cbv zeta.
           apply (wp_bind_runs _ _ _ _ _ _
                    (runs_as_itself _ _ n s20
                       (named_fold_no_code _ _ _ _ HC _
                          {| SNd.named := snn1; SNd.cost_metrics := cm1;
                             SNd.free_names := fns1 |} d' nm2 u3 _ _ Hrd1
                          Hans))).
           apply wp_ret_bind.
           apply Hr3; [assumption | grows_chain | stays_chain L]. }
    intros s21 Hok21 Hg21 Hs21. cbv beta.
    go L (k_art starts u3)
      with (wp_runs _ _ _ _ _
              (runs_as_itself _ _ n s21
                 (text_ua_are_rebuilding_terms _ HIT u3))
              (wp_of_if_returns _ _ _ _ Hart3))
      as art2 s22 Hart22.
    go L (k_re_create_let starts art2 (BPd.Singleton xb') nm2 re_b
            (UAt.name_occurrences (ua_text X uacc)))
      with (wp_of_if_returns _ _ _ _
              (re_create_let_named _ _ _ _ HC art2 xb'
                 {| SNd.named := snn1; SNd.cost_metrics := cm1;
                    SNd.free_names := fns1 |} nm2 re_b _ x d' e_b Hart22 Hx'
                 Hrd1 Hans Hre))
      as re s23 Hre23.
    repeat (cbv beta iota; walk_assoc; apply wp_ret_bind).
    cbv beta iota. apply wp_returns_to. intros E.
    exists s23, re, u3.
    split; [assumption | ].
    split; [stays_chain L | ].
    split; [held_solve L | ].
    split; [unfold ue_of; rewrite Hu3t, Hu2t; reflexivity | ].
    split; [rewrite Hu3t, Hu2t; reflexivity | ].
    split; [unfold acc_text_ok; rewrite Hu3t, Hu2t; exact Hacc | ].
    split; [ | exact E].
    left. split.
    + rewrite Hv' in Hre23. exact Hre23.
    + intros y. unfold acc_names. rewrite Hu3t.
      cbn [UAt.name_occurrences UAt.update_cost_metrics_name_occurrences].
      rewrite Hfnl, Hw, (Hfn1 y). reflexivity.
  - (* Dropped: the removed operations of the original. *)
    walk_assoc.
    match goal with
    | |- wp (bind _ ?k) ?Q _ _ _ =>
      assert (Hfin : forall (u3 : UAd.t) (s10 : ocaml_state),
                 ok (record_states starts) s10 ->
                 grows (record_states starts) s s10 ->
                 SimplifyStatesSpec.stays (record_states starts) s s10 ->
                 held (record_states starts) s10 u3 ->
                 (exists cm3 : CMd.t,
                    ua_text X u3 = UAt.update_cost_metrics (ua_text X uacc) cm3)
                 -> wp (k u3) Q any_exn n s10)
    end.
    { intros u3 s10 Hok10 Hg10 Hs10 Hh10 [cm3 Ht3].
      repeat (cbv beta iota; walk_assoc; apply wp_ret_bind).
      cbv beta iota. apply wp_returns_to. intros E.
      exists s10, re_b, u3.
      split; [assumption | ].
      split; [assumption | ].
      split; [held_solve L | ].
      split; [unfold ue_of; rewrite Ht3; reflexivity | ].
      split; [rewrite Ht3; reflexivity | ].
      split; [unfold acc_text_ok; rewrite Ht3; exact Hacc | ].
      split; [ | exact E].
      right. split; [exact Hre | split; [exact Hheap | split; [exact Hnx | ]]].
      intros y. unfold acc_names. rewrite Ht3. reflexivity. }
    destruct original as [o | ];
      [destruct o as [sv1 | p1 d1 | sc1 am1 | scg1 | ri1] | ]; cbv iota;
      try (apply wp_ret_bind;
           apply Hfin; [assumption | grows_chain | stays_chain L
                        | held_solve L | exists cm2; exact Hu2t]).
    + (* A primitive. *)
      held_unsome Horig.
      assert (Hp1 : held (record_states starts) s (Some (p1, d1)))
        by (held_by
              (mk_call _ _
                 (fun r : Fd.named =>
                    ret (match r with
                         | Fd.Prim x1 x2 => Some (x1, x2)
                         | _ => None
                         end)))
              (Fd.Prim p1 d1) values_Flambda L).
      held_unsome Hp1. held_split L.
      walk_assoc.
      go L (k_removed_prim starts p1) as op s10.
      go L (k_notify starts op u2) with (wp_self _ _ _) as u3 s11 Hu3.
      destruct (notify_text R X U I op u2 u3 n s10 s11 HC Hu3) as [cm3 Hu3t].
      apply Hfin; [assumption | grows_chain | stays_chain L | assumption | ].
      exists cm3. rewrite Hu3t, Hu2t. reflexivity.
    + (* A set of closures. *)
      assert (Hal : held (record_states starts) s9 ROd.alloc)
        by (held_by (mk_call _ _ (fun _ : unit => ret ROd.alloc)) tt
              values_Removed_operations L).
      go L (k_notify starts ROd.alloc u2) with (wp_self _ _ _) as u3 s11 Hu3.
      destruct (notify_text R X U I ROd.alloc u2 u3 n s9 s11 HC Hu3)
        as [cm3 Hu3t].
      apply Hfin; [assumption | grows_chain | stays_chain L | assumption | ].
      exists cm3. rewrite Hu3t, Hu2t. reflexivity.
Qed.
