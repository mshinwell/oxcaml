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


(* The proofs of the statements of SimplifyLetCorrectSpec.v. Nothing
   here needs review but that each theorem has the statement of its
   name. Nothing is assumed in this file: the claims are premises of
   the theorem, as the statement has them.

   HOW. The goal of the run form (where the run returns [out] at [s'],
   [out] and [s'] are what a run of the [down_to_up] given returns, at
   the same fuel of the run, from a state with [ok] that the state at
   which [simplify_expr] is called stays to (that state or one after
   it), on values of which [down_post] holds; it does not say that
   [simplify_expr] called the [down_to_up]) is turned
   into a condition on the end of the run of [simplify_expr] ([wp]):
   where it ends with the answer and the state given, that holds. The
   text is then walked one call at a time, as the landed walks of the
   states of record walk it (SimplifyNamedReachProofs.v): each call of
   the list of record keeps the states; the three that the list has
   not keep them by the claims; what the reading and what the [Let]
   asks say of each answer is taken from their nests, at the state at
   which the call is made. The body is simplified at a smaller fuel:
   the way down below (the first part of the hypothesis) gives the run
   form there, and
   the function that it is given makes the simplified [Let] at the
   state at which it is called (the two claims of the same state).
   The model's rules are used as the landed proof of the way down of a
   [Let] uses them (SimplifyLetDownProofs.v).

   THE WAY UP, in the run form of the way up: the run of [rebuild_expr]
   that returns is unfolded by its equation (two units of fuel, the
   opening by [match_t_parts]) until it is the run of [rebuild_expr]
   one unit below on the simplified body, with the function that calls
   [rebuild_let]; the way up below gives that run at the body (what
   the body asks is the arm of the [Let] of the asks of the way up,
   unfolded by [gfp_unfold]); the walk of [rebuild_let] gives the rest.
   The free names are counted with the model's free variables of a
   [Let] ([in_free_variables_let]).

   This file follows no file of the compiler: it steps through the
   Rocq text of Simplify ([simplify_expr], [simplify_let],
   Simplify_expr.v; [simplify_let] and [simplify_let0],
   Simplify_let_expr.v) by the names of that text, and writes out no
   function of it. *)

From Stdlib Require Import ZArith List.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Simplify_expr SimplifyPort.Simplify_let_expr.
From SimplifyPort.decl Require Bound_pattern Bound_var Closure_info
  Downwards_acc Downwards_env Flambda Lifted_constant_state Named_rewrite_id
  Or_invalid Removed_operations Simplified_expr Simplified_named
  Simplify_named Simplify_named_result.
From OxCamlFlambda2 Require Import FlambdaModel.
From OxCamlFlambda2 Require FlambdaAlphaSpec FlambdaContextSpec.
From OxCamlFlambda2Types Require FlambdaTypingEnv FlambdaMeetKeepsSpec
  FlambdaTypeGrammar FlambdaMeetSpec.
From SimplifyPortAgainstModel Require Import SimplifyMachineSpec
  SimplifyCodesSpec SimplifyCodesDecl SimplifyStatesSpec
  SimplifyStatesProofs SimplifyReachedSpec SimplifyReachedProofs
  SimplifyDeclCallsSpec SimplifyTextValuesSpec SimplifyTextCallsSpec
  SimplifyListTactics FlambdaModelExitsSpec FlambdaModelExitsProofs
  SimplifyNamedReachProofs SimplifyLetDownSpec SimplifyLetDownProofs
  SimplifyExprCorrectSpec SimplifyLetClausesSpec SimplifyLetCorrectSpec
  SimplifyExprFormsSpec SimplifyLetRebuildSpec.
From OxCamlFlambda2 Require FlambdaBindersSpec FlambdaNominalSpec
  FlambdaFreeNamesProofs FlambdaMapSpec FlambdaMapProofs.
From SimplifyPortAgainstModel Require SimplifyExprCorrectProofs
  SimplifyLetRebuildProofs SimplifyLetRebuildFlowProofs.
Import ListNotations.
From SimplifyPortAgainstModel Require Import SimplifyExprGeneralChoiceSpec.
From SimplifyPortAgainstModel Require SimplifyExprGeneralChoiceProofs.

(* ======================================================================== *)
(* 1. Of the monad                                                          *)
(* ======================================================================== *)

(* A run that returns, by a condition on its end. *)
Lemma run_by_wp {A : Type} (m : M A) (n : nat) (s : ocaml_state) (a : A)
    (s' : ocaml_state) (P : Prop) :
  wp m (fun a0 s0 => a0 = a -> s0 = s' -> P) any_exn n s ->
  run m n s = Returned a s' -> P.
Proof.
  intros H E. unfold wp, ends in H. rewrite E in H. exact (H eq_refl eq_refl).
Qed.

(* Two conditions on one end. *)
Lemma wp_both {A : Type} (m : M A) (Q1 Q2 : A -> ocaml_state -> Prop)
    (n : nat) (s : ocaml_state) :
  wp m Q1 any_exn n s -> wp m Q2 any_exn n s ->
  wp m (fun a s' => Q1 a s' /\ Q2 a s') any_exn n s.
Proof. unfold wp. destruct (run m n s); simpl; auto. Qed.

(* A condition of every [i] on one end. *)
Lemma wp_every {A J : Type} (m : M A) (Q : J -> A -> ocaml_state -> Prop)
    (n : nat) (s : ocaml_state) :
  (forall i : J, wp m (Q i) any_exn n s) ->
  wp m (fun a s' => forall i : J, Q i a s') any_exn n s.
Proof.
  intros H. unfold wp, Kit_laws.ends in *.
  destruct (run m n s) eqn:E;
    [intros i; exact (H i) | exact I | exact I].
Qed.

(* What [if_returns] says, on one end. *)
Lemma wp_of_if_returns {A : Type} (m : M A) (P : A -> Prop) (n : nat)
    (s : ocaml_state) :
  if_returns m P -> wp m (fun a _ => P a) any_exn n s.
Proof. intros H. exact (H n s). Qed.

(* A computation that runs as another. *)
Lemma wp_by_runs {A : Type} (m m' : M A) (Q : A -> ocaml_state -> Prop)
    (n : nat) (s : ocaml_state) :
  run m n s = run m' n s -> wp m' Q any_exn n s -> wp m Q any_exn n s.
Proof. intros E H. unfold wp in *. rewrite E. exact H. Qed.

(* A declared function that runs as its text, read as itself. *)
Lemma runs_as_itself {A : Type} (m text : M A) (n : nat) (s : ocaml_state) :
  runs_as_text m (fun a => a) text -> run m n s = run text n s.
Proof.
  intros H. rewrite <- (H n s). rewrite run_bind.
  destruct (run m n s); [rewrite run_ret | | ]; reflexivity.
Qed.

(* A run of a [bind] that returns. *)
Lemma run_bind_returned {A B : Type} (m : M A) (k : A -> M B) (n : nat)
    (s : ocaml_state) (b : B) (s' : ocaml_state) :
  run (bind m k) n s = Returned b s' ->
  exists (a : A) (s1 : ocaml_state),
    run m n s = Returned a s1 /\ run (k a) n s1 = Returned b s'.
Proof.
  rewrite run_bind. destruct (run m n s) as [a s1 | e s1 | ]; intro H;
    [exists a, s1; split; [reflexivity | exact H] | discriminate
    | discriminate].
Qed.

Section The_let.

  Context (starts : run_start -> Prop).

  #[local] Abbreviation St := (record_states starts).

  Lemma let_Lr : stays_laws St.
  Proof.
    exact
      (reached_stays_laws list_of_record (simplify_start starts)
         (simplify_seed starts)).
  Qed.

  Lemma let_grows (s s' : ocaml_state) :
    SimplifyStatesSpec.ok St s -> SimplifyStatesSpec.stays St s s' ->
    SimplifyStatesSpec.grows St s s'.
  Proof.
    exact
      (reached_grows_of_stays list_of_record (simplify_start starts)
         (simplify_seed starts) s s').
  Qed.

  (* ====================================================================== *)
  (* 2. The calls of the list that the walk makes keep the states          *)
  (* ====================================================================== *)

  Lemma let_keeps_descr (e : SimplifyPort.decl.Flambda.Expr.t) :
    call_keeps St e (SimplifyPort.decl.Flambda.Expr.descr e).
  Proof.
    keeps_by (mk_call _ _ (fun p => SimplifyPort.decl.Flambda.Expr.descr p))
      e using (in_list calls_Flambda).
  Qed.

  Lemma let_keeps_defining_expr (le : SimplifyPort.decl.Flambda.Let.t) :
    call_keeps St le (SimplifyPort.decl.Flambda.Let.defining_expr le).
  Proof.
    keeps_by
      (mk_call _ _ (fun p => SimplifyPort.decl.Flambda.Let.defining_expr p))
      le using (in_list calls_Flambda).
  Qed.

  Lemma let_keeps_clear (dacc : DA.t) :
    call_keeps St dacc
      (SimplifyPort.decl.Downwards_acc.get_and_clear_lifted_constants dacc).
  Proof.
    keeps_by
      (mk_call _ _
         (fun p =>
            SimplifyPort.decl.Downwards_acc.get_and_clear_lifted_constants p))
      dacc using (in_list calls_Downwards_acc).
  Qed.

  Lemma let_keeps_lifted (dacc : DA.t) :
    call_keeps St dacc
      (SimplifyPort.decl.Downwards_acc.get_lifted_constants dacc).
  Proof.
    keeps_by
      (mk_call _ _
         (fun p => SimplifyPort.decl.Downwards_acc.get_lifted_constants p))
      dacc using (in_list calls_Downwards_acc).
  Qed.

  Lemma let_keeps_add (o : option unit) (dacc : DA.t)
      (c : SimplifyPort.decl.Lifted_constant_state.t) :
    call_keeps St (o, dacc, c)
      (SimplifyPort.decl.Downwards_acc.add_to_lifted_constant_accumulator o
         dacc c).
  Proof.
    keeps_by
      (mk_call _ _
         (fun p =>
            SimplifyPort.decl.Downwards_acc.add_to_lifted_constant_accumulator
              (F (F p)) (S (F p)) (S p)))
      (o, dacc, c) using (in_list calls_Downwards_acc).
  Qed.

  Lemma let_keeps_denv (dacc : DA.t) :
    call_keeps St dacc (SimplifyPort.decl.Downwards_acc.denv dacc).
  Proof.
    keeps_by (mk_call _ _ (fun p => SimplifyPort.decl.Downwards_acc.denv p))
      dacc using (in_list calls_Downwards_acc).
  Qed.

  Lemma let_keeps_closure_info (denv : SimplifyPort.decl.Downwards_env.t) :
    call_keeps St denv (SimplifyPort.decl.Downwards_env.closure_info denv).
  Proof.
    keeps_by
      (mk_call _ _ (fun p => SimplifyPort.decl.Downwards_env.closure_info p))
      denv using (in_list calls_Downwards_env).
  Qed.

  Lemma let_keeps_toplevel (denv : SimplifyPort.decl.Downwards_env.t) :
    call_keeps St denv
      (SimplifyPort.decl.Downwards_env.at_unit_toplevel denv).
  Proof.
    keeps_by
      (mk_call _ _
         (fun p => SimplifyPort.decl.Downwards_env.at_unit_toplevel p))
      denv using (in_list calls_Downwards_env).
  Qed.

  Lemma let_keeps_rewrite_id :
    call_keeps St tt (SimplifyPort.decl.Named_rewrite_id.create tt).
  Proof.
    keeps_by
      (mk_call _ _ (fun p => SimplifyPort.decl.Named_rewrite_id.create p))
      tt using (in_list calls_Named_rewrite_id).
  Qed.

  Lemma let_keeps_result_dacc (r : SimplifyPort.decl.Simplify_named_result.t)
      : call_keeps St r (SimplifyPort.decl.Simplify_named_result.dacc r).
  Proof.
    keeps_by
      (mk_call _ _
         (fun p => SimplifyPort.decl.Simplify_named_result.dacc p))
      r using (in_list calls_Simplify_named_result).
  Qed.

  Lemma let_keeps_bindings (r : SimplifyPort.decl.Simplify_named_result.t) :
    call_keeps St r
      (SimplifyPort.decl.Simplify_named_result.bindings_to_place r).
  Proof.
    keeps_by
      (mk_call _ _
         (fun p => SimplifyPort.decl.Simplify_named_result.bindings_to_place p))
      r using (in_list calls_Simplify_named_result).
  Qed.

  Lemma let_keeps_invalid (inv : SimplifyPort.decl.Flambda.Invalid.t) :
    call_keeps St inv
      (SimplifyPort.decl.Simplified_expr.simplified_invalid inv).
  Proof.
    keeps_by
      (mk_call _ _
         (fun p => SimplifyPort.decl.Simplified_expr.simplified_invalid p))
      inv using (in_list calls_Simplified_expr).
  Qed.

  Lemma let_keeps_notify (r : SimplifyPort.decl.Removed_operations.t)
      (se : SimplifyPort.decl.Simplified_expr.t) :
    call_keeps St (r, se)
      (SimplifyPort.decl.Simplified_expr.notify_removed r se).
  Proof.
    keeps_by
      (mk_call _ _
         (fun p =>
            SimplifyPort.decl.Simplified_expr.notify_removed (F p) (S p)))
      (r, se) using (in_list calls_Simplified_expr).
  Qed.

  Lemma let_keeps_simplified_let
      (bs : list SimplifyPort.decl.Simplified_named.binding_to_place)
      (removed : SimplifyPort.decl.Removed_operations.t)
      (lifted : SimplifyPort.decl.Lifted_constant_state.t) (top : bool)
      (ci : SimplifyPort.decl.Closure_info.t)
      (rid : SimplifyPort.decl.Named_rewrite_id.t)
      (se : SimplifyPort.decl.Simplified_expr.t) :
    call_keeps St (bs, removed, lifted, top, ci, rid, se)
      (SimplifyPort.decl.Simplified_expr.simplified_let bs removed lifted top
         ci rid se).
  Proof.
    keeps_by
      (mk_call _ _
         (fun p =>
            SimplifyPort.decl.Simplified_expr.simplified_let
              (F (F (F (F (F (F p)))))) (S (F (F (F (F (F p))))))
              (S (F (F (F (F p))))) (S (F (F (F p)))) (S (F (F p)))
              (S (F p)) (S p)))
      (bs, removed, lifted, top, ci, rid, se)
      using (in_list calls_Simplified_expr).
  Qed.

  (* ====================================================================== *)
  (* 3. What a value held holds                                             *)
  (* ====================================================================== *)

  Lemma let_held_simplified (s : ocaml_state)
      (x : SimplifyPort.decl.Or_invalid.t
             SimplifyPort.decl.Simplify_named_result.t
           * SimplifyPort.decl.Removed_operations.t) :
    SimplifyStatesSpec.ok St s ->
    held St s (SimplifyPort.decl.Simplified_named.Simplified x) ->
    held St s x.
  Proof.
    intros Hok H.
    assert
      (Hk :
         call_keeps St (SimplifyPort.decl.Simplified_named.Simplified x)
           (ret (Some x))).
    { keeps_by
        (mk_call _ _
           (fun r : SimplifyPort.decl.Simplified_named.or_rewritten
                      (SimplifyPort.decl.Or_invalid.t
                         SimplifyPort.decl.Simplify_named_result.t
                       * SimplifyPort.decl.Removed_operations.t) =>
              ret (match r with
                   | SimplifyPort.decl.Simplified_named.Simplified x1 =>
                     Some x1
                   | _ => None
                   end)))
        (SimplifyPort.decl.Simplified_named.Simplified x)
        using (in_values values_Simplified_named). }
    pose (cx := dcode_of
                  (SimplifyPort.decl.Simplified_named.or_rewritten
                     (SimplifyPort.decl.Or_invalid.t
                        SimplifyPort.decl.Simplify_named_result.t
                      * SimplifyPort.decl.Removed_operations.t))).
    pose (ca := dcode_of
                  (option
                     (SimplifyPort.decl.Or_invalid.t
                        SimplifyPort.decl.Simplify_named_result.t
                      * SimplifyPort.decl.Removed_operations.t))).
    exact
      (held_by_ret_call St cx ca
         (SimplifyPort.decl.Simplified_named.Simplified x) (Some x) s Hk Hok
         H).
  Qed.

  Lemma let_held_ok (s : ocaml_state)
      (r : SimplifyPort.decl.Simplify_named_result.t) :
    SimplifyStatesSpec.ok St s ->
    held St s (SimplifyPort.decl.Or_invalid.Ok r) -> held St s r.
  Proof.
    intros Hok H.
    assert
      (Hk : call_keeps St (SimplifyPort.decl.Or_invalid.Ok r) (ret (Some r))).
    { keeps_by
        (mk_call _ _
           (fun x : SimplifyPort.decl.Or_invalid.t
                      SimplifyPort.decl.Simplify_named_result.t =>
              ret (match x with
                   | SimplifyPort.decl.Or_invalid.Ok x1 => Some x1
                   | _ => None
                   end)))
        (SimplifyPort.decl.Or_invalid.Ok r)
        using (in_values values_Or_invalid). }
    pose (cx := dcode_of
                  (SimplifyPort.decl.Or_invalid.t
                     SimplifyPort.decl.Simplify_named_result.t)).
    pose (ca := dcode_of (option SimplifyPort.decl.Simplify_named_result.t)).
    exact
      (held_by_ret_call St cx ca (SimplifyPort.decl.Or_invalid.Ok r) (Some r)
         s Hk Hok H).
  Qed.

  Lemma let_held_let (s : ocaml_state) (le : SimplifyPort.decl.Flambda.Let.t)
      : SimplifyStatesSpec.ok St s ->
        held St s (SimplifyPort.decl.Flambda.Let le) -> held St s le.
  Proof.
    intros Hok H.
    assert
      (Hk : call_keeps St (SimplifyPort.decl.Flambda.Let le) (ret (Some le))).
    { keeps_by
        (mk_call _ _
           (fun r : SimplifyPort.decl.Flambda.expr_descr =>
              ret (match r with
                   | SimplifyPort.decl.Flambda.Let x1 => Some x1
                   | _ => None
                   end)))
        (SimplifyPort.decl.Flambda.Let le)
        using (in_values values_Flambda). }
    pose (cx := dcode_of SimplifyPort.decl.Flambda.expr_descr).
    pose (ca := dcode_of (option SimplifyPort.decl.Flambda.Let.t)).
    exact
      (held_by_ret_call St cx ca (SimplifyPort.decl.Flambda.Let le) (Some le)
         s Hk Hok H).
  Qed.

  Lemma let_held_invalid (s : ocaml_state)
      (bp : SimplifyPort.decl.Bound_pattern.t)
      (named : SimplifyPort.decl.Flambda.Named.t) :
    SimplifyStatesSpec.ok St s -> held St s (bp, named) ->
    held St s
      (SimplifyPort.decl.Flambda.Invalid.Defining_expr_of_let bp named).
  Proof.
    intros Hok H.
    assert
      (Hk :
         call_keeps St (bp, named)
           (ret (SimplifyPort.decl.Flambda.Invalid.Defining_expr_of_let bp
                   named))).
    { keeps_by
        (mk_call _ _
           (fun p =>
              ret (@SimplifyPort.decl.Flambda.Invalid.Defining_expr_of_let
                     (F p) (S p))))
        (bp, named) using (in_values values_Flambda). }
    pose (cx := dcode_of
                  (SimplifyPort.decl.Bound_pattern.t
                   * SimplifyPort.decl.Flambda.Named.t)).
    pose (ca := dcode_of SimplifyPort.decl.Flambda.Invalid.t).
    exact
      (held_by_ret_call St cx ca (bp, named)
         (SimplifyPort.decl.Flambda.Invalid.Defining_expr_of_let bp named) s
         Hk Hok H).
  Qed.

End The_let.

(* A reading of a term admits only covered terms. *)
Lemma reads_covered (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Ss : ocaml_state -> switch_readings)
    (Gs : ocaml_state -> SimplifyLetStaticCaseSpec.static_readings)
    (P : ocaml_state * SimplifyPort.decl.Flambda.Expr.t * expr -> Prop)
    (s : ocaml_state) (e : SimplifyPort.decl.Flambda.Expr.t) (e_m : expr) :
  (forall u, P u -> reads_step St Rs Xs Ss Gs P u) -> P (s, e, e_m) ->
  the_covered e_m.
Proof.
  intros HP Pt. specialize (HP _ Pt).
  destruct e_m; cbv beta iota delta [reads_step reads_clause] in HP;
    solve [exact Logic.I | contradiction | exact (proj1 HP)].
Qed.

(* The same at the choice at [D]. *)
Lemma reads_covered_gen (D : direct_clauses) (St : states)
    (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Ss : ocaml_state -> switch_readings)
    (Gs : ocaml_state -> SimplifyLetStaticCaseSpec.static_readings)
    (P : ocaml_state * SimplifyPort.decl.Flambda.Expr.t * expr -> Prop)
    (s : ocaml_state) (e : SimplifyPort.decl.Flambda.Expr.t) (e_m : expr) :
  (forall u, P u -> reads_step_gen D St Rs Xs Ss Gs P u) -> P (s, e, e_m) ->
  the_covered e_m.
Proof.
  intros HP Pt. specialize (HP _ Pt).
  destruct e_m; cbv beta iota delta [reads_step_gen reads_clause_gen] in HP;
    solve [exact Logic.I | contradiction | exact (proj1 HP)].
Qed.

(* At every choice of the clauses at a direct call: the proof that
   the theorem below had, with the names of the choice at [D]. *)
Theorem simplify_let_down_correct_gen : simplify_let_down_correct_gen_statement.
Proof.
  intros D starts Rs Xs Ss Gs Us Ws Is Iu Ps PRp PRt good HLt HLr HC.
  unfold correct_down_case_gen, down_case. intros f IH.
  unfold down_at. intros w dacc expr k n s out s' Hok Hpre Hrun.
  destruct Hpre as (Hh & [Hcov Hlet] & Hreads & Hacc & Hfits & Huses & Hasks).
  destruct Hlet as (x & kind & d & b & Hterm).
  destruct Hreads as [PR [HPR HPRt]].
  pose proof (HPR _ HPRt) as Hr. rewrite Hterm in Hr.
  cbv beta iota delta [reads_step_gen reads_clause_gen with_landed_let
                       d_let_reads D_none] in Hr.
  destruct Hasks as [PA [HPA HPAt]].
  pose proof (HPA _ HPAt) as Ha. rewrite Hterm in Ha.
  cbv beta iota delta [asks_step_gen asks_clause_gen with_landed_let
                       d_let_asks D_none] in Ha.
  refine (run_by_wp _ n s out s' _ _ Hrun). clear Hrun.
  pose proof (let_Lr starts) as L.
  held_split L.
  destruct f as [ | f1]; [exact I | ].
  cbn [SimplifyPort.Simplify_expr.simplify_expr].
  unfold let_reads_arm, descr_then in Hr.
  unfold let_asks_arm, descr_then in Ha.
  eapply (wp_step _ _ _ _ _ _ _ _ (let_keeps_descr starts expr));
    [assumption | walk_side L
    | apply wp_both; [eapply Hr | eapply Ha]; walk_side L | ].
  intros dsc s1 [HR1 HR2] Hok1 Hdsc Hg1 Hst1.
  destruct HR1 as (le & -> & HO1).
  specialize (HR2 le eq_refl).
  assert (Hle : held (record_states starts) s1 le)
    by (apply let_held_let; assumption).
  cbv beta iota.
  destruct f1 as [ | f2]; [exact I | ].
  cbn [SimplifyPort.Simplify_expr.simplify_let].
  unfold papp1. apply wp_ret_bind. cbv beta. apply wp_ret_bind. cbv beta.
  apply (wp_by_runs _ _ _ _ _
           (runs_as_itself _ _ n s1
              (text_simplify_let (Xs s1) (HLt s1) _ _ dacc le k))).
  unfold SimplifyPort.Simplify_let_expr.simplify_let.
  apply (wp_by_runs _ _ _ _ _ (let_opens_as _ HC _ le _ n s1 Hok1)).
  eapply (wp_step _ _ _ _ _ _ _ _ (open_let_keeps _ HC le));
    [assumption | walk_side L
    | apply wp_both; [eapply HO1 | eapply HR2]; walk_side L | ].
  intros [bp body] s2 [HO HA] Hok2 Hop Hg2 Hst2. cbn [fst snd] in *.
  destruct HO as (xb & x' & b' & Hbp & Halpha & Hfrom).
  subst bp.
  specialize (HA xb x' b' eq_refl Halpha).
  held_split L.
  cbv beta. cbn [fst snd].
  unfold SimplifyPort.Simplify_let_expr.simplify_let0. cbv zeta.
  go L (let_keeps_clear starts dacc) with HA as cleared s3 HC3.
  destruct cleared as [dacc0 prior]. cbv beta iota. cbn [fst snd] in HC3.
  held_split L.
  go L (let_keeps_defining_expr starts le) with HC3 as named s4 HC4.
  go L (simplify_named_keeps _ HC dacc0
          (SimplifyPort.decl.Bound_pattern.Singleton xb) named f2)
    with (HC4 f2) as answer s5 HC5.
  destruct HC5 as [Hbinds Hafter].
  assert (Hok5 : ok (record_states starts) s5) by assumption.
  assert (Hans5 : held (record_states starts) s5 answer) by assumption.
  destruct answer as [[outcome removed] | g].
  2: { exfalso. exact (Hbinds s5 Hok5 (stays_refl _ L s5)). }
  apply let_held_simplified in Hans5; [ | exact Hok5].
  held_split L.
  destruct outcome as [r | ].
  - (* A result. *)
    assert (Hr5 : held (record_states starts) s5 r)
      by (apply let_held_ok; [exact Hok5 | assumption]).
    cbv beta iota.
    unfold let_after_result in Hafter.
    go L (let_keeps_result_dacc starts r) with Hafter as dacc1 s6 HA6.
    go L (let_keeps_denv starts dacc1) as denv1 s6a.
    go L (let_keeps_closure_info starts denv1) as ci s6b.
    go L (let_keeps_lifted starts dacc1) as lifted s6c.
    go L (let_keeps_add starts None dacc1 prior) with HA6 as dacc2 s7 HA7.
    go L (let_keeps_rewrite_id starts) as rid s7a.
    go L (map_flow_acc_keeps _ HC dacc2 ci lifted r rid) with (HA7 _)
      as dacc3 s8 HA8.
    destruct HA8 as (tenv' & Henv' & Hterms' & Hall & Hfrom8).
    held_split L.
    go L (let_keeps_denv starts dacc3) as denv3 s8a.
    go L (let_keeps_toplevel starts denv3) as top s8b.
    assert (Hokb : ok (record_states starts) s8b) by assumption.
    destruct (Hfrom8 s8b Hokb ltac:(stays_chain L))
      as (Hacc8 & Huses8 & Hask8).
    destruct (Hfrom s8b Hokb ltac:(stays_chain L)) as (Hvar8 & Hreads8).
    cbv zeta.
    (* The body, at a fuel below. *)
    assert (Hheldb : held (record_states starts) s8b (dacc3, body))
      by held_solve L.
    assert (Hfits' : FlambdaMeetSpec.typing_env_fits tenv')
      by exact (proj1 Henv').
    pose proof (proj2 (proj2 (proj2 Henv'))) as Hknows.
    unfold wp, Kit_laws.ends.
    match goal with
    | |- context [run ?m n s8b] =>
        destruct (run m n s8b) as [ab sb | | ] eqn:Eb; [ | exact I | exact I]
    end.
    intros -> ->.
    pose proof (proj1 IH f2 (Below_more _ _ (Below_one _))) as Hdown.
    pose (wb := {| dw_term := b'; dw_tenv := tenv'; dw_old := dw_old w;
                   dw_metadata_of := dw_metadata_of w |}).
    match type of Eb with
    | run (SimplifyPort.Simplify_expr.simplify_expr _ _ _ ?kk) _ _ = _ =>
        destruct (Hdown wb dacc3 body kk n s8b out s' Hokb) as
          (sp & daccp & seb & Hokp & Hstp & Hpostp & Ep); [ | exact Eb | ]
    end.
    { unfold down_pre. split; [exact Hheldb | ].
      split; [exact (reads_covered_gen _ _ _ _ _ _ PR s8b body b' HPR Hreads8) |
        ].
      split; [exists PR; split; [exact HPR | exact Hreads8] | ].
      split; [exact Hacc8 | split; [exact Hfits' | ]].
      split; [intros k0; exact (Huses8 k0 _ (Huses k0)) | ].
      exists PA. split; [exact HPA | exact Hask8]. }
    (* The function that the body is given makes the [Let]. *)
    apply run_bind_returned in Ep as (bs & sq & Ebs & Ep).
    pose proof (bindings_to_place_same _ HC r n sp bs sq Hokp Ebs) as Esq.
    subst sq.
    apply run_bind_returned in Ep as (se & sr & Ese & Ek).
    pose proof (simplified_let_same _ HC _ _ _ _ _ _ _ n sp se sr Hokp Ese)
      as Esr.
    subst sr.
    pose proof (let_grows starts s8b sp Hokb Hstp) as Hgp.
    destruct Hpostp as (Hhp & e'' & Hvar'' & Huses'' & _ & Hdata'').
    change (held (record_states starts) sp (daccp, seb)) in Hhp.
    held_split L.
    assert (Hrp : held (record_states starts) sp r) by held_solve L.
    pose proof (let_keeps_bindings starts r n sp Hokp Hrp) as Kbs.
    unfold wp, Kit_laws.ends in Kbs. rewrite Ebs in Kbs.
    destruct Kbs as (_ & Hbs & _ & _).
    assert
      (Hin : held (record_states starts) sp
               (bs, removed, lifted, top, ci, rid, seb))
      by held_solve L.
    pose proof
      (let_keeps_simplified_let starts bs removed lifted top ci rid seb n sp
         Hokp Hin) as Kse.
    unfold wp, Kit_laws.ends in Kse. rewrite Ese in Kse.
    destruct Kse as (_ & Hse & _ & _).
    exists sp, daccp, se.
    split; [exact Hokp | split; [stays_chain L | split; [ | exact Ek]]].
    unfold down_post. split; [held_solve L | ].
    exists (Let x' kind d e''). rewrite Hterm.
    split.
    { apply (FlambdaAlphaSpec.Alpha_trans _ _ _ Halpha).
      exact
        (FlambdaAlphaSpec.Alpha_context
           (FlambdaContextSpec.Let_body x' kind d FlambdaContextSpec.Hole)
           b' e'' Hvar''). }
    split.
    { intros k0 Hk0.
      assert (Hk0b : held (record_states starts) s8b k0) by held_solve L.
      destruct (Huses'' k0 Hk0b) as (new & Hnew & Hshownk & Hknowk).
      exists new. split; [exact Hnew | split].
      - intros outers Hknown.
        apply
          (let_exits_shown (within_all good outers) (dw_tenv w) tenv' x'
             kind d e'' _ _ new (Hall outers Hknown)).
        apply Hshownk.
        apply (outers_known_more (dw_tenv w) tenv' outers); [ | exact Hknown].
        intros y. exact (Hknows (FlambdaTypeGrammar.Name_var y)).
      - exact (uses_know_before (dw_tenv w) tenv' new Henv' Hterms' Hknowk). }
    split; [exact I | ].
    cbn [term_data the_work_gen let_data].
    right.
    pose proof (Hbinds sp Hokp ltac:(stays_chain L)) as Hb.
    cbn [named_binds_as] in Hb.
    specialize (Hb n sp). unfold wp, Kit_laws.ends in Hb. rewrite Ebs in Hb.
    destruct Hb as (sn & d' & Hbs_eq & Hrd & Hruns).
    pose proof
      (simplified_let_parts (Xs sp) (HLr sp) bs removed lifted top ci rid seb
         n sp) as Hse'.
    unfold wp, Kit_laws.ends in Hse'. rewrite Ese in Hse'.
    destruct (se_parts (Xs sp) seb) as [[[rest terminator] removed_body]
                                          is_cold] eqn:Hparts.
    destruct (Hfrom sp Hokp ltac:(stays_chain L)) as (Hvarp & _).
    eexists.
    exists rest, terminator, removed_body, is_cold, seb, xb, sn,
      (Some named), d', tenv'.
    split; [exact Hse' | ].
    split; [exact Hparts | ].
    split; [held_solve L | ].
    split; [exact Hbs_eq | ].
    exact
      (conj Hvarp
         (conj Hrd
            (conj Hruns
               (conj (Hall [] (outers_known_nil (dw_tenv w))) Hdata'')))).
  - (* An Invalid answer: the terminator Invalid, on the accumulator
       given. *)
    cbv beta iota.
    assert
      (Hinv :
         held (record_states starts) s5
           (SimplifyPort.decl.Flambda.Invalid.Defining_expr_of_let
              (SimplifyPort.decl.Bound_pattern.Singleton xb) named))
      by (apply let_held_invalid; [exact Hok5 | held_solve L]).
    go L (let_keeps_invalid starts _)
      with (wp_every _ (fun sX se1 _ => is_simplified_invalid (Xs sX) se1) _ _
              (fun sX =>
                 wp_of_if_returns _ _ _ _
                   (se_simplified_invalid (Xs sX) (HLr sX) _)))
      as se1 s6 Hse1.
    go L (let_keeps_notify starts removed se1)
      with (wp_every _
              (fun sX se2 _ =>
                 let '(lets, terminator, _, is_cold) := se_parts (Xs sX) se1 in
                 exists removed' : SimplifyPort.decl.Removed_operations.t,
                   se_parts (Xs sX) se2 = (lets, terminator, removed', is_cold))
              _ _
              (fun sX =>
                 wp_of_if_returns _ _ _ _
                   (SimplifyLetDownSpec.se_notify_removed (Xs sX) (HLr sX)
                      removed se1)))
      as se2 s7 Hse2.
    assert (Hok7 : ok (record_states starts) s7) by assumption.
    assert (Hst7 : SimplifyStatesSpec.stays (record_states starts) s s7)
      by stays_chain L.
    assert (Hse7 : held (record_states starts) s7 se2) by assumption.
    assert (Hd7 : held (record_states starts) s7 dacc) by held_solve L.
    assert (Hnone : named_no_value good (dw_tenv w) kind d)
      by exact (Hbinds s5 Hok5 (stays_refl _ L s5)).
    assert (Hu7 :
              forall (k0 : SimplifyPort.decl.Continuation.t) (u : uses_type),
                the_uses_of Rs Xs s dacc k0 u ->
                the_uses_of Rs Xs s7 dacc k0 u)
      by (apply Hafter; [exact Hok7 | stays_chain L]).
    unfold wp, Kit_laws.ends.
    destruct (run (k dacc se2) n s7) as [a7 s7' | | ] eqn:E7;
      [ | exact I | exact I].
    intros -> ->.
    exists s7, dacc, se2.
    split; [exact Hok7 | split; [exact Hst7 | split; [ | exact E7]]].
    unfold down_post. split; [held_solve L | ].
    exists (Let x' kind d b'). rewrite Hterm.
    split; [exact Halpha | ].
    split.
    + intros k0 _. exists []. split; [exact (Hu7 k0 _ (Huses k0)) | split].
      * apply no_value_exits. exact Hnone.
      * exact (Forall_nil _).
    + split; [exact I | ].
      cbn [term_data the_work_gen let_data].
      left. split; [ | exact Hnone].
      destruct (Hse1 s7) as (inv & removed1 & is_cold & Hparts1).
      specialize (Hse2 s7). rewrite Hparts1 in Hse2.
      destruct Hse2 as [removed2 Hparts2].
      exists inv, removed2, is_cold. exact Hparts2.
Qed.

(* At [D_none], the theorem above. *)
Theorem simplify_let_down_correct : simplify_let_down_correct_statement.
Proof. exact (simplify_let_down_correct_gen D_none). Qed.

(* ======================================================================== *)
(* THE WAY UP                                                               *)
(* ======================================================================== *)

(* A computation that is out of fuel does not return. *)
Lemma out_of_fuel_returns_not {A : Type} (n : nat) (s : ocaml_state)
    (r : A) (s' : ocaml_state) :
  run (@out_of_fuel A) n s = Returned r s' -> False.
Proof. intro H. cbv [run out_of_fuel] in H. discriminate H. Qed.

(* The variables of a list without others. *)
Lemma in_without_var (a : variable) (bound names : list variable) :
  In a (FlambdaMapSpec.without bound names) <-> In a names /\ ~ In a bound.
Proof.
  unfold FlambdaMapSpec.without. rewrite filter_In, Bool.negb_true_iff.
  split; intros [Hin Hb]; (split; [exact Hin | ]).
  - intros Ha. apply FlambdaMapProofs.among_In in Ha. congruence.
  - destruct (FlambdaMapSpec.among a bound) eqn:E; [ | reflexivity].
    apply FlambdaMapProofs.among_In in E. contradiction.
Qed.

(* The free variables of a [Let]. *)
Lemma in_free_variables_let (y x : variable) (k : flambda_kind) (d : named)
    (e : expr) :
  In y (FlambdaBindersSpec.free_variables_of_expr (Let x k d e))
  <-> In y (FlambdaBindersSpec.free_variables_of_named d)
      \/ (In y (FlambdaBindersSpec.free_variables_of_expr e) /\ y <> x).
Proof.
  cbn [FlambdaBindersSpec.free_variables_of_expr].
  rewrite in_app_iff, in_without_var. cbn [In].
  split; intros [H | [H1 H2]].
  - left. exact H.
  - right. split; [exact H1 | ]. intros ->. apply H2. left. reflexivity.
  - left. exact H.
  - right. split; [exact H1 | ]. intros [E | []]. apply H2. symmetry.
    exact E.
Qed.

(* At every choice of the clauses at a direct call: the proof that
   the theorem below had, with the names of the choice at [D]. *)
Theorem simplify_let_up_correct_gen : simplify_let_up_correct_gen_statement.
Proof.
  intros D starts R X S U W I Gs Iu Ps PRp PRt good HC HIT HIM HX HU Hinv.
  unfold correct_up_case_gen, up_case. intros f IH.
  intros w se uacc ar n s out s' Hok Hpre Hrun.
  pose proof
    (reached_stays_laws list_of_record (simplify_start starts)
       (simplify_seed starts)) as L.
  destruct w as [tenv after names e_m].
  destruct Hpre as (Hh & [Hcov His] & Htd & Hask & Hacc & Hans & Hao & Hnames).
  cbn [uw_tenv uw_after uw_names uw_term] in *.
  destruct His as (x & kind & d & b & ->).
  cbv beta in Htd. cbn [term_data the_work_gen let_data] in Htd.
  assert (Hse : held (record_states starts) s se)
    by (held_split L; held_solve L).
  destruct Htd as [[Hsi Hnv]
                  | (sde & rest & t & r & c & se_body & xb & sn & original & d'
                     & tenv' & Hp & Hpb & Hhb & Hbs & Hvr & Hrd & Hnas & Hls
                     & Hinner)].
  - (* A simplified Invalid: the way up at [Invalid]. *)
    destruct
      (Hinv f IH
         {| uw_tenv := tenv; uw_after := after; uw_names := names;
            uw_term := FlambdaModel.Invalid |} se uacc ar n s out s' Hok)
      as (s1 & re & uacc1 & Hok1 & Hst1 & Hpost & Har); [ | exact Hrun | ].
    { unfold up_pre. cbn [uw_tenv uw_after uw_names uw_term].
      split; [exact Hh | ].
      split; [split; [exact Logic.I | reflexivity] | ].
      split; [exact Hsi | ].
      split.
      { exists (fun a => a = (s, uacc, tenv, se, FlambdaModel.Invalid)).
        split; [intros a ->; exact Logic.I | reflexivity]. }
      split; [exact Hacc | split; [exact Hans | ]].
      split; [ | exact Hnames].
      split; [exact (proj1 Hao) | ].
      split; [intros l Hl; inversion Hl | intros k0 Hk0; inversion Hk0]. }
    exists s1, re, uacc1.
    split; [exact Hok1 | split; [exact Hst1 | split; [ | exact Har]]].
    destruct Hpost
      as (Hh1 & Hue & Hcr & Hfl & e' & Hre & Hunder & Hacc1 & Hn1).
    split; [exact Hh1 | split; [exact Hue | split; [exact Hcr | ]]].
    split; [exact Hfl | ].
    exists e'.
    split; [exact Hre | split; [ | split; [exact Hacc1 | exact Hn1]]].
    exact
      (wrong_rebuilt good tenv after _ e'
         (let_wrong good tenv x kind d b Hnv)).
  - (* A kept [Let]: the body, then [rebuild_let]. *)
    assert (Hhs : held (record_states starts) s sde)
      by exact (let_parts_held _ _ _ _ HU s se sde rest t r c Hok Hse Hp).
    pose proof
      (SimplifyExprCorrectProofs.gfp_unfold _ _
         (SimplifyExprGeneralChoiceProofs.asks_up_step_gen_monotone _
            (record_states starts) (fun _ => R) (fun _ => X) (fun _ => S) Gs
            (fun _ => U) (fun _ => W) (fun _ => I) Iu Ps PRp PRt good) _ Hask)
      as Hask'.
    unfold asks_up_step_gen, asks_up_clause_gen in Hask'. cbv beta iota zeta in
      Hask'.
    destruct (Hask' sde rest t r c Hp)
      as (Hnx & Hlcs & Hph & Hart & Hbind & Hbody).
    destruct (Hbind xb sn original Hbs) as (Hx & Hmode & Hkind & Hrest).
    pose proof (Hrest d' Hrd) as Hfn.
    (* Two units of fuel: [rebuild_expr], then its local function. *)
    destruct f as [ | f1].
    { cbn [SimplifyPort.Simplify_expr.rebuild_expr] in Hrun.
      exact (False_ind _ (out_of_fuel_returns_not _ _ _ _ Hrun)). }
    cbn [SimplifyPort.Simplify_expr.rebuild_expr] in Hrun.
    rewrite (match_t_parts X HX) in Hrun. rewrite Hp in Hrun.
    cbv beta iota zeta in Hrun.
    destruct f1 as [ | g]; cbv beta iota zeta in Hrun.
    { exact (False_ind _ (out_of_fuel_returns_not _ _ _ _ Hrun)). }
    (* The local function on the rest runs as [rebuild_expr] one unit
       above on the body. *)
    eassert (Hrb :
               run (SimplifyPort.Simplify_expr.rebuild_expr (More g) se_body
                      uacc ?[k]) n s
               = Returned out s').
    { cbn [SimplifyPort.Simplify_expr.rebuild_expr].
      rewrite (match_t_parts X HX). rewrite Hpb. cbv beta iota zeta.
      exact Hrun. }
    pose proof (IH (More g) (Below_one _)) as IHb.
    match type of Hrb with
    | run (SimplifyPort.Simplify_expr.rebuild_expr _ _ _ ?kk) _ _ = _ =>
      destruct
        (IHb
           {| uw_tenv := tenv'; uw_after := after; uw_names := names;
              uw_term := b |} se_body uacc kk n s out s' Hok)
        as (s1 & re_b & uacc_b & Hok1 & Hst1 & Hpostb & Hk);
        [ | exact Hrb | ]
    end.
    { unfold up_pre. cbn [uw_tenv uw_after uw_names uw_term].
      split; [held_split L; held_solve L | ].
      split.
      { destruct b; try exact Logic.I; cbn in Hinner;
          first [exact (False_ind _ Hinner) | exact (proj1 Hinner)]. }
      split; [exact Hinner | ].
      split; [exact (Hbody se_body tenv' Hpb Hls) | ].
      split; [exact Hacc | split; [exact Hans | ]].
      split; [ | exact Hnames].
      split; [exact (proj1 Hao) | ].
      split.
      - intros l Hl. exact (proj1 (proj2 Hao) l (Binds_let_body _ _ _ _ _ Hl)).
      - intros k0 Hk0.
        exact (proj2 (proj2 Hao) k0 (Binds_cont_let_body _ _ _ _ _ Hk0)). }
    destruct Hpostb
      as (Hhb1 & Hue1 & Hcr1 & Hfl1 & e_b & Hreb & Hunder & Hacc1 & Hnb).
    cbv beta in Hk, Hue1, Hcr1, Hfl1, Hreb, Hacc1, Hnb, Hnames.
    pose proof
      (reached_grows_of_stays list_of_record (simplify_start starts)
         (simplify_seed starts) s s1 Hok Hst1) as Hg1.
    held_split L.
    (* What the accumulator after the body asks: the same creation
       accumulator. *)
    assert (Hph1 : if_returns (UAt.generate_phantom_lets (ua_text X uacc_b))
                     (fun g => g = false))
      by (unfold UAt.generate_phantom_lets in *; rewrite Hcr1; exact Hph).
    assert (Hart1 : if_returns (UAt.are_rebuilding_terms (ua_text X uacc_b))
                      (art_rebuilds I))
      by (unfold UAt.are_rebuilding_terms in *; rewrite Hcr1; exact Hart).
    assert (Hub : held (record_states starts) s1 uacc_b) by held_solve L.
    pose proof
      (no_phantom_occurrences _ _ _ _ HU s1 uacc_b se sde rest t r c xb sn
         original Hok1 Hub Hp Hbs Hph1)
      as Hgm1.
    assert (Hheld3 : held (record_states starts) s1 (sde, re_b, uacc_b))
      by held_solve L.
    destruct
      (SimplifyLetRebuildFlowProofs.rebuild_let_one_binding_flow starts R X
         U I HC HIT HIM sde xb sn original x d' re_b e_b uacc_b ar n s1 out s'
         Hok1 Hheld3 Hbs Hlcs Hx Hmode Hrd Hfn Hacc1 Hph1 Hart1 Hgm1 Hreb Hk)
      as (s2 & re & uacc2 & Hok2 & Hst2 & Hh2 & Hue2 & Hcr2 & Hfl2 & Hacc2
          & Hcase & Har).
    exists s2, re, uacc2.
    split; [exact Hok2 | ].
    split; [exact (stays_trans _ L s s1 s2 Hst1 Hst2) | ].
    split; [ | exact Har].
    split; [exact Hh2 | ].
    split; [cbv beta; rewrite Hue2; exact Hue1 | ].
    split; [cbv beta; rewrite Hcr2; exact Hcr1 | ].
    split; [cbv beta; rewrite Hfl2; exact Hfl1 | ].
    assert (Hxn : ~ In x names)
      by (intros H'; apply Hnx; apply (proj2 (Hnames x)); exact H').
    unfold acc_names in Hcase.
    destruct Hcase as [[Hre Hn2] | (Hre & Hheap & Hnx2 & Hn2)].
    + (* Kept. *)
      exists (Let x kind d' e_b). rewrite Hkind in Hre.
      split; [exact Hre | ].
      split.
      { exact (let_rebuilt good good tenv tenv' after x kind d d' b e_b Hnas
                 Hls (proj1 (proj2 Hao) [x] (Binds_let _ _ _ _)) Hunder). }
      split; [exact Hacc2 | ].
      intros y. rewrite (Hn2 y), (Hnb y), !in_app_iff, in_free_variables_let.
      split.
      * intros [[[Q1 | Q1] Q2] | Q1];
          [left; exact Q1 | right; right; split; assumption
          | right; left; exact Q1].
      * intros [Q1 | [Q1 | [Q1 Q2]]].
        -- left. split; [left; exact Q1 | ]. intros ->. exact (Hxn Q1).
        -- right. exact Q1.
        -- left. split; [right; exact Q1 | exact Q2].
    + (* Dropped. *)
      exists e_b. split; [exact Hre | ].
      assert (Hxb : ~ FlambdaNominalSpec.var_free_in_expr x e_b).
      { intros Hf. apply FlambdaFreeNamesProofs.var_free_among in Hf.
        apply FlambdaMapProofs.among_In in Hf. apply Hnx2.
        apply (proj2 (Hnb x)). apply in_or_app. right. exact Hf. }
      split.
      { exact (let_rebuilt_unused good good tenv tenv' after x kind d d' b
                 e_b Hnas Hheap Hxb Hls
                 (proj1 (proj2 Hao) [x] (Binds_let _ _ _ _)) Hunder). }
      split; [exact Hacc2 | ].
      intros y. rewrite (Hn2 y). exact (Hnb y).
Qed.

(* At [D_none], the theorem above. *)
Theorem simplify_let_up_correct : simplify_let_up_correct_statement.
Proof. exact (simplify_let_up_correct_gen D_none). Qed.
