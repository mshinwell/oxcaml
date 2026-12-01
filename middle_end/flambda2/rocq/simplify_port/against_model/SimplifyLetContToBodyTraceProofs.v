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

(* THE PROOFS OF SimplifyLetContToBodyTraceSpec.v: the first part of
   the walk of [simplify_let_cont] at a [Let_cont] that is not
   recursive.

   THE ORDER. 1. Of a run: a computation after another, taken apart at
   one fuel, and the four tactics of the walk ([rnorm], [rstep],
   [rret], [rsub]). 2. Each call of the path keeps the states of
   record (it is in the list of record). 3. The two conditional
   sub-expressions keep. 4. The walk: the text of [simplify_let_cont],
   taken apart call by call at the fuel of its run.

   This file follows no file of the compiler: it steps through the
   Rocq text of Simplify by the names of that text, and writes out no
   function of it. *)

From Stdlib Require Import ZArith List Bool.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Simplify_expr SimplifyPort.Simplify_let_cont_expr.
From SimplifyPort.decl Require Bound_parameters Continuation
  Continuation_uses_env Downwards_acc Downwards_env Flambda
  Lifted_constant_state Lifted_cont_params Non_recursive_handler
  Num_occurrences Or_unknown Original_handlers Replay_history
  Simplified_expr Simplify_common Specialization_cost.
From SimplifyPortAgainstModel Require Import
  SimplifyLetContToBodyTraceSpec.
From SimplifyPortAgainstModel Require Import SimplifyCodesSpec
  SimplifyCodesDecl SimplifyStatesSpec SimplifyStatesProofs
  SimplifyReachedSpec SimplifyReachedProofs SimplifyDeclCallsSpec
  SimplifyTextCallsSpec SimplifyCallSites SimplifyListTactics
  SimplifyHeldLawsSpec SimplifyHeldLawsProofs.
Import ListNotations.

Module LC := SimplifyPort.Simplify_let_cont_expr.
Module Fd := SimplifyPort.decl.Flambda.
Module DAd := SimplifyPort.decl.Downwards_acc.
Module DEd := SimplifyPort.decl.Downwards_env.
Module CUEd := SimplifyPort.decl.Continuation_uses_env.
Module OH := SimplifyPort.decl.Original_handlers.
Module NRH := SimplifyPort.decl.Non_recursive_handler.
Module RH := SimplifyPort.decl.Replay_history.
Module SCd := SimplifyPort.decl.Specialization_cost.
Module LCP := SimplifyPort.decl.Lifted_cont_params.
Module LCS := SimplifyPort.decl.Lifted_constant_state.
Module BPs := SimplifyPort.decl.Bound_parameters.
Module Kd := SimplifyPort.decl.Continuation.

(* ======================================================================== *)
(* 1. Of a run                                                              *)
(* ======================================================================== *)

(* A computation after another, grouped to the right. *)
Lemma run_bind_assoc {A B C : Type} (m : M A) (f : A -> M B) (g : B -> M C)
    (n : nat) (s : ocaml_state) :
  run (bind (bind m f) g) n s = run (bind m (fun a => bind (f a) g)) n s.
Proof.
  rewrite !run_bind.
  destruct (run m n s) as [a s1 | e s1 | ]; cbv beta; try rewrite run_bind;
    reflexivity.
Qed.

(* A value returned, then the rest. *)
Lemma run_ret_bind {A B : Type} (a : A) (k : A -> M B) (n : nat)
    (s : ocaml_state) :
  run (bind (ret a) k) n s = run (k a) n s.
Proof. rewrite run_bind. reflexivity. Qed.

(* The fuel read, then the rest: the fuel read is the fuel of the run. *)
Lemma run_get_fuel_bind {B : Type} (k : fuel -> M B) (n : nat)
    (s : ocaml_state) :
  run (bind (get_fuel tt) k) n s = run (k (fuel_of_nat n)) n s.
Proof. rewrite run_bind. reflexivity. Qed.

(* A value returned. *)
Lemma run_ret_inv {A : Type} (a b : A) (n : nat) (s s' : ocaml_state) :
  run (ret a) n s = Returned b s' -> a = b /\ s = s'.
Proof.
  intro H. cbv [run ret] in H. injection H as Ha Hs. split; assumption.
Qed.

(* WHERE A COMPUTATION AFTER ANOTHER RETURNS, AT A FUEL: the first
   returned at that fuel, and the rest returned at that fuel from the
   state where the first ended. *)
Lemma run_bind_inv {A B : Type} (m : M A) (k : A -> M B) (n : nat)
    (s : ocaml_state) (r : B) (s' : ocaml_state) :
  run (bind m k) n s = Returned r s' ->
  exists (a : A) (s1 : ocaml_state),
    run m n s = Returned a s1 /\ run (k a) n s1 = Returned r s'.
Proof.
  rewrite run_bind.
  destruct (run m n s) as [a s1 | e s1 | ]; intro H;
    [ | discriminate | discriminate].
  exists a, s1. split; [reflexivity | exact H].
Qed.

(* Where a call that keeps returned, from a state with [ok] that holds
   its input: what [call_keeps] says of the state after. *)
Lemma run_keeps (St : states) {Y A : Type} {CY : dcoded Y} {CA : dcoded A}
    (y : Y) (m : M A) (n : nat) (s : ocaml_state) (a : A)
    (s1 : ocaml_state) :
  run m n s = Returned a s1 -> call_keeps St y m -> ok St s ->
  held St s y ->
  ok St s1 /\ held St s1 a /\ grows St s s1 /\ stays St s s1.
Proof.
  intros Hr K Hok Hy. specialize (K n s Hok Hy). unfold wp, ends in K.
  rewrite Hr in K. exact K.
Qed.

(* ONE STEP OF THE WALK OF A RUN: [H] says that a computation after
   another returned at a fuel; [K] that the first keeps. It names the
   answer of the first, the state where it ended and the fact that it
   returned there ([R]); it leaves in the context that this state has
   [ok], holds the answer and comes after the state before; [H] is
   then of the rest, at the same fuel. *)
Ltac rnorm H := cbv beta iota zeta in H.

Tactic Notation "rstep" constr(L) open_constr(K) "in" hyp(H) "as"
    ident(a) ident(s') ident(R) :=
  repeat rewrite run_bind_assoc in H;
  let X := fresh "X" in
  destruct (run_bind_inv _ _ _ _ _ _ H) as (a & s' & R & X);
  clear H; rename X into H;
  let F := fresh "F" in
  pose proof (run_keeps _ _ _ _ _ _ _ R K) as F;
  specialize (F ltac:(assumption) ltac:(held_solve L));
  destruct F as (? & ? & ? & ?);
  rnorm H.

(* A value returned, then the rest: [H] is then of the rest. *)
Ltac rret H :=
  repeat rewrite run_bind_assoc in H; rewrite run_ret_bind in H; rnorm H.

(* The same of a sub-expression taken whole: no fact of the states. *)
Tactic Notation "rsub" "in" hyp(H) "as" ident(a) ident(s') ident(R) :=
  let X := fresh "X" in
  destruct (run_bind_inv _ _ _ _ _ _ H) as (a & s' & R & X);
  clear H; rename X into H;
  rnorm H.

(* ======================================================================== *)
(* 2. The calls of the path keep the states of record                       *)
(* ======================================================================== *)

Lemma k_open_cont (starts : run_start -> Prop)
    (handler : Fd.Non_recursive_let_cont_handler.t) :
  call_keeps (record_states starts) handler (open_cont_text handler).
Proof.
  keeps_by Opener_sites.open_let_cont_call handler
    using (in_text Opener_sites.text_calls_openers).
Qed.

Lemma k_handler (starts : run_start -> Prop)
    (handler : Fd.Non_recursive_let_cont_handler.t) :
  call_keeps (record_states starts) handler
    (Fd.Non_recursive_let_cont_handler.handler handler).
Proof.
  keeps_by
    (mk_call _ _ (fun p => Fd.Non_recursive_let_cont_handler.handler p))
    handler
    using (in_list calls_Flambda).
Qed.

Lemma k_is_exn (starts : run_start -> Prop) (ch : Fd.Continuation_handler.t) :
  call_keeps (record_states starts) ch
    (Fd.Continuation_handler.is_exn_handler ch).
Proof.
  keeps_by (mk_call _ _ (fun p => Fd.Continuation_handler.is_exn_handler p))
    ch
    using (in_list calls_Flambda).
Qed.

Lemma k_is_cold (starts : run_start -> Prop) (ch : Fd.Continuation_handler.t) :
  call_keeps (record_states starts) ch (Fd.Continuation_handler.is_cold ch).
Proof.
  keeps_by (mk_call _ _ (fun p => Fd.Continuation_handler.is_cold p)) ch
    using (in_list calls_Flambda).
Qed.

Lemma k_open_params (starts : run_start -> Prop)
    (ch : Fd.Continuation_handler.t) :
  call_keeps (record_states starts) ch (open_params_text ch).
Proof.
  keeps_by Opener_sites.open_handler_call ch
    using (in_text Opener_sites.text_calls_openers).
Qed.

Lemma k_create (starts : run_start -> Prop) (cont : Kd.t) (params : BPs.t)
    (lifted : LCP.t) (h : Fd.Expr.t) (ie cbl ic : bool) :
  call_keeps (record_states starts) (cont, params, lifted, h, ie, cbl, ic)
    (NRH.create cont params lifted h ie cbl ic).
Proof.
  keeps_by
    (mk_call _ _
       (fun p =>
          NRH.create (F (F (F (F (F (F p)))))) (S (F (F (F (F (F p))))))
            (S (F (F (F (F p))))) (S (F (F (F p)))) (S (F (F p))) (S (F p))
            (S p)))
    (cont, params, lifted, h, ie, cbl, ic)
    using (in_list calls_Non_recursive_handler).
Qed.

Lemma k_empty_held (starts : run_start -> Prop) (s : ocaml_state) :
  ok (record_states starts) s -> held (record_states starts) s LCP.empty.
Proof.
  intro Hok.
  exact
    (held_of_constant list_of_record (simplify_start starts)
       (simplify_seed starts) (dcode_of LCP.t) LCP.empty s
       ltac:(in_values values_Lifted_cont_params) Hok).
Qed.

Lemma k_create_nr (starts : run_start -> Prop) (h : NRH.t) :
  call_keeps (record_states starts) h (OH.create_non_recursive h).
Proof.
  keeps_by (mk_call _ _ (fun p => OH.create_non_recursive p)) h
    using (in_list calls_Original_handlers).
Qed.

Lemma k_get_and_clear (starts : run_start -> Prop) (dacc : DAd.t) :
  call_keeps (record_states starts) dacc
    (DAd.get_and_clear_lifted_constants dacc).
Proof.
  keeps_by (mk_call _ _ (fun p => DAd.get_and_clear_lifted_constants p)) dacc
    using (in_list calls_Downwards_acc).
Qed.

Lemma k_denv (starts : run_start -> Prop) (dacc : DAd.t) :
  call_keeps (record_states starts) dacc (DAd.denv dacc).
Proof.
  keeps_by (mk_call _ _ (fun p => DAd.denv p)) dacc
    using (in_list calls_Downwards_acc).
Qed.

Lemma k_can_be_lifted (starts : run_start -> Prop) (h : OH.t) :
  call_keeps (record_states starts) h (OH.can_be_lifted h).
Proof.
  keeps_by (mk_call _ _ (fun p => OH.can_be_lifted p)) h
    using (in_list calls_Original_handlers).
Qed.

Lemma k_has_seen (starts : run_start -> Prop) (denv : DEd.t) :
  call_keeps (record_states starts) denv
    (DEd.has_seen_a_non_liftable_continuation denv).
Proof.
  keeps_by (mk_call _ _ (fun p => DEd.has_seen_a_non_liftable_continuation p))
    denv
    using (in_list calls_Downwards_env).
Qed.

Lemma k_increment (starts : run_start -> Prop) (denv : DEd.t) :
  call_keeps (record_states starts) denv
    (DEd.increment_continuation_scope denv).
Proof.
  keeps_by (mk_call _ _ (fun p => DEd.increment_continuation_scope p)) denv
    using (in_list calls_Downwards_env).
Qed.

Lemma k_vars (starts : run_start -> Prop) (denv : DEd.t) :
  call_keeps (record_states starts) denv (variables_defined_text denv).
Proof.
  keeps_by
    (mk_call _ _ (fun p => DEd.variables_defined_in_current_continuation p))
    denv
    using (in_list calls_Downwards_env).
Qed.

Lemma k_length (starts : run_start -> Prop) (l : LCP.t) :
  call_keeps (record_states starts) l (LCP.length l).
Proof.
  keeps_by (mk_call _ _ (fun p => LCP.length p)) l
    using (in_list calls_Lifted_cont_params).
Qed.

Lemma k_bound (starts : run_start -> Prop) (h : OH.t) :
  call_keeps (record_states starts) h (OH.bound_continuations h).
Proof.
  keeps_by (mk_call _ _ (fun p => OH.bound_continuations p)) h
    using (in_list calls_Original_handlers).
Qed.

Lemma k_define (starts : run_start -> Prop) (cbl : bool) (denv : DEd.t)
    (conts : list Kd.t) :
  call_keeps (record_states starts) (cbl, denv, conts)
    (DEd.define_continuations cbl denv conts).
Proof.
  keeps_by
    (mk_call _ _
       (fun p => DEd.define_continuations (F (F p)) (S (F p)) (S p)))
    (cbl, denv, conts)
    using (in_list calls_Downwards_env).
Qed.

Lemma k_add_cost (starts : run_start -> Prop) (cost : int) (denv : DEd.t) :
  call_keeps (record_states starts) (cost, denv)
    (DEd.add_lifting_cost cost denv).
Proof.
  keeps_by (mk_call _ _ (fun p => DEd.add_lifting_cost (F p) (S p)))
    (cost, denv)
    using (in_list calls_Downwards_env).
Qed.

Lemma k_map_cost (starts : run_start -> Prop) (b : bool) (handlers : OH.t)
    (denv : DEd.t) :
  call_keeps (record_states starts) (b, handlers, denv)
    (DEd.map_specialization_cost (SCd.add_continuations b handlers) denv).
Proof.
  keeps_by
    (mk_call _ _
       ((fun p : bool * OH.t * DEd.t =>
           DEd.map_specialization_cost
             (SCd.add_continuations (F (F p)) (S (F p))) (S p))
        : _ -> M DEd.t))
    (b, handlers, denv)
    using (in_text Let_cont_sites.text_calls_let_cont).
Qed.

Lemma k_replay (starts : run_start -> Prop) (denv : DEd.t) :
  call_keeps (record_states starts) denv (DEd.replay_history denv).
Proof.
  keeps_by (mk_call _ _ (fun p => DEd.replay_history p)) denv
    using (in_list calls_Downwards_env).
Qed.

Lemma k_mapping (starts : run_start -> Prop) (h : RH.t) :
  call_keeps (record_states starts) h (RH.replay_continuation_mapping h).
Proof.
  keeps_by (mk_call _ _ (fun p => RH.replay_continuation_mapping p)) h
    using (in_list calls_Replay_history).
Qed.

Lemma k_with_denv (starts : run_start -> Prop) (dacc : DAd.t) (denv : DEd.t) :
  call_keeps (record_states starts) (dacc, denv) (DAd.with_denv dacc denv).
Proof.
  keeps_by (mk_call _ _ (fun p => DAd.with_denv (F p) (S p))) (dacc, denv)
    using (in_list calls_Downwards_acc).
Qed.

Lemma k_map_denv_seen (starts : run_start -> Prop) (dacc : DAd.t) :
  call_keeps (record_states starts) dacc (DAd.map_denv dacc
    DEd.set_has_seen_a_non_liftable_continuation).
Proof.
  keeps_by
    (mk_call _ _
       ((fun d : DAd.t =>
           DAd.map_denv d DEd.set_has_seen_a_non_liftable_continuation)
        : _ -> M DAd.t))
    dacc
    using (in_text Let_cont_sites.text_calls_let_cont).
Qed.

Lemma k_cue (starts : run_start -> Prop) (dacc : DAd.t) :
  call_keeps (record_states starts) dacc (DAd.continuation_uses_env dacc).
Proof.
  keeps_by (mk_call _ _ (fun p => DAd.continuation_uses_env p)) dacc
    using (in_list calls_Downwards_acc).
Qed.

Lemma k_record_arity (starts : run_start -> Prop) (cue : CUEd.t)
    (handlers : OH.t) :
  call_keeps (record_states starts) (cue, handlers)
    (CUEd.record_continuation_arity cue handlers).
Proof.
  keeps_by (mk_call _ _ (fun p => CUEd.record_continuation_arity (F p) (S p)))
    (cue, handlers)
    using (in_list calls_Continuation_uses_env).
Qed.

Lemma k_with_cue (starts : run_start -> Prop) (dacc : DAd.t) (cue : CUEd.t) :
  call_keeps (record_states starts) (dacc, cue)
    (DAd.with_continuation_uses_env dacc cue).
Proof.
  keeps_by (mk_call _ _ (fun p => DAd.with_continuation_uses_env (F p) (S p)))
    (dacc, cue)
    using (in_list calls_Downwards_acc).
Qed.

(* ======================================================================== *)
(* 3. The two conditional sub-expressions keep                              *)
(* ======================================================================== *)

Lemma can_be_lifted_text_kept (starts : run_start -> Prop) (handlers : OH.t)
    (denv : DEd.t) (n : nat) (s : ocaml_state) (b : bool) (s' : ocaml_state) :
  ok (record_states starts) s -> held (record_states starts) s handlers ->
  held (record_states starts) s denv ->
  run (can_be_lifted_text handlers denv) n s = Returned b s' ->
  ok (record_states starts) s' /\ grows (record_states starts) s s' /\
  stays (record_states starts) s s'.
Proof.
  intros Hok Hh Hd H.
  pose proof (reached_stays_laws list_of_record (simplify_start starts)
                (simplify_seed starts)) as L.
  unfold can_be_lifted_text in H.
  rstep L (k_can_be_lifted starts handlers) in H as tmp1 s2 R1.
  destruct tmp1; cbv [and_then] in H.
  - rstep L (k_has_seen starts denv) in H as tmp2 s3 R2.
    destruct (run_ret_inv _ _ _ _ _ H) as [_ <-].
    split; [assumption | split; [grows_chain | stays_chain L]].
  - destruct (run_ret_inv _ _ _ _ _ H) as [_ <-].
    split; [assumption | split; [grows_chain | stays_chain L]].
Qed.

Lemma seen_text_kept (starts : run_start -> Prop) (cbl : bool) (dacc : DAd.t)
    (n : nat) (s : ocaml_state) (d : DAd.t) (s' : ocaml_state) :
  ok (record_states starts) s -> held (record_states starts) s dacc ->
  run (seen_text cbl dacc) n s = Returned d s' ->
  ok (record_states starts) s' /\ held (record_states starts) s' d /\
  grows (record_states starts) s s' /\ stays (record_states starts) s s'.
Proof.
  intros Hok Hd H.
  pose proof (reached_stays_laws list_of_record (simplify_start starts)
                (simplify_seed starts)) as L.
  destruct cbl; unfold seen_text in H.
  - destruct (run_ret_inv _ _ _ _ _ H) as [<- <-].
    split; [assumption | split; [assumption | split]];
      [ exact (grows_refl (record_states starts) s)
      | exact (stays_refl (record_states starts) L s) ].
  - exact (run_keeps (record_states starts) dacc _ n s d s' H
             (k_map_denv_seen starts dacc) Hok Hd).
Qed.


(* ======================================================================== *)
(* 4. The walk                                                              *)
(* ======================================================================== *)

Theorem to_body_same_run : to_body_same_run_statement.
Proof.
  intros starts c f1 handler occ traps cbl0 n s1 r s' St Hrec Hok1 Hst1
    Hheld1 H.
  pose proof (reached_stays_laws list_of_record (simplify_start starts)
                (simplify_seed starts)) as L.
  held_split L.
  (* The parts of the [Let_cont] are held. *)
  assert (Hparts : held St s1 (handler, occ, traps, cbl0)).
  { exact (held_of_inverse list_of_record (simplify_start starts)
             (simplify_seed starts) (dcode_of Fd.Let_cont.t)
             (dcode_of
                (Fd.Non_recursive_let_cont_handler.t
                 * SimplifyPort.decl.Or_unknown.t
                     SimplifyPort.decl.Num_occurrences.t
                 * bool * bool)%type)
             (fun r =>
                match r with
                | Fd.Non_recursive x1 x2 x3 x4 => Some (x1, x2, x3, x4)
                | _ => None
                end)
             (lc_term handler occ traps cbl0) (handler, occ, traps, cbl0) s1
             ltac:(in_values values_Flambda) ltac:(assumption)
             ltac:(assumption) eq_refl). }
  held_split L.
  unfold LC.simplify_let_cont, lc_term in H. rnorm H.
  unfold LC.split_non_recursive_let_cont in H.
  (* The split: the two openings, between them three calls, then the
     handler made. *)
  rstep L (k_open_cont starts handler) in H as p t1 R1.
  destruct p as [cont body]. held_split L. rnorm H.
  rstep L (k_handler starts handler) in H as ch t2 R2.
  rstep L (k_is_exn starts ch) in H as ie t3 R3.
  rstep L (k_is_cold starts ch) in H as ic t4 R4.
  rstep L (k_open_params starts ch) in H as q t5 R5.
  destruct q as [params hexpr]. held_split L. rnorm H.
  assert (Hemp : held St t5 LCP.empty)
    by (apply (k_empty_held starts); assumption).
  rstep L (k_create starts cont params LCP.empty hexpr ie cbl0 ic) in H
    as nrh t6 R6.
  rret H.
  (* The handlers. *)
  rstep L (k_create_nr starts nrh) in H as oh t7 R7.
  rret H.
  unfold LC.simplify_let_cont0 in H.
  cbv beta iota zeta delta [LC.body LC.handlers_] in H.
  (* The lifted constants taken out; the environment; the flag. *)
  rstep L (k_get_and_clear starts (en_dacc c)) in H as p8 t8 R8.
  destruct p8 as [dacc1 prior]. held_split L. rnorm H.
  rstep L (k_denv starts dacc1) in H as denv0 t9 R9.
  rsub in H as cbl t10 R10.
  destruct (can_be_lifted_text_kept starts oh denv0 n t9 cbl t10
              ltac:(assumption) ltac:(held_solve L) ltac:(held_solve L) R10)
    as (Hok10 & Hg10 & Hs10).
  (* The environments of the join and of the body. *)
  rstep L (k_increment starts denv0) in H as denv_j t11 R11.
  rstep L (k_increment starts denv_j) in H as denv_b0 t12 R12.
  rstep L (k_vars starts denv_b0) in H as vars t13 R13.
  rstep L (k_length starts vars) in H as cost t14 R14.
  rstep L (k_bound starts oh) in H as bound t15 R15.
  rstep L (k_define starts cbl denv_b0 bound) in H as d1 t16 R16.
  rstep L (k_add_cost starts cost d1) in H as d2 t17 R17.
  rstep L (k_can_be_lifted starts oh) in H as tmp3 t18 R18.
  unfold papp2 in H. rret H.
  rstep L (k_map_cost starts tmp3 oh d2) in H as denv_b t19 R19.
  (* The replay history: still recording. *)
  rstep L (k_replay starts denv_b) in H as rh t20 R20.
  rstep L (k_mapping starts rh) in H as x t21 R21.
  pose (hd :=
          {| th_n := n; th_handler := handler; th_occurrences := occ;
             th_traps := traps; th_lc_can_be_lifted := cbl0; th_s1 := s1;
             th_cont := cont; th_body := body; th_t1 := t1; th_ch := ch;
             th_t2 := t2; th_is_exn := ie; th_t3 := t3; th_is_cold := ic;
             th_t4 := t4; th_params := params; th_hexpr := hexpr;
             th_t5 := t5; th_nrh := nrh; th_t6 := t6; th_handlers := oh;
             th_t7 := t7; th_dacc1 := dacc1; th_prior := prior; th_t8 := t8;
             th_denv0 := denv0; th_t9 := t9; th_can_be_lifted := cbl;
             th_t10 := t10; th_denv_join := denv_j; th_t11 := t11;
             th_denv_body0 := denv_b0; th_t12 := t12; th_vars := vars;
             th_t13 := t13; th_cost := cost; th_t14 := t14;
             th_bound := bound; th_t15 := t15; th_denv_defined := d1;
             th_t16 := t16; th_denv_cost := d2; th_t17 := t17;
             th_cbl_again := tmp3; th_t18 := t18; th_denv_body := denv_b;
             th_t19 := t19; th_replay := rh; th_t20 := t20 |}).
  assert (Hstart : trace_start St c hd).
  { split; [exact Hok1 | split; [exact Hst1 | ]].
    change (held St s1 (en_dacc c, lc_term handler occ traps cbl0)).
    held_solve L. }
  assert (Hto : trace_to_replay c hd).
  { unfold trace_to_replay. cbv zeta. cbn [hd th_n th_handler th_s1 th_cont
      th_body th_t1 th_ch th_t2 th_is_exn th_t3 th_is_cold th_t4 th_params
      th_hexpr th_t5 th_nrh th_t6 th_handlers th_t7 th_dacc1 th_prior th_t8
      th_denv0 th_t9 th_can_be_lifted th_t10 th_denv_join th_t11
      th_denv_body0 th_t12 th_vars th_t13 th_cost th_t14 th_bound th_t15
      th_denv_defined th_t16 th_denv_cost th_t17 th_cbl_again th_t18
      th_denv_body th_t19 th_replay th_t20 th_lc_can_be_lifted].
    repeat split; assumption. }
  pose proof (Hrec hd x t21 eq_refl eq_refl eq_refl Hstart Hto R21) as Hx.
  subst x. rnorm H.
  rret H.
  (* The accumulator of the body. *)
  rstep L (k_with_denv starts dacc1 denv_b) in H as dacc2 t22 R22.
  rsub in H as dacc3 t23 R23.
  destruct (seen_text_kept starts cbl dacc2 n t22 dacc3 t23 ltac:(assumption)
              ltac:(held_solve L) R23)
    as (Hok23 & Hh23 & Hg23 & Hs23).
  rstep L (k_cue starts dacc3) in H as cue t24 R24.
  rstep L (k_record_arity starts cue oh) in H as cue' t25 R25.
  rstep L (k_with_cue starts dacc3 cue') in H as dacc_b t26 R26.
  (* The fuel read, and the call on the body. *)
  rewrite run_get_fuel_bind in H. rnorm H.
  exists {| bt_head := hd; bt_t21 := t21; bt_dacc2 := dacc2; bt_t22 := t22;
            bt_dacc3 := dacc3; bt_t23 := t23; bt_cue := cue; bt_t24 := t24;
            bt_cue_arity := cue'; bt_t25 := t25; bt_dacc_body := dacc_b;
            bt_t26 := t26 |}.
  cbn [bt_head bt_t26 bt_dacc_body].
  split; [reflexivity | split; [reflexivity | split; [reflexivity | ]]].
  split.
  { split; [exact Hstart | split; [exact Hto | ]].
    unfold trace_from_replay. cbv zeta.
    cbn [bt_head bt_t21 bt_dacc2 bt_t22 bt_dacc3 bt_t23 bt_cue bt_t24
      bt_cue_arity bt_t25 bt_dacc_body bt_t26 hd th_n th_replay th_t20
      th_dacc1 th_denv_body th_can_be_lifted th_handlers].
    repeat split; assumption. }
  split.
  { unfold trace_end_held.
    cbn [bt_head bt_t26 bt_dacc_body hd th_body th_cont th_params
      th_denv_join th_prior th_handlers].
    split; [assumption | split; [stays_chain L | split; held_solve L]]. }
  exact H.
Qed.
