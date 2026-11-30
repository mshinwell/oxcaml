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

(* THE PROOFS of SimplifyNamedReachSpec.v: the three theorems
   [primitive_arm_reaches_reify], [named_primitive_reaches_reify] and
   [reify_called_holds_three].

   HOW. The arm is walked from its start to the call of
   [try_to_reify], one declared call at a time, with a conclusion
   that does not look at what the arm returns: each call of the walk
   is shown in the list of record (the sixteen lemmas
   [arm_keeps_...]; [arm_keeps_cost] is the one call that takes a
   function, by its entry among the calls of the text), so it keeps
   the states of record and what it answers is held at the state
   after; what a result holds is held where the result is, by the
   values of the list ([arm_held_simplified], [arm_held_result_dacc],
   [arm_held_result_term], [arm_held_ok]). Where the walk meets a
   call whose return the conclusion names, the run that returned is
   kept as a fact ([wp_self]). The arm where the mode is not normal,
   a result that does not ask for reification, and what follows the
   call of [try_to_reify] are closed without a walk ([wp_const]): the
   conclusion is known there. A fatal error never returns
   ([wp_fatal_bind]).
   WHAT IS USED OF THE STATES OF RECORD: that [stays] is reflexive and
   transitive there ([reached_stays_laws]) and that each call of the
   list keeps them. What is held of a tuple is by computation.

   This file follows no file of the compiler: it steps through the
   Rocq text of Simplify (the arm of a primitive of
   [simplify_named0], Simplify_named.v 143 to 244, and the handler
   of [simplify_named], 406 to 408) by the names of that text, and
   writes out the body of no function of it. *)

From Stdlib Require Import String.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Simplify_named.
From SimplifyPort.decl Require Bound_pattern Bound_var Debuginfo
  Downwards_acc Downwards_env Flambda Flambda2_types Flambda_features
  Flambda_kind Flambda_primitive Name Name_mode Or_invalid Reification
  Removed_operations Simplified_named Simplify_common
  Simplify_named_result Simplify_primitive Simplify_primitive_result
  Specialization_cost Variable_.
From SimplifyPortAgainstModel Require Import SimplifyMachineSpec
  SimplifyMachineProofs SimplifyCodesSpec SimplifyCodesDecl
  SimplifyStatesSpec SimplifyStatesProofs SimplifyReachedSpec
  SimplifyReachedProofs SimplifyDeclCallsSpec SimplifyTextValuesSpec
  SimplifyTextCallsSpec SimplifyListTactics SimplifyHeldLawsSpec
  SimplifyHeldLawsProofs SimplifyNamedReachSpec.

(* ======================================================================== *)
(* 1. Of the monad                                                          *)
(* ======================================================================== *)

(* A conclusion that looks at nothing of the run. *)
Lemma wp_const {A : Type} (m : M A) (C : Prop) (n : nat)
    (s : ocaml_state) :
  C -> wp m (fun _ _ => C) any_exn n s.
Proof. intro H. apply wp_any; intros; [exact H | exact I]. Qed.

(* What a run returns, it returned. *)
Lemma wp_self {A : Type} (m : M A) (n : nat) (s : ocaml_state) :
  wp m (fun a s' => run m n s = Returned a s') any_exn n s.
Proof.
  unfold wp. destruct (run m n s) as [a s' | e s' | ];
    [reflexivity | exact I | exact I].
Qed.

(* A value, then the rest. *)
Lemma wp_ret_bind {A B : Type} (a : A) (k : A -> M B)
    (Q : B -> ocaml_state -> Prop) (E : exn -> ocaml_state -> Prop)
    (n : nat) (s : ocaml_state) :
  wp (k a) Q E n s -> wp (bind (ret a) k) Q E n s.
Proof. intro H. unfold wp in *. rewrite run_bind, run_ret. exact H. Qed.

(* A fatal error, then the rest: it never returns. *)
Lemma wp_fatal_bind {A B : Type} (format : string) (args : fmt_args)
    (k : A -> M B) (Q : B -> ocaml_state -> Prop) (n : nat)
    (s : ocaml_state) :
  wp (bind (fatal_errorf_args format args) k) Q any_exn n s.
Proof.
  apply wp_bind. apply wp_never_returns.
  - intros a s'. apply fatal_errorf_args_never_returns.
  - intros e s'. exact I.
Qed.

(* The steps of the walk, after the reduction of what the step before
   left applied. *)
Tactic Notation "go" constr(L) open_constr(K) "as" ident(a) ident(s') :=
  cbv beta; walk L K as a s'.

Tactic Notation "go" constr(L) open_constr(K) "with" open_constr(C)
    "as" ident(a) ident(s') ident(H) :=
  cbv beta; walk L K with C as a s' H.

Ltac skip_ret := cbv beta; walk_assoc; apply wp_ret_bind; cbv beta.

(* What a call that keeps and returns a value without a step answers is
   held at the state of the call: the state after is that state. *)
Lemma held_by_ret_call (St : states) (cx ca : dcode) (x : dEl cx)
    (a : dEl ca) (s : ocaml_state) :
  call_keeps St x (ret a) -> ok St s -> held St s x -> held St s a.
Proof.
  intros H Hok Hx. specialize (H 0 s Hok Hx). unfold wp, ends in H.
  rewrite run_ret in H. exact (proj1 (proj2 H)).
Qed.

(* The second case of [reaches_reify]. *)
Lemma reaches_of_primitive (St : states) (s : ocaml_state) (n : nat)
    (pattern : BPt.t) (prim : P.t) (x : BV.t)
    (dbg1 : SimplifyPort.decl.Debuginfo.t) (r : SPR.t) (s' : ocaml_state) :
  pattern_variable n pattern x ->
  primitive_called St s n prim x dbg1 r s' ->
  (forall (term : SdN.t) (dacc1 : DA.t),
     asks_reify r term dacc1 ->
     reify_called St s' n prim x dbg1 term dacc1) ->
  reaches_reify St s n pattern prim.
Proof.
  intros Hx Hp Hr. right. exists x, dbg1, r, s'.
  split; [exact Hx | split; [exact Hp | exact Hr]].
Qed.

Section The_arm.

  Context (starts : run_start -> Prop).

  #[local] Abbreviation St := (record_states starts).

  Lemma arm_Lr : stays_laws St.
  Proof.
    exact
      (reached_stays_laws list_of_record (simplify_start starts)
         (simplify_seed starts)).
  Qed.

  (* ====================================================================== *)
  (* 2. The calls of the walk keep the states of record                     *)
  (* ====================================================================== *)

  Lemma arm_keeps_denv (dacc : DA.t) : call_keeps St dacc (DA.denv dacc).
  Proof.
    keeps_by (mk_call _ _ (fun p => DA.denv p)) dacc
      using (in_list calls_Downwards_acc).
  Qed.

  Lemma arm_keeps_typing_env (dacc : DA.t) :
    call_keeps St dacc (DA.typing_env dacc).
  Proof.
    keeps_by (mk_call _ _ (fun p => DA.typing_env p)) dacc
      using (in_list calls_Downwards_acc).
  Qed.

  Lemma arm_keeps_machine_width (denv : DE.t) :
    call_keeps St denv (DE.machine_width denv).
  Proof.
    keeps_by (mk_call _ _ (fun p => DE.machine_width p)) denv
      using (in_list calls_Downwards_env).
  Qed.

  Lemma arm_keeps_add_debuginfo (denv : DE.t)
      (dbg : SimplifyPort.decl.Debuginfo.t) :
    call_keeps St (denv, dbg) (DE.add_inlined_debuginfo denv dbg).
  Proof.
    keeps_by (mk_call _ _ (fun p => DE.add_inlined_debuginfo (F p) (S p)))
      (denv, dbg) using (in_list calls_Downwards_env).
  Qed.

  Lemma arm_keeps_pattern_mode (pattern : BPt.t) :
    call_keeps St pattern (BPt.name_mode pattern).
  Proof.
    keeps_by (mk_call _ _ (fun p => BPt.name_mode p)) pattern
      using (in_list calls_Bound_pattern).
  Qed.

  Lemma arm_keeps_singleton (pattern : BPt.t) :
    call_keeps St pattern (BPt.must_be_singleton pattern).
  Proof.
    keeps_by (mk_call _ _ (fun p => BPt.must_be_singleton p)) pattern
      using (in_list calls_Bound_pattern).
  Qed.

  Lemma arm_keeps_is_normal (nm : NM.t) :
    call_keeps St nm (NM.is_normal nm).
  Proof.
    keeps_by (mk_call _ _ (fun p => NM.is_normal p)) nm
      using (in_list calls_Name_mode).
  Qed.

  Lemma arm_keeps_var (x : BV.t) : call_keeps St x (BV.var x).
  Proof.
    keeps_by (mk_call _ _ (fun p => BV.var p)) x
      using (in_list calls_Bound_var).
  Qed.

  Lemma arm_keeps_var_mode (x : BV.t) : call_keeps St x (BV.name_mode x).
  Proof.
    keeps_by (mk_call _ _ (fun p => BV.name_mode p)) x
      using (in_list calls_Bound_var).
  Qed.

  Lemma arm_keeps_name_var (v : SimplifyPort.decl.Variable_.t) :
    call_keeps St v (SimplifyPort.decl.Name.var v).
  Proof.
    keeps_by (mk_call _ _ (fun p => SimplifyPort.decl.Name.var p)) v
      using (in_list calls_Name).
  Qed.

  Lemma arm_keeps_mem (o : option NM.t)
      (te : SimplifyPort.decl.Flambda2_types.Typing_env.t)
      (name : SimplifyPort.decl.Name.t) :
    call_keeps St (o, te, name)
      (SimplifyPort.decl.Flambda2_types.Typing_env.mem o te name).
  Proof.
    keeps_by
      (mk_call _ _
         (fun p =>
            SimplifyPort.decl.Flambda2_types.Typing_env.mem (F (F p))
              (S (F p)) (S p)))
      (o, te, name) using (in_list calls_Flambda2_types).
  Qed.

  Lemma arm_keeps_check_invariants :
    call_keeps St tt (SimplifyPort.decl.Flambda_features.check_invariants tt).
  Proof.
    keeps_by
      (mk_call _ _
         (fun p => SimplifyPort.decl.Flambda_features.check_invariants p))
      tt using (in_list calls_Flambda_features).
  Qed.

  Lemma arm_keeps_generative (prim : P.t) :
    call_keeps St prim (P.only_generative_effects prim).
  Proof.
    keeps_by (mk_call _ _ (fun p => P.only_generative_effects p)) prim
      using (in_list calls_Flambda_primitive).
  Qed.

  Lemma arm_keeps_result_kind (prim : P.t) :
    call_keeps St prim (P.result_kind' prim).
  Proof.
    keeps_by (mk_call _ _ (fun p => P.result_kind' p)) prim
      using (in_list calls_Flambda_primitive).
  Qed.

  Lemma arm_keeps_simplify_primitive (dacc : DA.t) (prim : P.t)
      (dbg : SimplifyPort.decl.Debuginfo.t) (x : BV.t) :
    call_keeps St (dacc, prim, dbg, x)
      (SimplifyPort.decl.Simplify_primitive.simplify_primitive dacc prim dbg
         x).
  Proof.
    keeps_by
      (mk_call _ _
         (fun p =>
            SimplifyPort.decl.Simplify_primitive.simplify_primitive
              (F (F (F p))) (S (F (F p))) (S (F p)) (S p)))
      (dacc, prim, dbg, x) using (in_list calls_Simplify_primitive).
  Qed.

  (* THE CALL THAT TAKES A FUNCTION: [DA.map_denv] at the function that
     the text gives it, one call on the accumulator, the bound variable
     and the primitive; the list of record has it among the calls of
     the text. *)
  Lemma arm_keeps_cost (dacc : DA.t) (x : BV.t) (prim : P.t) :
    call_keeps St (dacc, x, prim)
      (DA.map_denv dacc
         (DE.map_specialization_cost
            (SimplifyPort.decl.Specialization_cost.add_prim x prim))).
  Proof.
    keeps_by
      (mk_call _ _
         ((fun p =>
             DA.map_denv (F (F p))
               (DE.map_specialization_cost
                  (SimplifyPort.decl.Specialization_cost.add_prim (S (F p))
                     (S p))))
          : (DA.t * BV.t * P.t) -> M DA.t))
      (dacc, x, prim) using (in_text Named_sites.text_calls_named).
  Qed.

  (* ====================================================================== *)
  (* 3. What a result held holds                                            *)
  (* ====================================================================== *)

  Lemma arm_held_simplified (s : ocaml_state) (rs : SPR.t_simplified) :
    ok St s -> held St s (SdN.Simplified rs) -> held St s rs.
  Proof.
    intros Hok H.
    assert (Hk : call_keeps St (SdN.Simplified rs) (ret (Some rs))).
    { keeps_by
        (mk_call _ _
           (fun r : SdN.or_rewritten SPR.t_simplified =>
              ret (match r with
                   | SdN.Simplified x1 => Some x1
                   | _ => None
                   end)))
        (SdN.Simplified rs) using (in_values values_Simplified_named). }
    pose (cx := dcode_of (SdN.or_rewritten SPR.t_simplified)).
    pose (ca := dcode_of (option SPR.t_simplified)).
    exact (held_by_ret_call St cx ca (SdN.Simplified rs) (Some rs) s Hk Hok H).
  Qed.

  Lemma arm_held_ok (s : ocaml_state) (term : SdN.t) :
    ok St s -> held St s (SimplifyPort.decl.Or_invalid.Ok term) ->
    held St s term.
  Proof.
    intros Hok H.
    assert
      (Hk :
         call_keeps St (SimplifyPort.decl.Or_invalid.Ok term)
           (ret (Some term))).
    { keeps_by
        (mk_call _ _
           (fun r : SimplifyPort.decl.Or_invalid.t SdN.t =>
              ret (match r with
                   | SimplifyPort.decl.Or_invalid.Ok x1 => Some x1
                   | _ => None
                   end)))
        (SimplifyPort.decl.Or_invalid.Ok term)
        using (in_values values_Or_invalid). }
    pose (cx := dcode_of (SimplifyPort.decl.Or_invalid.t SdN.t)).
    pose (ca := dcode_of (option SdN.t)).
    exact
      (held_by_ret_call St cx ca (SimplifyPort.decl.Or_invalid.Ok term)
         (Some term) s Hk Hok H).
  Qed.

  Lemma arm_held_result_dacc (s : ocaml_state) (rs : SPR.t_simplified) :
    ok St s -> held St s rs -> held St s (SPR.dacc rs).
  Proof.
    intros Hok H.
    assert (Hk : call_keeps St rs (ret (SPR.dacc rs))).
    { keeps_by
        (mk_call _ _ (fun r : SPR.t_simplified => ret (SPR.dacc r))) rs
        using (in_values values_Simplify_primitive_result). }
    pose (cx := dcode_of SPR.t_simplified).
    pose (ca := dcode_of DA.t).
    exact (held_by_ret_call St cx ca rs (SPR.dacc rs) s Hk Hok H).
  Qed.

  Lemma arm_held_result_term (s : ocaml_state) (rs : SPR.t_simplified) :
    ok St s -> held St s rs -> held St s (SPR.simplified_named rs).
  Proof.
    intros Hok H.
    assert (Hk : call_keeps St rs (ret (SPR.simplified_named rs))).
    { keeps_by
        (mk_call _ _
           (fun r : SPR.t_simplified => ret (SPR.simplified_named r)))
        rs using (in_values values_Simplify_primitive_result). }
    pose (cx := dcode_of SPR.t_simplified).
    pose (ca := dcode_of (SimplifyPort.decl.Or_invalid.t SdN.t)).
    exact (held_by_ret_call St cx ca rs (SPR.simplified_named rs) s Hk Hok H).
  Qed.

  (* ====================================================================== *)
  (* 4. The walk                                                            *)
  (* ====================================================================== *)

  (* THE ARM, with a conclusion that does not look at what it
     returns. *)
  Lemma arm_wp (dacc : DA.t) (pattern : BPt.t) (prim : P.t)
      (dbg : SimplifyPort.decl.Debuginfo.t)
      (sfb : SimplifyPort.decl.Simplify_common.simplify_function_body)
      (n : nat) (s : ocaml_state) :
    ok St s ->
    held St s (dacc, pattern, prim, dbg) ->
    wp
      (SN.simplify_named0 dacc pattern
         (SimplifyPort.decl.Flambda.Prim prim dbg) sfb)
      (fun _ _ => reaches_reify St s n pattern prim) any_exn n s.
  Proof.
    intros Hok Hheld.
    pose proof arm_Lr as L.
    held_split L.
    unfold SN.simplify_named0. cbv beta iota zeta.
    go L (arm_keeps_denv dacc) as denv s1.
    go L (arm_keeps_machine_width denv) as mw s2.
    go L (arm_keeps_pattern_mode pattern) with (wp_self _ _ _) as nm s3 Hnm.
    go L (arm_keeps_is_normal nm) with (wp_self _ _ _) as b s4 Hb.
    destruct b.
    2: { apply wp_const. left. exists nm, s2, s3, s4.
         split; [stays_chain L | split; [exact Hnm | exact Hb]]. }
    change (negb true) with false. cbv beta iota.
    go L (arm_keeps_singleton pattern) with (wp_self _ _ _) as x s5 Hx.
    assert (Hpv : pattern_variable n pattern x) by (exists s4, s5; exact Hx).
    cbv beta. walk_assoc. unfold papp2. apply wp_ret_bind.
    cbv beta. walk_assoc. unfold papp1. apply wp_ret_bind.
    go L (arm_keeps_cost dacc x prim) as dacc0 s6.
    go L (arm_keeps_denv dacc0) as denv0 s7.
    go L (arm_keeps_add_debuginfo denv0 dbg) as dbg1 s8.
    assert (Hok8 : ok St s8) by assumption.
    assert (Hin8 : held St s8 (dacc0, prim, dbg1, x)) by held_solve L.
    assert (Hst8 : stays St s s8) by stays_chain L.
    go L (arm_keeps_simplify_primitive dacc0 prim dbg1 x)
      with (wp_self _ _ _) as r s9 Hr.
    assert (Hok9 : ok St s9) by assumption.
    assert (Hheld9 : held St s9 r) by assumption.
    assert (Hpc : primitive_called St s n prim x dbg1 r s9).
    { exists s8, dacc0.
      split; [exact Hok8 | split; [exact Hin8 | split; [exact Hst8 | ]]].
      exact Hr. }
    cbv beta.
    destruct r as [rs | f].
    2: { apply wp_const.
         apply (reaches_of_primitive _ _ _ _ _ x dbg1 _ s9 Hpv Hpc).
         intros term dacc1 Habs. unfold asks_reify in Habs.
         discriminate Habs. }
    pose proof (arm_held_simplified s9 rs Hok9 Hheld9) as Hrs.
    pose proof (arm_held_result_dacc s9 rs Hok9 Hrs) as Hd1.
    pose proof (arm_held_result_term s9 rs Hok9 Hrs) as Hsn.
    destruct rs as [sn try_reify dacc1]. cbv beta iota.
    cbn [SPR.dacc SPR.simplified_named] in Hd1, Hsn.
    destruct sn as [term | ].
    2: { apply wp_const.
         apply (reaches_of_primitive _ _ _ _ _ x dbg1 _ s9 Hpv Hpc).
         intros term dacc1' Habs. unfold asks_reify in Habs.
         discriminate Habs. }
    cbv beta iota.
    pose proof (arm_held_ok s9 term Hok9 Hsn) as Hterm.
    unfold seq. cbv beta iota.
    (* What follows the check of the invariants, from any later state. *)
    match goal with
    | |- wp (bind _ ?k) _ _ _ _ =>
        assert (Hrest :
                  forall (u : unit) (s10 : ocaml_state),
                    ok St s10 -> grows St s9 s10 -> stays St s9 s10 ->
                    wp (k u) (fun _ _ => reaches_reify St s n pattern prim)
                      any_exn n s10)
    end.
    { intros u s10 Hok10 Hg10 Hst10. cbv beta.
      destruct try_reify.
      2: { apply wp_const.
           apply (reaches_of_primitive _ _ _ _ _ x dbg1 _ s9 Hpv Hpc).
           intros term' dacc1' Habs. unfold asks_reify in Habs.
           discriminate Habs. }
      change (negb true) with false. cbv beta iota.
      (* The call, from any later state, with any flag. *)
      match goal with
      | |- wp (bind _ ?k2) _ _ _ _ =>
          assert (Hfinal :
                    forall (allow : bool) (s11 : ocaml_state),
                      ok St s11 -> grows St s10 s11 -> stays St s10 s11 ->
                      wp (k2 allow)
                        (fun _ _ => reaches_reify St s n pattern prim)
                        any_exn n s11)
      end.
      { intros allow s11 Hok11 Hg11 Hst11.
        go L (arm_keeps_result_kind prim) with (wp_self _ _ _)
          as kind_c s12 Hk.
        cbv beta. apply wp_bind.
        eapply wp_weaken; [apply wp_self | | intros e se Hany; exact Hany].
        intros out s13 Hout. cbv beta. apply wp_const.
        apply (reaches_of_primitive _ _ _ _ _ x dbg1 _ s9 Hpv Hpc).
        intros term' dacc1' Habs. unfold asks_reify in Habs.
        inversion Habs. subst term' dacc1'.
        exists s11, s12, s13, kind_c, allow, out.
        split; [assumption | ].
        split; [held_solve L | ].
        split; [stays_chain L | ].
        split; [exact Hk | exact Hout]. }
      go L (arm_keeps_generative prim) as g s11.
      cbv beta. unfold and_then. destruct g; cbv beta iota.
      - go L (arm_keeps_var_mode x) as nm2 s12.
        go L (arm_keeps_is_normal nm2) as allow s13.
        apply (Hfinal allow); [assumption | grows_chain | stays_chain L].
      - skip_ret.
        apply (Hfinal false); [assumption | grows_chain | stays_chain L]. }
    go L arm_keeps_check_invariants as ci s10.
    cbv beta. unfold and_then. destruct ci; cbv beta iota.
    - go L (arm_keeps_var x) as v s11.
      go L (arm_keeps_name_var v) as nv s12.
      go L (arm_keeps_typing_env dacc1) as te s13.
      go L (arm_keeps_mem None te nv) as found s14.
      skip_ret.
      destruct found.
      + change (negb true) with false. cbv beta iota. skip_ret.
        apply (Hrest tt); [assumption | grows_chain | stays_chain L].
      + change (negb false) with true. cbv beta iota.
        unfold fatal_errorf4. apply wp_fatal_bind.
    - skip_ret. cbv beta iota. skip_ret.
      apply (Hrest tt); [assumption | grows_chain | stays_chain L].
  Qed.

End The_arm.

(* ======================================================================== *)
(* 5. The theorems                                                          *)
(* ======================================================================== *)

Theorem primitive_arm_reaches_reify : primitive_arm_reaches_reify_statement.
Proof.
  intros starts dacc pattern prim dbg sfb n s s' answer Hok Hheld Hrun.
  pose proof (arm_wp starts dacc pattern prim dbg sfb n s Hok Hheld) as H.
  unfold wp in H. rewrite Hrun in H. exact H.
Qed.

Theorem named_primitive_reaches_reify : named_primitive_reaches_reify_statement.
Proof.
  intros starts dacc pattern prim dbg sfb n s s' answer Hok Hheld Hrun.
  unfold SN.simplify_named in Hrun. rewrite run_match_exn in Hrun.
  cbv beta in Hrun.
  destruct (run
              (SN.simplify_named0 dacc pattern
                 (SimplifyPort.decl.Flambda.Prim prim dbg) sfb) n s)
    as [a s1 | e s1 | ] eqn:Hbody.
  - right.
    exact (primitive_arm_reaches_reify starts dacc pattern prim dbg sfb n s
             s1 a Hok Hheld Hbody).
  - left. exists e, s1. split; [exact Hbody | ].
    destruct (exn_match Fatal_error e); [discriminate | discriminate Hrun].
  - discriminate Hrun.
Qed.

Theorem reify_called_holds_three : reify_called_holds_three_statement.
Proof.
  intros starts s n prim x dbg1 term dacc1
    [s0 [s1 [s2 [kind_c [allow [out [Hok [Hheld [Hst [_ Hrun]]]]]]]]]].
  pose proof (arm_Lr starts) as L.
  held_split L.
  exists s1, kind_c, allow, out, s2.
  split; [exact Hok | split; [held_solve L | split; [exact Hst | ]]].
  exact Hrun.
Qed.
