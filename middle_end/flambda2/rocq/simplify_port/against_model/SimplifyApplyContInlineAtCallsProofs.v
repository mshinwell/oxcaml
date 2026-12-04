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


(* THE PROOFS OF THE STATEMENTS OF SimplifyApplyContInlineAtCallsSpec.v:
   THE HANDLER OF A CONTINUATION INLINED AT A USE, WALKED IN THE FORM
   OF THE STATES.

   THE THREE THEOREMS.
   - [simple_equal_is_equality_gives_inlined_use_own_calls]: at a
     reading that is the same at each state, the claim gives the
     premise. By induction on the variables, with
     [simple_equal_is_equality_gives_own_calls]
     (SimplifySimpleEqualCallsPortProofs.v) at each pair.
   - [inline_at_calls]: the walk of
     [inline_linearly_used_continuation] at one fuel and one state.
     Each call before the map keeps the states of record (the lemmas
     whose names begin with [ia_keeps_], of the parts 2 and 6: each
     call is of the list of record). The map is walked by the claim
     of text [listlabels_map2_text_claim], two pairs at a time
     ([ia_map2_text_walk]). At each pair the nest
     [own_arguments_calls] gives [own_argument_calls] at the state of
     the call and, where [Simple.var] and then [Simple.equal] return,
     the nest of the rest; what [Simple.equal] answers is read by
     [simple_equal_var_gives_own]
     (SimplifySimpleEqualCallsPortProofs.v). After the map no call is
     walked: the end is in the form of all states.
   - [rebuild_ac_dropped_inlined_at_calls]: the walk of the text of
     [rebuild_apply_cont] to its call of
     [inline_linearly_used_continuation], at one fuel and one state.
     Each call keeps the states of record. The call of
     [Continuation_callsite_map.find] under [match_exn] is walked by
     [wp_match_exn] (Kit_laws.v): [callsite_find_none] says that it
     does not return, and the rest of the walk is given from the
     state at which it raises. The premise [inlined_use_own_calls]
     gives the nest at the state of the call of the inlining, and
     [inline_at_calls] gives what that call returns. After it no call
     is walked.

   NOTHING IS ASSUMED BY THIS FILE: each premise is a premise of a
   statement. The theorems show nothing of the compiler beyond their
   statements. The head of SimplifyApplyContInlineAtCallsSpec.v lists
   the premises and what may not hold of the compiler, as far as it
   is known.

   WHERE THE TEXT IS FROM. The proof of [inline_at_calls] follows the
   proof of the lemma [inline_core] (SimplifyApplyContInlineProofs.v):
   its opening and the readings of its calls, put in the form of the
   states; its end, after the map, is the end of that proof, line for
   line. [ia_simple_var_reads] and [ia_sn_create_reads] take the two
   fields of the group [inline_terms]
   (SimplifyExprInlineContractsSpec.v) that that proof takes at the
   same calls ([simple_var], [sn_create_simple]). The proof of
   [rebuild_ac_dropped_inlined_at_calls] follows the proof of the
   lemma [rebuild_ac_dropped_inlined_acc]
   (SimplifyApplyContUpCorrectProofs.v): its opening and the readings
   of its calls, put in the form of the states; the reading of
   [UE.find_continuation], the rebuilding of the term answered and the
   end, from [UA.add_free_names], are lines of that proof, with other
   names for some of its variables and with [names_union] spelled
   with the name of its file. Of SimplifyApplyContCorrectProofs.v:
   [ia_stays_laws] repeats [ac_Lr]; the lemmas [ia_keeps_...] have
   the form of the lemmas [k_ac_args] to [k_simplified_apply_cont];
   [ia_held_normal] has that of [h_apply_cont_expr]; and
   [ia_held_eb_apply_cont] and [ia_held_inlinable] that of
   [h_apply_cont_of_descr]. Of files that this file does not load:
   [ia_wp_runs_as] is [wp_runs] (SimplifyLetRebuildProofs.v) with a
   claim [E] of the exceptions in the place of [any_exn];
   [ia_wp_assert] has the statement of [wp_bind_assert]
   (SimplifyWalkStepsLemmas.v); the tactic [ia_held_cons] has the
   form of [held_uncons] (SimplifyLetRebuildProofs.v), and keeps the
   two parts. [ia_wp_step3] has the form of [wp_step2]
   (SimplifyStatesProofs.v), whose tactics the walks use.
   [ia_map2_text_walk] follows the text of [list_map2_text]
   (SimplifyListMap2TextSpec.v). No function of the compiler is
   transcribed in this file. *)

From Stdlib Require Import ZArith List Setoid Bool Lia.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaValueSpec FlambdaSemanticsSpec FlambdaSemanticsLawsProofs
  FlambdaExitWorldSpec FlambdaBindersSpec FlambdaMapSpec FlambdaNominalSpec
  FlambdaUnusedParamsSpec.
From OxCamlFlambda2 Require FlambdaApplySpec.
From OxCamlFlambda2Types Require Import FlambdaTypingEnv FlambdaTypingEnvSpec
  FlambdaTypingEnvRefinementSpec FlambdaTypingEnvRefinementProofs.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Simplify_apply_cont_expr SimplifyPort.Expr_builder.
Require SimplifyPort.env.Downwards_acc SimplifyPort.env.Upwards_acc
  SimplifyPort.env.Upwards_env.
From SimplifyPort.decl Require Apply_cont_expr Apply_cont_rewrite
  Apply_cont_rewrite_id Bound_parameter Bound_parameters Bound_pattern
  Bound_var Continuation Continuation_callsite_map Continuation_in_env
  Cost_metrics Expr_builder Flambda Flambda_debug_uid List ListLabels
  Name_mode Name_occurrences Option Rebuilt_expr Simple Simplified_named
  Simplify_common Target_system Trap_action Upwards_acc Upwards_env
  Variable_.
From SimplifyPortAgainstModel Require Import FlambdaPortIntArithInvalidSpec
  FlambdaPortIntArithInvalidProofs SimplifyContractsSpec SimplifyTactics
  SimplifyExprReadingsSpec SimplifyExprContractsSpec
  SimplifyExprUpReadingsSpec SimplifyExprUpContractsSpec
  SimplifyExprInlineReadingsSpec SimplifyExprInlineContractsSpec
  SimplifyExprRewriteReadingsSpec SimplifyExprRewriteContractsSpec
  FlambdaModelParamsDroppedSpec FlambdaPortIntArithOtherSideResultSpec
  FlambdaModelExitsSpec FlambdaModelExitsProofs SimplifyApplyContProofs
  SimplifyApplyContInlineProofs SimplifyApplyContUpSpec
  SimplifyApplyContUpProofs SimplifyExprUpRelationSpec
  SimplifyExprUpRelationProofs SimplifyMachineSpec SimplifyCodesSpec
  SimplifyCodesDecl SimplifyStatesSpec SimplifyStatesProofs
  SimplifyMachineReadingsSpec SimplifyReachedSpec SimplifyReachedProofs
  SimplifyHeldLawsSpec SimplifyHeldLawsProofs SimplifyDeclCallsSpec
  SimplifyTextCallsSpec SimplifyListTactics SimplifySimpleEqualCallsPortSpec
  SimplifySimpleEqualCallsPortProofs SimplifyApplyContDropProofs
  SimplifyListMap2TextSpec SimplifyApplyContInlineAtCallsSpec.
Import ListNotations.

(* ======================================================================== *)
(* 1. From the claim                                                        *)
(* ======================================================================== *)

Theorem simple_equal_is_equality_gives_inlined_use_own_calls : simple_equal_is_equality_gives_inlined_use_own_calls_statement.
Proof.
  intros R SE St Rs X I HR uacc t bp re fno cm s0 _ _ _.
  generalize (snd (fst (ac_parts X t))) as args.
  generalize (map (bp_var I) (bps_list I bp)) as vs.
  intros vs. revert s0.
  induction vs as [ | v vs IH]; intros s0 args;
    destruct args as [ | arg args]; cbn [own_arguments_calls];
    try exact Logic.I.
  split;
    [exact (simple_equal_is_equality_gives_own_calls R SE St Rs HR arg v s0)
    | ].
  intros n s Hok Hst Hheld. unfold wp, ends.
  destruct (Port_monad.run (SimplifyPort.decl.Simple.var v) n s)
    as [t1 s1 | e s1 | ]; [ | exact Logic.I | exact Logic.I].
  intros n' s' Hok' Hst' Hh'. unfold wp, ends.
  destruct (Port_monad.run (SimplifyPort.decl.Simple.equal arg t1) n' s')
    as [b s2 | e s2 | ]; [ | exact Logic.I | exact Logic.I].
  exact (IH s2 args).
Qed.

(* ======================================================================== *)
(* 2. The calls of the walk keep the states of record                       *)
(* ======================================================================== *)

Lemma ia_stays_laws (starts : run_start -> Prop) :
  stays_laws (record_states starts).
Proof.
  exact
    (reached_stays_laws list_of_record (simplify_start starts)
       (simplify_seed starts)).
Qed.

Lemma ia_keeps_to_list (starts : run_start -> Prop)
    (bp : SimplifyPort.decl.Bound_parameters.t) :
  call_keeps (record_states starts) bp
    (SimplifyPort.decl.Bound_parameters.to_list bp).
Proof.
  keeps_by (mk_call _ _ (fun p => SimplifyPort.decl.Bound_parameters.to_list p))
    bp using (in_list calls_Bound_parameters).
Qed.

Lemma ia_keeps_trap_action (starts : run_start -> Prop)
    (t : SimplifyPort.decl.Flambda.Apply_cont.t) :
  call_keeps (record_states starts) t
    (SimplifyPort.decl.Flambda.Apply_cont.trap_action t).
Proof.
  keeps_by
    (mk_call _ _ (fun p => SimplifyPort.decl.Flambda.Apply_cont.trap_action p))
    t using (in_list calls_Flambda).
Qed.

Lemma ia_keeps_is_none (starts : run_start -> Prop)
    (o : option SimplifyPort.decl.Trap_action.t) :
  call_keeps (record_states starts) o
    (@SimplifyPort.decl.Option.is_none SimplifyPort.decl.Trap_action.t o).
Proof.
  keeps_by
    (mk_call _ _
       (fun p =>
          @SimplifyPort.decl.Option.is_none SimplifyPort.decl.Trap_action.t p))
    o using (in_list calls_Option).
Qed.

Lemma ia_keeps_args (starts : run_start -> Prop)
    (t : SimplifyPort.decl.Flambda.Apply_cont.t) :
  call_keeps (record_states starts) t
    (SimplifyPort.decl.Flambda.Apply_cont.args t).
Proof.
  keeps_by (mk_call _ _ (fun p => SimplifyPort.decl.Flambda.Apply_cont.args p))
    t using (in_list calls_Flambda).
Qed.

Lemma ia_keeps_compare_lengths (starts : run_start -> Prop)
    (l1 : list SimplifyPort.decl.Bound_parameter.t)
    (l2 : list SimplifyPort.decl.Simple.t) :
  call_keeps (record_states starts) (l1, l2)
    (SimplifyPort.decl.List.compare_lengths l1 l2).
Proof.
  keeps_by
    (mk_call _ _
       (fun p =>
          @SimplifyPort.decl.List.compare_lengths
            SimplifyPort.decl.Bound_parameter.t SimplifyPort.decl.Simple.t
            (F p) (S p)))
    (l1, l2) using (in_list calls_List).
Qed.

Lemma ia_keeps_var_and_uid (starts : run_start -> Prop)
    (p0 : SimplifyPort.decl.Bound_parameter.t) :
  call_keeps (record_states starts) p0
    (SimplifyPort.decl.Bound_parameter.var_and_uid p0).
Proof.
  keeps_by
    (mk_call _ _ (fun p => SimplifyPort.decl.Bound_parameter.var_and_uid p))
    p0 using (in_list calls_Bound_parameter).
Qed.

Lemma ia_keeps_create_simple (starts : run_start -> Prop)
    (a : SimplifyPort.decl.Simple.t) :
  call_keeps (record_states starts) a
    (SimplifyPort.decl.Flambda.Named.create_simple a).
Proof.
  keeps_by
    (mk_call _ _ (fun p => SimplifyPort.decl.Flambda.Named.create_simple p))
    a using (in_list calls_Flambda).
Qed.

Lemma ia_keeps_var (starts : run_start -> Prop)
    (v : SimplifyPort.decl.Variable_.t) :
  call_keeps (record_states starts) v (SimplifyPort.decl.Simple.var v).
Proof.
  keeps_by (mk_call _ _ (fun p => SimplifyPort.decl.Simple.var p)) v
    using (in_list calls_Simple).
Qed.

Lemma ia_keeps_equal (starts : run_start -> Prop)
    (a b : SimplifyPort.decl.Simple.t) :
  call_keeps (record_states starts) (a, b) (SimplifyPort.decl.Simple.equal a b).
Proof.
  keeps_by (mk_call _ _ (fun p => SimplifyPort.decl.Simple.equal (F p) (S p)))
    (a, b) using (in_list calls_Simple).
Qed.

Lemma ia_keeps_bound_var (starts : run_start -> Prop)
    (v : SimplifyPort.decl.Variable_.t)
    (uid : SimplifyPort.decl.Flambda_debug_uid.t)
    (m : SimplifyPort.decl.Name_mode.t) :
  call_keeps (record_states starts) (v, uid, m)
    (SimplifyPort.decl.Bound_var.create v uid m).
Proof.
  keeps_by
    (mk_call _ _
       (fun p => SimplifyPort.decl.Bound_var.create (F (F p)) (S (F p)) (S p)))
    (v, uid, m) using (in_list calls_Bound_var).
Qed.

Lemma ia_keeps_singleton (starts : run_start -> Prop)
    (bv : SimplifyPort.decl.Bound_var.t) :
  call_keeps (record_states starts) bv
    (SimplifyPort.decl.Bound_pattern.singleton bv).
Proof.
  keeps_by (mk_call _ _ (fun p => SimplifyPort.decl.Bound_pattern.singleton p))
    bv using (in_list calls_Bound_pattern).
Qed.

Lemma ia_keeps_uenv (starts : run_start -> Prop)
    (uacc : SimplifyPort.decl.Upwards_acc.t) :
  call_keeps (record_states starts) uacc
    (SimplifyPort.decl.Upwards_acc.uenv uacc).
Proof.
  keeps_by (mk_call _ _ (fun p => SimplifyPort.decl.Upwards_acc.uenv p)) uacc
    using (in_list calls_Upwards_acc).
Qed.

Lemma ia_keeps_machine_width (starts : run_start -> Prop)
    (ue : SimplifyPort.decl.Upwards_env.t) :
  call_keeps (record_states starts) ue
    (SimplifyPort.decl.Upwards_env.machine_width ue).
Proof.
  keeps_by
    (mk_call _ _ (fun p => SimplifyPort.decl.Upwards_env.machine_width p)) ue
    using (in_list calls_Upwards_env).
Qed.

Lemma ia_keeps_sn_create (starts : run_start -> Prop)
    (mw : SimplifyPort.decl.Target_system.Machine_width.t)
    (nm : SimplifyPort.decl.Flambda.Import_.Named.t) :
  call_keeps (record_states starts) (mw, nm)
    (SimplifyPort.decl.Simplified_named.create mw nm).
Proof.
  keeps_by
    (mk_call _ _
       (fun p => SimplifyPort.decl.Simplified_named.create (F p) (S p)))
    (mw, nm) using (in_list calls_Simplified_named).
Qed.

Lemma ia_held_normal (starts : run_start -> Prop) (s : ocaml_state) :
  ok (record_states starts) s ->
  held (record_states starts) s SimplifyPort.decl.Name_mode.normal.
Proof.
  intro Hok.
  exact
    (held_of_constant list_of_record (simplify_start starts)
       (simplify_seed starts) (dcode_of SimplifyPort.decl.Name_mode.t)
       SimplifyPort.decl.Name_mode.normal s
       ltac:(in_values values_Name_mode) Hok).
Qed.

(* A step that runs as another. *)
Lemma ia_wp_runs_as {A : Type} (m m' : M A) (Q : A -> ocaml_state -> Prop)
    (E : exn -> ocaml_state -> Prop) (n : nat) (s : ocaml_state) :
  run m n s = run m' n s -> wp m' Q E n s -> wp m Q E n s.
Proof. unfold wp. intros H. rewrite H. exact (fun x => x). Qed.

(* [assert_] of a value, then the rest: the rest where the value is
   [true]. *)
Lemma ia_wp_assert {B : Type} (b : bool) (k : unit -> M B)
    (Q : B -> ocaml_state -> Prop) (n : nat) (s : ocaml_state) :
  (b = true -> wp (k tt) Q any_exn n s) ->
  wp (bind (assert_ b) k) Q any_exn n s.
Proof.
  intro H. destruct b.
  - apply wp_bind. apply wp_ret. exact (H eq_refl).
  - apply wp_bind. exact I.
Qed.

(* ======================================================================== *)
(* 3. The text of [map2], walked                                            *)
(* ======================================================================== *)

(* THE WALK OF THE TEXT OF [map2], two pairs at a time: [N] is what is
   asked of the pairs that are left, from an anchor; [HL] is what the
   state holds for them; the step runs the function given on the pair
   in front. *)
Lemma ia_map2_text_walk {A B C : Type} (St : states) (L : stays_laws St)
    (f : A -> B -> M C) (P : A -> B -> C -> Prop)
    (N : list A -> list B -> ocaml_state -> Prop)
    (HL : ocaml_state -> list A -> list B -> Prop) :
  (forall (a : A) (b : B) (l1 : list A) (l2 : list B) (s s' : ocaml_state),
     HL s (a :: l1) (b :: l2) -> grows St s s' -> HL s' l1 l2) ->
  (forall (a : A) (b : B) (l1 : list A) (l2 : list B) (sa s : ocaml_state)
     (n : nat),
     ok St s -> stays St sa s -> HL s (a :: l1) (b :: l2) ->
     N (a :: l1) (b :: l2) sa ->
     wp (f a b)
       (fun c s' =>
          P a b c /\ ok St s' /\ grows St s s'
          /\ exists sb : ocaml_state, stays St sb s' /\ N l1 l2 sb)
       any_exn n s) ->
  forall (k : nat) (l1 : list A) (l2 : list B),
    length l1 <= k -> length l1 = length l2 ->
    forall (sa s : ocaml_state) (n : nat),
      ok St s -> stays St sa s -> HL s l1 l2 -> N l1 l2 sa ->
      wp (list_map2_text f l1 l2) (fun cs _ => triples_ok P l1 l2 cs)
        any_exn n s.
Proof.
  intros Hmono Hstep. induction k as [ | k IH]; intros l1 l2 Hk Hlen sa s n
    Hok Hst Hh Hn.
  - destruct l1; [ | cbn in Hk; inversion Hk].
    destruct l2; [ | discriminate Hlen].
    cbn [list_map2_text]. apply wp_ret. exact Logic.I.
  - destruct l1 as [ | a1 [ | a2 l1]]; destruct l2 as [ | b1 [ | b2 l2]];
      try discriminate Hlen.
    + cbn [list_map2_text]. apply wp_ret. exact Logic.I.
    + cbn [list_map2_text]. apply wp_bind.
      eapply wp_weaken;
        [exact (Hstep a1 b1 [] [] sa s n Hok Hst Hh Hn) |
        | intros; exact Logic.I].
      intros c s' (HP & _). apply wp_ret. cbn [triples_ok].
      split; [exact HP | exact Logic.I].
    + cbn [list_map2_text]. apply wp_bind.
      eapply wp_weaken;
        [exact (Hstep a1 b1 (a2 :: l1) (b2 :: l2) sa s n Hok Hst Hh Hn) |
        | intros; exact Logic.I].
      intros c1 s1 (HP1 & Hok1 & Hg1 & sb1 & Hst1 & Hn1).
      pose proof (Hmono a1 b1 _ _ s s1 Hh Hg1) as Hh1.
      apply wp_bind.
      eapply wp_weaken;
        [exact (Hstep a2 b2 l1 l2 sb1 s1 n Hok1 Hst1 Hh1 Hn1) |
        | intros; exact Logic.I].
      intros c2 s2 (HP2 & Hok2 & Hg2 & sb2 & Hst2 & Hn2).
      pose proof (Hmono a2 b2 _ _ s1 s2 Hh1 Hg2) as Hh2.
      assert (Hk' : length l1 <= k) by (cbn in Hk; lia).
      assert (Hlen' : length l1 = length l2) by (cbn in Hlen; lia).
      apply wp_bind.
      eapply wp_weaken;
        [exact (IH l1 l2 Hk' Hlen' sb2 s2 n Hok2 Hst2 Hh2 Hn2) |
        | intros; exact Logic.I].
      intros cs s3 Hcs. apply wp_ret. cbn [triples_ok].
      split; [exact HP1 | split; [exact HP2 | exact Hcs]].
Qed.

(* ======================================================================== *)
(* 4. The step of the map of the text on one pair, and the walk             *)
(* ======================================================================== *)

(* [Simple.var], where it returns: the answer reads as the variable
   where the variable given reads. *)
Lemma ia_simple_var_reads (R : readings) (X : expr_readings)
    (U : up_readings) (I : inline_readings) (IM : inline_terms R X U I)
    (v : SimplifyPort.decl.Variable_.t) :
  if_returns (SimplifyPort.decl.Simple.var v)
    (fun t1 =>
       forall x : variable, var_of I v = Some x -> simple_reads R t1 (Var x)).
Proof.
  destruct (var_of I v) as [x | ] eqn:Ex.
  - eapply if_returns_weaken; [exact (simple_var R X U I IM v x Ex) | ].
    intros t1 H x' Ex'. injection Ex' as <-. exact H.
  - apply if_returns_any. intros t1 x' Ex'. discriminate Ex'.
Qed.

(* [Simplified_named.create] of a simple, where it returns: the two
   facts of the answer where the simple reads. *)
Lemma ia_sn_create_reads (R : readings) (X : expr_readings)
    (U : up_readings) (I : inline_readings) (IM : inline_terms R X U I)
    (mw : SimplifyPort.decl.Target_system.Machine_width.t)
    (arg : SimplifyPort.decl.Simple.t) :
  if_returns
    (SimplifyPort.decl.Simplified_named.create mw
       (SimplifyPort.decl.Flambda.Simple arg))
    (fun sn =>
       forall a : simple,
         simple_reads R arg a ->
         SimplifyPort.decl.Simplified_named.named sn
         = SimplifyPort.decl.Simplified_named.Simple arg
         /\ names_read U (SimplifyPort.decl.Simplified_named.free_names sn)
              (free_variables_of_simple a)).
Proof.
  destruct (simple_of R arg) as [a | ] eqn:Ea.
  - eapply if_returns_weaken;
      [exact (sn_create_simple R X U I IM mw arg a Ea) | ].
    intros sn H a' Ea'. unfold simple_reads in Ea'. rewrite Ea in Ea'.
    injection Ea' as <-. exact H.
  - apply if_returns_any. intros sn a' Ea'. unfold simple_reads in Ea'.
    rewrite Ea in Ea'. discriminate Ea'.
Qed.

(* ONE STEP WITH THREE FACTS of what the call returns. *)
Lemma ia_wp_step3 (St : states) {Y A B : Type} {CY : dcoded Y}
    {CA : dcoded A} (y : Y) (m : M A) (k : A -> M B)
    (R1 R2 R3 : A -> ocaml_state -> Prop) (Q : B -> ocaml_state -> Prop)
    (n : nat) (s : ocaml_state) :
  call_keeps St y m -> ok St s -> held St s y ->
  wp m R1 any_exn n s -> wp m R2 any_exn n s -> wp m R3 any_exn n s ->
  (forall (a : A) (s' : ocaml_state),
     R1 a s' -> R2 a s' -> R3 a s' -> ok St s' -> held St s' a ->
     grows St s s' -> stays St s s' -> wp (k a) Q any_exn n s') ->
  wp (bind m k) Q any_exn n s.
Proof.
  intros Hk Hok Hy H1 H2 H3 Hrest.
  apply (wp_step2 St y m k (fun a s' => R1 a s' /\ R2 a s') R3 Q n s Hk Hok
           Hy (wp_and m R1 R2 n s H1 H2) H3).
  intros a s' [Ha1 Ha2] Ha3. exact (Hrest a s' Ha1 Ha2 Ha3).
Qed.

(* What a state holds of a list with an element in front: of the element
   and of the rest. *)
Ltac ia_held_cons H :=
  match type of H with
  | held ?St ?s (?a :: ?l) =>
      let ta := type of a in let ca := decl_code ta in
      apply (proj1 (held_cons_at St ca s a l)) in H; destruct H
  end.

(* ======================================================================== *)
(* 5. The inlining, walked                                                  *)
(* ======================================================================== *)

Theorem inline_at_calls : inline_at_calls_statement.
Proof.
  intros starts R X U I A T TM IT IM CS MT uacc bp re fno cm t k3 args3
    params handler' args_m n s Hok Hheld Hnest Ht Hargs Hpar Hre Hfno Hreb.
  pose proof (ia_stays_laws starts) as L.
  held_split L.
  unfold
    SimplifyPort.Simplify_apply_cont_expr.inline_linearly_used_continuation.
  walk L (ia_keeps_to_list starts bp)
    with (rat_ret _ _ _ (bps_to_list R X U I IM bp)) as ps s1 Hps.
  subst ps. unfold seq. cbv beta.
  walk L (ia_keeps_trap_action starts t) as tr0 s2. cbv beta.
  walk L (ia_keeps_is_none starts tr0) as u0 s3. cbv beta.
  walk_assoc. apply ia_wp_assert. intros _. cbv beta.
  walk L (ia_keeps_args starts t)
    with (rat_ret _ _ _ (ac_get_args X A t)) as a3 s4 Ha3.
  rewrite Ht in Ha3. cbn in Ha3. subst a3. cbv beta.
  walk L (ia_keeps_compare_lengths starts (bps_list I bp) args3)
    with (list_compare_lengths R X U I IM _ _ (bps_list I bp) args3)
    as c s5 Hc.
  cbv beta.
  destruct (c <>? 0%Z) eqn:Ec.
  { match goal with
    | |- wp ?m (fun a _ => @?Q a) any_exn ?n ?s =>
        enough (Hir : if_returns m Q) by exact (Hir n s)
    end.
    apply (if_returns_bind _ _ (fun _ => False)); [ | intros _ []].
    m_any t2. m_any t3. apply if_returns_never. intros n0 s0 a0 s0'.
    apply fatal_errorf_args_never_returns. }
  assert (Hlen : length (bps_list I bp) = length args3).
  { apply Hc. unfold int_neq in Ec. apply negb_false_iff, Z.eqb_eq in Ec.
    exact Ec. }
  apply wp_bind. apply wp_ret. cbv beta.
  apply wp_bind.
  eapply wp_weaken;
    [ eapply ia_wp_runs_as; [apply MT | ] | | intros; exact Logic.I ].
  { refine
      (ia_map2_text_walk (record_states starts) L _ (binding_of R U I)
         (fun (l1 : list SimplifyPort.decl.Bound_parameter.t)
              (l2 : list SimplifyPort.decl.Simple.t) (sx : ocaml_state) =>
            own_arguments_calls (record_states starts) (fun _ => R)
              (map (bp_var I) l1) l2 sx)
         (fun (sx : ocaml_state)
              (l1 : list SimplifyPort.decl.Bound_parameter.t)
              (l2 : list SimplifyPort.decl.Simple.t) =>
            held (record_states starts) sx l1
            /\ held (record_states starts) sx l2
            /\ held (record_states starts) sx uacc)
         _ _ (length (bps_list I bp)) (bps_list I bp) args3 (le_n _) Hlen
         s s5 n _ _ _ Hnest).
    - clear - L. intros a0 b0 l1 l2 sx sx' (H1 & H2 & H3) Hg.
      ia_held_cons H1. ia_held_cons H2. (split; [ | split]); held_solve L.
    - clear - L IM CS.
      intros p arg l1 l2 sa sx n' Hokx Hstx (Hh1 & Hh2 & Hh3) Hn.
      cbn [map own_arguments_calls] in Hn. destruct Hn as [Hn1 Hn2].
      ia_held_cons Hh1. ia_held_cons Hh2. cbv beta.
      walk L (ia_keeps_var_and_uid starts p)
        with (bp_var_and_uid R X U I IM p) as pr s1' Hv.
      destruct pr as [v uid]. held_split L. cbn in Hv. subst v.
      cbv beta iota.
      walk L (ia_keeps_create_simple starts arg) with (CS arg)
        as nmd s2' Hnmd.
      subst nmd. cbv beta. walk_assoc.
      eapply (ia_wp_step3 _ _ _ _ _ _ _ _ _ _
                (ia_keeps_var starts (bp_var I p)));
        [ walk_side L | walk_side L | eapply Hn1; walk_side L
        | eapply Hn2; walk_side L
        | eapply (ia_simple_var_reads R X U I IM (bp_var I p)) | ].
      intros t1 s3' Hq1 Hq2 Hq3 ? ? ? ?. cbv beta in Hq1, Hq2, Hq3.
      walk2 L (ia_keeps_equal starts arg t1)
        with (simple_equal_var_gives_own _ _ _ _ _ Hq1) and Hq2
        as e s4' He Hn'.
      destruct e.
      + apply wp_ret.
        split; [ | split; [assumption | split; [grows_chain | ]]].
        * unfold binding_of.
          destruct (var_of I (bp_var I p)) as [x | ] eqn:Ex;
            [ | exact Logic.I].
          destruct (simple_of R arg) as [a | ] eqn:Ea; [ | exact Logic.I].
          unfold binding_ok. rewrite <- (He a x Ea (Hq3 x eq_refl)).
          reflexivity.
        * exists s4'. split; [stays_chain L | exact Hn'].
      + match goal with
        | Hk : ok (record_states starts) s4' |- _ =>
            pose proof (ia_held_normal starts s4' Hk) as Hnorm
        end.
        walk L (ia_keeps_bound_var starts (bp_var I p) uid
                  SimplifyPort.decl.Name_mode.normal)
          with (bound_var_create R X U I IM (bp_var I p) uid
                  SimplifyPort.decl.Name_mode.normal) as bv s5' Hbv.
        destruct Hbv as [Hbv1 Hbv2]. cbv beta.
        walk L (ia_keeps_singleton starts bv)
          with (bound_pattern_singleton R X U I IM bv) as pt s6' Hpt.
        subst pt. cbv beta.
        walk L (ia_keeps_uenv starts uacc) as ue s7'. cbv beta.
        walk L (ia_keeps_machine_width starts ue) as mw s8'. cbv beta.
        walk L (ia_keeps_sn_create starts mw
                  (SimplifyPort.decl.Flambda.Simple arg))
          with (ia_sn_create_reads R X U I IM mw arg) as sn s9' Hsn.
        apply wp_ret.
        split; [ | split; [assumption | split; [grows_chain | ]]].
        * unfold binding_of.
          destruct (var_of I (bp_var I p)) as [x | ] eqn:Ex;
            [ | exact Logic.I].
          destruct (simple_of R arg) as [a | ] eqn:Ea; [ | exact Logic.I].
          unfold binding_ok. rewrite <- (He a x Ea (Hq3 x eq_refl)).
          destruct (Hsn a Ea) as [Hsn1 Hsn2].
          exists bv, sn. auto.
        * exists s4'. split; [stays_chain L | exact Hn'].
    - assumption.
    - stays_chain L.
    - (split; [ | split]); held_solve L. }
  intros bs s6 Hbs. cbv beta in Hbs.
  match goal with
  | |- wp ?m (fun a _ => @?Q a) any_exn ?n ?s =>
      enough (Hir : if_returns m Q) by exact (Hir n s)
  end.
  assert (Hent : entries_ok R U I (bps_list I bp) args3 params args_m bs)
    by exact (entries_of R U I _ _ _ _ _ Hbs Hpar Hargs).
  set (c0 := SimplifyPort.env.Upwards_acc.creation_dacc (ua_text X uacc)).
  repeat m_assoc.
  eapply if_returns_bind.
  { refine (rat_if_returns _ _ _
              (fun t' =>
                 SimplifyPort.env.Upwards_acc.name_occurrences t' = fno
                 /\ SimplifyPort.env.Upwards_acc.creation_dacc t' = c0)
              (text_ua_with_name_occurrences X IT uacc fno) _).
    unfold SimplifyPort.env.Upwards_acc.with_name_occurrences.
    eapply if_returns_bind; [exact (phys_equal_names R X U I IM _ _) | ].
    intros e He. destruct e; m_ret.
    - split; [symmetry; apply He; reflexivity | reflexivity].
    - cbn. split; reflexivity. }
  intros u1 (Hn1 & Hc1).
  eapply if_returns_bind.
  { refine (rat_if_returns _ _ _
              (fun t' =>
                 SimplifyPort.env.Upwards_acc.name_occurrences t' = fno
                 /\ SimplifyPort.env.Upwards_acc.creation_dacc t' = c0)
              (text_ua_with_cost_metrics X IT cm u1) _).
    unfold SimplifyPort.env.Upwards_acc.with_cost_metrics.
    m_ret. cbn. split; assumption. }
  intros u2 (Hn2 & Hc2).
  set (m := own_mask params args_m).
  set (e0 := FlambdaApplySpec.let_params (keep m params)
               (keep m (params_kinds I bp)) (keep m args_m) handler').
  eapply if_returns_bind.
  { refine (rat_if_returns _ _ _ (lets_inv X U I c0 e0)
              (text_eb_make_new_let_bindings X IT u2 bs re) _).
    unfold SimplifyPort.Expr_builder.make_new_let_bindings. cbv zeta.
    eapply if_returns_bind;
      [exact (rat_ret _ _ _ (list_rev R X U I IM _ bs)) | ].
    intros l Hl. cbv beta in Hl. subst l.
    refine (rat_if_returns _ _ _ (lets_inv X U I c0 e0)
              (listlabels_fold_left R X U I IM _ _ _ _ _) _).
    refine (fold_lets R X U I _ c0 _ _ (bps_list I bp) args3 params args_m bs
              Hent handler' (re, u2) _).
    - intros [r0 u0'] s0. cbv beta. m_pure. m_ret. reflexivity.
    - intros h0 [r0 u0'] bv sn s0 a0 x0 Hinv Hx0 Hm0 Hn0 Hnr0 Hs0.
      cbv beta. m_pure.
      destruct sn as [nd cmd fnd]. cbn in Hn0, Hnr0. subst nd.
      m_pure.
      eapply if_returns_bind; [exact (sn_to_named_simple R X U I IM s0) | ].
      intros n0 ->.
      eapply if_returns_bind;
        [exact (create_let_step R X U I TM IT IM c0 h0 r0 u0' bv s0 fnd cmd
                  a0 x0 Hinv Hx0 Hm0 Hnr0 Hs0) | ].
      intros [r1 u1'] Hr1. m_ret. exact Hr1.
    - unfold lets_inv. cbn [fst snd].
      split; [exact Hre | split; [rewrite Hn2; exact Hfno | split]].
      + exact Hc2.
      + apply (uacc_rebuilds_same X I uacc u2); [ | exact Hreb].
        rewrite Hc2. reflexivity. }
  intros [e u3] He3. cbv beta iota.
  destruct He3 as (He3 & Hn3 & _ & _). cbn [fst snd] in He3, Hn3.
  eapply if_returns_bind;
    [exact (rat_ret _ _ _ (text_ua_name_occurrences X IT u3)) | ].
  intros no Hno. cbv beta in Hno. subst no.
  m_any cm3. m_ret.
  split; [ | split; [exact He3 | exact Hn3]].
  unfold params_read in Hpar.
  rewrite <- (Forall2_length Hpar), Hlen. exact (Forall2_length Hargs).
Qed.

(* ======================================================================== *)
(* 6. The calls of [rebuild_apply_cont] before the inlining keep            *)
(* ======================================================================== *)

Lemma ia_keeps_ac_continuation (starts : run_start -> Prop)
    (t : SimplifyPort.decl.Flambda.Apply_cont.t) :
  call_keeps (record_states starts) t
    (SimplifyPort.decl.Flambda.Apply_cont.continuation t).
Proof.
  keeps_by
    (mk_call _ _ (fun p => SimplifyPort.decl.Flambda.Apply_cont.continuation p))
    t using (in_list calls_Flambda).
Qed.

Lemma ia_keeps_specialization_map (starts : run_start -> Prop)
    (uacc : SimplifyPort.decl.Upwards_acc.t) :
  call_keeps (record_states starts) uacc
    (SimplifyPort.decl.Upwards_acc.specialization_map uacc).
Proof.
  keeps_by
    (mk_call _ _ (fun p => SimplifyPort.decl.Upwards_acc.specialization_map p))
    uacc using (in_list calls_Upwards_acc).
Qed.

Lemma ia_keeps_callsite_find (starts : run_start -> Prop)
    (k : SimplifyPort.decl.Continuation.t)
    (id : SimplifyPort.decl.Apply_cont_rewrite_id.t)
    (m : SimplifyPort.decl.Continuation_callsite_map.t
           SimplifyPort.decl.Continuation.t) :
  call_keeps (record_states starts) (k, id, m)
    (@SimplifyPort.decl.Continuation_callsite_map.find
       SimplifyPort.decl.Continuation.t k id m).
Proof.
  keeps_by
    (mk_call _ _
       (fun p =>
          @SimplifyPort.decl.Continuation_callsite_map.find
            SimplifyPort.decl.Continuation.t (F (F p)) (S (F p)) (S p)))
    (k, id, m) using (in_list calls_Continuation_callsite_map).
Qed.

Lemma ia_keeps_is_cold (starts : run_start -> Prop)
    (ue : SimplifyPort.decl.Upwards_env.t)
    (k : SimplifyPort.decl.Continuation.t) :
  call_keeps (record_states starts) (ue, k)
    (SimplifyPort.decl.Upwards_env.is_cold_continuation ue k).
Proof.
  keeps_by
    (mk_call _ _
       (fun p =>
          SimplifyPort.decl.Upwards_env.is_cold_continuation (F p) (S p)))
    (ue, k) using (in_list calls_Upwards_env).
Qed.

Lemma ia_keeps_update_args (starts : run_start -> Prop)
    (t : SimplifyPort.decl.Flambda.Apply_cont.t)
    (args : list SimplifyPort.decl.Simple.t) :
  call_keeps (record_states starts) (t, args)
    (SimplifyPort.decl.Flambda.Apply_cont.update_args t args).
Proof.
  keeps_by
    (mk_call _ _
       (fun p => SimplifyPort.decl.Flambda.Apply_cont.update_args (F p) (S p)))
    (t, args) using (in_list calls_Flambda).
Qed.

Lemma ia_keeps_find_rewrite (starts : run_start -> Prop)
    (ue : SimplifyPort.decl.Upwards_env.t)
    (k : SimplifyPort.decl.Continuation.t) :
  call_keeps (record_states starts) (ue, k)
    (SimplifyPort.decl.Upwards_env.find_apply_cont_rewrite ue k).
Proof.
  keeps_by
    (mk_call _ _
       (fun p =>
          SimplifyPort.decl.Upwards_env.find_apply_cont_rewrite (F p) (S p)))
    (ue, k) using (in_list calls_Upwards_env).
Qed.

Lemma ia_keeps_clear_demoted (starts : run_start -> Prop)
    (uacc : SimplifyPort.decl.Upwards_acc.t)
    (t : SimplifyPort.decl.Flambda.Apply_cont.t) :
  call_keeps (record_states starts) (uacc, t)
    (SimplifyPort.decl.Simplify_common
       .clear_demoted_trap_action_and_patch_unused_exn_bucket uacc t).
Proof.
  keeps_by
    (mk_call _ _
       (fun p =>
          SimplifyPort.decl.Simplify_common
            .clear_demoted_trap_action_and_patch_unused_exn_bucket (F p)
            (S p)))
    (uacc, t) using (in_list calls_Simplify_common).
Qed.

Lemma ia_keeps_rewrite_apply_cont (starts : run_start -> Prop)
    (uacc : SimplifyPort.decl.Upwards_acc.t)
    (rw : SimplifyPort.decl.Apply_cont_rewrite.t)
    (id : SimplifyPort.decl.Apply_cont_rewrite_id.t)
    (t : SimplifyPort.decl.Flambda.Apply_cont.t) :
  call_keeps (record_states starts) (uacc, rw, id, t)
    (SimplifyPort.decl.Expr_builder.rewrite_apply_cont uacc rw id t).
Proof.
  keeps_by
    (mk_call _ _
       (fun p =>
          SimplifyPort.decl.Expr_builder.rewrite_apply_cont (F (F (F p)))
            (S (F (F p))) (S (F p)) (S p)))
    (uacc, rw, id, t) using (in_list calls_Expr_builder).
Qed.

Lemma ia_keeps_find_continuation (starts : run_start -> Prop)
    (ue : SimplifyPort.decl.Upwards_env.t)
    (k : SimplifyPort.decl.Continuation.t) :
  call_keeps (record_states starts) (ue, k)
    (SimplifyPort.decl.Upwards_env.find_continuation ue k).
Proof.
  keeps_by
    (mk_call _ _
       (fun p => SimplifyPort.decl.Upwards_env.find_continuation (F p) (S p)))
    (ue, k) using (in_list calls_Upwards_env).
Qed.

Lemma ia_keeps_mark_as_cold (starts : run_start -> Prop)
    (re : SimplifyPort.decl.Rebuilt_expr.t) :
  call_keeps (record_states starts) re
    (SimplifyPort.decl.Rebuilt_expr.mark_as_cold re).
Proof.
  keeps_by
    (mk_call _ _ (fun p => SimplifyPort.decl.Rebuilt_expr.mark_as_cold p)) re
    using (in_list calls_Rebuilt_expr).
Qed.

(* What a state holds of the [Apply_cont] that a rewrite answered, and
   of the parts of an entry that is linearly used and inlinable. *)
Lemma ia_held_eb_apply_cont (starts : run_start -> Prop) (s : ocaml_state)
    (t : SimplifyPort.decl.Flambda.Import_.Apply_cont.t) :
  ok (record_states starts) s ->
  held (record_states starts) s (SimplifyPort.decl.Expr_builder.Apply_cont t) ->
  held (record_states starts) s t.
Proof.
  intros Hok Hh.
  exact
    (held_of_inverse list_of_record (simplify_start starts)
       (simplify_seed starts)
       (dcode_of SimplifyPort.decl.Expr_builder.rewrite_apply_cont_result)
       (dcode_of SimplifyPort.decl.Flambda.Import_.Apply_cont.t)
       (fun r =>
          match r with
          | SimplifyPort.decl.Expr_builder.Apply_cont x1 => Some x1
          | _ => None
          end)
       (SimplifyPort.decl.Expr_builder.Apply_cont t) t s
       ltac:(in_values values_Expr_builder) Hok Hh eq_refl).
Qed.

Lemma ia_held_inlinable (starts : run_start -> Prop) (s : ocaml_state)
    (bp : SimplifyPort.decl.Bound_parameters.t)
    (re : SimplifyPort.decl.Rebuilt_expr.t)
    (fno : SimplifyPort.decl.Name_occurrences.t)
    (cm : SimplifyPort.decl.Cost_metrics.t) :
  ok (record_states starts) s ->
  held (record_states starts) s
    (SimplifyPort.decl.Continuation_in_env.Linearly_used_and_inlinable bp re
       fno cm) ->
  held (record_states starts) s (bp, re, fno, cm).
Proof.
  intros Hok Hh.
  exact
    (held_of_inverse list_of_record (simplify_start starts)
       (simplify_seed starts)
       (dcode_of SimplifyPort.decl.Continuation_in_env.t)
       ltac:(let T := type of (bp, re, fno, cm) in exact (dcode_of T))
       (fun r =>
          match r with
          | SimplifyPort.decl.Continuation_in_env.Linearly_used_and_inlinable
              x1 x2 x3 x4 => Some (x1, x2, x3, x4)
          | _ => None
          end)
       (SimplifyPort.decl.Continuation_in_env.Linearly_used_and_inlinable bp
          re fno cm)
       (bp, re, fno, cm) s ltac:(in_values values_Continuation_in_env) Hok Hh
       eq_refl).
Qed.

(* ======================================================================== *)
(* 7. The text of [rebuild_apply_cont] where the handler is inlined         *)
(* ======================================================================== *)

Theorem rebuild_ac_dropped_inlined_at_calls : rebuild_ac_dropped_inlined_at_calls_statement.
Proof.
  intros starts R X U I W C A T TM IT IM CS OC MT RW good good' tenv
    target_env after mask0 params metadata handler handler' names ac_m ac
    args id uacc after_rebuild Q n s Hok Hheld Hdesc Htrap Hspec Hsc Hrw0
    Hinl Hreb Hdist Hcap Hstarts Hstable Hhandler Hnames Hafter.
  pose proof (ia_stays_laws starts) as L.
  held_split L.
  destruct Hdesc as [Hac (args_m' & Hargs & Hcan)].
  unfold apply_cont_reads in Hac.
  destruct (ac_parts X ac) as [[cont args0] trap] eqn:Hp.
  cbn [fst snd] in Hspec, Hsc, Hrw0, Hinl.
  destruct Hrw0 as (rw & Hrw & Hrwr).
  destruct Hac as (Hk & Hargs0 & Htr).
  rewrite Htrap in Htr. destruct trap as [t | ]; [destruct t; contradiction | ].
  destruct Hinl as (bp & hre & fno & hcm & Ecie & Hpar & Hkinds & Hhre & Hfno).
  pose proof (Forall2_keep _ mask0 _ _ Hargs) as Hargs'.
  pose (mask := own_mask params (keep mask0 args_m')).
  pose (e0 := FlambdaApplySpec.let_params (keep mask params)
                (keep mask (hm_params_kinds metadata))
                (keep mask (keep mask0 args_m')) handler').
  assert (HFC : if_returns
                  (SimplifyPort.decl.Upwards_env.find_continuation
                     (SimplifyPort.env.Upwards_acc.uenv (ua_text X uacc)) cont)
                  (fun c =>
                     c = SimplifyPort.decl.Continuation_in_env
                           .Linearly_used_and_inlinable bp hre fno hcm)).
  { refine (rat_if_returns _ _ _
              (fun c => c = SimplifyPort.decl.Continuation_in_env
                              .Linearly_used_and_inlinable bp hre fno hcm)
              (text_ue_find_continuation X T _ cont) _).
    unfold SimplifyPort.env.Upwards_env.find_continuation.
    refine (if_returns_match_exn _ _ _ _
              (fun c => c = SimplifyPort.decl.Continuation_in_env
                              .Linearly_used_and_inlinable bp hre fno hcm)
              _ _ _ _).
    - exact (rat_ret _ _ _ (cmap_find_found R X U TM _ cont _ _ Ecie)).
    - intros u. apply if_returns_never. intros n0 s0 a0 s0'.
      apply fatal_errorf_args_never_returns.
    - intros a0 Ha0. m_ret. exact Ha0. }
  unfold SimplifyPort.Simplify_apply_cont_expr.rebuild_apply_cont.
  walk L (ia_keeps_uenv starts uacc)
    with (rat_ret _ _ _ (text_ua_uenv X T uacc)) as uenv s1 Hu.
  subst uenv. cbv beta.
  walk L (ia_keeps_ac_continuation starts ac)
    with (rat_ret _ _ _ (ac_get_continuation X A ac)) as c s2 Hc.
  rewrite Hp in Hc. cbn in Hc. subst c. cbv beta.
  apply wp_bind. apply wp_match_exn. cbv beta.
  match goal with
  | |- wp _ _ ?E n s2 =>
      assert (HE : forall (x : exn) (s' : ocaml_state),
                ok (record_states starts) s' ->
                grows (record_states starts) s2 s' ->
                SimplifyStatesSpec.stays (record_states starts) s2 s' ->
                E x s')
  end.
  2: { eapply (wp_step_e _ _ _ _ _ _ _ _ _
                 (ia_keeps_specialization_map starts uacc));
         [ walk_side L | walk_side L
         | eapply (rat_if_returns _ _ _ _
                     (text_ua_specialization_map X T uacc)
                     (rat_ret _ _ _ (text_da_specialization_map X T _)))
         | | ].
       - intros m s3 Hm Hok3 Hhm Hg3 Hst3. cbv beta in Hm. subst m.
         eapply (wp_end_e _ _ _ _ _ _ _ _
                   (ia_keeps_callsite_find starts cont id _));
           [ walk_side L | walk_side L
           | eapply (callsite_find_none R X U TM _ cont id Hspec) | | ].
         + intros a0 s4 [].
         + intros e s4 Hok4 _ Hg4 Hst4.
           apply HE; [assumption | grows_chain | stays_chain L].
       - intros e s3 Hok3 _ Hg3 Hst3. apply HE; assumption. }
  intros x s' Hok' Hg' Hst'. unfold handled.
  destruct (exn_match _ x) as [p | ]; [ | exact Logic.I].
  apply wp_ret. cbv beta iota.
  walk L (ia_keeps_uenv starts uacc)
    with (rat_ret _ _ _ (text_ua_uenv X T uacc)) as ue1 s5 Hue1.
  subst ue1. cbv beta.
  walk L (ia_keeps_is_cold starts _ cont) as is_cold s6. cbv beta.
  walk L (ia_keeps_update_args starts ac args)
    with (SimplifyExprUpContractsSpec.ac_update_args R X U TM ac args)
    as ac1 s7 Hac1.
  rewrite Hp in Hac1. cbn in Hac1. cbv beta.
  walk L (ia_keeps_find_rewrite starts _ cont)
    with (rat_if_returns _ _ _ _ (text_ue_find_apply_cont_rewrite X T _ cont)
            (rat_ret _ _ _ (cmap_find_opt X C _ cont _))) as r s8 Hr.
  unfold rewrite_of, ue_of in Hrw. rewrite Hrw in Hr. subst r.
  assert (Hhrw : held (record_states starts) s8 rw).
  { match goal with
    | H : held _ _ (Some rw) |- _ =>
        first
          [ exact H
          | let ta := type of rw in
            let ca := decl_code ta in
            exact (proj1 (held_some_at (record_states starts) ca _ rw) H) ]
    end. }
  cbv beta iota zeta.
  walk L (ia_keeps_clear_demoted starts uacc ac1)
    with (clear_demoted_no_trap R X U TM uacc ac1 (f_equal snd Hac1))
    as ac2 s9 Hac2.
  rewrite Hac1 in Hac2. cbv beta iota.
  walk L (ia_keeps_rewrite_apply_cont starts uacc rw id ac2)
    with (eb_rewrite_mask R X U W C T TM RW uacc rw mask0 id ac2 cont args
            Hrwr Hac2 Hsc) as r s10 Hr10.
  destruct Hr10 as (t & -> & Hac3). cbv beta iota.
  assert (Hht : held (record_states starts) s10 t)
    by (first
          [ apply (ia_held_eb_apply_cont starts s10 t); assumption
          | exact (ia_held_eb_apply_cont starts s10 t ltac:(assumption)
                     ltac:(assumption)) ]).
  walk L (ia_keeps_ac_continuation starts t)
    with (rat_ret _ _ _ (ac_get_continuation X A t)) as c s11 Hc11.
  rewrite Hac3 in Hc11. cbn in Hc11. subst c. cbv beta.
  walk L (ia_keeps_find_continuation starts _ cont) with HFC as cie s12 Hcie.
  subst cie. cbv beta iota.
  assert (Hhparts : held (record_states starts) s12 (bp, hre, fno, hcm))
    by (apply (ia_held_inlinable starts s12 bp hre fno hcm); assumption).
  held_split L.
  match goal with
  | |- wp (bind (bind _ ?F) ?G) ?Qo any_exn _ _ =>
      assert (Hrest :
                forall (hre' : SimplifyPort.decl.Rebuilt_expr.t)
                  (sK : ocaml_state),
                  ok (record_states starts) sK ->
                  grows (record_states starts) s12 sK ->
                  rebuilt_reads X hre' handler' ->
                  wp (bind (F hre') G) Qo any_exn n sK)
  end.
  2: { destruct is_cold.
       - walk L (ia_keeps_mark_as_cold starts hre)
           with (re_mark_as_cold R X U I IM hre handler' Hhre)
           as hre' s13 Hhre'.
         cbv beta. apply Hrest; [assumption | grows_chain | exact Hhre'].
       - walk_assoc. apply wp_bind. apply wp_ret. cbv beta.
         apply Hrest; [assumption | grows_chain | exact Hhre]. }
  intros hre' sK HokK HgK Hhre'. cbv beta.
  assert (HheldK : held (record_states starts) sK (uacc, bp, t))
    by held_solve L.
  assert (HnestK :
            own_arguments_calls (record_states starts) (fun _ => R)
              (map (bp_var I) (bps_list I bp)) (keep mask0 args) sK).
  { pose proof (OC uacc t bp hre fno hcm sK HokK ltac:(held_solve L)) as Hn.
    rewrite Hac3 in Hn. cbn [fst snd] in Hn. exact (Hn Ecie). }
  apply wp_bind.
  eapply wp_weaken;
    [ exact (inline_at_calls starts R X U I A T TM IT IM CS MT uacc bp hre'
               fno hcm t cont (keep mask0 args) params handler'
               (keep mask0 args_m') n sK HokK HheldK HnestK Hac3 Hargs' Hpar
               Hhre' Hfno Hreb)
    | | intros; exact Logic.I ].
  intros [e1 cm1 no1] sK' (Hlen & He1 & Hno). cbv beta iota.
  rewrite Hkinds in He1, Hno. fold mask in He1, Hno. fold e0 in He1, Hno.
  assert (Hreb' :
            rebuilt_under good tenv
              (answers_dropping (ac_continuation ac_m) (Some mask0)
                 (answers_through (ac_continuation ac_m) params metadata
                    handler after))
              (Apply_cont ac_m) e0).
  { assert (Has : Forall2 (simple_as good tenv) (ac_args ac_m) args_m').
    { clear - Hcan. induction Hcan; constructor;
        [apply simple_as_canonical; assumption | assumption]. }
    pose proof (Forall2_keep _ mask0 _ _ Has) as Has'.
    destruct ac_m as [k_m a_m t_m]. cbn [ac_continuation ac_args] in *.
    apply (apply_cont_dropping_rebuilt good tenv
             (answers_through k_m params metadata handler after)
             (Apply_cont_expr k_m a_m t_m) (Some mask0) e0).
    cbn [ac_continuation ac_args ac_trap_action keep_all_or].
    apply (apply_cont_inlined_id_rebuilt good good' tenv target_env after
             k_m params metadata handler handler' (keep mask0 a_m)
             (keep mask0 args_m') t_m mask Hstarts Hstable Hhandler Has'
             Hdist).
    - unfold mask. apply own_mask_length. exact Hlen.
    - intros x0 a0 Hin. left.
      exact (own_mask_dropped params (keep mask0 args_m') x0 a0 Hin).
    - exact (Hcap (keep mask0 args_m') Hargs'). }
  match goal with
  | |- wp ?m (fun a _ => @?Q0 a) any_exn ?n0 ?s0 =>
      enough (Hir : if_returns m Q0) by exact (Hir n0 s0)
  end.
  repeat m_assoc.
  eapply if_returns_bind.
  { refine (rat_if_returns _ _ _
              (fun t' =>
                 SimplifyPort.env.Upwards_acc.uenv t'
                 = SimplifyPort.env.Upwards_acc.uenv (ua_text X uacc)
                 /\ SimplifyPort.env.Upwards_acc.creation_dacc t'
                    = SimplifyPort.env.Upwards_acc.creation_dacc
                        (ua_text X uacc)
                 /\ (forall x : variable,
                       In x (names_of U
                               (SimplifyPort.env.Upwards_acc
                                  .name_occurrences t'))
                       <-> In x (names ++ free_variables_of_expr e0))
                 /\ SimplifyPort.env.Upwards_acc.lifted_constants t'
                    = SimplifyPort.env.Upwards_acc.lifted_constants
                        (ua_text X uacc)
                 /\ SimplifyPort.env.Upwards_acc.flow_result t'
                    = SimplifyPort.env.Upwards_acc.flow_result
                        (ua_text X uacc))
              (text_ua_add_free_names X T uacc no1) _).
    unfold SimplifyPort.env.Upwards_acc.add_free_names.
    m_with (SimplifyExprUpContractsSpec.names_union R X U TM
              (SimplifyPort.env.Upwards_acc.name_occurrences (ua_text X uacc))
              no1) as no1' Hno'.
    m_ret. cbn. split; [reflexivity | split; [reflexivity | ]].
    split; [| split; reflexivity].
    unfold uacc_names, names_read in Hnames. unfold names_read in Hno.
    cbv beta in Hno'.
    intros x0. rewrite Hno', in_app_iff, (Hnames x0), (Hno x0). reflexivity. }
  intros uacc1 (Hu1 & Hc1 & Hn1 & Hl1 & Hf1).
  eapply if_returns_bind.
  { refine (rat_if_returns _ _ _
              (fun t' =>
                 SimplifyPort.env.Upwards_acc.uenv t'
                 = SimplifyPort.env.Upwards_acc.uenv (ua_text X uacc1)
                 /\ SimplifyPort.env.Upwards_acc.creation_dacc t'
                    = SimplifyPort.env.Upwards_acc.creation_dacc
                        (ua_text X uacc1)
                 /\ SimplifyPort.env.Upwards_acc.name_occurrences t'
                    = SimplifyPort.env.Upwards_acc.name_occurrences
                        (ua_text X uacc1)
                 /\ SimplifyPort.env.Upwards_acc.lifted_constants t'
                    = SimplifyPort.env.Upwards_acc.lifted_constants
                        (ua_text X uacc1)
                 /\ SimplifyPort.env.Upwards_acc.flow_result t'
                    = SimplifyPort.env.Upwards_acc.flow_result
                        (ua_text X uacc1))
              (text_ua_add_cost_metrics X T cm1 uacc1) _).
    unfold SimplifyPort.env.Upwards_acc.add_cost_metrics.
    m_any cm1'. m_ret. cbn. auto. }
  intros uacc2 (Hu2 & Hc2 & Hn2 & Hl2 & Hf2).
  apply (Hafter e1 uacc2 e0 He1 Hreb').
  - exists (keep mask0 args_m'). split; [exact Hargs' | reflexivity].
  - unfold ue_of. rewrite Hu2, Hu1. reflexivity.
  - rewrite Hc2, Hc1. reflexivity.
  - unfold uacc_names, names_read. rewrite Hn2. exact Hn1.
  - split; [rewrite Hl2, Hl1; reflexivity | rewrite Hf2, Hf1; reflexivity].
Qed.
