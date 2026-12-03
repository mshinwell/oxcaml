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


(* THE PROOFS OF THE STATEMENTS OF SimplifySimplesCallsPortSpec.v.
   - Each instance of a form over a machine is the premise in the form
     of the states, by the law of SimplifyStatesProofs.v that says so
     of [later_ok].
   - The four statements from the group [simples]: each opens the
     form and takes the cases of the run of the call, with the field
     of the group at the reading that is the reading of each state.
   - The two statements of [simplify_simple] and of
     [simplify_simples]: a walk of the text over the states of the
     record of runs. The calls are kept by the record (the lists of
     SimplifyDeclCallsSpec.v); what each call answers is from the
     calls of the statement. [simple_walk] has the conclusion and
     what is kept, for one model's simple given before the run; the
     statement, which has the simple after the run, follows by the
     cases of the run. The walk of the list is by induction on the
     list, over the text of [List.fold_right].
   Nothing is assumed in this file: the readings, the claims and the
   calls are premises of the theorems, as the statements have them.

   WHERE THE TEXT IS FROM. The proofs of the two instances repeat the
   proof of [port_equation_keeps_calls_iff]
   (SimplifyEquationClaimsPortProofs.v) at these statements.
   [sc_stays_laws] and [sc_keeps_typing_env] repeat [Lr] and
   [keeps_da_typing_env] of SimplifyUnaryArithBindsStatesProofs.v,
   and the other lemmas of what the record keeps follow them;
   [sc_held_normal] repeats [held_normal] of
   SimplifyApplyCorrectProofs.v. The walk follows [invalid_walk] and
   the proof of [unary_arith_invalid_tagged_states] of
   SimplifyUnaryArithInvalidStatesProofs.v, with the tactics of
   SimplifyStatesProofs.v. The end of [simple_walk] (the normal mode)
   and the induction on the list repeat the proofs of
   [simplify_simple_correct] and [simplify_simples_correct] of
   SimplifySimpleProofs.v; [mem_normal_mem_none] is that file's, by
   import.

   This file follows no file of the compiler. *)

From Stdlib Require Import ZArith Bool List.
From OxCamlFlambda2 Require FlambdaModel.
From OxCamlFlambda2Types Require FlambdaTypeGrammar FlambdaBindingTime
  FlambdaTypingEnv FlambdaTypingEnvRefinementSpec
  FlambdaSimplifyPrimitivesSpec.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Simplify_simple.
From SimplifyPort.decl Require Coercion Downwards_acc Flambda2_types List
  Name_mode Simple.
From SimplifyPortAgainstModel Require Import FlambdaPortIntArithInvalidSpec
  SimplifyReadingsSpec SimplifyAccumulatorContractsSpec
  SimplifySimpleContractsSpec SimplifySimpleProofs SimplifyMachineSpec
  SimplifyCodesSpec
  SimplifyCodesDecl SimplifyStatesSpec SimplifyStatesProofs
  SimplifyMachineReadingsSpec SimplifyReachedSpec SimplifyReachedProofs
  SimplifyHeldLawsSpec SimplifyHeldLawsProofs SimplifyDeclCallsSpec
  SimplifyTextCallsSpec SimplifyListTactics SimplifySimplesCallsSpec
  SimplifySimplesCallsPortSpec.
Import ListNotations.

(* ======================================================================== *)
(* The instances                                                            *)
(* ======================================================================== *)

Theorem port_type_simple_calls_iff : port_type_simple_calls_iff_statement.
Proof.
  intros St Rs te mode smp s0. apply iff_sym.
  pose
    (cx :=
       dcode_of (T.Typing_env.t * SimplifyPort.decl.Name_mode.t * Simple.t)).
  exact
    (port_later_ok_iff St s0 cx _ (te, mode, smp) _ _ _
       (fun _ _ _ => iff_refl _)).
Qed.

Theorem port_coercion_calls_iff : port_coercion_calls_iff_statement.
Proof.
  intros St Rs smp s0. apply iff_sym.
  unfold port_coercion_calls, gcoercion_calls, coercion_calls.
  pose (cs := dcode_of Simple.t).
  pose (cc := dcode_of SimplifyPort.decl.Coercion.t).
  apply (port_later_ok_iff St s0 cs _ smp).
  intros s co s1.
  split; intros H c_m Hc.
  - exact
      (proj1
         (port_later_ok_iff St s1 cc _ co _ _ _ (fun _ _ _ => iff_refl _))
         (H c_m Hc)).
  - exact
      (proj2
         (port_later_ok_iff St s1 cc _ co _ _ _ (fun _ _ _ => iff_refl _))
         (H c_m Hc)).
Qed.

(* ======================================================================== *)
(* From the group [simples]                                                 *)
(* ======================================================================== *)

Theorem simples_give_type_simple_calls : simples_give_type_simple_calls_statement.
Proof.
  intros R HS St Rs HR te mode smp s0 n s Hok Hst Hheld.
  unfold wp, ends.
  destruct (run (T.Typing_env.type_simple_in_term_exn te (Some mode) smp) n s)
    as [answer s' | e s' | ] eqn:Hrun; [ | exact I | exact I].
  intros tenv arg_m Henv Hs Hmem.
  rewrite (HR s) in Henv, Hs. rewrite (HR s').
  pose proof
    (type_simple_in_term R HS te tenv smp arg_m mode Henv Hs Hmem n s) as H.
  unfold wp, ends in H. rewrite Hrun in H. exact H.
Qed.

Theorem simples_give_coercion_calls : simples_give_coercion_calls_statement.
Proof.
  intros R HS St Rs HR smp s0 n s Hok Hst Hheld.
  unfold wp, ends.
  destruct (run (Simple.coercion smp) n s) as [co s1 | e s1 | ] eqn:Hrun;
    [ | exact I | exact I].
  intros c_m Hc. rewrite (HR s) in Hc.
  pose proof (coercion_of_reading R HS smp c_m Hc n s) as H.
  unfold wp, ends in H. rewrite Hrun in H.
  intros n' s' Hok' Hst' Hheld'.
  eapply wp_weaken; [exact (H n' s') | | intros e s2 _; exact I].
  intros b s2 Hb. exact Hb.
Qed.

Theorem simples_give_two_claims : simples_give_two_claims_statement.
Proof.
  intros R HS.
  split; [exact (normal_is_normal R HS) | exact (list_fold_right R HS)].
Qed.

Theorem simples_give_simple_calls : simples_give_simple_calls_statement.
Proof.
  intros R HA HS St Rs HR dacc smp mode tenv s0 Hacc n s Hok Hst Hheld.
  eapply wp_weaken;
    [ exact (typing_env_of_accumulator R HA dacc tenv Hacc n s)
    | | intros e s1 _; exact I].
  intros te s1 Hte. cbv beta in Hte.
  split; [rewrite (HR s1); exact Hte | ].
  split;
    [exact (simples_give_type_simple_calls R HS St Rs HR te mode smp s1) | ].
  intros n' s' _ _ _. apply wp_any; [ | intros e s2; exact I].
  intros answer s2.
  exact (simples_give_coercion_calls R HS St Rs HR (snd answer) s2).
Qed.

(* ======================================================================== *)
(* The calls are kept by the record                                         *)
(* ======================================================================== *)

Lemma sc_stays_laws (starts : run_start -> Prop) :
  stays_laws (record_states starts).
Proof.
  exact
    (reached_stays_laws list_of_record (simplify_start starts)
       (simplify_seed starts)).
Qed.

Lemma sc_keeps_typing_env (starts : run_start -> Prop) (dacc : DA.t) :
  call_keeps (record_states starts) dacc (DA.typing_env dacc).
Proof.
  keeps_by (mk_call _ _ (fun p => DA.typing_env p)) dacc
    using (in_list calls_Downwards_acc).
Qed.

Lemma sc_keeps_type_simple (starts : run_start -> Prop)
    (te : T.Typing_env.t) (o : option SimplifyPort.decl.Name_mode.t)
    (smp : Simple.t) :
  call_keeps (record_states starts) (te, o, smp)
    (T.Typing_env.type_simple_in_term_exn te o smp).
Proof.
  keeps_by
    (mk_call _ _
       (fun p =>
          T.Typing_env.type_simple_in_term_exn (F (F p)) (S (F p)) (S p)))
    (te, o, smp) using (in_list calls_Flambda2_types).
Qed.

Lemma sc_keeps_coercion (starts : run_start -> Prop) (smp : Simple.t) :
  call_keeps (record_states starts) smp (Simple.coercion smp).
Proof.
  keeps_by (mk_call _ _ (fun p => Simple.coercion p)) smp
    using (in_list calls_Simple).
Qed.

Lemma sc_keeps_is_id (starts : run_start -> Prop)
    (co : SimplifyPort.decl.Coercion.t) :
  call_keeps (record_states starts) co (SimplifyPort.decl.Coercion.is_id co).
Proof.
  keeps_by (mk_call _ _ (fun p => SimplifyPort.decl.Coercion.is_id p)) co
    using (in_list calls_Coercion).
Qed.

Lemma sc_held_normal (starts : run_start -> Prop) (s : ocaml_state) :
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

(* ======================================================================== *)
(* The walk of [simplify_simple]                                            *)
(* ======================================================================== *)

(* The conclusion of the statement for one model's simple. *)
Definition simple_typed_as (Rs : ocaml_state -> readings)
    (mode : SimplifyPort.decl.Name_mode.t)
    (tenv : FlambdaTypingEnv.Typing_env.t) (arg_m : FlambdaModel.simple)
    (answer : T.t * Simple.t) (s' : ocaml_state) : Prop :=
  exists (ty_m : FlambdaTypeGrammar.flambda_type)
    (c_m : FlambdaModel.simple),
    type_reads (Rs s') (fst answer) ty_m
    /\ simple_reads (Rs s') (snd answer) c_m
    /\ FlambdaTypingEnv.Typing_env.type_simple_in_term_exn tenv
         (Some (name_mode_of mode)) arg_m
       = Some (Some (ty_m, c_m))
    /\ (mode = SimplifyPort.decl.Name_mode.normal ->
        FlambdaTypingEnv.Typing_env.mem_simple
          (Some FlambdaBindingTime.Name_mode.normal) tenv arg_m
        = true ->
        FlambdaSimplifyPrimitivesSpec.argument_type tenv arg_m ty_m
        /\ FlambdaTypingEnvRefinementSpec.canonical_in_terms tenv arg_m c_m).

(* The handler of a fatal error, and what is not handled. *)
Lemma handled_fatal {P B : Type} {C : Carried P} (e : exception P)
    (format : string) (args : fmt_args) (Q : B -> ocaml_state -> Prop)
    (n : nat) (x : exn) (s : ocaml_state) :
  handled e (fun _ s' => wp (fatal_errorf_args format args) Q any_exn n s')
    any_exn x s.
Proof.
  unfold handled. destruct (exn_match e x) as [p | ]; [ | exact I].
  apply wp_never_returns; [ | intros e' s'; exact I].
  intros a s'. apply fatal_errorf_args_never_returns.
Qed.

(* From the state [s], which stays from the anchor [sa] of the calls. *)
Lemma simple_walk (starts : run_start -> Prop)
    (Rs : ocaml_state -> readings) (dacc : DA.t) (smp : Simple.t)
    (mode : SimplifyPort.decl.Name_mode.t)
    (tenv : FlambdaTypingEnv.Typing_env.t) (arg_m : FlambdaModel.simple)
    (sa s : ocaml_state) (n : nat) :
  readings_follow (record_states starts) Rs ->
  normal_mode_claim ->
  simple_calls (record_states starts) Rs dacc smp mode tenv sa ->
  ok (record_states starts) s ->
  stays (record_states starts) sa s ->
  held (record_states starts) s (dacc, smp, mode) ->
  simple_reads (Rs s) smp arg_m ->
  FlambdaTypingEnv.Typing_env.mem_simple None tenv arg_m = true ->
  wp (SimplifyPort.Simplify_simple.simplify_simple dacc smp mode)
    (fun answer s' =>
       simple_typed_as Rs mode tenv arg_m answer s'
       /\ ok (record_states starts) s'
       /\ grows (record_states starts) s s'
       /\ stays (record_states starts) s s'
       /\ held (record_states starts) s' answer)
    any_exn n s.
Proof.
  intros Fo Hn Hnest Hok Hsa Hheld Hs Hmem.
  pose proof (sc_stays_laws starts) as L.
  held_split L.
  unfold SimplifyPort.Simplify_simple.simplify_simple.
  apply wp_match_exn.
  refine (wp_weaken _ _ _ any_exn _ n s _ (fun _ _ H => H) _);
    [ | intros e s' _; apply handled_fatal].
  unfold SimplifyPort.Simplify_simple.simplify_simple0.
  unfold simple_calls in Hnest.
  walk L (sc_keeps_typing_env starts dacc) with Hnest as te s1 Hte.
  destruct Hte as (Henv & Hts & Hco).
  assert (Hs1 : simple_reads (Rs s1) smp arg_m) by (carry Fo L Hs).
  apply wp_match_exn.
  refine (wp_weaken _ _ _ any_exn _ n s1 _ (fun _ _ H => H) _);
    [ | intros e s' _; unfold handled;
        destruct (exn_match _ e); [apply wp_raise | ]; exact I].
  unfold type_simple_calls in Hts.
  eapply
    (wp_end _ (te, Some mode, smp) _ _ _ n s1
       (sc_keeps_type_simple starts te (Some mode) smp));
    [ walk_side L | walk_side L
    | apply wp_and; [eapply Hts; walk_side L | eapply Hco; walk_side L] | ].
  intros [ty smp'] s2 [Hty Hco2] Hok2 Hh2 Hg2 Hst2.
  cbv beta in Hty, Hco2. cbn [fst snd] in Hty, Hco2.
  held_split L.
  destruct (Hty tenv arg_m Henv Hs1 Hmem) as (ty_m & c_m & Hmodel & Hty2 & Hs2).
  cbv beta iota.
  unfold coercion_calls in Hco2.
  walk L (sc_keeps_coercion starts smp') with Hco2 as co s3 Hid.
  pose proof (Hid c_m Hs2) as Hid'.
  walk L (sc_keeps_is_id starts co) with Hid' as b s4 Hb.
  subst b. cbv beta iota.
  apply wp_ret. apply wp_ret.
  split.
  - exists ty_m, c_m. cbn [fst snd].
    split; [carry Fo L Hty2 | ].
    split; [carry Fo L Hs2 | ].
    split; [exact Hmodel | ].
    intros Hmode Hmem'. rewrite Hmode, Hn in Hmodel.
    split.
    + split; [exact Hmem' | exists c_m; exact Hmodel].
    + split; [exact Hmem' | exists ty_m; exact Hmodel].
  - split; [assumption | ].
    split; [grows_chain | ].
    split; [stays_chain L | held_solve L].
Qed.

Theorem simplify_simple_states : simplify_simple_states_statement.
Proof.
  intros starts Rs Fo Hn dacc smp mode tenv n s Hok Hnest Hheld.
  unfold wp, ends.
  destruct (run (SimplifyPort.Simplify_simple.simplify_simple dacc smp mode)
              n s) as [answer s' | e s' | ] eqn:Hrun; [ | exact I | exact I].
  intros arg_m Hs Hmem.
  pose proof
    (simple_walk starts Rs dacc smp mode tenv arg_m s s n Fo Hn Hnest Hok
       (stays_refl _ (sc_stays_laws starts) s) Hheld Hs Hmem) as W.
  unfold wp, ends in W. rewrite Hrun in W. exact (proj1 W).
Qed.

(* ======================================================================== *)
(* The walk of [simplify_simples]                                           *)
(* ======================================================================== *)

(* Readings of a list that is held, at a state that stays. *)
Lemma types_read_later (St : states) (Rs : ocaml_state -> readings)
    (Fo : readings_follow St Rs) (s s' : ocaml_state) (tys : list T.t)
    (tys_m : list FlambdaTypeGrammar.flambda_type) :
  Forall2 (type_reads (Rs s)) tys tys_m -> stays St s s' -> held St s tys ->
  Forall2 (type_reads (Rs s')) tys tys_m.
Proof.
  pose (ct := dcode_of T.t).
  intros H Hst. induction H as [ | ty ty_m tys tys_m Hty Hrest IH];
    intro Hh; [constructor | ].
  apply (proj1 (held_cons_at St ct s ty tys)) in Hh.
  destruct Hh as [Hh1 Hh2].
  constructor; [ | exact (IH Hh2)].
  exact (type_reads_later St Rs Fo s s' ty ty_m Hty Hst Hh1).
Qed.

Lemma simples_read_later (St : states) (Rs : ocaml_state -> readings)
    (Fo : readings_follow St Rs) (s s' : ocaml_state) (l : list Simple.t)
    (l_m : list FlambdaModel.simple) :
  Forall2 (simple_reads (Rs s)) l l_m -> stays St s s' -> held St s l ->
  Forall2 (simple_reads (Rs s')) l l_m.
Proof.
  pose (cs := dcode_of Simple.t).
  intros H Hst. induction H as [ | x x_m l l_m Hx Hrest IH];
    intro Hh; [constructor | ].
  apply (proj1 (held_cons_at St cs s x l)) in Hh.
  destruct Hh as [Hh1 Hh2].
  constructor; [ | exact (IH Hh2)].
  exact (simple_reads_later St Rs Fo s s' x x_m Hx Hst Hh1).
Qed.

Theorem simplify_simples_states : simplify_simples_states_statement.
Proof.
  intros starts Rs Fo Hn Hfold dacc args tenv n s Hok Hnest Hheld.
  pose proof (sc_stays_laws starts) as L.
  unfold wp, ends.
  destruct (run (SimplifyPort.Simplify_simple.simplify_simples dacc args) n s)
    as [result s' | e s' | ] eqn:Hrun; [ | exact I | exact I].
  intros args_m Hargs Hmem.
  pose (cs := dcode_of Simple.t).
  unfold SimplifyPort.Simplify_simple.simplify_simples in Hrun.
  rewrite Hfold in Hrun.
  held_split L.
  match type of Hrun with
  | run (fold_right_text ?f _ ?i) _ _ = _ => set (f0 := f) in *;
                                             set (i0 := i) in *
  end.
  assert
    (G :
       forall (l : list Simple.t) (l_m : list FlambdaModel.simple)
         (sx : ocaml_state),
         simples_calls (record_states starts) Rs dacc l tenv s ->
         ok (record_states starts) sx ->
         stays (record_states starts) s sx ->
         held (record_states starts) sx dacc ->
         held (record_states starts) sx l ->
         Forall2 (simple_reads (Rs sx)) l l_m ->
         Forall
           (fun arg_m =>
              FlambdaTypingEnv.Typing_env.mem_simple
                (Some FlambdaBindingTime.Name_mode.normal) tenv arg_m
              = true)
           l_m ->
         wp (fold_right_text f0 l i0)
           (fun r sy =>
              (exists (tys_m : list FlambdaTypeGrammar.flambda_type)
                 (canonicals_m : list FlambdaModel.simple),
                 Forall2 (type_reads (Rs sy))
                   (SimplifyPort.Simplify_simple.simple_tys r) tys_m
                 /\ Forall2 (simple_reads (Rs sy))
                      (SimplifyPort.Simplify_simple.simples r) canonicals_m
                 /\ Forall2
                      (FlambdaSimplifyPrimitivesSpec.argument_type tenv) l_m
                      tys_m
                 /\ Forall2
                      (FlambdaTypingEnvRefinementSpec.canonical_in_terms
                         tenv)
                      l_m canonicals_m)
              /\ ok (record_states starts) sy
              /\ grows (record_states starts) sx sy
              /\ stays (record_states starts) sx sy
              /\ held (record_states starts) sy
                   (SimplifyPort.Simplify_simple.simples r)
              /\ held (record_states starts) sy
                   (SimplifyPort.Simplify_simple.simple_tys r))
           any_exn n sx).
  { induction l as [ | arg l IH]; intros l_m sx Hc Hokx Hstx Hhd Hhl Hl Hm;
      inversion Hl as [ | arg' arg_m l' l_m' Harg Hrest]; subst;
      cbn [fold_right_text].
    - apply wp_ret. unfold i0. cbv beta.
      cbn [SimplifyPort.Simplify_simple.simples
             SimplifyPort.Simplify_simple.simple_tys].
      split.
      + exists [], [].
        split; [constructor | split; [constructor | split; constructor]].
      + split; [exact Hokx | ].
        split; [exact (grows_refl _ sx) | ].
        split; [exact (stays_refl _ L sx) | split; exact I].
    - inversion Hm as [ | arg_m' l_m'' Hm_arg Hm_rest]; subst.
      inversion Hc as [ | arg'' l'' Hc_arg Hc_rest]; subst.
      apply (proj1 (held_cons_at _ cs sx arg l)) in Hhl.
      destruct Hhl as [Hha Hhl].
      apply wp_bind.
      eapply wp_weaken;
        [ exact (IH l_m' sx Hc_rest Hokx Hstx Hhd Hhl Hrest Hm_rest)
        | | intros e sy _; exact I].
      intros [simples0 tys0] s1
        ((tys_m & canonicals_m & Htys & Hsimples & Htypes & Hcanonicals)
         & Hok1 & Hg1 & Hst1 & Hhs & Hht).
      cbn [SimplifyPort.Simplify_simple.simples
             SimplifyPort.Simplify_simple.simple_tys] in *.
      unfold f0. cbv beta iota.
      apply wp_bind.
      assert (Harg1 : simple_reads (Rs s1) arg arg_m)
        by exact (simple_reads_later _ Rs Fo sx s1 arg arg_m Harg Hst1 Hha).
      assert (Hh1 : held (record_states starts) s1
                      (dacc, arg, SimplifyPort.decl.Name_mode.normal)).
      { pose proof (sc_held_normal starts s1 Hok1) as Hnm. held_solve L. }
      eapply wp_weaken;
        [ exact
            (simple_walk starts Rs dacc arg
               SimplifyPort.decl.Name_mode.normal tenv arg_m s s1 n Fo Hn
               Hc_arg Hok1 ltac:(stays_chain L) Hh1 Harg1
               (mem_normal_mem_none tenv arg_m Hm_arg))
        | | intros e sy _; exact I].
      intros [ty smp'] s2 ((ty_m & c_m & Hty & Hsm & _ & Hnormal)
                           & Hok2 & Hg2 & Hst2 & Hh2).
      cbn [fst snd] in Hty, Hsm. cbv beta iota.
      held_split L.
      destruct (Hnormal eq_refl Hm_arg) as [Htype Hcanonical].
      apply wp_ret. cbv beta.
      cbn [SimplifyPort.Simplify_simple.simples
             SimplifyPort.Simplify_simple.simple_tys].
      split.
      + exists (ty_m :: tys_m), (c_m :: canonicals_m).
        split;
          [ constructor;
              [exact Hty | exact (types_read_later _ Rs Fo s1 s2 tys0 tys_m
                                    Htys Hst2 Hht)] | ].
        split;
          [ constructor;
              [ exact Hsm
              | exact (simples_read_later _ Rs Fo s1 s2 simples0
                         canonicals_m Hsimples Hst2 Hhs)] | ].
        split; constructor; assumption.
      + split; [exact Hok2 | ].
        split; [grows_chain | ].
        split; [stays_chain L | ].
        split; held_solve L. }
  pose proof
    (G args args_m s Hnest Hok (stays_refl _ L s) ltac:(assumption)
       ltac:(assumption) Hargs Hmem) as W.
  unfold wp, ends in W. rewrite Hrun in W. exact (proj1 W).
Qed.
