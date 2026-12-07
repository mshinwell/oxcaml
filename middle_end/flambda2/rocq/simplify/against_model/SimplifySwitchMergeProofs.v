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

(* The proofs of the statements (M1), (M2) and (M4) of
   SimplifySwitchMergeSpec.v. Nothing here needs review but that each
   theorem has the statement of its name.
   Nothing is assumed in this file: the readings, the groups of
   contracts and the premises of the statement are premises of the
   theorem.

   THE ORDER. 1. The monad: what never returns. 2. The alias set of a
   variable. 3. The shared alias set, and the invariant argument.
   4. The lookup table. 5. (M1). 6. (M2). 7. (M4).

   NO PIECE OF THE TEXT IS WRITTEN OUT. A function of the text that a
   lemma needs is either a premise of the lemma, for every function
   with the property that the proof uses ([shared_fold_ok]), or taken
   from the goal by a pattern ([FF], the fix of [rebuild_switch]); a
   step of the text is taken from the goal as it comes.

   This file follows no file of the compiler. *)

From Stdlib Require Import ZArith List Sorting Lia.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaValueSpec
  FlambdaSemanticsSpec FlambdaSemanticsLawsProofs FlambdaExitWorldSpec
  FlambdaBindersSpec.
From OxCamlFlambda2Types Require Import FlambdaTypingEnv FlambdaTypingEnvSpec
  FlambdaTypingEnvRefinementSpec FlambdaTypingEnvRefinementProofs.
From Simplify Require Import Port_monad Kit_laws.
Require Simplify.Simplify_switch_expr Simplify.Expr_builder.
Require Simplify.env.Upwards_acc Simplify.env.Upwards_env.
From SimplifyAgainstModel Require Import FlambdaPortIntArithInvalidSpec
  FlambdaPortIntArithInvalidProofs SimplifyTactics SimplifyReadingsSpec
  SimplifyExprReadingsSpec SimplifyExprContractsSpec
  SimplifyExprUpReadingsSpec SimplifyExprUpContractsSpec
  SimplifySwitchReadingsSpec SimplifySwitchContractsSpec
  SimplifySwitchUpContractsSpec SimplifySwitchUpSpec FlambdaModelExitsSpec
  FlambdaModelExitsProofs SimplifyApplyContProofs SimplifyApplyContUpProofs
  SimplifySwitchProofs SimplifySwitchUpProofs SimplifySimpleProofs
  SimplifySwitchMergeContractsSpec SimplifySwitchMergeSpec.
Import ListNotations.

Module SSE := Simplify.Simplify_switch_expr.

(* ======================================================================== *)
(* Part 1                                                                   *)
(* ======================================================================== *)

(* A step that never returns, then the rest. *)
Lemma if_returns_never_bind {A B : Type} (m : M A) (k : A -> M B)
    (Q : B -> Prop) :
  if_returns m (fun _ => False) -> if_returns (bind m k) Q.
Proof. intro H. eapply if_returns_bind; [exact H | intros a []]. Qed.

(* A fatal error never returns. *)
Lemma if_returns_fatal_error {A : Type} (message : String.string)
    (Q : A -> Prop) :
  if_returns (fatal_error message) Q.
Proof.
  unfold fatal_error. apply if_returns_bind_any. intros _.
  apply if_returns_raise.
Qed.

(* A handler of [e] around a body that never returns: what the handler
   returns. *)
Lemma if_returns_match_exn_never {P A B : Type} {C : Carried P}
    (body : unit -> M A) (e : exception P) (h : P -> M B) (k : A -> M B)
    (Q : B -> Prop) :
  if_returns (body tt) (fun _ => False) ->
  (forall p : P, if_returns (h p) Q) ->
  if_returns (match_exn body e h k) Q.
Proof.
  intros Hb Hh n s. specialize (Hb n s). unfold wp, ends in *.
  rewrite run_match_exn.
  destruct (run (body tt) n s) as [a s' | x s' | ]; [destruct Hb | | exact I].
  destruct (exn_match e x) as [p | ]; [ | exact I].
  exact (Hh p n s').
Qed.

(* The fold of a list of bindings never returns where the call on one of
   them never returns. *)
Lemma fold_bindings_never {K A B : Type} (f : K -> A -> B -> M B)
    (e : K * A) :
  (forall b : B, if_returns (f (fst e) (snd e) b) (fun _ => False)) ->
  forall (l : list (K * A)) (b : B),
    In e l -> if_returns (fold_bindings f l b) (fun _ => False).
Proof.
  intros He l. induction l as [ | [i a] l IH]; intros b Hin;
    [destruct Hin | ].
  cbn [fold_bindings]. destruct Hin as [Heq | Hin].
  - subst e. apply if_returns_never_bind. exact (He b).
  - apply if_returns_bind_any. intros b'. exact (IH b' Hin).
Qed.

(* ======================================================================== *)
(* Part 2                                                                   *)
(* ======================================================================== *)

(* The alias set of a simple whose reading is a variable holds only that
   simple. *)
Definition aliases_of_only (AR : alias_readings)
    (s : Simplify.decl.Simple.t) (v : SSE.alias_set) : Prop :=
  exists a, v = SSE.Aliases a /\ forall y, In y (alias_elems AR a) -> y = s.

Lemma find_all_aliases_var (R : readings) (AR : alias_readings)
    (HM : merges R AR) (env : Simplify.decl.Flambda2_types.Typing_env.t)
    (s : Simplify.decl.Simple.t) (x : FlambdaIdentifiers.variable) :
  simple_reads R s (FlambdaIdentifiers.Var x) ->
  if_returns (SSE.find_all_aliases env s) (aliases_of_only AR s).
Proof.
  intros Hs. unfold SSE.find_all_aliases.
  apply (simple_pattern_match'_var R AR HM _ s x); [exact Hs | ].
  intros v c.
  eapply if_returns_bind; [exact (alias_set_singleton R AR HM s x Hs) | ].
  intros a Ha. apply if_returns_ret. exists a. split; [reflexivity | exact Ha].
Qed.

(* ======================================================================== *)
(* Part 3                                                                   *)
(* ======================================================================== *)

(* The state of the fold of [recognize_invariant_argument]: a shared
   alias set holds only what every alias set seen holds; a poison is
   shared only where no alias set was seen. *)
Definition shared_ok (AR : alias_readings)
    (seen : list (Simplify.decl.Target_ocaml_int.t * SSE.alias_set))
    (o : option SSE.alias_set) : Prop :=
  match o with
  | Some (SSE.Aliases sh) =>
    forall i a, In (i, SSE.Aliases a) seen ->
      forall y, In y (alias_elems AR sh) -> In y (alias_elems AR a)
  | Some (SSE.Poison _) => forall i a, ~ In (i, SSE.Aliases a) seen
  | None => seen = []
  end.

Lemma inter_alias_set_ok (R : readings) (AR : alias_readings)
    (HM : merges R AR)
    (seen : list (Simplify.decl.Target_ocaml_int.t * SSE.alias_set))
    (i : Simplify.decl.Target_ocaml_int.t) (v sh : SSE.alias_set) :
  shared_ok AR seen (Some sh) ->
  if_returns (SSE.inter_alias_set v sh)
    (fun r => shared_ok AR (seen ++ [(i, v)]) (Some r)).
Proof.
  intros Hsh. unfold SSE.inter_alias_set.
  destruct v as [a | k1]; destruct sh as [s | k2]; cbn [shared_ok] in *.
  - eapply if_returns_bind; [exact (alias_set_inter R AR HM a s) | ].
    intros c Hc. apply if_returns_ret. cbn [shared_ok].
    intros i' a' Hin y Hy. apply in_app_or in Hin.
    destruct (Hc y Hy) as (Hya & Hys).
    destruct Hin as [Hin | [Heq | []]].
    + exact (Hsh i' a' Hin y Hys).
    + injection Heq as _ <-. exact Hya.
  - apply if_returns_ret. cbn [shared_ok].
    intros i' a' Hin y Hy. apply in_app_or in Hin.
    destruct Hin as [Hin | [Heq | []]].
    + destruct (Hsh i' a' Hin).
    + injection Heq as _ <-. exact Hy.
  - apply if_returns_ret. cbn [shared_ok].
    intros i' a' Hin y Hy. apply in_app_or in Hin.
    destruct Hin as [Hin | [Heq | []]].
    + exact (Hsh i' a' Hin y Hy).
    + discriminate Heq.
  - apply if_returns_bind_any. intros b. destruct b.
    + apply if_returns_ret. cbn [shared_ok].
      intros i' a' Hin. apply in_app_or in Hin.
      destruct Hin as [Hin | [Heq | []]];
        [exact (Hsh i' a' Hin) | discriminate Heq].
    + unfold fatal_errorf4. apply if_returns_fatal.
Qed.

(* THE FOLD OF THE ALIAS SETS, for EVERY function [f] of the fold that has
   the two properties that the proof uses: from no shared set, it
   answers the alias set seen; from a shared set that every alias set
   seen holds, it answers one that the alias set seen also holds. The
   proof of [recognize_invariant_none] applies it to the function that
   its goal shows. *)
Lemma shared_fold_ok (AR : alias_readings)
    (f : Simplify.decl.Target_ocaml_int.t -> SSE.alias_set ->
         option SSE.alias_set -> M (option SSE.alias_set))
    (l : list (Simplify.decl.Target_ocaml_int.t * SSE.alias_set)) :
  (forall i v, if_returns (f i v None) (fun o => o = Some v)) ->
  (forall seen i v sh,
     shared_ok AR seen (Some sh) ->
     if_returns (f i v (Some sh)) (shared_ok AR (seen ++ [(i, v)]))) ->
  if_returns (fold_bindings f l None) (shared_ok AR l).
Proof.
  intros Hnone Hsome.
  apply fold_bindings_inv; [ | reflexivity].
  intros seen [i v] rest o _ Ho. cbn [fst snd].
  destruct o as [sh | ].
  - exact (Hsome seen i v sh Ho).
  - eapply if_returns_weaken; [exact (Hnone i v) | ].
    intros o' ->. cbn [shared_ok] in Ho. subst seen.
    destruct v as [a | k]; cbn [shared_ok app].
    + intros i' a' [Heq | []] y Hy. injection Heq as _ <-. exact Hy.
    + intros i' a' [Heq | []]. discriminate Heq.
Qed.

(* Two alias sets of two distinct simples among those of the argument:
   the argument is not invariant. *)
Lemma recognize_invariant_none (R : readings) (X : expr_readings)
    (S : switch_readings) (AR : alias_readings)
    (HS : switches R X S) (HM : merges R AR)
    (r : Simplify.decl.Name.Set_.t)
    (m : Simplify.decl.Target_ocaml_int.Map.t SSE.alias_set)
    (i1 i2 : Simplify.decl.Target_ocaml_int.t)
    (v1 v2 : SSE.alias_set) (s1 s2 : Simplify.decl.Simple.t)
    (x1 : FlambdaIdentifiers.variable) :
  In (i1, v1) (ti_bindings S _ m) -> In (i2, v2) (ti_bindings S _ m) ->
  aliases_of_only AR s1 v1 -> aliases_of_only AR s2 v2 -> s1 <> s2 ->
  simple_reads R s1 (FlambdaIdentifiers.Var x1) ->
  if_returns (SSE.recognize_invariant_argument r m) (fun o => o = None).
Proof.
  intros Hin1 Hin2 (a1 & -> & Ha1) (a2 & -> & Ha2) Hne Hs1.
  unfold SSE.recognize_invariant_argument.
  eapply if_returns_bind.
  { eapply if_returns_as_run; [intros n st; apply (ti_fold R X S HS) | ].
    apply shared_fold_ok.
    - intros i v. cbv beta iota. apply if_returns_ret. reflexivity.
    - intros seen i v sh Hsh. cbv beta iota.
      eapply if_returns_bind;
        [exact (inter_alias_set_ok R AR HM seen i v sh Hsh) | ].
      intros r0 Hr0. apply if_returns_ret. exact Hr0. }
  intros o Ho.
  destruct o as [[sh | k] | ]; cbn [shared_ok] in Ho.
  - apply if_returns_ret_bind. unfold SSE.filter_and_choose_alias.
    eapply if_returns_bind;
      [exact (alias_set_filter R AR HM sh _) | ].
    intros sh' Hsh'.
    eapply if_returns_weaken;
      [ apply (alias_set_find_best R AR HM sh');
        intros y Hy; exists x1;
        rewrite (Ha1 y (Ho i1 a1 Hin1 y (Hsh' y Hy))); exact Hs1 | ].
    intros [y | ] Hy; [ | reflexivity].
    exfalso. apply Hne.
    pose proof (Ho i1 a1 Hin1 y (Hsh' y Hy)) as Hy1.
    pose proof (Ho i2 a2 Hin2 y (Hsh' y Hy)) as Hy2.
    rewrite <- (Ha1 y Hy1), <- (Ha2 y Hy2). reflexivity.
  - destruct (Ho i1 a1 Hin1).
  - rewrite Ho in Hin1. destruct Hin1.
Qed.

(* ======================================================================== *)
(* Part 4                                                                   *)
(* ======================================================================== *)

(* [recognize_mergeable_argument] on an argument whose alias set at one
   arm holds no simple other than one simple whose reading is a variable,
   and that is not invariant: [None]. *)
Lemma recognize_mergeable_none (R : readings) (X : expr_readings)
    (S : switch_readings) (AR : alias_readings)
    (HS : switches R X S) (HM : merges R AR)
    mw scrutinee r dbg
    (m : Simplify.decl.Target_ocaml_int.Map.t SSE.alias_set)
    (i1 : Simplify.decl.Target_ocaml_int.t) (v1 : SSE.alias_set)
    (s1 : Simplify.decl.Simple.t) (x1 : FlambdaIdentifiers.variable) :
  In (i1, v1) (ti_bindings S _ m) -> aliases_of_only AR s1 v1 ->
  simple_reads R s1 (FlambdaIdentifiers.Var x1) ->
  if_returns (SSE.recognize_invariant_argument r m) (fun o => o = None) ->
  if_returns (SSE.recognize_mergeable_argument mw scrutinee r dbg m)
    (fun o => o = None).
Proof.
  intros Hin1 (a1 & -> & Ha1) Hs1 Hinv.
  unfold SSE.recognize_mergeable_argument.
  eapply if_returns_bind; [exact Hinv | ].
  intros o ->. apply if_returns_bind_any. intros first_discr.
  apply if_returns_match_exn_never;
    [ | intros p; apply if_returns_ret; reflexivity].
  eapply if_returns_as_run; [intros n st; apply (ti_fold R X S HS) | ].
  apply (fold_bindings_never _ (i1, SSE.Aliases a1)); [ | exact Hin1].
  intros [affine_arg args]. cbn [fst snd].
  apply if_returns_ret_bind.
  eapply if_returns_bind;
    [ apply (alias_set_find_best R AR HM a1);
      intros y Hy; exists x1; rewrite (Ha1 y Hy); exact Hs1 | ].
  intros [y | ] Hy.
  - rewrite (Ha1 y Hy).
    apply if_returns_never_bind.
    apply (simple_pattern_match'_var R AR HM _ s1 x1); [exact Hs1 | ].
    intros v c. apply if_returns_raise.
  - apply if_returns_fatal_error.
Qed.

(* ======================================================================== *)
(* Part 5                                                                   *)
(* ======================================================================== *)

(* An arm that stays is among the arms that stay. *)
Lemma stays_filtered_in (X : expr_readings)
    (uacc : Simplify.decl.Upwards_acc.t)
    (l sl : list (Simplify.decl.Target_ocaml_int.t
                  * Simplify.decl.Simplified_expr.arms_tuple))
    (b : Simplify.decl.Target_ocaml_int.t
         * Simplify.decl.Simplified_expr.arms_tuple) :
  stays_filtered X uacc l sl -> In b l ->
  stays X uacc (data_arm_continuation X (snd b)) -> In b sl.
Proof.
  intros Hf. unfold stays_filtered in Hf.
  induction Hf as [ | i a a' l l' Hp Hf IH | i a l l' Hp Hf IH];
    intros Hin Hst; [destruct Hin | | ].
  - destruct Hin as [<- | Hin].
    + destruct Hp as [(_ & Heq) | (Hn & _)]; [ | contradiction].
      injection Heq as <-. left. reflexivity.
    + right. exact (IH Hin Hst).
  - destruct Hin as [<- | Hin].
    + destruct Hp as [(_ & Heq) | (Hn & _)]; [discriminate Heq | contradiction].
    + exact (IH Hin Hst).
Qed.

(* At the place [j], the binding of an arm that stays has, as its alias
   set, an answer of [find_all_aliases] of the arm's argument at [j]. *)
Lemma merge_arg_of_arm (X : expr_readings) (S : switch_readings)
    sl args (b : Simplify.decl.Target_ocaml_int.t
                 * Simplify.decl.Simplified_expr.arms_tuple)
    (j : nat) (s : Simplify.decl.Simple.t) :
  merge_args X S sl args -> In b sl ->
  nth_error (data_arm_args X (snd b)) j = Some s ->
  exists m v,
    nth_error args j = Some m /\ In (fst b, v) (ti_bindings S _ m)
    /\ answer_of (SSE.find_all_aliases (data_arm_env (snd b)) s) v.
Proof.
  intros (Hlen & Hplace) Hb Hj.
  destruct (nth_error args j) as [m | ] eqn:Hm.
  2:{ apply nth_error_None in Hm. rewrite <- (Hlen b Hb) in Hm.
      assert (Hlt : j < length (data_arm_args X (snd b))).
      { apply nth_error_Some. rewrite Hj. discriminate. }
      exfalso. apply (Nat.lt_irrefl j). eapply Nat.lt_le_trans; eauto. }
  destruct (Forall2_in_r _ _ _ (Hplace j m Hm) b Hb)
    as ([i v] & Hin & Hi & arg & Harg & Hans).
  cbn [fst snd] in Hi, Hans. rewrite Hj in Harg. injection Harg as <-.
  exists m, v. split; [reflexivity | ].
  split; [rewrite <- Hi; exact Hin | exact Hans].
Qed.

Theorem distinct_vars_merge_fails : distinct_vars_merge_fails_statement.
Proof.
  intros R X S AR uacc data HS HM
    (b1 & b2 & j & s1 & s2 & x1 & x2 & Hb1 & Hb2 & Hst1 & Hst2 & Hj1 & Hj2
     & Hs1 & Hs2 & Hx).
  unfold merge_fails.
  intros sl args mw r Hsf _ _ Hma _ _. cbv zeta. left.
  pose proof (stays_filtered_in X uacc _ sl b1 Hsf Hb1 Hst1) as Hsl1.
  pose proof (stays_filtered_in X uacc _ sl b2 Hsf Hb2 Hst2) as Hsl2.
  destruct (merge_arg_of_arm X S sl args b1 j s1 Hma Hsl1 Hj1)
    as (m & v1 & Hm & Hin1 & Hans1).
  destruct (merge_arg_of_arm X S sl args b2 j s2 Hma Hsl2 Hj2)
    as (m' & v2 & Hm' & Hin2 & Hans2).
  rewrite Hm in Hm'. injection Hm' as <-.
  pose proof (answer_if_returns _ _ _ Hans1
                (find_all_aliases_var R AR HM _ s1 x1 Hs1)) as Hv1.
  pose proof (answer_if_returns _ _ _ Hans2
                (find_all_aliases_var R AR HM _ s2 x2 Hs2)) as Hv2.
  assert (Hne : s1 <> s2).
  { intros <-. unfold simple_reads in Hs1, Hs2. rewrite Hs1 in Hs2.
    injection Hs2 as Heq. exact (Hx Heq). }
  exists m. split; [exact (nth_error_In args j Hm) | ].
  apply (recognize_mergeable_none R X S AR HS HM _ _ _ _ m (fst b1) v1 s1 x1
           Hin1 Hv1 Hs1).
  exact (recognize_invariant_none R X S AR HS HM r m _ _ v1 v2 s1 s2 x1
           Hin1 Hin2 Hv1 Hv2 Hne Hs1).
Qed.

(* ======================================================================== *)
(* Part 6                                                                   *)
(* ======================================================================== *)

Lemma filter_map_text_all {A B : Type} (f : A -> M (option B)) :
  forall (l : list A) (n : nat) (s : ocaml_state) (l' : list B) s',
    (forall a, In a l -> if_returns (f a) (fun o => o <> None)) ->
    run (Simplify.contracts.List.filter_map_text f l) n s
    = Returned l' s' ->
    Forall2 (fun a y => answer_of (f a) (Some y)) l l'.
Proof.
  induction l as [ | x l IH]; intros n s l' s' Hall E;
    cbn [Simplify.contracts.List.filter_map_text] in E.
  - rewrite run_ret in E. injection E as <- _. constructor.
  - rewrite run_bind in E.
    destruct (run (f x) n s) as [o s1 | e s1 | ] eqn:Ef; try discriminate.
    destruct o as [v | ].
    + rewrite run_bind in E.
      destruct (run (Simplify.contracts.List.filter_map_text f l) n s1)
        as [l0 s2 | e s2 | ] eqn:E0; try discriminate.
      rewrite run_ret in E. injection E as <- _.
      constructor; [exists n, s, s1; exact Ef | ].
      exact (IH n s1 l0 s2 (fun a Ha => Hall a (or_intror Ha)) E0).
    + exfalso. specialize (Hall x (or_introl eq_refl) n s).
      unfold wp, ends in Hall. rewrite Ef in Hall. exact (Hall eq_refl).
Qed.

Lemma filter_map_all {A B : Type} :
  lists ->
  forall (f : A -> M (option B)) (l : list A),
    (forall a, In a l -> if_returns (f a) (fun o => o <> None)) ->
    if_returns (Simplify.decl.List.filter_map f l)
      (Forall2 (fun a y => answer_of (f a) (Some y)) l).
Proof.
  intros Ls f l Hall. apply if_returns_of_runs. intros n s l' s' E.
  rewrite (list_filter_map Ls A B f l n s) in E.
  exact (filter_map_text_all f l n s l' s' Hall E).
Qed.

Lemma eval_simples_as (vars : env) :
  forall l l' : list simple,
    Forall2 (fun a y => eval_simple vars y = eval_simple vars a) l l' ->
    eval_simples vars l' = eval_simples vars l.
Proof.
  intros l l' H. induction H as [ | a y l l' Hay H IH]; [reflexivity | ].
  cbn [eval_simples]. rewrite Hay, IH. reflexivity.
Qed.

Lemma rebuilt_as (good : Typing_env.t -> static_env -> env -> Prop)
    (tenv : Typing_env.t) (after : answers) (ac : apply_cont)
    (args' : list simple) :
  let k := FlambdaApplyContExpr.ac_continuation ac in
  (forall statics vars valuation,
     starts good tenv statics vars valuation ->
     eval_simples vars args' = eval_simples vars (FlambdaApplyContExpr.ac_args ac)) ->
  (forall (vars : env) (w : exit_world) (o : ending),
     exit_cont w = k -> (after vars w o <-> o = Leaves w)) ->
  rebuilt_under good tenv after (Apply_cont ac)
    (Apply_cont (Apply_cont_expr k args' (FlambdaApplyContExpr.ac_trap_action ac))).
Proof.
  intros k Has Hsame. apply apply_cont_rebuilt.
  intros vars statics hp rd valuation vs Hstart Hcl Hev.
  pose proof (Has statics vars valuation Hstart) as Hev'.
  rewrite Hev in Hev'.
  set (ac' := Apply_cont_expr k args' (FlambdaApplyContExpr.ac_trap_action ac)).
  split.
  - intros w' Ha. apply Hsame in Ha; [ | reflexivity].
    injection Ha as ->.
    pose proof (proj2 (apply_cont_alone ac' vars statics hp rd
                         (Leaves (Exit_world k vs statics hp rd)))) as Hal.
    unfold ac' in Hal.
    cbn [FlambdaApplyContExpr.ac_args FlambdaApplyContExpr.ac_continuation] in Hal.
    rewrite Hev' in Hal. exact (Hal eq_refl).
  - intros o Ho. apply (proj1 (apply_cont_alone _ vars statics hp rd o)) in Ho.
    unfold ac' in Ho.
    cbn [FlambdaApplyContExpr.ac_args FlambdaApplyContExpr.ac_continuation] in Ho.
    rewrite Hev' in Ho. subst o. apply Hsame; reflexivity.
Qed.

Lemma Forall2_of_nth {A B : Type} (P : A -> B -> Prop) :
  forall (l : list A) (l' : list B),
    length l = length l' ->
    (forall j x y, nth_error l j = Some x -> nth_error l' j = Some y ->
       P x y) ->
    Forall2 P l l'.
Proof.
  induction l as [ | x l IH]; intros [ | y l'] Hlen H;
    try discriminate; [constructor | ].
  constructor; [exact (H 0%nat x y eq_refl eq_refl) | ].
  apply IH; [injection Hlen as Hlen; exact Hlen | ].
  intros j x' y' Hx Hy. exact (H (S j) x' y' Hx Hy).
Qed.

(* The answers of the merge, place by place: each is an invariant
   argument whose simple reads, with the property [P] of its place. *)
Lemma invariant_answers {A : Type} (f : A -> M (option
                                         Simplify.Simplify_switch_expr
                                           .mergeable_argument))
    (R : readings) :
  forall (args : list A) margs (P : nat -> FlambdaIdentifiers.simple -> Prop),
    Forall2 (fun a mg => answer_of (f a) (Some mg)) args margs ->
    (forall j a mg, nth_error args j = Some a -> answer_of (f a) (Some mg) ->
       exists y y_m,
         Some mg
         = Some (Simplify.Simplify_switch_expr.Invariant_argument y)
         /\ simple_reads R y y_m /\ P j y_m) ->
    exists ys ys_m,
      margs = map Simplify.Simplify_switch_expr.Invariant_argument ys
      /\ Forall2 (simple_reads R) ys ys_m
      /\ forall j y_m, nth_error ys_m j = Some y_m -> P j y_m.
Proof.
  intros args margs P H. revert P.
  induction H as [ | a mg args margs Ha H IH]; intros P Hp.
  - exists [], []. split; [reflexivity | split; [constructor | ]].
    intros [ | j] y_m Hj; discriminate.
  - destruct (Hp 0%nat a mg eq_refl Ha) as (y & y_m & Ey & Hy & Hp0).
    injection Ey as ->.
    destruct (IH (fun j => P (S j))
                (fun j a' mg' Hj Ha' => Hp (S j) a' mg' Hj Ha'))
      as (ys & ys_m & -> & Hys & Hps).
    exists (y :: ys), (y_m :: ys_m).
    split; [reflexivity | split; [constructor; assumption | ]].
    intros [ | j] y_m' Hj; cbn in Hj.
    + injection Hj as <-. exact Hp0.
    + exact (Hps j y_m' Hj).
Qed.

Theorem rebuild_switch_merged : rebuild_switch_merged_statement.
Proof.
  intros R X S U SU C A Ls T TM SW SWU MU good tenv after names s_m arms_m
    data uacc after_rebuild Q Hdesc Htraps Harms Hall Hone Hinv Hreb Hans
    Hnames Hafter.
  destruct Hdesc as (c_m & kept & (Hscr & _ & Hfa) & Hcan & Hkept & Hothers).
  destruct data as [arms cdbg scr sty sh te cse].
  unfold all_stay, one_continuation, merge_invariant in *.
  cbn [Simplify.decl.Simplified_expr.arms
       Simplify.decl.Simplified_expr.scrutinee
       Simplify.decl.Simplified_expr.condition_dbg
       Simplify.decl.Simplified_expr.typing_env_before_switch]
    in Hscr, Hfa, Harms, Hall, Hone, Hinv.
  set (l := ti_bindings S _ arms) in *.
  assert (Hsl : StronglySorted
                  (fun b1 b2 => (ti_value S (fst b1) < ti_value S (fst b2))%Z)
                  l) by exact (ti_sorted R X S SW _ arms).
  assert (Hok : forall b, In b l ->
                  arm_up_ok X U uacc (snd b)
                  /\ snd (ac_parts X (data_action (snd b))) = None).
  { intros b Hb. split; [exact (Harms b Hb) | ].
    destruct (Forall2_in_l _ _ _ Hfa b Hb) as ([[d ac] e] & Hin & Hrd).
    cbv beta iota in Hrd.
    destruct (Hkept d ac e Hin) as [Hfind _].
    exact (proj1 (proj2 (kept_arm_reads R X S b d ac e Hrd
                           (Htraps d ac (find_arm_in d arms_m ac Hfind))))). }
  unfold Simplify.Simplify_switch_expr.rebuild_switch.
  m_pure.
  eapply if_returns_bind; [apply returns_answer | intros mw Hmw].
  eapply if_returns_bind with (R := rebuilt_inv X S uacc l).
  { apply (if_returns_as_run _ _ _
             (fun n s => ti_fold R X S SW _ _ _ _ _ n s)).
    apply fold_bindings_inv.
    - intros seen e rest st El Hinv'.
      exact (rebuild_arm_step R X S U SU C A T TM SW SWU uacc l Hsl Hok
               seen e rest st El Hinv').
    - cbn. split; [reflexivity | split; [ | split]].
      + intros b'. rewrite (ti_empty R X S SW). intros [].
      + intros b [].
      + intros b []. }
  intros [nlc m ms] (-> & Hfrom & Hto & Hmerge). cbv beta iota.
  m_with (ti_cardinal R X S SW _ m) as n Hn.
  cbv beta in Hn. subst n.
  destruct Hone as (Hne & Hsame).
  destruct ms as [ | c args | ]; cbn [merge_inv] in Hmerge.
  { exfalso. destruct l as [ | b0 l0] eqn:El; [exact (Hne eq_refl) | ].
    exact (Hmerge b0 (or_introl eq_refl) (Hall b0 (or_introl eq_refl))). }
  2:{ exfalso. destruct Hmerge as (b1 & b2 & H1 & H2 & _ & _ & Hd).
      exact (Hd (Hsame b1 b2 H1 H2)). }
  destruct Hmerge as ((b0 & Hb0 & Hs0) & Hallc & sl & Hsls & Hma).
  assert (Hsl_c : forall b, In b sl -> data_arm_continuation X (snd b) = c).
  { intros [i1 a1] Hb1.
    destruct (filtered_from _ _ _ Hsls i1 a1 Hb1)
      as (a0 & Hin0 & [(Hst0 & E') | (_ & E')]); [ | discriminate E'].
    injection E' as <-. exact (Hallc _ Hin0 Hst0). }
  (* THE MERGE: every argument is invariant. *)
  eapply if_returns_bind with
    (R := fun o =>
            exists r margs,
              answer_of (Simplify.decl.Upwards_acc.required_names uacc) r
              /\ o = Some (c, margs)
              /\ Forall2
                   (fun arg mg =>
                      answer_of
                        (Simplify.Simplify_switch_expr
                           .recognize_mergeable_argument mw scr r cdbg arg)
                        (Some mg))
                   args margs).
  { m_with (length_answers Ls args) as na Hna. cbv beta in Hna. subst na.
    repeat m_assoc.
    eapply if_returns_bind; [apply returns_answer | intros r Hr].
    assert (Hsome : forall arg, In arg args ->
              if_returns
                (Simplify.Simplify_switch_expr.recognize_mergeable_argument
                   mw scr r cdbg arg)
                (fun o => o <> None)).
    { intros arg Harg. destruct (In_nth_error args arg Harg) as (j & Hj).
      eapply if_returns_weaken;
        [exact (Hinv sl args mw r Hsls Hma Hmw Hr j arg Hj) | ].
      intros o (y & y_m & -> & _). discriminate. }
    eapply if_returns_bind;
      [exact (filter_map_all Ls _ args Hsome) | intros margs Hfm].
    eapply if_returns_bind;
      [apply (list_compare_length_eq R X U MU _ margs (Z.of_nat (length args)));
       rewrite (Forall2_length Hfm); reflexivity
      | intros cmp Hcmp].
    cbv beta in Hcmp. subst cmp. unfold and_then. rewrite Z.eqb_refl.
    eapply if_returns_bind;
      [apply (list_for_all_false R X U MU) | intros bq Hbq].
    destruct bq.
    - m_ret. exists r, margs. split; [exact Hr | split; [reflexivity | ]].
      exact Hfm.
    - exfalso. destruct (Hbq eq_refl) as (mg & Hmg & Hf).
      destruct (Forall2_in_r _ _ _ Hfm mg Hmg) as (arg & Harg & Hans1).
      destruct (In_nth_error args arg Harg) as (j & Hj).
      destruct (answer_if_returns _ _ _ Hans1
                  (Hinv sl args mw r Hsls Hma Hmw Hr j arg Hj))
        as (y & y_m & Ey & _).
      injection Ey as ->.
      unfold Simplify.Simplify_switch_expr.enough_arms in Hf.
      apply answer_ret in Hf. discriminate Hf. }
  intros o (r & margs & Hr & -> & Hfm). cbv beta iota.
  (* The invariant simples, and what they read as. *)
  destruct (invariant_answers _ R args margs
              (fun j y_m =>
                 forall b a a_m d ac tenv_b,
                   In b sl ->
                   nth_error (data_arm_args X (snd b)) j = Some a ->
                   simple_reads R a a_m ->
                   data_arm_reads R X S b d ac tenv_b ->
                   FlambdaModelExitsSpec.simple_as good tenv_b a_m y_m)
              Hfm
              (fun j a mg Hj Ha =>
                 answer_if_returns _ _ _ Ha
                   (Hinv sl args mw r Hsls Hma Hmw Hr j a Hj)))
    as (ys & ys_m & -> & Hys & Hyp).
  (* An arm is rebuilt. *)
  destruct (Z.of_nat (length (ti_bindings S _ m)) <? 1)%Z eqn:E.
  { exfalso. apply Z.ltb_lt in E.
    destruct (Hto b0 Hb0 Hs0) as (b0' & Hb0' & _).
    destruct (ti_bindings S _ m); [destruct Hb0' | cbn in E; lia]. }
  cbv zeta iota. m_assoc.
  m_with (notify_removed_keeps R X S U SU SWU
            Simplify.decl.Removed_operations.branch uacc)
    as u0 (Hu0a & Hu0b & Hu0c).
  set (ac_m := FlambdaApplyContExpr.Apply_cont_expr (cont_of X c) ys_m None).
  m_assoc.
  match goal with
  | |- if_returns (bind (?F _ []) _) _ => set (FF := F)
  end.
  assert (HF : forall ys0 ar zs_m,
            Forall2 (simple_reads R) (rev ar ++ ys0) zs_m ->
            if_returns
              (FF (map Simplify.Simplify_switch_expr.Invariant_argument
                     ys0) ar)
              (fun rb =>
                 exists re no,
                   rebuilt_reads X re
                     (FlambdaTermLanguage.Apply_cont
                        (FlambdaApplyContExpr.Apply_cont_expr (cont_of X c) zs_m
                           None))
                   /\ names_read U no
                        (free_variables_of_apply_cont
                           (FlambdaApplyContExpr.Apply_cont_expr (cont_of X c) zs_m
                              None))
                   /\ forall u a b d e,
                        if_returns (rb u a b d e)
                          (fun p =>
                             fst p = re
                             /\ Simplify.env.Upwards_acc.uenv
                                  (ua_text X (snd p))
                                = Simplify.env.Upwards_acc.uenv
                                    (ua_text X u)
                             /\ Simplify.env.Upwards_acc.creation_dacc
                                  (ua_text X (snd p))
                                = Simplify.env.Upwards_acc.creation_dacc
                                    (ua_text X u)
                             /\ forall x,
                                  In x (names_of U
                                          (Simplify.env.Upwards_acc
                                             .name_occurrences
                                             (ua_text X (snd p))))
                                  <-> In x (names_of U
                                              (Simplify.env.Upwards_acc
                                                 .name_occurrences
                                                 (ua_text X u)))
                                      \/ In x (names_of U no)))).
  { induction ys0 as [ | y ys0 IH]; intros ar zs_m Hz.
    - unfold FF. cbn [map]. cbv fix beta.
      m_with (list_rev R X U MU _ ar) as a1 Ha1. cbv beta in Ha1. subst a1.
      m_assoc. m_any ue. m_any is_cold.
      m_with (ac_create R X U MU None c (rev ar)
                Simplify.decl.Debuginfo.none) as ac Hac.
      assert (Hacr : apply_cont_reads R X ac
                       (FlambdaApplyContExpr.Apply_cont_expr (cont_of X c) zs_m
                          None)).
      { unfold apply_cont_reads. rewrite Hac. cbn.
        rewrite app_nil_r in Hz.
        split; [reflexivity | split; [exact Hz | exact I]]. }
      m_with (re_create_apply_cont R X U TM is_cold ac _ Hacr) as re Hre.
      m_with (ac_free_names R X U TM ac _ Hacr) as no Hno.
      m_any size.
      unfold Simplify.Simplify_switch_expr.return_. m_ret.
      exists re, no.
      split; [exact Hre | split; [exact Hno | ]].
      intros u a b d e. cbv beta.
      m_with (notify_added_keeps R X S U SU SWU size u)
        as u1 (H1a & H1b & H1c).
      m_with (add_free_names_adds R X U T TM u1 no) as u2 (H2a & H2b & H2c).
      m_ret. cbn [fst snd].
      split; [reflexivity | ].
      split; [rewrite H2a; exact H1a | split; [rewrite H2b; exact H1b | ]].
      intros x. rewrite H2c, H1c. reflexivity.
    - (* One step of the fix that the goal shows, and the fix folded back
         under its name. *)
      cbn [map]. unfold FF. cbv fix beta iota. fold FF.
      unfold Simplify.Simplify_switch_expr.rebuild_mergeable_argument.
      cbv zeta beta iota.
      apply IH. cbn [rev]. rewrite <- app_assoc. exact Hz. }
  m_with (HF ys [] ys_m Hys) as rb (re & no & Hre & Hno & Hrb).
  unfold Simplify.Simplify_switch_expr.run.
  eapply if_returns_bind; [exact (Hrb _ _ _ _ _) | ].
  intros [re' u2] (Hre' & Hu2a & Hu2b & Hu2c).
  cbn [fst snd] in Hre', Hu2a, Hu2b, Hu2c. subst re'.
  try m_pure.
  m_with (eb_bind_let_conts_nil R X S U SU SWU u2 re) as p Hp.
  cbv beta in Hp. subst p. cbv beta iota.
  apply (Hafter re u2 (FlambdaTermLanguage.Apply_cont ac_m) Hre).
  - apply switch_rebuilt_one. intros d ac Hfind.
    destruct (kept_dec d kept) as [(a & e & Hin) | Hnone];
      [ | left; exact (Hothers d ac Hfind Hnone)].
    right. destruct (Hkept d a e Hin) as [Hfa_d Hstart].
    rewrite Hfind in Hfa_d. injection Hfa_d as <-.
    exists good, e. split; [exact Hstart | ].
    destruct (Forall2_in_r _ _ _ Hfa _ Hin) as (b & Hb & Hrd).
    cbv beta iota in Hrd.
    pose proof (Htraps d ac (find_arm_in d arms_m ac Hfind)) as Htrap.
    destruct (kept_arm_reads R X S b d ac e Hrd Htrap)
      as (Hi & Htr & ac' & Hrac & Hk & Hac' & Hcanon).
    pose proof (stays_filtered_in X uacc l sl b Hsls Hb (Hall b Hb)) as Hbsl.
    unfold ac_m. rewrite <- (Hsl_c b Hbsl), Hk, <- Htrap.
    apply rebuilt_as.
    + intros statics vars valuation Hst.
      pose proof (starts_satisfies good e statics vars valuation Hst) as Hsat.
      rewrite <- (canonical_in_terms_simples e statics vars _ _ Hsat Hcanon).
      apply eval_simples_as.
      pose proof Hrac as Hr'. unfold apply_cont_reads in Hr'.
      destruct (ac_parts X (data_action (snd b))) as [[k0 dargs] t0] eqn:Hp.
      destruct Hr' as (_ & Hrargs & _).
      assert (Hdargs : data_arm_args X (snd b) = dargs)
        by (unfold data_arm_args; rewrite Hp; reflexivity).
      apply Forall2_of_nth.
      * rewrite <- (Forall2_length Hrargs), <- (Forall2_length Hys),
          <- Hdargs, (proj1 Hma b Hbsl), (Forall2_length Hfm), length_map.
        reflexivity.
      * intros j a_m y_m Ha Hy.
        destruct (Forall2_nth_error_r _ _ _ Hrargs j a_m Ha)
          as (a & Hdj & Hra).
        rewrite <- Hdargs in Hdj.
        exact (Hyp j y_m Hy b a a_m d ac e Hbsl Hdj Hra Hrd statics vars
                 valuation Hst).
    + intros vars w o Hw. rewrite <- Hk in Hw.
      exact (proj1 (Hans _ vars w o Hw) (Hall b Hb)).
  - unfold ue_of. rewrite Hu2a, Hu0a. reflexivity.
  - rewrite Hu2b, Hu0b. reflexivity.
  - unfold uacc_names, names_read in *. intros x.
    rewrite Hu2c, Hu0c. cbn [free_variables_of_expr].
    rewrite in_app_iff, (Hnames x), (Hno x). reflexivity.
Qed.

(* ======================================================================== *)
(* Part 7                                                                   *)
(* ======================================================================== *)

(* Where the [Apply_cont] of every rebuilt arm has the parts of
   [action] ([ac_parts]), each arm of the model is not taken, or is
   rebuilt to the [Apply_cont] that is the reading of [action]. *)
Lemma collapse_rebuilt (R : readings) (X : expr_readings) (S : switch_readings)
    (good : FlambdaTypingEnv.Typing_env.t -> FlambdaValueSpec.static_env ->
            FlambdaSemanticsStateSpec.env -> Prop)
    (tenv : FlambdaTypingEnv.Typing_env.t)
    (after : FlambdaModelExitsSpec.answers) (s_m : FlambdaIdentifiers.simple)
    (arms_m : list (Z * FlambdaApplyContExpr.apply_cont))
    (kept : list (Z * FlambdaApplyContExpr.apply_cont
                  * FlambdaTypingEnv.Typing_env.t))
    (uacc : Simplify.decl.Upwards_acc.t)
    (l : list (Simplify.decl.Target_ocaml_int.t
               * Simplify.decl.Simplified_expr.arms_tuple))
    (bm : list (Simplify.decl.Target_ocaml_int.t
                * Simplify.decl.Switch_arm.t))
    (action : Simplify.decl.Apply_cont_expr.t)
    (ac'' : FlambdaApplyContExpr.apply_cont) :
  Forall2
    (fun arm kept_arm =>
       let '(i_m, ac_m, tenv_i) := kept_arm in
       data_arm_reads R X S arm i_m ac_m tenv_i) l kept ->
  (forall b, In b l -> stays X uacc (data_arm_continuation X (snd b))) ->
  (forall (d : Z) (ac_m : FlambdaApplyContExpr.apply_cont)
          (tenv_d : FlambdaTypingEnv.Typing_env.t),
     In (d, ac_m, tenv_d) kept ->
     FlambdaSemanticsSwitchSpec.find_arm d arms_m = Some ac_m
     /\ FlambdaModelExitsSpec.arm_starts good good tenv s_m d tenv_d) ->
  (forall (d : Z) (ac_m : FlambdaApplyContExpr.apply_cont),
     FlambdaSemanticsSwitchSpec.find_arm d arms_m = Some ac_m ->
     (forall a e, ~ In (d, a, e) kept) ->
     FlambdaModelExitsSpec.arm_not_taken good tenv s_m d) ->
  (forall (d : Z) (ac_m : FlambdaApplyContExpr.apply_cont),
     In (d, ac_m) arms_m -> FlambdaApplyContExpr.ac_trap_action ac_m = None) ->
  uacc_answers X uacc after ->
  (forall b, In b l ->
     stays X uacc (data_arm_continuation X (snd b)) ->
     exists b', In b' bm /\ fst b' = fst b
                /\ ac_parts X (arm_action S (snd b'))
                   = ac_parts X (data_action (snd b))) ->
  (forall b', In b' bm ->
     ac_parts X (arm_action S (snd b')) = ac_parts X action) ->
  apply_cont_reads R X action ac'' ->
  forall (d : Z) (ac : FlambdaApplyContExpr.apply_cont),
    FlambdaSemanticsSwitchSpec.find_arm d arms_m = Some ac ->
    FlambdaModelExitsSpec.arm_not_taken good tenv s_m d
    \/ exists (good' : FlambdaTypingEnv.Typing_env.t ->
                       FlambdaValueSpec.static_env ->
                       FlambdaSemanticsStateSpec.env -> Prop)
         (tenv' : FlambdaTypingEnv.Typing_env.t),
         FlambdaModelExitsSpec.arm_starts good good' tenv s_m d tenv'
         /\ FlambdaModelExitsSpec.rebuilt_under good' tenv' after
              (FlambdaTermLanguage.Apply_cont ac) (FlambdaTermLanguage.Apply_cont ac'').
Proof.
  intros Hfa Hall Hkept Hothers Htraps Hans Hto Hact Hr'' d ac Hfind.
  destruct (kept_dec d kept) as [(a & e & Hin) | Hnone];
    [ | left; exact (Hothers d ac Hfind Hnone)].
  right. destruct (Hkept d a e Hin) as [Hfa_d Hstart].
  rewrite Hfind in Hfa_d. injection Hfa_d as <-.
  exists good, e. split; [exact Hstart | ].
  destruct (Forall2_in_r _ _ _ Hfa _ Hin) as (b & Hb & Hrd).
  cbv beta iota in Hrd.
  destruct (kept_arm_reads R X S b d ac e Hrd
              (Htraps d ac (find_arm_in d arms_m ac Hfind)))
    as (Hi & Htr & ac' & Hr & Hk & Hac' & Hcan).
  pose proof (Hall b Hb) as Hst.
  destruct (Hto b Hb Hst) as (b' & Hb' & _ & Hp).
  apply (apply_cont_reads_parts R X _ _ _ (eq_sym (Hact b' Hb'))) in Hr''.
  apply (apply_cont_reads_parts R X _ _ _ Hp) in Hr''.
  rewrite (apply_cont_reads_functional R X _ _ _ Htr Hr'' Hr), Hac'.
  apply rebuilt_stays; [exact Hcan | ].
  intros vars w o Hw. rewrite <- Hk in Hw.
  exact (proj1 (Hans _ vars w o Hw) Hst).
Qed.

Theorem rebuild_switch_stay : rebuild_switch_stay_statement.
Proof.
  intros R X S U SU C A Ls T TM SW SWU MU good tenv after names s_m arms_m data
    uacc after_rebuild Q Hdesc Htraps Harms Hall Hmf Hreb Hans Hnames Hafter.
  destruct Hdesc as (c_m & kept & (Hscr & _ & Hfa) & Hcan & Hkept & Hothers).
  destruct data as [arms cdbg scr sty sh te cse].
  cbn [Simplify.decl.Simplified_expr.arms
       Simplify.decl.Simplified_expr.scrutinee] in Hscr, Hfa, Harms.
  unfold all_stay in Hall. cbn [Simplify.decl.Simplified_expr.arms] in Hall.
  unfold merge_fails in Hmf.
  cbn [Simplify.decl.Simplified_expr.arms
       Simplify.decl.Simplified_expr.scrutinee
       Simplify.decl.Simplified_expr.condition_dbg
       Simplify.decl.Simplified_expr.typing_env_before_switch] in Hmf.
  set (l := ti_bindings S _ arms) in *.
  assert (Hsl : StronglySorted
                  (fun b1 b2 => (ti_value S (fst b1) < ti_value S (fst b2))%Z)
                  l) by exact (ti_sorted R X S SW _ arms).
  assert (Hok : forall b, In b l ->
                  arm_up_ok X U uacc (snd b)
                  /\ snd (ac_parts X (data_action (snd b))) = None).
  { intros b Hb. split; [exact (Harms b Hb) | ].
    destruct (Forall2_in_l _ _ _ Hfa b Hb) as ([[d ac] e] & Hin & Hrd).
    cbv beta iota in Hrd.
    destruct (Hkept d ac e Hin) as [Hfind _].
    exact (proj1 (proj2 (kept_arm_reads R X S b d ac e Hrd
                           (Htraps d ac (find_arm_in d arms_m ac Hfind))))). }
  assert (Hcase : forall b, In b l ->
                    stays X uacc (data_arm_continuation X (snd b))
                    \/ unreachable X uacc (data_arm_continuation X (snd b))).
  { intros b Hb. left. exact (Hall b Hb). }
  unfold Simplify.Simplify_switch_expr.rebuild_switch.
  m_pure.
  eapply if_returns_bind; [apply returns_answer | intros mw Hmw].
  eapply if_returns_bind with (R := rebuilt_inv X S uacc l).
  { apply (if_returns_as_run _ _ _
             (fun n s => ti_fold R X S SW _ _ _ _ _ n s)).
    apply fold_bindings_inv.
    - intros seen e rest st El Hinv.
      exact (rebuild_arm_step R X S U SU C A T TM SW SWU uacc l Hsl Hok
               seen e rest st El Hinv).
    - cbn. split; [reflexivity | split; [ | split]].
      + intros b'. rewrite (ti_empty R X S SW). intros [].
      + intros b [].
      + intros b []. }
  intros [nlc m ms] (-> & Hfrom & Hto & Hmerge). cbv beta iota.
  m_with (ti_cardinal R X S SW _ m) as n Hn.
  cbv beta in Hn. subst n.
  eapply if_returns_bind with
    (R := fun o : option (Simplify.decl.Continuation.t
                          * list Simplify.Simplify_switch_expr
                                   .mergeable_argument) => o = None).
  { destruct ms as [ | c args | ]; cbv iota;
      [m_ret; reflexivity | | m_ret; reflexivity].
    (* Mergeable: the merge fails. *)
    destruct Hmerge as ((b0 & Hb0 & Hs0) & Hallc & sl & Hsls & Hma).
    assert (Hsl_ne : sl <> []).
    { destruct b0 as [i0 a0].
      destruct (filtered_in _ _ _ Hsls i0 a0 Hb0)
        as [[(_ & E') | (Hn & _)] | (a' & Ha' & _)];
        [discriminate E' | contradiction | ].
      intros E'. rewrite E' in Ha'. destruct Ha'. }
    assert (Hsl_c : forall b, In b sl -> data_arm_continuation X (snd b) = c).
    { intros [i1 a1] Hb1.
      destruct (filtered_from _ _ _ Hsls i1 a1 Hb1)
        as (a0 & Hin0 & [(Hst0 & E') | (_ & E')]); [ | discriminate E'].
      injection E' as <-. exact (Hallc _ Hin0 Hst0). }
    m_with (length_answers Ls args) as na Hna. cbv beta in Hna. subst na.
    repeat m_assoc.
    eapply if_returns_bind; [apply returns_answer | intros r Hr].
    eapply if_returns_bind;
      [apply (filter_map_facts Ls) | intros margs (Hle & Heq & Hfrm)].
    eapply if_returns_bind;
      [apply (list_compare_length_with R X S U SU SWU) | intros cmp Hcmp].
    unfold and_then.
    destruct (cmp =? 0)%Z eqn:Ec; [ | m_pure; m_ret; reflexivity].
    apply Z.eqb_eq in Ec. specialize (Hcmp Ec). apply Nat2Z.inj in Hcmp.
    eapply if_returns_bind;
      [apply (list_for_all R X S U SU SWU) | intros bq Hbq].
    destruct bq; [ | m_ret; reflexivity].
    exfalso. specialize (Hbq eq_refl).
    pose proof (Hmf sl args mw r Hsls Hsl_ne
                  (fun b1 b2 H1 H2 =>
                     eq_trans (Hsl_c b1 H1) (eq_sym (Hsl_c b2 H2)))
                  Hma Hmw Hr) as Hmf'.
    cbv zeta in Hmf'.
    destruct Hmf' as [(arg & Harg & Hnone) | (Hlt3 & Hne0 & Hall3)].
    - destruct (Heq Hcmp arg Harg) as (y & Hy).
      pose proof (answer_if_returns _ _ _ Hy Hnone) as E'. discriminate E'.
    - destruct margs as [ | y margs'].
      { destruct args; [exact (Hne0 eq_refl) | discriminate Hcmp]. }
      destruct (Hfrm y (or_introl eq_refl)) as (arg & Harg & Hy).
      pose proof (answer_if_returns _ _ _ Hy (Hall3 arg Harg)) as Hk.
      cbv beta iota in Hk.
      pose proof (Hbq y (or_introl eq_refl)) as Htrue.
      assert (Hlen : (length (ti_bindings S _ m) <= length sl)%nat).
      { rewrite <- (length_map (fun b => ti_value S (fst b))
                      (ti_bindings S _ m)),
                <- (length_map (fun b => ti_value S (fst b)) sl).
        apply NoDup_incl_length.
        - exact (sorted_nodup S _ (ti_sorted R X S SW _ m)).
        - intros v Hv. apply in_map_iff in Hv.
          destruct Hv as (b' & <- & Hb').
          destruct (Hfrom b' Hb') as ([i a] & Hb & Hfst & Hst & _).
          destruct (filtered_in _ _ _ Hsls i a Hb)
            as [[(_ & E') | (Hns' & _)] | (a' & Ha' & _)];
            [discriminate E' | contradiction | ].
          apply in_map_iff. exists (i, a'). split; [ | exact Ha'].
          cbn [fst] in Hfst |- *. rewrite Hfst. reflexivity. }
      destruct y; try contradiction;
        unfold Simplify.Simplify_switch_expr.enough_arms in Htrue;
        apply answer_ret in Htrue; unfold i3 in Htrue;
        symmetry in Htrue; apply Z.geb_le in Htrue; lia. }
  intros o Ho. subst o. cbv beta iota.
  destruct (Z.of_nat (length (ti_bindings S _ m)) <? 1)%Z eqn:E.
  (* No arm rebuilt: [Invalid]. *)
  - cbv iota.
    assert (Em : ti_bindings S _ m = []).
    { apply Z.ltb_lt in E.
      destruct (ti_bindings S _ m); [reflexivity | cbn in E; lia]. }
    eapply if_returns_bind with
      (R := fun p => rebuilt_reads X (fst p) FlambdaTermLanguage.Invalid
                     /\ ua_keeps X uacc (snd p)).
    { m_with (notify_removed_keeps R X S U SU SWU
                Simplify.decl.Removed_operations.branch uacc) as u Hu.
      m_with (re_create_invalid R X U TM
                Simplify.decl.Flambda.Invalid.Zero_switch_arms) as re Hre.
      m_ret. split; [exact Hre | exact Hu]. }
    intros [re u] (Hre & Hu1 & Hu2 & Hu3). cbv beta iota.
    cbn [fst snd] in Hre, Hu1, Hu2, Hu3.
    m_with (eb_bind_let_conts_nil R X S U SU SWU u re) as p Hp.
    cbv beta in Hp. subst p. cbv beta iota.
    apply (Hafter re u FlambdaTermLanguage.Invalid Hre).
    + refine (switch_rebuilt_one good tenv after s_m arms_m
                FlambdaTermLanguage.Invalid _).
      intros d ac Hfind.
      assert (Har : arms_read R X S (ti_bindings S _ m) []).
      { rewrite Em. constructor. }
      exact (arms_rebuilt R X S U good tenv after s_m arms_m kept uacc l
               (ti_bindings S _ m) [] Hfa Hsl (ti_sorted R X S SW _ m) Hcase
               Hkept Hothers Htraps Hans Hfrom Hto Har d ac Hfind).
    + unfold ue_of. rewrite Hu1. reflexivity.
    + exact Hu2.
    + unfold uacc_names, names_read in *. rewrite Hu3.
      cbn [FlambdaBindersSpec.free_variables_of_expr]. rewrite app_nil_r.
      exact Hnames.
  (* Arms rebuilt: a [Switch]. *)
  - cbv zeta beta iota.
    destruct (Forall2_of_exists
                (fun b' x =>
                   ti_value S (fst b') = fst x
                   /\ apply_cont_reads R X (arm_action S (snd b')) (snd x))
                (ti_bindings S _ m)) as (arms'_m & Har).
    { intros b' Hb'. destruct (Hfrom b' Hb') as (b & Hb & _ & _ & Hp).
      destruct (Forall2_in_l _ _ _ Hfa b Hb) as ([[d ac] e] & Hin & Hrd).
      cbv beta iota in Hrd.
      destruct (Hkept d ac e Hin) as [Hfind _].
      destruct (kept_arm_reads R X S b d ac e Hrd
                  (Htraps d ac (find_arm_in _ _ _ Hfind)))
        as (_ & _ & ac' & Hr & _).
      exists (ti_value S (fst b'), ac'). split; [reflexivity | ].
      exact (apply_cont_reads_parts R X _ _ _ (eq_sym Hp) Hr). }
    change (arms_read R X S (ti_bindings S _ m) arms'_m) in Har.
    m_assoc.
    eapply if_returns_bind with
      (R := fun p => exists e',
              rebuilt_post X U uacc names e' p
              /\ FlambdaModelExitsSpec.rebuilt_under good tenv after
                   (FlambdaTermLanguage.Switch s_m arms_m) e').
    { refine (rat_if_returns _ _ _
                (fun p => exists e',
                   rebuilt_post X U uacc names e' p
                   /\ FlambdaModelExitsSpec.rebuilt_under good tenv after
                        (FlambdaTermLanguage.Switch s_m arms_m) e')
                (text_eb_create_switch R X S U SU SWU uacc cdbg scr m) _).
      unfold Simplify.Expr_builder.create_switch.
      m_with (ti_cardinal R X S SW _ m) as n Hn. cbv beta in Hn. subst n.
      rewrite E. cbv zeta iota.
      m_with (ti_get_singleton R X S SW _ m) as gs Hgs.
      destruct gs as [b | ]; cbv iota.
      { destruct b as [i0 arm0]. cbv iota.
        m_with (arm_get_action R X S SW arm0) as ac Hac.
        cbv beta in Hac. subst ac.
        (* One [Apply_cont]: the steps of the goal, one by one. *)
        assert (Hact : forall b', In b' (ti_bindings S _ m) ->
                         arm_action S (snd b') = arm_action S arm0).
        { intros b' Hb'. rewrite Hgs in Hb'. destruct Hb' as [<- | []].
          reflexivity. }
        destruct (arms_read_in R X S _ arms'_m Har i0 arm0
                    ltac:(rewrite Hgs; left; reflexivity))
          as (ac'' & _ & Hr'').
        repeat m_assoc.
        m_with (ac_import_free_names R X U MU (arm_action S arm0) ac'' Hr'')
          as no Hno.
        repeat m_assoc.
        m_with (add_free_names_adds R X U T TM uacc no)
          as u1 (Hu1a & Hu1b & Hu1c).
        repeat m_assoc. m_any size. repeat m_assoc.
        m_with (notify_added_keeps R X S U SU SWU size u1)
          as u2 (Hu2a & Hu2b & Hu2c).
        repeat m_assoc. m_any c0. repeat m_assoc. m_any ue. m_any is_cold.
        m_with (re_create_apply_cont R X U TM is_cold (arm_action S arm0) ac''
                  Hr'')
          as re Hre.
        m_ret. exists (FlambdaTermLanguage.Apply_cont ac''). split.
        - unfold rebuilt_post. cbn [fst snd]. split; [exact Hre | ].
          split; [rewrite Hu2a; exact Hu1a | ].
          split; [rewrite Hu2b; exact Hu1b | ].
          unfold uacc_names, names_read in *. intros x.
          rewrite Hu2c, Hu1c, in_app_iff, (Hnames x), (Hno x).
          reflexivity.
        - refine (switch_rebuilt_one good tenv after s_m arms_m _ _).
          intros d ac Hfind.
          exact (collapse_rebuilt R X S good tenv after s_m arms_m kept uacc l
                   _ _ ac'' Hfa Hall Hkept Hothers
                   Htraps Hans Hto
                   (fun b' Hb' => f_equal (ac_parts X) (Hact b' Hb')) Hr'' d ac
                   Hfind).
      }
      eapply if_returns_bind with
        (R := fun s => forall b', In b' (ti_bindings S _ m) ->
                         set_has_parts X SU s (arm_action S (snd b'))).
      { apply (if_returns_as_run _ _ _
                 (fun n s => ti_fold R X S SW _ _ _ _ _ n s)).
        apply (fold_bindings_inv _
                 (fun seen s =>
                    forall b', In b' seen ->
                      set_has_parts X SU s (arm_action S (snd b')))).
        - intros seen e rest s0 El Hinv.
          m_with (arm_get_action R X S SW (snd e)) as ac Hac.
          cbv beta in Hac. subst ac.
          m_weaken (ac_set_add R X S U SU SWU (arm_action S (snd e)) s0)
            as s1 Hs1.
          intros b' Hb'.
          destruct (in_seen_last _ _ _ Hb') as [Hb | ->];
            [exact (set_has_parts_kept X SU s0 s1 _ (proj1 Hs1) (Hinv b' Hb))
            | exact (proj2 (proj2 Hs1))].
        - intros b' []. }
      intros s Hs.
      m_with (ac_set_get_singleton R X S U SU SWU s) as o Ho.
      destruct o as [a0 | ]; cbv iota.
      { (* One [Apply_cont]: the steps of the goal, one by one. *)
        assert (Hact : forall b', In b' (ti_bindings S _ m) ->
                         ac_parts X (arm_action S (snd b')) = ac_parts X a0)
          by (intros b' Hb'; exact (set_singleton_parts X SU s a0 _ Ho
                                      (Hs b' Hb'))).
        destruct (ti_bindings S _ m) as [ | [i' arm'] bm] eqn:Em;
          [cbn in E; discriminate E | ].
        destruct (arms_read_in R X S _ arms'_m Har i' arm' (or_introl eq_refl))
          as (ac'' & _ & Hr'').
        pose proof (Hact (i', arm') (or_introl eq_refl)) as Ha'.
        cbn [snd] in Ha'. apply (apply_cont_reads_parts R X _ _ _ Ha') in Hr''.
        repeat m_assoc.
        m_with (ac_import_free_names R X U MU a0 ac'' Hr'') as no Hno.
        repeat m_assoc.
        m_with (add_free_names_adds R X U T TM uacc no)
          as u1 (Hu1a & Hu1b & Hu1c).
        repeat m_assoc. m_any size. repeat m_assoc.
        m_with (notify_added_keeps R X S U SU SWU size u1)
          as u2 (Hu2a & Hu2b & Hu2c).
        repeat m_assoc. m_any c0. repeat m_assoc. m_any ue. m_any is_cold.
        m_with (re_create_apply_cont R X U TM is_cold a0 ac'' Hr'')
          as re Hre.
        m_ret. exists (FlambdaTermLanguage.Apply_cont ac''). split.
        - unfold rebuilt_post. cbn [fst snd]. split; [exact Hre | ].
          split; [rewrite Hu2a; exact Hu1a | ].
          split; [rewrite Hu2b; exact Hu1b | ].
          unfold uacc_names, names_read in *. intros x.
          rewrite Hu2c, Hu1c, in_app_iff, (Hnames x), (Hno x).
          reflexivity.
        - refine (switch_rebuilt_one good tenv after s_m arms_m _ _).
          intros d ac Hfind.
          exact (collapse_rebuilt R X S good tenv after s_m arms_m kept uacc l
                   _ _ ac'' Hfa Hall Hkept Hothers
                   Htraps Hans Hto Hact Hr'' d ac Hfind).
      }
      m_with (switch_create R X S U SU SWU cdbg scr m) as sw Hsw.
      assert (Hswr : switch_reads R X S sw c_m arms'_m).
      { unfold switch_reads. rewrite Hsw. split; [exact Hscr | exact Har]. }
      repeat m_assoc.
      m_with (switch_free_names R X S U SU SWU sw c_m arms'_m Hswr) as no Hno.
      repeat m_assoc.
      m_with (add_free_names_adds R X U T TM uacc no)
        as u1 (Hu1a & Hu1b & Hu1c).
      repeat m_assoc.
      m_any size.
      repeat m_assoc.
      m_with (notify_added_keeps R X S U SU SWU size u1)
        as u2 (Hu2a & Hu2b & Hu2c).
      repeat m_assoc.
      m_any is_cold.
      assert (Hreb2 :
                if_returns
                  (Simplify.env.Upwards_acc.are_rebuilding_terms
                     (ua_text X u2))
                  (fun art =>
                     if_returns
                       (Simplify.decl.Are_rebuilding_terms.do_rebuild_terms
                          art)
                       (fun b => b = true))).
      { unfold rebuilds_terms in Hreb.
        unfold Simplify.env.Upwards_acc.are_rebuilding_terms in Hreb |- *.
        rewrite Hu2b, Hu1b. exact Hreb. }
      m_with (rat_if_returns _ _ _ _
                (text_ua_are_rebuilding_terms R X S U SU SWU u2) Hreb2)
        as art Hart.
      cbv beta in Hart.
      m_with (re_create_switch R X S U SU SWU art is_cold sw c_m arms'_m Hart
                Hswr) as re Hre.
      m_ret. exists (FlambdaTermLanguage.Switch c_m arms'_m). split.
      - unfold rebuilt_post. cbn [fst snd]. split; [exact Hre | ].
        split; [rewrite Hu2a; exact Hu1a | ].
        split; [rewrite Hu2b; exact Hu1b | ].
        unfold uacc_names, names_read in *. intros x.
        rewrite Hu2c, Hu1c, in_app_iff, (Hnames x), (Hno x). reflexivity.
      - refine (switch_rebuilt good tenv after s_m c_m arms_m arms'_m
                  (simple_as_canonical good tenv s_m c_m Hcan) _).
        intros d ac Hfind.
        exact (arms_rebuilt R X S U good tenv after s_m arms_m kept uacc l
                 (ti_bindings S _ m) arms'_m Hfa Hsl (ti_sorted R X S SW _ m)
                 Hcase Hkept Hothers Htraps Hans Hfrom Hto Har d ac Hfind). }
    intros [re u] (e' & (Hre & Hu1 & Hu2 & Hu3) & Hrb). cbv beta iota.
    cbn [fst snd] in Hre, Hu1, Hu2, Hu3.
    unfold seq. m_assoc. m_any v. m_pure.
    m_with (eb_bind_let_conts_nil R X S U SU SWU u re) as p Hp.
    cbv beta in Hp. subst p. cbv beta iota.
    apply (Hafter re u e' Hre Hrb).
    + unfold ue_of. rewrite Hu1. reflexivity.
    + exact Hu2.
    + exact Hu3.
Qed.
