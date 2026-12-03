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


(* The proofs of the statements of SimplifyLetStaticCorrectSpec.v.
   Nothing here needs review but that each theorem has the statement of
   its name. Nothing is assumed in this file: the claims are premises of
   the theorems, as the statements have them.

   THE WAY DOWN, as the way down of a [Let] (SimplifyLetCorrectProofs.v,
   whose lemmas of the calls this file uses): the goal of the run form
   is turned into a condition on the end of the run, and the text is
   walked one call at a time; each call of the list of record keeps the
   states, the three that the list has not keep them by the claims;
   what the reading and what the [Let_static] asks say of each answer is
   taken from their nests, at the state at which the call is made. The
   body goes down at a smaller fuel (the way down below); the function
   that it is given makes the simplified [Let] at the state at which it
   is called. The exits are those of the body, by the model's
   [let_static_exits_shown]; the variant is the [Let_static] of the
   variant of the body.

   THE WAY UP, as the way up of a [Let]: the run of [rebuild_expr] that
   returns is unfolded by its equation until it is the run of
   [rebuild_expr] one unit below on the simplified body, with the
   function that calls [rebuild_let]; the way up below gives that run at
   the body; the walk of [rebuild_let] at a [Let_static] gives the rest,
   the fold being asked at the accumulator after the body, whose flow
   result is that of the accumulator given; [let_static_class_rebuilt]
   (SimplifyLetStaticCaseProofs.v, from the model's
   [let_static_bindings_rebuilt]) gives the rebuilding.

   This file follows no file of the compiler: it steps through the Rocq
   text of Simplify by the names of that text and writes out no function
   of it. *)

From Stdlib Require Import ZArith List.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Simplify_expr SimplifyPort.Simplify_let_expr.
From SimplifyPort.decl Require Bound_pattern Closure_info Downwards_acc
  Downwards_env Flambda Lifted_constant_state Named_rewrite_id Or_invalid
  Removed_operations Simplified_expr Simplified_named Simplify_named
  Simplify_named_result.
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
  SimplifyExprFormsSpec SimplifyLetCorrectProofs
  SimplifyLetStaticCaseSpec SimplifyLetStaticCorrectSpec.
From SimplifyPortAgainstModel Require FlambdaModelLetStaticSpec
  FlambdaModelLetStaticProofs SimplifyLetStaticCaseProofs
  SimplifyExprCorrectProofs.
Import ListNotations.
From SimplifyPortAgainstModel Require Import SimplifyExprGeneralChoiceSpec.
From SimplifyPortAgainstModel Require SimplifyExprGeneralChoiceProofs.

(* What a bind answers, after its first part has returned. *)
Lemma wp_bind_after {A B : Type} (m : M A) (k : A -> M B)
    (Q : B -> ocaml_state -> Prop) (n : nat) (s : ocaml_state) (a : A)
    (s' : ocaml_state) :
  run m n s = Returned a s' -> wp (bind m k) Q any_exn n s ->
  wp (k a) Q any_exn n s'.
Proof. intros E H. unfold wp in *. rewrite run_bind, E in H. exact H. Qed.

(* At every choice of the clauses at a direct call: the proof that
   the theorem below had, with the names of the choice at [D]. *)
Theorem simplify_let_static_down_correct_gen : simplify_let_static_down_correct_gen_statement.
Proof.
  intros D starts Rs Xs Ss Gs Us Ws Is Iu Ps PRp PRt good HLt HLr HC.
  unfold correct_down_case_gen, down_case. intros f IH.
  unfold down_at. intros w dacc expr k n s out s' Hok Hpre Hrun.
  destruct Hpre as (Hh & [Hcov Hls] & Hreads & Hacc & Hfits & Huses & Hasks).
  destruct Hls as (bs & b & Hterm).
  destruct Hreads as [PR [HPR HPRt]].
  pose proof (HPR _ HPRt) as Hr. rewrite Hterm in Hr.
  cbv beta iota delta [reads_step_gen reads_clause_gen] in Hr.
  destruct Hasks as [PA [HPA HPAt]].
  pose proof (HPA _ HPAt) as Ha. rewrite Hterm in Ha.
  cbv beta iota delta [asks_step_gen asks_clause_gen] in Ha.
  refine (run_by_wp _ n s out s' _ _ Hrun). clear Hrun.
  pose proof (let_Lr starts) as L.
  held_split L.
  destruct f as [ | f1]; [exact Logic.I | ].
  cbn [SimplifyPort.Simplify_expr.simplify_expr].
  destruct Hr as [Hcl Hr].
  unfold descr_then in Hr.
  unfold let_static_asks_arm, descr_then in Ha.
  eapply (wp_step _ _ _ _ _ _ _ _ (let_keeps_descr starts expr));
    [assumption | walk_side L
    | apply wp_both; [eapply Hr | eapply Ha]; walk_side L | ].
  intros dsc s1 [HR1 HR2] Hok1 Hdsc Hg1 Hst1.
  destruct HR1 as (le & -> & HO1).
  specialize (HR2 le eq_refl).
  assert (Hle : held (record_states starts) s1 le)
    by (apply let_held_let; assumption).
  cbv beta iota.
  destruct f1 as [ | f2]; [exact Logic.I | ].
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
  destruct HO as (bst & Hbp & HD).
  subst bp.
  specialize (HA bst eq_refl).
  held_split L.
  cbv beta. cbn [fst snd].
  unfold SimplifyPort.Simplify_let_expr.simplify_let0. cbv zeta.
  go L (let_keeps_clear starts dacc) with HA as cleared s3 HC3.
  destruct cleared as [dacc0 prior]. cbv beta iota. cbn [fst snd] in HC3.
  held_split L.
  walk2 L (let_keeps_defining_expr starts le) with HD and HC3
    as named s4 HD4 HC4.
  destruct HD4 as (g & -> & Hfrom).
  go L (simplify_named_keeps _ HC dacc0
          (SimplifyPort.decl.Bound_pattern.Static bst)
          (SimplifyPort.decl.Flambda.Static_consts g) f2)
    with (HC4 f2) as answer s5 HC5.
  assert (Hok5 : ok (record_states starts) s5) by assumption.
  assert (Hans5 : held (record_states starts) s5 answer) by assumption.
  destruct answer as [[outcome removed] | g0]; [ | destruct HC5].
  destruct outcome as [r | ]; [ | destruct HC5].
  apply let_held_simplified in Hans5; [ | exact Hok5].
  held_split L.
  assert (Hr5 : held (record_states starts) s5 r)
    by (apply let_held_ok; [exact Hok5 | assumption]).
  cbv beta iota.
  destruct HC5 as [[Hbp HGL] Hafter].
  walk2 L (let_keeps_result_dacc starts r) with HGL and Hafter
    as dacc1 s6 HG6 HA6.
  destruct HG6 as ((bs' & Hrb & Hfl) & Hci6).
  go L (let_keeps_denv starts dacc1) with (wp_self _ _ _) as denv1 s6a Hd1.
  go L (let_keeps_closure_info starts denv1)
    with (wp_bind_after _ _ _ _ _ _ _ Hd1 (Hci6 n _)) as ci s6b Hci.
  go L (let_keeps_lifted starts dacc1) with (wp_self _ _ _)
    as lifted s6c Hl1.
  go L (let_keeps_add starts None dacc1 prior) with HA6 as dacc2 s7 HA7.
  go L (let_keeps_rewrite_id starts) as rid s7a.
  go L (map_flow_acc_keeps _ HC dacc2 ci lifted r rid) with (HA7 _)
    as dacc3 s8 HA8.
  destruct HA8 as (Htop8 & tenv' & Henv' & Hterms' & Hall & Hfrom8).
  held_split L.
  go L (let_keeps_denv starts dacc3) with (wp_self _ _ _) as denv3 s8a Hd3.
  go L (let_keeps_toplevel starts denv3)
    with (wp_bind_after _ _ _ _ _ _ _ Hd3 (Htop8 n _)) as top s8b Htop.
  subst top.
  assert (Hokb : ok (record_states starts) s8b) by assumption.
  destruct (Hfrom8 s8b Hokb ltac:(stays_chain L))
    as (Hacc8 & Huses8 & Hask8).
  destruct (Hfrom s8b Hokb ltac:(stays_chain L)) as (Hgrp8 & Hreads8).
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
      destruct (run m n s8b) as [ab sb | | ] eqn:Eb;
        [ | exact Logic.I | exact Logic.I]
  end.
  intros -> ->.
  pose proof (proj1 IH f2 (Below_more _ _ (Below_one _))) as Hdown.
  pose (wb := {| dw_term := b; dw_tenv := tenv'; dw_old := dw_old w;
                 dw_metadata_of := dw_metadata_of w |}).
  match type of Eb with
  | run (SimplifyPort.Simplify_expr.simplify_expr _ _ _ ?kk) _ _ = _ =>
      destruct (Hdown wb dacc3 body kk n s8b out s' Hokb) as
        (sp & daccp & seb & Hokp & Hstp & Hpostp & Ep); [ | exact Eb | ]
  end.
  { unfold down_pre. split; [exact Hheldb | ].
    split; [exact (reads_covered_gen _ _ _ _ _ _ PR s8b body b HPR Hreads8) | ].
    split; [exists PR; split; [exact HPR | exact Hreads8] | ].
    split; [exact Hacc8 | split; [exact Hfits' | ]].
    split; [intros k0; exact (Huses8 k0 _ (Huses k0)) | ].
    exists PA. split; [exact HPA | exact Hask8]. }
  (* The function that the body is given makes the [Let]. *)
  apply run_bind_returned in Ep as (bs0 & sq & Ebs & Ep).
  pose proof (bindings_to_place_same _ HC r n sp bs0 sq Hokp Ebs) as Esq.
  subst sq.
  assert (Ebs0 : bs0 = []).
  { pose proof (Hbp n sp) as W. unfold wp, Kit_laws.ends in W.
    rewrite Ebs in W. exact W. }
  subst bs0.
  apply run_bind_returned in Ep as (se & sr & Ese & Ek).
  pose proof (simplified_let_same _ HC _ _ _ _ _ _ _ n sp se sr Hokp Ese)
    as Esr.
  subst sr.
  pose proof (let_grows starts s8b sp Hokb Hstp) as Hgp.
  destruct Hpostp as (Hhp & e'' & Hvar'' & Huses'' & _ & Hdata'').
  change (held (record_states starts) sp (daccp, seb)) in Hhp.
  held_split L.
  assert
    (Hin : held (record_states starts) sp
             ([] : list SimplifyPort.decl.Simplified_named.binding_to_place,
              removed, lifted, true, ci, rid, seb))
    by held_solve L.
  pose proof
    (let_keeps_simplified_let starts [] removed lifted true ci rid seb n sp
       Hokp Hin) as Kse.
  unfold wp, Kit_laws.ends in Kse. rewrite Ese in Kse.
  destruct Kse as (_ & Hse & _ & _).
  exists sp, daccp, se.
  split; [exact Hokp | split; [stays_chain L | split; [ | exact Ek]]].
  unfold down_post. split; [held_solve L | ].
  exists (Let_static bs e''). rewrite Hterm.
  split.
  { exact
      (FlambdaAlphaSpec.Alpha_context
         (FlambdaContextSpec.Let_static_body bs FlambdaContextSpec.Hole)
         b e'' Hvar''). }
  split.
  { intros k0 Hk0.
    assert (Hk0b : held (record_states starts) s8b k0) by held_solve L.
    destruct (Huses'' k0 Hk0b) as (new & Hnew & Hshownk & Hknowk).
    exists new. split; [exact Hnew | split].
    - intros outers Hknown.
      apply
        (FlambdaModelLetStaticProofs.let_static_exits_shown
           (within_all good outers) (dw_tenv w) tenv' bs e'' _ _ new
           (SimplifyLetStaticCaseProofs.let_static_class_no_code bs Hcl)
           (Hall outers Hknown)).
      apply Hshownk.
      apply (outers_known_more (dw_tenv w) tenv' outers); [ | exact Hknown].
      intros y. exact (Hknows (FlambdaTypeGrammar.Name_var y)).
    - exact (uses_know_before (dw_tenv w) tenv' new Henv' Hterms' Hknowk). }
  split; [exact Logic.I | ].
  cbn [term_data the_work_gen let_static_data].
  split; [exact Hcl | ].
  pose proof
    (simplified_let_parts (Xs sp) (HLr sp) [] removed lifted true ci rid seb
       n sp) as Hse'.
  unfold wp, Kit_laws.ends in Hse'. rewrite Ese in Hse'.
  destruct (se_parts (Xs sp) seb) as [[[rest terminator] removed_body]
                                        is_cold] eqn:Hparts.
  assert (Hlp : lcs_of (Gs sp) lifted = Some bs').
  { pose proof (Hfl sp Hokp ltac:(stays_chain L) n s6b) as W.
    unfold wp, Kit_laws.ends in W. rewrite Hl1 in W. exact W. }
  eexists.
  exists rest, terminator, removed_body, is_cold, seb, tenv', bs'.
  split; [exact Hse' | ].
  split; [exact Hparts | ].
  split; [held_solve L | ].
  split; [reflexivity | ].
  split; [exact Hlp | ].
  split; [exact Hrb | ].
  split; [reflexivity | ].
  split; [exact Hci | ].
  split; [exact Hall | exact Hdata''].
Qed.

(* At [D_none], the theorem above. *)
Theorem simplify_let_static_down_correct : simplify_let_static_down_correct_statement.
Proof. exact (simplify_let_static_down_correct_gen D_none). Qed.

(* At every choice of the clauses at a direct call: the proof that
   the theorem below had, with the names of the choice at [D]. *)
Theorem simplify_let_static_up_correct_gen : simplify_let_static_up_correct_gen_statement.
Proof.
  intros D starts R X S G U W I Iu Ps PRp PRt good HC HIT HIM HX HU HS.
  unfold correct_up_case_gen, up_case. intros f IH.
  intros w se uacc ar n s out s' Hok Hpre Hrun.
  pose proof
    (reached_stays_laws list_of_record (simplify_start starts)
       (simplify_seed starts)) as L.
  destruct w as [tenv after names e_m].
  destruct Hpre as (Hh & [Hcov His] & Htd & Hask & Hacc & Hans & Hao & Hnames).
  cbn [uw_tenv uw_after uw_names uw_term] in *.
  destruct His as (bs & b & ->).
  cbv beta in Htd. cbn [term_data the_work_gen let_static_data] in Htd.
  unfold let_static_data_at in Htd.
  assert (Hse : held (record_states starts) s se)
    by (held_split L; held_solve L).
  destruct Htd as [Hcl (sde & rest & t & r & c & se_body & tenv' & bs' & Hp
                        & Hpb & Hhb & Hbs & Hlcs & Hrb & Htop & Hci & Hall
                        & Hinner)].
  assert (Hhs : held (record_states starts) s sde)
    by exact (HU s se sde rest t r c Hok Hse Hp).
  pose proof
    (SimplifyExprCorrectProofs.gfp_unfold _ _
       (SimplifyExprGeneralChoiceProofs.asks_up_step_gen_monotone _
          (record_states starts) (fun _ => R) (fun _ => X) (fun _ => S)
          (fun _ => G) (fun _ => U) (fun _ => W) (fun _ => I) Iu Ps PRp PRt
          good)
       _ Hask)
    as Hask'.
  unfold asks_up_step_gen, asks_up_clause_gen in Hask'. cbv beta iota zeta in
    Hask'.
  destruct (Hask' sde rest t r c Hp) as (Hfold & Hart & Hbody).
  (* Two units of fuel: [rebuild_expr], then its local function. *)
  destruct f as [ | f1].
  { cbn [SimplifyPort.Simplify_expr.rebuild_expr] in Hrun.
    exact (False_ind _ (out_of_fuel_returns_not _ _ _ _ Hrun)). }
  cbn [SimplifyPort.Simplify_expr.rebuild_expr] in Hrun.
  rewrite (match_t_parts X HX) in Hrun. rewrite Hp in Hrun.
  cbv beta iota zeta in Hrun.
  destruct f1 as [ | g]; cbv beta iota zeta in Hrun.
  { exact (False_ind _ (out_of_fuel_returns_not _ _ _ _ Hrun)). }
  eassert (Hrb' :
             run (SimplifyPort.Simplify_expr.rebuild_expr (More g) se_body
                    uacc ?[k]) n s
             = Returned out s').
  { cbn [SimplifyPort.Simplify_expr.rebuild_expr].
    rewrite (match_t_parts X HX). rewrite Hpb. cbv beta iota zeta.
    exact Hrun. }
  pose proof (IH (More g) (Below_one _)) as IHb.
  match type of Hrb' with
  | run (SimplifyPort.Simplify_expr.rebuild_expr _ _ _ ?kk) _ _ = _ =>
    destruct
      (IHb
         {| uw_tenv := tenv'; uw_after := after; uw_names := names;
            uw_term := b |} se_body uacc kk n s out s' Hok)
      as (s1 & re_b & uacc_b & Hok1 & Hst1 & Hpostb & Hk);
      [ | exact Hrb' | ]
  end.
  { unfold up_pre. cbn [uw_tenv uw_after uw_names uw_term].
    split; [held_split L; held_solve L | ].
    split.
    { destruct b; try exact Logic.I; cbn in Hinner;
        first [exact (False_ind _ Hinner) | exact (proj1 Hinner)]. }
    split; [exact Hinner | ].
    split; [exact (Hbody se_body tenv' Hpb Hall) | ].
    split; [exact Hacc | split; [exact Hans | ]].
    split; [ | exact Hnames].
    split; [exact (proj1 Hao) | ].
    split.
    - intros l Hl.
      exact (proj1 (proj2 Hao) l (Binds_static_body _ _ _ Hl)).
    - intros k0 Hk0.
      exact (proj2 (proj2 Hao) k0 (Binds_cont_static_body _ _ _ Hk0)). }
  destruct Hpostb
    as (Hhb1 & Hue1 & Hcr1 & Hfl1 & e_b & Hreb & Hunder & Hacc1 & Hnb).
  cbv beta in Hk, Hue1, Hcr1, Hfl1, Hreb, Hacc1, Hnb, Hnames.
  pose proof
    (reached_grows_of_stays list_of_record (simplify_start starts)
       (simplify_seed starts) s s1 Hok Hst1) as Hg1.
  held_split L.
  assert (Hheld3 : held (record_states starts) s1 (sde, re_b, uacc_b))
    by held_solve L.
  pose proof (Hfold bs' uacc_b Hlcs Hfl1) as Hfold1.
  pose proof
    (SimplifyLetStaticCaseProofs.group_rebuilt_class good tenv bs bs' Hcl Hrb)
    as Hcl'.
  destruct
    (SimplifyLetStaticCaseProofs.let_static_rebuild starts R X U I G HC HIT
       HIM HS sde bs' re_b e_b uacc_b ar n s1 out s' Hok1 Hheld3 Hcl' Hbs
       Hlcs Htop Hci Hfold1 Hacc1 Hreb Hk)
    as (s2 & re & uacc2 & Hok2 & Hst2 & Hh2 & Hue2 & Hcr2 & Hfl2 & Hacc2
        & Hre & Hn2 & Har).
  exists s2, re, uacc2.
  split; [exact Hok2 | ].
  split; [exact (stays_trans _ L s s1 s2 Hst1 Hst2) | ].
  split; [ | exact Har].
  split; [exact Hh2 | ].
  split; [cbv beta; rewrite Hue2; exact Hue1 | ].
  split; [cbv beta; rewrite Hcr2; exact Hcr1 | ].
  split; [cbv beta; rewrite Hfl2; exact Hfl1 | ].
  exists (Let_static bs' e_b).
  split; [exact Hre | ].
  split.
  { exact
      (SimplifyLetStaticCaseProofs.let_static_class_rebuilt good tenv tenv'
         after bs bs' b e_b Hcl Hrb Hall Hunder). }
  split; [exact Hacc2 | ].
  unfold uacc_names, names_read in *. intros y.
  unfold SimplifyLetRebuildSpec.acc_names in Hn2.
  rewrite (Hn2 y), (Hnb y).
  cbn [FlambdaBindersSpec.free_variables_of_expr].
  rewrite !in_app_iff. tauto.
Qed.

(* At [D_none], the theorem above. *)
Theorem simplify_let_static_up_correct : simplify_let_static_up_correct_statement.
Proof. exact (simplify_let_static_up_correct_gen D_none). Qed.
