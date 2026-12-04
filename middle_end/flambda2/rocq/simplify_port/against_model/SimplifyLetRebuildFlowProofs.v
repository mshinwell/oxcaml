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


(* The proof of the statement of SimplifyLetRebuildFlowSpec.v: the proof
   of [rebuild_let_one_binding] (SimplifyLetRebuildProofs.v,
   landed), word for word, with the lemmas of that file, and at each of
   its two ends one more step: the text of the accumulator handed on is
   that of the accumulator given but for the cost metrics and the name
   occurrences, so its flow result is the same. Nothing here needs review
   but that the theorem has the statement of its name. Nothing is
   assumed in this file.

   This file follows no file of the compiler. *)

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
  SimplifyReadingsSpec SimplifyLetRebuildSpec SimplifyLetRebuildProofs
  SimplifyLetRebuildFlowSpec.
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

Theorem rebuild_let_one_binding_flow : rebuild_let_one_binding_flow_statement.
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
