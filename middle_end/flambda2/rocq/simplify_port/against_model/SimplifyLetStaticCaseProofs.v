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


(* The proofs of the statements of SimplifyLetStaticCaseSpec.v: the
   walk ([let_static_rebuild_statement]), the rebuilding of the model
   ([let_static_class_rebuilt_statement]) and two lemmas of the
   classes. Nothing here needs review but that
   the theorem has the statement of its name. Nothing is assumed in this
   file: the claims are premises of the theorem, as the statement has
   them.

   HOW. As the walk of [rebuild_let] of one binding
   (SimplifyLetRebuildProofs.v, whose lemmas of the monad and of the
   calls this file uses): the goal of the run form is turned into a
   condition on the end of the run, and the text is walked one call at a
   time. Not in a closure, the fold keeps the group ([fold_keep_keeps]),
   which is not empty ([is_empty_group]); there are constants to place
   and the unit is at its toplevel, so the branch that places them is
   taken. The constants of the body are none ([get_and_clear_none]).
   [place_lifted_constants] answers by [place_one_group], which names
   the run of the function [put_bindings_around_body] of the text on the
   body; that run is walked through the text: with no binding, the
   lists mapped are empty, the unboxing rewrites no [Let]
   ([acc_text_ok]), and [make_new_let_bindings] of no binding answers
   the body and the accumulator given; the notice of what is removed
   changes the cost metrics of the text only.

   THE REBUILDING OF THE MODEL is the model's
   [let_static_bindings_rebuilt]: the group of the classes binds no
   code; [static_bindings_as_replaced] gives its premise from
   [group_rebuilt_as]; claim (2) at the list of no outer place is
   [let_static_starts] at [good]. *)

From Stdlib Require Import ZArith List String.
From OxCamlFlambda2 Require Import FlambdaModel.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Simplify_let_expr SimplifyPort.Expr_builder
  SimplifyPort.env.Upwards_acc.
From SimplifyPort.decl Require Closure_info Flow_types
  Lifted_constant_state List ListLabels Named_rewrite_id Rebuilt_expr
  Removed_operations Simplified_expr Simplify_common Simplify_let_expr
  Upwards_acc.
From SimplifyPortAgainstModel Require Import SimplifyMachineSpec
  SimplifyCodesSpec SimplifyCodesDecl SimplifyStatesSpec
  SimplifyStatesProofs SimplifyReachedSpec SimplifyReachedProofs
  SimplifyDeclCallsSpec SimplifyTextValuesSpec SimplifyTextCallsSpec
  SimplifyListTactics SimplifyNamedReachProofs SimplifyReadingsSpec
  SimplifyLetRebuildSpec SimplifyLetRebuildProofs
  SimplifyLetStaticCaseSpec.
From SimplifyPortAgainstModel Require FlambdaModelExitsSpec
  FlambdaModelExitsProofs FlambdaModelLetStaticBindingsSpec
  FlambdaModelLetStaticBindingsProofs.
Import ListNotations.

Module UAd := SimplifyPort.decl.Upwards_acc.
Module LCSp := SimplifyPort.decl.Lifted_constant_state.
Module SEp := SimplifyPort.decl.Simplified_expr.

Section The_walk.

  Context (starts : run_start -> Prop).

  #[local] Abbreviation St := (record_states starts).

  Lemma k_get_and_clear (u : UAd.t) :
    call_keeps St u (UAd.get_and_clear_lifted_constants u).
  Proof.
    keeps_by (mk_call _ _ (fun p => UAd.get_and_clear_lifted_constants p)) u
      using (in_list calls_Upwards_acc).
  Qed.

End The_walk.

Theorem let_static_rebuild : let_static_rebuild_statement.
Proof.
  intros starts R X U I G HC HIT HIM HS sde bs re_b e_b uacc ar n s out s'
    Hok Hheld Hcl Hbind Hlcs Htop Hci Hfold Hacc Hre Hrun.
  refine (run_by_wp _ n s out s' _ _ Hrun). clear Hrun.
  apply (wp_runs _ _ _ _ _
           (runs_as_itself _ _ n s (text_rebuild_let _ _ _ _ HC _ uacc ar))).
  pose proof (walk_Lr starts) as L.
  held_split L.
  assert (Hci0 : held (record_states starts) s (SEp.closure_info sde))
    by (held_by
          (mk_call _ _ (fun r : SEp.simplified_defining_expr => ret
             (SEp.closure_info r)))
          sde values_Simplified_expr L).
  assert (Hlc0 : held (record_states starts) s
                   (SEp.lifted_constants_from_defining_expr sde))
    by (held_by
          (mk_call _ _ (fun r : SEp.simplified_defining_expr => ret
             (SEp.lifted_constants_from_defining_expr r)))
          sde values_Simplified_expr L).
  destruct sde as [bs0 removed lcs top ci rid].
  cbn [SEp.bindings_to_place SEp.lifted_constants_from_defining_expr
       SEp.closure_info SEp.removed_operations SEp.at_unit_toplevel]
    in Hbind, Hlcs, Htop, Hci, Hfold, Hci0, Hlc0.
  subst bs0 top.
  unfold SimplifyPort.Simplify_let_expr.rebuild_let. cbv beta iota zeta.
  (* Not in a closure: the fold keeps the group. *)
  go L (k_in_or_out starts ci) with (wp_of_if_returns _ _ _ _ Hci)
    as io s1 Hio.
  subst io. cbv iota.
  go L (fold_keep_keeps _ _ _ _ HS lcs uacc)
    with (wp_of_if_returns _ _ _ _ Hfold) as l s2 Hl.
  (* The group is not empty: constants to place, at the toplevel. *)
  go L (k_lcs_is_empty starts l)
    with (wp_of_if_returns _ _ _ _ (is_empty_group _ _ _ _ HS l bs Hl Hcl))
    as b1 s3 Hb1.
  subst b1. unfold and_then. cbv iota. apply wp_ret_bind. cbv beta iota.
  cbn [orb negb]. cbv iota.
  (* The constants of the body: none. *)
  go L (k_get_and_clear starts uacc) with (wp_self _ _ _) as r s4 Hr.
  assert (Hu3 : held (record_states starts) s3 uacc) by held_solve L.
  destruct (get_and_clear_none _ _ _ _ HS uacc n s3 r s4 H10 Hu3 Hacc Hr)
    as (E4 & Hrt & Hrb).
  destruct r as [u2 lb]. cbn [fst snd] in Hrt, Hrb. subst lb. cbv iota.
  held_split L.
  (* The group placed, around what [put_bindings_around_body] makes of
     the body. *)
  apply wp_bind. unfold wp at 1.
  match goal with
  | |- Kit_laws.ends (run ?m n s4) _ _ =>
    destruct (run m n s4) as [[b5 u5] s5 | e5 s5 | ] eqn:Ep;
      cbn [Kit_laws.ends]; [ | exact Logic.I | exact Logic.I]
  end.
  cbv iota. apply wp_returns_to. intros Ear.
  assert (Hpair : held (record_states starts) s4 (u2, re_b))
    by held_solve L.
  destruct (place_one_group _ _ _ _ HS u2 l bs _ re_b n s4 (b5, u5) s5 H14
              Hpair Hl Hcl Ep)
    as (s6 & body1 & uacc1 & Hok6 & Hs6 & Hput & Hok5 & Hs5 & Hh5 & Hrd
        & Hnm & Hue & Hcd & Hfl & Hat).
  cbn [fst snd] in Hrd, Hnm, Hue, Hcd, Hfl, Hat, Hh5.
  (* The run of [put_bindings_around_body]: the body, and the text of the
     accumulator but for its cost metrics. *)
  assert (Hp : body1 = re_b
               /\ exists cm : SimplifyPort.decl.Cost_metrics.t,
                    ua_text X uacc1
                    = UAt.update_cost_metrics (ua_text X u2) cm).
  { refine (run_by_wp _ n s4 (body1, uacc1) s6 _ _ Hput). clear Hput.
    apply (wp_post _ _ _ _ _ _ (wp_self _ n s4)). intros u3 s7 Hn3.
    destruct (notify_text R X U I _ _ _ _ _ _ HC Hn3) as [cm3 Ht3].
    apply (wp_bind_runs _ _ _ _ _ _
             (runs_as_itself _ _ n s7 (text_list_map _ _ _ _ HC _ _ _ _))).
    cbn [list_map_text]. apply wp_ret_bind. cbv beta.
    apply wp_bind. apply wp_any; [intros g s8 | intros; exact Logic.I].
    apply wp_bind. apply wp_any; [intros fnb s9 | intros; exact Logic.I].
    cbv beta zeta.
    apply (wp_bind_runs _ _ _ _ _ _
             (runs_as_itself _ _ n s9 (text_list_map _ _ _ _ HC _ _ _ _))).
    cbn [list_map_text]. apply wp_ret_bind. cbv beta.
    walk_assoc.
    (* The unboxing rewrites no [Let]. *)
    apply (wp_post _ _ _ _ _ _
             (wp_text_ret _ _ _ _
                (text_ua_mutable_unboxing_result _ _ _ _ HC u3))).
    intros r s10 Er.
    assert (Elr : SimplifyPort.decl.Flow_types.Mutable_unboxing_result
                    .let_rewrites r
                  = SimplifyPort.decl.Named_rewrite_id.Map.empty).
    { destruct Hacc as [_ Hlr]. rewrite Er, Ht3, Hrt. exact Hlr. }
    destruct r as [dub epa lr].
    assert (Elr' : lr = SimplifyPort.decl.Named_rewrite_id.Map.empty)
      by exact Elr.
    subst lr. cbv iota.
    apply wp_bind. apply wp_match_exn. cbv beta.
    unfold wp at 1. rewrite (map_find_empty _ _ _ _ HC _ rid n s10).
    cbn [Kit_laws.ends]. unfold handled. rewrite exn_match_make.
    cbv beta iota. apply wp_ret. cbv beta iota.
    (* [EB.make_new_let_bindings] of no binding. *)
    apply (wp_runs _ _ _ _ _
             (runs_as_itself _ _ n s10
                (text_eb_make_new_let_bindings _ HIT u3 [] re_b))).
    unfold SimplifyPort.Expr_builder.make_new_let_bindings. cbv beta zeta.
    walk_assoc.
    apply (wp_bind_runs _ _ _ _ _ _
             (runs_as_itself _ _ n s10 (list_rev _ _ _ _ HIM _ []))).
    apply wp_ret_bind. cbn [rev]. cbv beta.
    apply (wp_runs _ _ _ _ _
             (runs_as_itself _ _ n s10
                (listlabels_fold_left _ _ _ _ HIM _ _ _ _ _))).
    cbn [fold_of_list]. apply wp_ret. intros E _.
    injection E as <- <-. split; [reflexivity | ].
    exists cm3. exact Ht3. }
  destruct Hp as [-> [cm Hu1t]].
  exists s5, b5, u5.
  split; [exact Hok5 | ].
  split; [stays_chain L | ].
  split; [exact Hh5 | ].
  split; [rewrite Hue; unfold ue_of; rewrite Hu1t, Hrt; reflexivity | ].
  split; [rewrite Hcd, Hu1t, Hrt; reflexivity | ].
  split; [rewrite Hfl, Hu1t, Hrt; reflexivity | ].
  split; [apply Hat; unfold acc_text_ok; rewrite Hu1t, Hrt; exact Hacc | ].
  split; [exact (Hrd e_b Hre) | ].
  split; [ | exact Ear].
  intros y. rewrite (Hnm y). unfold acc_names. rewrite Hu1t, Hrt.
  reflexivity.
Qed.

(* ======================================================================== *)
(* The classes, and the rebuilding of the model                             *)
(* ======================================================================== *)

Theorem let_static_class_no_code : let_static_class_no_code_statement.
Proof.
  intros bs (sym & const & -> & _). reflexivity.
Qed.

Theorem group_rebuilt_class : group_rebuilt_class_statement.
Proof.
  intros good tenv bs bs' (sym & c & -> & Hk) HF.
  inversion HF as [ | b b' l l' Hb Hl]; subst.
  inversion Hl; subst.
  inversion Hb as [ | | s0 c0 c' Hc]; subst.
  exists sym, c'. split; [reflexivity | ].
  inversion Hc; subst; cbn in Hk |- *; tauto.
Qed.

Theorem let_static_class_rebuilt : let_static_class_rebuilt_statement.
Proof.
  intros good tenv tenv' after bs bs' body body' Hcl Hr Hf Hb.
  apply (FlambdaModelLetStaticBindingsProofs.let_static_bindings_rebuilt
           good good tenv tenv' after bs bs' body body').
  - exact (let_static_class_no_code bs Hcl).
  - exact (FlambdaModelLetStaticBindingsProofs.static_bindings_as_replaced
             good tenv bs bs' Hr).
  - exact (Hf [] (FlambdaModelExitsProofs.outers_known_nil tenv)).
  - exact Hb.
Qed.
