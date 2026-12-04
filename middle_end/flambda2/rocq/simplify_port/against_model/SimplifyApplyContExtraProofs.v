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


(* The proofs of the statements of SimplifyApplyContExtraSpec.v. They
   adapt the proof of SimplifyApplyContDropProofs.v and use its lemmas,
   and the model's leaf of FlambdaModelLetContExtraMaskedProofs.v (its
   proof, copied with the arguments of the rebuilt application read
   through the environment). Nothing is assumed in this file. *)

From Stdlib Require Import ZArith List Bool Lia.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaValueSpec FlambdaSemanticsSpec FlambdaSemanticsLawsProofs
  FlambdaExitWorldSpec FlambdaExitWorldProofs FlambdaBindersSpec
  FlambdaRunUnderSpec FlambdaUnusedParamsSpec.
From OxCamlFlambda2Types Require Import FlambdaTypingEnv FlambdaTypingEnvSpec
  FlambdaTypingEnvRefinementSpec FlambdaTypingEnvRefinementProofs.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Simplify_apply_cont_expr SimplifyPort.Expr_builder
  SimplifyPort.Apply_cont_rewrite.
Require SimplifyPort.env.Downwards_acc SimplifyPort.env.Upwards_acc
  SimplifyPort.env.Upwards_env.
From SimplifyPortAgainstModel Require Import FlambdaPortIntArithInvalidSpec
  FlambdaPortIntArithInvalidProofs SimplifyTactics SimplifyExprReadingsSpec
  SimplifyExprContractsSpec SimplifyExprUpReadingsSpec
  SimplifyExprUpContractsSpec SimplifyExprRewriteReadingsSpec
  SimplifyExprRewriteContractsSpec SimplifyApplyContDropProofs
  FlambdaModelExitsSpec FlambdaModelExitsProofs SimplifyApplyContProofs
  SimplifyApplyContUpProofs FlambdaModelLetContExtraSpec
  FlambdaModelLetContExtraProofs FlambdaModelLetContExtraMaskedSpec
  FlambdaModelLetContExtraMaskedProofs SimplifyApplyContExtraSpec.
Import ListNotations.

(* ======================================================================== *)
(* Of the model                                                             *)
(* ======================================================================== *)

(* Arguments that have the values of others, from a start. *)
Lemma eval_simples_as
    (good : Typing_env.t -> static_env -> env -> Prop) (tenv : Typing_env.t)
    (statics : static_env) (vars valuation : env) :
  starts good tenv statics vars valuation ->
  forall l l' : list simple,
    Forall2 (simple_as good tenv) l l' ->
    eval_simples vars l' = eval_simples vars l.
Proof.
  intros Hs l l' H.
  induction H as [ | a b l l' Hab H IH]; cbn; [reflexivity | ].
  rewrite (Hab statics vars valuation Hs), IH. reflexivity.
Qed.

(* THE MODEL'S LEAF, with the kept arguments of the rebuilt application
   any that have the values of the term's: its proof
   (FlambdaModelLetContExtraMaskedProofs.v, [apply_cont_masked_at])
   copied. *)
Lemma apply_cont_masked_at_as
    (good : Typing_env.t -> static_env -> env -> Prop) (tenv : Typing_env.t)
    (after : answers) (metadata : handler_metadata)
    (mask : option (list bool)) (places : list bool)
    (extra_mask : option (list bool))
    (passes : env -> exit_world -> list value -> Prop) (ac : apply_cont)
    (args' extra_args : list simple) :
  Forall2 (simple_as good tenv) (ac_args ac) args' ->
  (forall (statics : static_env) (hp : heap) (rd : read_record)
     (vars valuation : env) (vs : list value),
    starts good tenv statics vars valuation ->
    static_code_closed statics ->
    start_in_range (Apply_cont ac) vars statics hp ->
    eval_simples vars (ac_args ac) = Some vs ->
    accepts metadata (Exit_world (ac_continuation ac) vs statics hp rd) ->
    exists extras : list value,
      passes vars (Exit_world (ac_continuation ac) vs statics hp rd) extras
      /\ eval_simples vars extra_args
         = Some (keep_all_or extra_mask extras)) ->
  rebuilt_under good tenv
    (answers_masked_at (ac_continuation ac) metadata mask places extra_mask
       passes after)
    (Apply_cont ac)
    (Apply_cont
       (Apply_cont_expr (ac_continuation ac)
          (at_places places (keep_all_or mask args') extra_args)
          (ac_trap_action ac))).
Proof.
  intros Has Hextra vars statics hp rd valuation Hstart Hstatics Hrange.
  pose proof (apply_cont_alone ac vars statics hp rd) as Halone.
  destruct (eval_simples vars (ac_args ac)) as [vs | ] eqn:Hargs;
    [ | apply wrong_rebuilt_here; exact (proj2 (Halone Fails) eq_refl) ].
  assert (Hargs' : eval_simples vars args' = Some vs).
  { rewrite (eval_simples_as good tenv statics vars valuation Hstart _ _ Has).
    exact Hargs. }
  set (ac' := Apply_cont_expr (ac_continuation ac) args' (ac_trap_action ac)).
  set (w := Exit_world (ac_continuation ac) vs statics hp rd) in *.
  assert (Hw : exits_world (alone (Apply_cont ac) vars statics hp rd) w)
    by exact (proj2 (Halone (Leaves w)) eq_refl).
  assert
    (Hat :
      forall o : ending,
        answers_masked_at (ac_continuation ac) metadata mask places
          extra_mask passes after vars w o
        <-> (accepts metadata w ->
             exists extras : list value,
               passes vars w extras
               /\ o
                  = Leaves
                      (world_at_places mask places
                         (keep_all_or extra_mask extras) w))).
  { intros o. apply masked_at_k. reflexivity. }
  split.
  - intros w0 Hw0 _ Hnot.
    rewrite (exits_world_unique _ _ _ Hw0 Hw) in Hnot.
    destruct (accepts_dec metadata w) as [Haccepts | Hrefuses].
    + destruct
        (Hextra statics hp rd vars valuation vs Hstart Hstatics Hrange Hargs
           Haccepts)
        as (extras & _ & Hextras).
      exists
        (Leaves
           (world_at_places mask places (keep_all_or extra_mask extras) w)).
      exact
        (proj2
           (apply_cont_at_places_alone ac' mask places extra_args vars statics
              hp rd vs (keep_all_or extra_mask extras) _ Hargs' Hextras)
           eq_refl).
    + exfalso. apply Hnot. apply (Hat Fails). intros Haccepts.
      contradiction (Hrefuses Haccepts).
  - intros o Ho. right. exists w. split; [ exact Hw | ].
    apply (Hat o). intros Haccepts.
    destruct
      (Hextra statics hp rd vars valuation vs Hstart Hstatics Hrange Hargs
         Haccepts)
      as (extras & Hpasses & Hextras).
    exists extras. split; [ exact Hpasses | ].
    exact
      (proj1
         (apply_cont_at_places_alone ac' mask places extra_args vars statics hp
            rd vs (keep_all_or extra_mask extras) o Hargs' Hextras)
         Ho).
Qed.

(* An application rebuilt to [Invalid], under answers that permit every
   ending at its exits. *)
Lemma invalid_rebuilt_every
    (good : Typing_env.t -> static_env -> env -> Prop) (tenv : Typing_env.t)
    (after : answers) (ac : apply_cont) :
  (forall (vars : env) (w : exit_world) (o : ending),
     exit_cont w = ac_continuation ac -> after vars w o) ->
  rebuilt_under good tenv after (Apply_cont ac) Invalid.
Proof.
  intros Hevery vars statics hp rd valuation _ _ _.
  pose proof (apply_cont_alone ac vars statics hp rd) as Halone.
  destruct (eval_simples vars (ac_args ac)) as [vs | ] eqn:Hargs;
    [ | apply wrong_rebuilt_here; exact (proj2 (Halone Fails) eq_refl) ].
  set (w := Exit_world (ac_continuation ac) vs statics hp rd) in *.
  assert (Hw : exits_world (alone (Apply_cont ac) vars statics hp rd) w)
    by exact (proj2 (Halone (Leaves w)) eq_refl).
  split.
  - intros w0 Hw0 _ Hnot. exfalso. apply Hnot.
    rewrite (exits_world_unique _ _ _ Hw0 Hw). apply Hevery. reflexivity.
  - intros o Ho. right. exists w. split; [ exact Hw | ].
    apply Hevery. reflexivity.
Qed.

(* ======================================================================== *)
(* Lists                                                                    *)
(* ======================================================================== *)

Lemma length_keep {A : Type} :
  forall (mask : list bool) (l : list A),
    length l = length mask ->
    length (keep mask l) = length (filter (fun b : bool => b) mask).
Proof.
  induction mask as [ | [ | ] mask IH]; intros [ | a l] H; cbn in *;
    try discriminate; try reflexivity; auto.
Qed.

Lemma at_places_app {A : Type} :
  forall (kept extras : list A),
    at_places (repeat true (length kept) ++ repeat false (length extras))
      kept extras
    = kept ++ extras.
Proof.
  induction kept as [ | a kept IH]; intros extras; cbn.
  - induction extras as [ | b extras IHe]; cbn; [reflexivity | ].
    rewrite IHe. reflexivity.
  - rewrite IH. reflexivity.
Qed.

(* Extra arguments in scope are those of a list of [Simple]s. *)
Lemma extras_in_scope (R : readings) :
  forall (eas :
            list SimplifyPort.decl.Continuation_extra_params_and_args
                   .Extra_arg.t)
    (extra_m : list simple),
    Forall2 (extra_in_scope R) eas extra_m ->
    exists ss : list SimplifyPort.decl.Simple.t,
      eas
      = map
          SimplifyPort.decl.Continuation_extra_params_and_args.Extra_arg
            .Already_in_scope
          ss
      /\ Forall2 (simple_reads R) ss extra_m.
Proof.
  intros eas extra_m H.
  induction H as [ | ea s_m eas extra_m (s & -> & Hs) H (ss & -> & Hss)].
  - exists []. split; [reflexivity | constructor].
  - exists (s :: ss). split; [reflexivity | constructor; assumption].
Qed.

(* ======================================================================== *)
(* The text of the rewrite                                                  *)
(* ======================================================================== *)

(* The extra arguments of the use, as the rewrite records them (where
   the rewrite has no extra parameter, the handler answers none, which
   are then those recorded). *)
Lemma extra_args_some (R : readings) (X : expr_readings)
    (W : rewrite_readings) :
  rewrites R X W ->
  forall (rw : SimplifyPort.decl.Apply_cont_rewrite.t)
    (id : SimplifyPort.decl.Apply_cont_rewrite_id.t)
    (eas :
       list SimplifyPort.decl.Continuation_extra_params_and_args.Extra_arg.t),
    rid_find W _ (SimplifyPort.Apply_cont_rewrite.extra_args (acr_text W rw))
      id
    = Some (SimplifyPort.decl.Or_invalid.Ok eas) ->
    length eas
    = length (SimplifyPort.Apply_cont_rewrite.extra_params_usage
                (acr_text W rw)) ->
    if_returns
      (SimplifyPort.Apply_cont_rewrite.extra_args_list (acr_text W rw) id)
      (fun r => r = SimplifyPort.decl.Or_invalid.Ok eas).
Proof.
  intros RW rw id eas Hfind Hlen.
  unfold SimplifyPort.Apply_cont_rewrite.extra_args_list.
  apply if_returns_try_with.
  - exact (rid_find_some R X W RW _ _ id _ Hfind).
  - intros p.
    destruct (SimplifyPort.Apply_cont_rewrite.extra_params_usage
                (acr_text W rw)) eqn:Eu.
    + destruct eas; [ | discriminate Hlen]. m_ret. reflexivity.
    + apply if_returns_never. intros n s a s'.
      apply fatal_errorf_args_never_returns.
Qed.

(* [make_rewrite] of a rewrite that reads as two masks, at a use whose
   extra arguments are all in scope: no extra binding, the arguments
   kept, then the extra arguments kept. *)
Lemma make_rewrite_extra (R : readings) (X : expr_readings)
    (W : rewrite_readings) :
  rewrites R X W -> lists_extra ->
  forall (rw : SimplifyPort.decl.Apply_cont_rewrite.t)
    (mask extra_mask : list bool)
    (mw : SimplifyPort.decl.Target_system.Machine_width.t)
    (id : SimplifyPort.decl.Apply_cont_rewrite_id.t)
    (args ss : list SimplifyPort.decl.Simple.t),
    rewrite_reads_extra W rw mask extra_mask ->
    rid_find W _ (SimplifyPort.Apply_cont_rewrite.extra_args (acr_text W rw))
      id
    = Some
        (SimplifyPort.decl.Or_invalid.Ok
           (map
              SimplifyPort.decl.Continuation_extra_params_and_args.Extra_arg
                .Already_in_scope
              ss)) ->
    length ss = length extra_mask ->
    if_returns
      (SimplifyPort.decl.Apply_cont_rewrite.make_rewrite rw mw
         SimplifyPort.decl.Apply_cont_rewrite.Apply_cont id args)
      (fun r =>
         r
         = SimplifyPort.decl.Or_invalid.Ok
             ([], keep mask args ++ keep extra_mask ss)).
Proof.
  intros RW LX rw mask extra_mask mw id args ss (Hm & Hem) Hfind Hlen.
  refine (rat_if_returns _ _ _
            (fun r =>
               r
               = SimplifyPort.decl.Or_invalid.Ok
                   ([], keep mask args ++ keep extra_mask ss))
            (text_acr_make_rewrite R X W RW rw mw id args) _).
  assert (Hlen' :
            length ss
            = length (SimplifyPort.Apply_cont_rewrite.extra_params_usage
                        (acr_text W rw))).
  { rewrite Hlen. symmetry. exact (Forall2_length Hem). }
  unfold SimplifyPort.Apply_cont_rewrite.make_rewrite.
  eapply if_returns_bind; [exact (partition_mask args _ mask Hm) | ].
  intros p ->. cbv beta iota.
  eapply if_returns_bind;
    [exact (extra_args_some R X W RW rw id _ Hfind
              ltac:(rewrite length_map; exact Hlen')) | ].
  intros r ->. cbv beta iota.
  match goal with
  | |- if_returns
         (bind (SimplifyPort.decl.List.fold_left2 ?F _ _ _) _) _ =>
    set (f := F)
  end.
  assert (Hf :
            forall (ss0 : list SimplifyPort.decl.Simple.t)
              (us : list SimplifyPort.Apply_cont_rewrite.used)
              (em : list bool) (acc : list SimplifyPort.decl.Simple.t)
              (req : SimplifyPort.decl.Name_occurrences.t),
              Forall2 used_reads us em ->
              length ss0 = length us ->
              if_returns
                (SimplifyPort.decl.List.fold_left2 f (T4 [] acc [] req)
                   (map
                      SimplifyPort.decl.Continuation_extra_params_and_args
                        .Extra_arg.Already_in_scope
                      ss0)
                   us)
                (fun r =>
                   exists req' : SimplifyPort.decl.Name_occurrences.t,
                     r = T4 [] (rev (keep em ss0) ++ acc) [] req')).
  { induction ss0 as [ | s0 ss0 IH]; intros us em acc req Hus Hl.
    - destruct us; [ | discriminate Hl]. inversion Hus; subst.
      eapply if_returns_weaken;
        [apply (list_fold_left2_nil R X W RW) | ].
      intros a ->. exists req. reflexivity.
    - destruct us as [ | u us]; [discriminate Hl | ].
      inversion Hus as [ | u' b us' em' Hub Hus' Heq1 Heq2]; subst.
      cbn [map]. apply (list_fold_left2_cons LX).
      destruct Hub as [[-> ->] | [-> ->]].
      + eapply (if_returns_bind _ _
                  (fun a =>
                     exists req1 : SimplifyPort.decl.Name_occurrences.t,
                       a = T4 [] (s0 :: acc) [] req1)).
        { unfold f. cbv beta iota. repeat m_assoc. m_any fn. m_pure.
          m_pure. m_any u1. m_ret. exists u1. reflexivity. }
        intros a (req1 & ->).
        eapply if_returns_weaken;
          [exact (IH us em' (s0 :: acc) req1 Hus'
                    ltac:(injection Hl; auto)) | ].
        intros r (req' & ->). exists req'. cbn.
        rewrite <- app_assoc. reflexivity.
      + eapply (if_returns_bind _ _
                  (fun a =>
                     exists req1 : SimplifyPort.decl.Name_occurrences.t,
                       a = T4 [] acc [] req1)).
        { unfold f. cbv beta iota. repeat m_assoc. m_any fn. m_pure.
          repeat m_assoc. m_any b. m_pure. destruct b; cbv iota.
          - m_any u1. m_ret. exists u1. reflexivity.
          - m_ret. exists req. reflexivity. }
        intros a (req1 & ->).
        exact (IH us em' acc req1 Hus' ltac:(injection Hl; auto)). }
  eapply if_returns_bind; [exact (Hf ss _ extra_mask [] _ Hem Hlen') | ].
  intros r (req' & ->). cbv beta iota. rewrite app_nil_r.
  eapply if_returns_bind; [exact (list_rev_any LX _ _) | ]. intros l ->.
  eapply if_returns_bind;
    [exact (list_rev_append_any LX _ [] (keep mask args)) | ].
  intros l' ->. m_ret. cbn. rewrite rev_involutive. reflexivity.
Qed.

(* [EB.rewrite_apply_cont] of such a rewrite, for an [Apply_cont]
   without a trap action whose continuation has no shortcut: the
   [Apply_cont] with the arguments kept and the extra arguments kept. *)
Lemma eb_rewrite_extra (R : readings) (X : expr_readings) (U : up_readings)
    (W : rewrite_readings) :
  cmaps X -> up_texts X -> up_terms R X U -> rewrites R X W -> lists_extra ->
  forall (uacc : SimplifyPort.decl.Upwards_acc.t)
    (rw : SimplifyPort.decl.Apply_cont_rewrite.t)
    (mask extra_mask : list bool)
    (id : SimplifyPort.decl.Apply_cont_rewrite_id.t)
    (ac : SimplifyPort.decl.Apply_cont_expr.t)
    (k : SimplifyPort.decl.Continuation.t)
    (args ss : list SimplifyPort.decl.Simple.t),
    rewrite_reads_extra W rw mask extra_mask ->
    rid_find W _ (SimplifyPort.Apply_cont_rewrite.extra_args (acr_text W rw))
      id
    = Some
        (SimplifyPort.decl.Or_invalid.Ok
           (map
              SimplifyPort.decl.Continuation_extra_params_and_args.Extra_arg
                .Already_in_scope
              ss)) ->
    length ss = length extra_mask ->
    ac_parts X ac = (k, args, None) ->
    shortcut_of X uacc k = None ->
    if_returns
      (SimplifyPort.decl.Expr_builder.rewrite_apply_cont uacc rw id ac)
      (fun r =>
         exists ac' : SimplifyPort.decl.Apply_cont_expr.t,
           r = SimplifyPort.decl.Expr_builder.Apply_cont ac'
           /\ ac_parts X ac'
              = (k, keep mask args ++ keep extra_mask ss, None)).
Proof.
  intros C T TM RW LX uacc rw mask extra_mask id ac k args ss Hrw Hfind Hlen
    Hp Hsc.
  eapply if_returns_weaken.
  { refine (rat_if_returns _ _ _
              (fun r =>
                 exists ac' : SimplifyPort.decl.Apply_cont_expr.t,
                   r = SimplifyPort.Expr_builder.Apply_cont ac'
                   /\ ac_parts X ac'
                      = (k, keep mask args ++ keep extra_mask ss, None))
              (text_eb_rewrite_apply_cont R X W RW uacc rw id ac) _).
    unfold SimplifyPort.Expr_builder.rewrite_apply_cont,
      SimplifyPort.Expr_builder.rewrite_apply_cont0.
    eapply if_returns_bind;
      [exact (rat_ret _ _ _ (ac_import_args R X W RW ac)) | ].
    intros a Ha. cbv beta in Ha. rewrite Hp in Ha. cbn in Ha. subst a.
    repeat m_assoc. m_any u0. m_any mw.
    eapply if_returns_bind;
      [exact (make_rewrite_extra R X W RW LX rw mask extra_mask mw id args ss
                Hrw Hfind Hlen) | ].
    intros r ->. cbv beta iota.
    eapply if_returns_bind;
      [exact (ac_import_update_args R X W RW ac
                (keep mask args ++ keep extra_mask ss)) | ].
    intros ac1 Hac1. rewrite Hp in Hac1. cbn in Hac1.
    repeat m_assoc.
    eapply if_returns_bind; [exact (rat_ret _ _ _ (text_ua_uenv X T uacc)) | ].
    intros uenv Hu. cbv beta in Hu. subst uenv.
    eapply if_returns_bind.
    { unfold SimplifyPort.Expr_builder.apply_continuation_shortcuts.
      repeat m_assoc.
      eapply if_returns_bind;
        [exact (rat_ret _ _ _ (ac_import_continuation R X U TM ac1)) | ].
      intros c Hc. cbv beta in Hc. rewrite Hac1 in Hc. cbn in Hc. subst c.
      repeat m_assoc.
      eapply if_returns_bind.
      { refine (rat_if_returns _ _ _ (fun o => o = None)
                  (text_ue_find_continuation_shortcut X T _ k) _).
        unfold SimplifyPort.env.Upwards_env.find_continuation_shortcut.
        eapply if_returns_bind;
          [exact (rat_ret _ _ _ (cmap_find_or_null R X U TM _ k _)) | ].
        intros o Ho. cbv beta in Ho. unfold shortcut_of, ue_of in Hsc.
        rewrite Hsc in Ho. subst o. cbn. m_ret. reflexivity. }
      intros o Ho. cbv beta in Ho. subst o. cbv iota. m_pure.
      apply (if_returns_ret _ (fun a => a = ac1)). reflexivity. }
    intros ac2 ->. cbv iota. m_ret. exists ac1. split; [reflexivity | ].
    exact Hac1. }
  intros r (ac' & Hr & Hac'). exists ac'. split; [ | exact Hac'].
  destruct r; cbn in Hr; try discriminate. injection Hr as ->. reflexivity.
Qed.

(* ======================================================================== *)
(* The way up                                                               *)
(* ======================================================================== *)

Theorem rebuild_apply_cont_extra : rebuild_apply_cont_extra_statement.
Proof.
  intros R X U W C A T TM RW LX good tenv after metadata mask extra_mask passes
    names ac_m ac args id uacc rw extra_m after_rebuild Q Hdesc Htrap Hspec
    Hsc Hrwk Hrwr (eas & Hfind & Heas) Hstays Hlen Hlene Hpasses Hnames
    Hafter.
  destruct (extras_in_scope R eas extra_m Heas) as (ss & -> & Hss).
  assert (Hlenss : length ss = length extra_mask)
    by (rewrite (Forall2_length Hss); exact Hlene).
  destruct Hdesc as [Hac (args_m' & Hargs & Hcan)].
  unfold apply_cont_reads in Hac.
  destruct (ac_parts X ac) as [[cont args0] trap] eqn:Hp.
  cbn [fst snd] in Hspec, Hsc, Hrwk, Hstays.
  destruct Hac as (Hk & Hargs0 & Htr).
  rewrite Htrap in Htr. destruct trap as [t | ]; [destruct t; contradiction | ].
  unfold SimplifyPort.Simplify_apply_cont_expr.rebuild_apply_cont.
  eapply if_returns_bind; [exact (rat_ret _ _ _ (text_ua_uenv X T uacc)) | ].
  intros uenv Hu. cbv beta in Hu. subst uenv.
  repeat m_assoc.
  eapply if_returns_bind;
    [exact (rat_ret _ _ _ (ac_get_continuation X A ac)) | ].
  intros c Hc. cbv beta in Hc. rewrite Hp in Hc. cbn in Hc. subst c.
  eapply if_returns_bind.
  { refine (if_returns_match_exn _ _ _ _ (fun _ => False) _ _ _ _).
    - eapply if_returns_bind;
        [exact (rat_if_returns _ _ _ _ (text_ua_specialization_map X T uacc)
                  (rat_ret _ _ _ (text_da_specialization_map X T _))) | ].
      intros m Hm. cbv beta in Hm. subst m.
      exact (callsite_find_none R X U TM _ cont id Hspec).
    - intros u. apply (if_returns_ret _ (fun p => p = (cont, ac))).
      reflexivity.
    - intros a []. }
  intros p Hp'. cbv beta in Hp'. subst p. cbv beta iota.
  repeat m_assoc. m_any tmp. m_any is_cold.
  eapply if_returns_bind; [exact (ac_update_args R X U TM ac args) | ].
  intros ac1 Hac1. rewrite Hp in Hac1. cbn in Hac1.
  eapply if_returns_bind;
    [exact (rat_if_returns _ _ _ _ (text_ue_find_apply_cont_rewrite X T _ cont)
              (rat_ret _ _ _ (cmap_find_opt X C _ cont _))) | ].
  intros r Hr. cbv beta in Hr. unfold rewrite_of, ue_of in Hrwk.
  rewrite Hrwk in Hr. subst r.
  repeat m_assoc.
  eapply if_returns_bind;
    [exact (clear_demoted_no_trap R X U TM uacc ac1
              (f_equal snd Hac1)) | ].
  intros ac2 Hac2. rewrite Hac1 in Hac2. cbv iota.
  eapply if_returns_bind;
    [exact (eb_rewrite_extra R X U W C T TM RW LX uacc rw mask extra_mask id
              ac2 cont args ss Hrwr Hfind Hlenss Hac2 Hsc) | ].
  intros r (t & -> & Hac3). cbv beta iota.
  set (ac_m2 := Apply_cont_expr (ac_continuation ac_m)
                  (keep mask args_m' ++ keep extra_mask extra_m)
                  (ac_trap_action ac_m)).
  assert (Hreads2 : apply_cont_reads R X t ac_m2).
  { unfold apply_cont_reads. rewrite Hac3. cbn. rewrite Htrap.
    split; [exact Hk | split; [ | exact I]].
    apply Forall2_app; [exact (Forall2_keep _ mask _ _ Hargs) | ].
    exact (Forall2_keep _ extra_mask _ _ Hss). }
  assert (Has : Forall2 (simple_as good tenv) (ac_args ac_m) args_m').
  { clear - Hcan. induction Hcan; constructor;
      [apply simple_as_canonical; assumption | assumption]. }
  assert (Hmasked :
            rebuilt_under good tenv
              (answers_masked_at (ac_continuation ac_m) metadata (Some mask)
                 (places_of mask extra_mask) (Some extra_mask) passes after)
              (Apply_cont ac_m) (Apply_cont ac_m2)).
  { assert (Hl1 : length args_m' = length mask)
      by (rewrite <- (Forall2_length Has); exact Hlen).
    pose proof (apply_cont_masked_at_as good tenv after metadata (Some mask)
                  (places_of mask extra_mask) (Some extra_mask) passes ac_m
                  args_m' (keep extra_mask extra_m) Has Hpasses) as H.
    assert (Hat :
              at_places (places_of mask extra_mask) (keep mask args_m')
                (keep extra_mask extra_m)
              = keep mask args_m' ++ keep extra_mask extra_m).
    { unfold places_of.
      rewrite <- (length_keep mask args_m' Hl1),
        <- (length_keep extra_mask extra_m Hlene).
      apply at_places_app. }
    cbn [keep_all_or] in H. rewrite Hat in H. exact H. }
  eapply (if_returns_bind _ _
            (fun tr =>
               match tr with
               | T3 re cm no =>
                 exists e' : expr,
                   rebuilt_reads X re e'
                   /\ rebuilt_under good tenv
                        (answers_masked_at (ac_continuation ac_m) metadata
                           (Some mask) (places_of mask extra_mask)
                           (Some extra_mask) passes after)
                        (Apply_cont ac_m) e'
                   /\ names_read U no (free_variables_of_expr e')
               end)).
  { repeat m_assoc.
    eapply if_returns_bind;
      [exact (rat_ret _ _ _ (ac_get_continuation X A t)) | ].
    intros c Hc. cbv beta in Hc. rewrite Hac3 in Hc. cbn in Hc. subst c.
    unfold stays_kept in Hstays.
    destruct (cont_in_env X uacc cont) as [cie | ] eqn:Ecie;
      [ | contradiction].
    eapply if_returns_bind.
    { refine (rat_if_returns _ _ _ (fun c => c = cie)
                (text_ue_find_continuation X T _ cont) _).
      unfold SimplifyPort.env.Upwards_env.find_continuation.
      refine (if_returns_match_exn _ _ _ _ (fun c => c = cie) _ _ _ _).
      - exact (rat_ret _ _ _ (cmap_find_found R X U TM _ cont _ cie Ecie)).
      - intros u. apply if_returns_never. intros n s a s'.
        apply fatal_errorf_args_never_returns.
      - intros a Ha. m_ret. exact Ha. }
    intros c Hc. cbv beta in Hc. subst c.
    destruct cie; try contradiction; cbv iota;
      m_any is_cold'; m_with (ac_free_names R X U TM t ac_m2 Hreads2)
        as no Hno; m_any size; m_any cm;
      m_with (re_create_apply_cont R X U TM is_cold' t ac_m2 Hreads2)
        as re Hre;
      m_ret; exists (Apply_cont ac_m2);
      (split; [exact Hre | split; [exact Hmasked | exact Hno]]). }
  intros [re cm no] (e' & Hre & Hreb & Hno). cbv beta iota.
  repeat m_assoc.
  eapply if_returns_bind.
  { refine (rat_if_returns _ _ _
              (fun t' =>
                 SimplifyPort.env.Upwards_acc.uenv t'
                 = SimplifyPort.env.Upwards_acc.uenv (ua_text X uacc)
                 /\ SimplifyPort.env.Upwards_acc.creation_dacc t'
                    = SimplifyPort.env.Upwards_acc.creation_dacc
                        (ua_text X uacc)
                 /\ forall x : variable,
                      In x (names_of U
                              (SimplifyPort.env.Upwards_acc
                                 .name_occurrences t'))
                      <-> In x (names ++ free_variables_of_expr e'))
              (text_ua_add_free_names X T uacc no) _).
    unfold SimplifyPort.env.Upwards_acc.add_free_names.
    m_with (names_union R X U TM
              (SimplifyPort.env.Upwards_acc.name_occurrences (ua_text X uacc))
              no) as no' Hno'.
    m_ret. cbn. split; [reflexivity | split; [reflexivity | ]].
    unfold uacc_names, names_read in Hnames. unfold names_read in Hno.
    cbv beta in Hno'.
    intros x. rewrite Hno', in_app_iff, (Hnames x), (Hno x). reflexivity. }
  intros uacc1 (Hu1 & Hc1 & Hn1).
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
                        (ua_text X uacc1))
              (text_ua_add_cost_metrics X T cm uacc1) _).
    unfold SimplifyPort.env.Upwards_acc.add_cost_metrics.
    m_any cm'. m_ret. cbn. auto. }
  intros uacc2 (Hu2 & Hc2 & Hn2).
  apply (Hafter re uacc2 e' Hre Hreb).
  - unfold ue_of. rewrite Hu2, Hu1. reflexivity.
  - rewrite Hc2, Hc1. reflexivity.
  - unfold uacc_names, names_read. rewrite Hn2. exact Hn1.
Qed.

Theorem rebuild_apply_cont_extra_unreachable : rebuild_apply_cont_extra_unreachable_statement.
Proof.
  intros R X U W C A T TM RW LX good tenv after mask extra_mask names ac_m ac
    args id uacc rw extra_m after_rebuild Q Hdesc Htrap Hspec Hsc Hrwk Hrwr
    (eas & Hfind & Heas) Hstays Hlen Hlene Hevery Hnames Hafter.
  destruct (extras_in_scope R eas extra_m Heas) as (ss & -> & Hss).
  assert (Hlenss : length ss = length extra_mask)
    by (rewrite (Forall2_length Hss); exact Hlene).
  destruct Hdesc as [Hac (args_m' & Hargs & Hcan)].
  unfold apply_cont_reads in Hac.
  destruct (ac_parts X ac) as [[cont args0] trap] eqn:Hp.
  cbn [fst snd] in Hspec, Hsc, Hrwk, Hstays.
  destruct Hac as (Hk & Hargs0 & Htr).
  rewrite Htrap in Htr. destruct trap as [t | ]; [destruct t; contradiction | ].
  unfold SimplifyPort.Simplify_apply_cont_expr.rebuild_apply_cont.
  eapply if_returns_bind; [exact (rat_ret _ _ _ (text_ua_uenv X T uacc)) | ].
  intros uenv Hu. cbv beta in Hu. subst uenv.
  repeat m_assoc.
  eapply if_returns_bind;
    [exact (rat_ret _ _ _ (ac_get_continuation X A ac)) | ].
  intros c Hc. cbv beta in Hc. rewrite Hp in Hc. cbn in Hc. subst c.
  eapply if_returns_bind.
  { refine (if_returns_match_exn _ _ _ _ (fun _ => False) _ _ _ _).
    - eapply if_returns_bind;
        [exact (rat_if_returns _ _ _ _ (text_ua_specialization_map X T uacc)
                  (rat_ret _ _ _ (text_da_specialization_map X T _))) | ].
      intros m Hm. cbv beta in Hm. subst m.
      exact (callsite_find_none R X U TM _ cont id Hspec).
    - intros u. apply (if_returns_ret _ (fun p => p = (cont, ac))).
      reflexivity.
    - intros a []. }
  intros p Hp'. cbv beta in Hp'. subst p. cbv beta iota.
  repeat m_assoc. m_any tmp. m_any is_cold.
  eapply if_returns_bind; [exact (ac_update_args R X U TM ac args) | ].
  intros ac1 Hac1. rewrite Hp in Hac1. cbn in Hac1.
  eapply if_returns_bind;
    [exact (rat_if_returns _ _ _ _ (text_ue_find_apply_cont_rewrite X T _ cont)
              (rat_ret _ _ _ (cmap_find_opt X C _ cont _))) | ].
  intros r Hr. cbv beta in Hr. unfold rewrite_of, ue_of in Hrwk.
  rewrite Hrwk in Hr. subst r.
  repeat m_assoc.
  eapply if_returns_bind;
    [exact (clear_demoted_no_trap R X U TM uacc ac1
              (f_equal snd Hac1)) | ].
  intros ac2 Hac2. rewrite Hac1 in Hac2. cbv iota.
  eapply if_returns_bind;
    [exact (eb_rewrite_extra R X U W C T TM RW LX uacc rw mask extra_mask id
              ac2 cont args ss Hrwr Hfind Hlenss Hac2 Hsc) | ].
  intros r (t & -> & Hac3). cbv beta iota.
  eapply (if_returns_bind _ _
            (fun tr =>
               match tr with
               | T3 re cm no =>
                 exists e' : expr,
                   rebuilt_reads X re e'
                   /\ rebuilt_under good tenv after (Apply_cont ac_m) e'
                   /\ names_read U no (free_variables_of_expr e')
               end)).
  { repeat m_assoc.
    eapply if_returns_bind;
      [exact (rat_ret _ _ _ (ac_get_continuation X A t)) | ].
    intros c Hc. cbv beta in Hc. rewrite Hac3 in Hc. cbn in Hc. subst c.
    unfold unreachable_kept in Hstays.
    destruct (cont_in_env X uacc cont) as [cie | ] eqn:Ecie;
      [ | contradiction].
    eapply if_returns_bind.
    { refine (rat_if_returns _ _ _ (fun c => c = cie)
                (text_ue_find_continuation X T _ cont) _).
      unfold SimplifyPort.env.Upwards_env.find_continuation.
      refine (if_returns_match_exn _ _ _ _ (fun c => c = cie) _ _ _ _).
      - exact (rat_ret _ _ _ (cmap_find_found R X U TM _ cont _ cie Ecie)).
      - intros u. apply if_returns_never. intros n s a s'.
        apply fatal_errorf_args_never_returns.
      - intros a Ha. m_ret. exact Ha. }
    intros c Hc. cbv beta in Hc. subst c.
    destruct cie; try contradiction; cbv iota.
    m_with (re_create_invalid R X U TM
              (SimplifyPort.decl.Flambda.Invalid
                 .Apply_cont_of_unreachable_continuation cont)) as re Hre.
    m_ret. exists Invalid. split; [exact Hre | split].
    + exact (invalid_rebuilt_every good tenv after ac_m Hevery).
    + intros x. rewrite (names_empty R X U TM). reflexivity. }
  intros [re cm no] (e' & Hre & Hreb & Hno). cbv beta iota.
  repeat m_assoc.
  eapply if_returns_bind.
  { refine (rat_if_returns _ _ _
              (fun t' =>
                 SimplifyPort.env.Upwards_acc.uenv t'
                 = SimplifyPort.env.Upwards_acc.uenv (ua_text X uacc)
                 /\ SimplifyPort.env.Upwards_acc.creation_dacc t'
                    = SimplifyPort.env.Upwards_acc.creation_dacc
                        (ua_text X uacc)
                 /\ forall x : variable,
                      In x (names_of U
                              (SimplifyPort.env.Upwards_acc
                                 .name_occurrences t'))
                      <-> In x (names ++ free_variables_of_expr e'))
              (text_ua_add_free_names X T uacc no) _).
    unfold SimplifyPort.env.Upwards_acc.add_free_names.
    m_with (names_union R X U TM
              (SimplifyPort.env.Upwards_acc.name_occurrences (ua_text X uacc))
              no) as no' Hno'.
    m_ret. cbn. split; [reflexivity | split; [reflexivity | ]].
    unfold uacc_names, names_read in Hnames. unfold names_read in Hno.
    cbv beta in Hno'.
    intros x. rewrite Hno', in_app_iff, (Hnames x), (Hno x). reflexivity. }
  intros uacc1 (Hu1 & Hc1 & Hn1).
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
                        (ua_text X uacc1))
              (text_ua_add_cost_metrics X T cm uacc1) _).
    unfold SimplifyPort.env.Upwards_acc.add_cost_metrics.
    m_any cm'. m_ret. cbn. auto. }
  intros uacc2 (Hu2 & Hc2 & Hn2).
  apply (Hafter re uacc2 e' Hre Hreb).
  - unfold ue_of. rewrite Hu2, Hu1. reflexivity.
  - rewrite Hc2, Hc1. reflexivity.
  - unfold uacc_names, names_read. rewrite Hn2. exact Hn1.
Qed.
