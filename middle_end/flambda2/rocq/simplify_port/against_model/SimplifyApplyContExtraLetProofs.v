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


(* The proof of the statement of SimplifyApplyContExtraLetSpec.v. It
   adapts the proof of SimplifyApplyContExtraProofs.v and
   uses its lemmas, and the model's rule of a [Let] of a new variable
   (FlambdaModelLetContExtraProofs.v, [let_new_rebuilt]). THE ORDER OF
   THE [Let]s: that [make_rewrite] gives the bindings LAST FIRST is
   shown here, from its text ([make_rewrite_lets]); that
   [bind_no_simplification] puts the first given outermost is the
   claim [re_bind_lets] of the statement. Nothing is assumed in this
   file. *)

From Stdlib Require Import ZArith List Bool Lia.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaValueSpec FlambdaSemanticsSpec FlambdaExitWorldSpec
  FlambdaBindersSpec FlambdaNominalSpec FlambdaUnusedParamsSpec.
From OxCamlFlambda2Types Require Import FlambdaTypingEnv
  FlambdaTypingEnvRefinementSpec FlambdaTypingEnvRefinementProofs.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Simplify_apply_cont_expr SimplifyPort.Expr_builder
  SimplifyPort.Apply_cont_rewrite.
Require SimplifyPort.env.Upwards_acc SimplifyPort.env.Upwards_env.
From SimplifyPortAgainstModel Require Import FlambdaPortIntArithInvalidSpec
  FlambdaPortIntArithInvalidProofs SimplifyTactics
  SimplifyExprReadingsSpec SimplifyExprContractsSpec
  SimplifyExprUpReadingsSpec SimplifyExprUpContractsSpec
  SimplifyExprRewriteReadingsSpec SimplifyExprRewriteContractsSpec
  SimplifyExprInlineReadingsSpec SimplifyExprInlineContractsSpec
  SimplifyApplyContDropProofs FlambdaModelExitsSpec FlambdaModelExitsProofs
  SimplifyApplyContProofs FlambdaModelLetContExtraSpec
  FlambdaModelLetContExtraProofs FlambdaModelLetContExtraMaskedSpec
  FlambdaModelLetContExtraMaskedProofs SimplifyApplyContExtraSpec
  SimplifyApplyContExtraProofs SimplifyApplyContExtraLetSpec.
Import ListNotations.

Local Abbreviation EAt :=
  SimplifyPort.decl.Continuation_extra_params_and_args.Extra_arg.t.
Local Abbreviation Lt :=
  (FlambdaModel.variable * FlambdaKindModel.flambda_kind
   * FlambdaModel.named)%type.
Local Abbreviation Bt :=
  (tuple3 SimplifyPort.decl.Bound_var.t SimplifyPort.decl.Code_size.t
     SimplifyPort.decl.Flambda.Named.t).

(* ======================================================================== *)
(* Of the model                                                             *)
(* ======================================================================== *)

(* The [Let]s around a rebuilding, the first outermost, by the model's
   rule of a [Let] of a new variable. *)
Lemma nest_lets_rebuilt
    (good : Typing_env.t -> static_env -> env -> Prop) (A : answers)
    (app app' : expr) :
  forall (lets : list Lt) (tenv tenv_in : Typing_env.t),
    lets_start good tenv lets tenv_in ->
    (forall (x : variable) (kind : flambda_kind) (d : FlambdaModel.named),
       In (x, kind, d) lets ->
       ~ var_free_in_expr x app /\ answers_stable [x] A) ->
    rebuilt_under good tenv_in A app app' ->
    rebuilt_under good tenv A app (nest_lets lets app').
Proof.
  induction lets as [ | [[x kind] d] lets IH]; intros tenv tenv_in Hs Hf Hr.
  - cbn in Hs. subst. exact Hr.
  - destruct Hs as (Hg & tenv1 & Hls & Hs).
    destruct (Hf x kind d (or_introl eq_refl)) as [Hx Hst].
    cbn [nest_lets].
    apply (let_new_rebuilt good good tenv tenv1 A x kind d app
             (nest_lets lets app') Hx Hg Hls Hst).
    apply (IH tenv1 tenv_in Hs); [ | exact Hr].
    intros y k e Hin. exact (Hf y k e (or_intror Hin)).
Qed.

(* ======================================================================== *)
(* The readings, item by item                                               *)
(* ======================================================================== *)

(* A binding of the text reads as a [Let] of the model. *)
Definition binding_reads (I : inline_readings)
    (PRt : SimplifyPort.decl.Flambda.Named.t -> FlambdaModel.named -> Prop)
    (bi : Bt) (lt : Lt) : Prop :=
  let '(T3 bv _ t) := bi in
  let '(x, kind, d) := lt in
  var_of I (bv_var I bv) = Some x
  /\ var_kind I (bv_var I bv) = kind
  /\ PRt t d.

(* The extra arguments, what they pass, their [Let]s and their usages,
   item by item. *)
Fixpoint items_read (R : readings) (I : inline_readings)
    (PRp : SimplifyPort.decl.Flambda_primitive.t -> FlambdaModel.named ->
           Prop)
    (eas : list EAt) (ms : list simple) (lts : list (option Lt))
    (em : list bool) : Prop :=
  match eas, ms, lts, em with
  | [], [], [], [] => True
  | ea :: eas, m :: ms, lt :: lts, b :: em =>
    extra_arg_reads R I PRp ea m lt /\ (lt <> None -> b = true)
    /\ items_read R I PRp eas ms lts em
  | _, _, _, _ => False
  end.

Lemma items_of_nth (R : readings) (I : inline_readings)
    (PRp : SimplifyPort.decl.Flambda_primitive.t -> FlambdaModel.named ->
           Prop) :
  forall (eas : list EAt) (ms : list simple) (lts : list (option Lt))
    (em : list bool),
    length eas = length ms -> length eas = length lts ->
    length ms = length em ->
    (forall (n : nat) (ea : EAt) (s_m : simple) (lt : option Lt),
       nth_error eas n = Some ea -> nth_error ms n = Some s_m ->
       nth_error lts n = Some lt ->
       extra_arg_reads R I PRp ea s_m lt
       /\ (lt <> None -> nth_error em n = Some true)) ->
    items_read R I PRp eas ms lts em.
Proof.
  induction eas as [ | ea eas IH]; intros ms lts em H1 H2 H3 Hn;
    destruct ms as [ | m ms]; destruct lts as [ | lt lts];
    destruct em as [ | b em]; cbn in *; try discriminate; auto.
  destruct (Hn 0 ea m lt eq_refl eq_refl eq_refl) as [Hr Hb].
  split; [exact Hr | split].
  - intros Hne. specialize (Hb Hne). cbn in Hb. injection Hb. auto.
  - apply IH; try lia. intros n ea' s' lt' Ha Hm Hl.
    exact (Hn (S n) ea' s' lt' Ha Hm Hl).
Qed.

Lemma items_length (R : readings) (I : inline_readings)
    (PRp : SimplifyPort.decl.Flambda_primitive.t -> FlambdaModel.named ->
           Prop) :
  forall (eas : list EAt) (ms : list simple) (lts : list (option Lt))
    (em : list bool),
    items_read R I PRp eas ms lts em -> length eas = length em.
Proof.
  induction eas as [ | ea eas IH]; intros ms lts em H;
    destruct ms; destruct lts; destruct em; cbn in *; try contradiction;
    auto.
  destruct H as (_ & _ & H). f_equal. exact (IH _ _ _ H).
Qed.

(* ======================================================================== *)
(* The text of the rewrite                                                  *)
(* ======================================================================== *)

(* [make_rewrite] at a use whose extra arguments read: no invariant,
   the arguments kept then the extra arguments kept, and the bindings
   of the [Let]s, LAST FIRST. *)
Lemma make_rewrite_lets (R : readings) (X : expr_readings) (U : up_readings)
    (W : rewrite_readings) (I : inline_readings)
    (PRp : SimplifyPort.decl.Flambda_primitive.t -> FlambdaModel.named ->
           Prop)
    (PRt : SimplifyPort.decl.Flambda.Named.t -> FlambdaModel.named -> Prop) :
  inline_terms R X U I -> rewrites R X W -> lists_extra ->
  extra_let_texts X U I PRp PRt ->
  forall (rw : SimplifyPort.decl.Apply_cont_rewrite.t)
    (mask extra_mask : list bool)
    (mw : SimplifyPort.decl.Target_system.Machine_width.t)
    (id : SimplifyPort.decl.Apply_cont_rewrite_id.t)
    (args : list SimplifyPort.decl.Simple.t) (eas : list EAt)
    (ms : list simple) (lts : list (option Lt)),
    rewrite_reads_extra W rw mask extra_mask ->
    rid_find W _ (SimplifyPort.Apply_cont_rewrite.extra_args (acr_text W rw))
      id
    = Some (SimplifyPort.decl.Or_invalid.Ok eas) ->
    items_read R I PRp eas ms lts extra_mask ->
    if_returns
      (SimplifyPort.decl.Apply_cont_rewrite.make_rewrite rw mw
         SimplifyPort.decl.Apply_cont_rewrite.Apply_cont id args)
      (fun r =>
         exists (ss : list SimplifyPort.decl.Simple.t) (bs : list Bt),
           r = SimplifyPort.decl.Or_invalid.Ok (bs, keep mask args ++ ss)
           /\ Forall2 (simple_reads R) ss (keep extra_mask ms)
           /\ Forall2 (binding_reads I PRt) bs (rev (lets_of lts))).
Proof.
  intros IM RW LX LT rw mask extra_mask mw id args eas ms lts (Hm & Hem)
    Hfind Hitems.
  refine (rat_if_returns _ _ _
            (fun r =>
               exists (ss : list SimplifyPort.decl.Simple.t) (bs : list Bt),
                 r = SimplifyPort.decl.Or_invalid.Ok
                       (bs, keep mask args ++ ss)
                 /\ Forall2 (simple_reads R) ss (keep extra_mask ms)
                 /\ Forall2 (binding_reads I PRt) bs (rev (lets_of lts)))
            (text_acr_make_rewrite R X W RW rw mw id args) _).
  assert (Hlen' :
            length eas
            = length (SimplifyPort.Apply_cont_rewrite.extra_params_usage
                        (acr_text W rw))).
  { rewrite (items_length R I PRp eas ms lts extra_mask Hitems).
    symmetry. exact (Forall2_length Hem). }
  unfold SimplifyPort.Apply_cont_rewrite.make_rewrite.
  eapply if_returns_bind; [exact (partition_mask args _ mask Hm) | ].
  intros p ->. cbv beta iota.
  eapply if_returns_bind;
    [exact (extra_args_some R X W RW rw id _ Hfind Hlen') | ].
  intros r ->. cbv beta iota.
  match goal with
  | |- if_returns
         (bind (SimplifyPort.decl.List.fold_left2 ?F _ _ _) _) _ =>
    set (f := F)
  end.
  assert (Hf :
            forall (eas0 : list EAt)
              (us : list SimplifyPort.Apply_cont_rewrite.used)
              (em : list bool) (ms0 : list simple) (lts0 : list (option Lt))
              (acc_s : list SimplifyPort.decl.Simple.t) (acc_m : list simple)
              (acc_b : list Bt) (acc_l : list Lt)
              (req : SimplifyPort.decl.Name_occurrences.t),
              Forall2 used_reads us em ->
              items_read R I PRp eas0 ms0 lts0 em ->
              Forall2 (simple_reads R) (rev acc_s) acc_m ->
              Forall2 (binding_reads I PRt) acc_b acc_l ->
              if_returns
                (SimplifyPort.decl.List.fold_left2 f (T4 [] acc_s acc_b req)
                   eas0 us)
                (fun r =>
                   exists (s' : list SimplifyPort.decl.Simple.t)
                     (b' : list Bt)
                     (req' : SimplifyPort.decl.Name_occurrences.t),
                     r = T4 [] s' b' req'
                     /\ Forall2 (simple_reads R) (rev s')
                          (acc_m ++ keep em ms0)
                     /\ Forall2 (binding_reads I PRt) b'
                          (rev (lets_of lts0) ++ acc_l))).
  { induction eas0 as [ | ea eas0 IH];
      intros us em ms0 lts0 acc_s acc_m acc_b acc_l req Hus Hit Hs Hb.
    - destruct ms0; destruct lts0; destruct em; cbn in Hit;
        try contradiction.
      inversion Hus; subst.
      eapply if_returns_weaken;
        [apply (list_fold_left2_nil R X W RW) | ].
      intros a ->. exists acc_s, acc_b, req.
      cbn. rewrite app_nil_r. auto.
    - destruct ms0 as [ | m ms0]; destruct lts0 as [ | lt lts0];
        destruct em as [ | b em]; cbn in Hit; try contradiction.
      destruct Hit as (Hea & Hlt & Hit).
      destruct us as [ | u us']; [inversion Hus | ].
      inversion Hus as [ | ? ? ? ? Hub Hus']; subst.
      apply (list_fold_left2_cons LX).
      destruct ea as [s | v prim | v g]; cbn in Hea.
      + (* A [Simple] in scope: no [Let]. *)
        destruct Hea as [Hsm ->].
        destruct Hub as [[-> ->] | [-> ->]].
        * eapply (if_returns_bind _ _
                    (fun a =>
                       exists req1 : SimplifyPort.decl.Name_occurrences.t,
                         a = T4 [] (s :: acc_s) acc_b req1)).
          { unfold f. cbv beta iota. repeat m_assoc. m_any fn. m_pure.
            m_pure. m_any u1. m_ret. exists u1. reflexivity. }
          intros a (req1 & ->).
          eapply if_returns_weaken.
          { apply (IH us' em ms0 lts0 (s :: acc_s) (acc_m ++ [m]) acc_b
                     acc_l req1 Hus' Hit); [ | exact Hb].
            cbn. apply Forall2_app; [exact Hs | constructor; auto]. }
          intros r (s' & b2 & req' & -> & H1 & H2).
          exists s', b2, req'. split; [reflexivity | ].
          split; [ | exact H2]. rewrite <- app_assoc in H1. exact H1.
        * eapply (if_returns_bind _ _
                    (fun a =>
                       exists req1 : SimplifyPort.decl.Name_occurrences.t,
                         a = T4 [] acc_s acc_b req1)).
          { unfold f. cbv beta iota. repeat m_assoc. m_any fn. m_pure.
            repeat m_assoc. m_any c. m_pure. destruct c; cbv iota.
            - m_any u1. m_ret. exists u1. reflexivity.
            - m_ret. exists req. reflexivity. }
          intros a (req1 & ->).
          exact (IH us' em ms0 lts0 acc_s acc_m acc_b acc_l req1 Hus' Hit
                   Hs Hb).
      + (* A new variable bound to a primitive: a [Let], and it is
           used. *)
        destruct Hea as (x & d & Hx & -> & Hd & ->).
        assert (Hbt : b = true) by (apply Hlt; discriminate).
        subst b.
        destruct Hub as [[-> _] | [_ Hf']]; [ | discriminate Hf'].
        eapply (if_returns_bind _ _
                  (fun a =>
                     exists (sv : SimplifyPort.decl.Simple.t) (bi : Bt)
                       (req1 : SimplifyPort.decl.Name_occurrences.t),
                       a = T4 [] (sv :: acc_s) (bi :: acc_b) req1
                       /\ simple_reads R sv (Var x)
                       /\ binding_reads I PRt bi (x, var_kind I v, d))).
        { unfold f. cbv beta iota zeta. repeat m_assoc.
          m_with (named_create_prim_reads X U I PRp PRt LT prim
                    SimplifyPort.decl.Debuginfo.none d Hd) as t Ht.
          repeat m_assoc. m_any size. repeat m_assoc.
          m_with (bound_var_create_var X U I PRp PRt LT v
                    SimplifyPort.decl.Flambda_debug_uid.none) as bv Hbv.
          m_pure. repeat m_assoc. m_any n1. repeat m_assoc. m_any n2.
          repeat m_assoc.
          m_with (simple_var R X U I IM v x Hx) as sv Hsv.
          m_pure. m_pure. m_any u1. m_ret.
          exists sv, (T3 bv size t), u1. split; [reflexivity | ].
          split; [exact Hsv | ]. cbn. rewrite Hbv.
          split; [exact Hx | split; [reflexivity | exact Ht]]. }
        intros a (sv & bi & req1 & -> & Hsv & Hbi).
        eapply if_returns_weaken.
        { apply (IH us' em ms0 lts0 (sv :: acc_s) (acc_m ++ [Var x])
                   (bi :: acc_b) ((x, var_kind I v, d) :: acc_l) req1 Hus'
                   Hit).
          - cbn. apply Forall2_app; [exact Hs | constructor; auto].
          - constructor; assumption. }
        intros r (s' & b2 & req' & -> & H1 & H2).
        exists s', b2, req'. split; [reflexivity | ].
        split.
        * rewrite <- app_assoc in H1. exact H1.
        * cbn [lets_of rev]. rewrite <- app_assoc. exact H2.
      + contradiction. }
  eapply if_returns_bind;
    [exact (Hf eas _ extra_mask ms lts [] [] [] [] _ Hem Hitems
              (Forall2_nil _) (Forall2_nil _)) | ].
  intros r (s' & b' & req' & -> & H1 & H2). cbv beta iota.
  rewrite app_nil_r in H2.
  eapply if_returns_bind; [exact (list_rev_any LX _ _) | ]. intros l ->.
  eapply if_returns_bind;
    [exact (list_rev_append_any LX _ [] (keep mask args)) | ].
  intros l' ->. m_ret. exists (rev s'), b'. split; [reflexivity | ].
  split; [exact H1 | exact H2].
Qed.

(* [EB.rewrite_apply_cont] at such a use, for an [Apply_cont] without a
   trap action whose continuation has no shortcut: the [Apply_cont]
   with the arguments kept then the extra arguments kept; with no
   [Let], that application; else a function that puts the [Let]s,
   nested in the order of [nest_lets (rev lets)], around what it is
   given to make of the application. *)
Lemma eb_rewrite_lets (R : readings) (X : expr_readings) (U : up_readings)
    (W : rewrite_readings) (I : inline_readings)
    (PRp : SimplifyPort.decl.Flambda_primitive.t -> FlambdaModel.named ->
           Prop)
    (PRt : SimplifyPort.decl.Flambda.Named.t -> FlambdaModel.named -> Prop) :
  cmaps X -> up_texts X -> up_terms R X U -> inline_texts X ->
  inline_terms R X U I -> rewrites R X W -> lists_extra ->
  extra_let_texts X U I PRp PRt ->
  forall (uacc : SimplifyPort.decl.Upwards_acc.t)
    (rw : SimplifyPort.decl.Apply_cont_rewrite.t)
    (mask extra_mask : list bool)
    (id : SimplifyPort.decl.Apply_cont_rewrite_id.t)
    (ac : SimplifyPort.decl.Apply_cont_expr.t)
    (k : SimplifyPort.decl.Continuation.t)
    (args : list SimplifyPort.decl.Simple.t) (eas : list EAt)
    (ms : list simple) (lts : list (option Lt)),
    rewrite_reads_extra W rw mask extra_mask ->
    rid_find W _ (SimplifyPort.Apply_cont_rewrite.extra_args (acr_text W rw))
      id
    = Some (SimplifyPort.decl.Or_invalid.Ok eas) ->
    items_read R I PRp eas ms lts extra_mask ->
    ac_parts X ac = (k, args, None) ->
    shortcut_of X uacc k = None ->
    uacc_rebuilds X I uacc ->
    if_returns
      (SimplifyPort.decl.Expr_builder.rewrite_apply_cont uacc rw id ac)
      (fun r =>
         exists (ac' : SimplifyPort.decl.Apply_cont_expr.t)
           (ss : list SimplifyPort.decl.Simple.t),
           ac_parts X ac' = (k, keep mask args ++ ss, None)
           /\ Forall2 (simple_reads R) ss (keep extra_mask ms)
           /\ ((lets_of lts = []
                /\ r = SimplifyPort.decl.Expr_builder.Apply_cont ac')
               \/ exists build,
                    r = SimplifyPort.decl.Expr_builder.Expr build
                    /\ forall
                         (g : SimplifyPort.decl.Apply_cont_expr.t ->
                              M (tuple3 SimplifyPort.decl.Rebuilt_expr.t
                                   SimplifyPort.decl.Cost_metrics.t
                                   SimplifyPort.decl.Name_occurrences.t))
                         (e0 : expr),
                         if_returns (g ac')
                           (fun tr =>
                              match tr with
                              | T3 re _ no =>
                                rebuilt_reads X re e0
                                /\ names_read U no (free_variables_of_expr e0)
                              end) ->
                         if_returns (build g)
                           (fun tr =>
                              match tr with
                              | T3 re _ no =>
                                rebuilt_reads X re
                                  (nest_lets (rev (lets_of lts)) e0)
                                /\ names_read U no
                                     (free_variables_of_expr
                                        (nest_lets (rev (lets_of lts)) e0))
                              end))).
Proof.
  intros C T TM IT IM RW LX LT uacc rw mask extra_mask id ac k args eas ms lts
    Hrw Hfind Hitems Hp Hsc Hreb.
  eapply if_returns_weaken.
  { refine (rat_if_returns _ _ _
              (fun r =>
                 exists (ac' : SimplifyPort.decl.Apply_cont_expr.t)
                   (ss : list SimplifyPort.decl.Simple.t),
                   ac_parts X ac' = (k, keep mask args ++ ss, None)
                   /\ Forall2 (simple_reads R) ss (keep extra_mask ms)
                   /\ ((lets_of lts = []
                        /\ r = SimplifyPort.Expr_builder.Apply_cont ac')
                       \/ exists build,
                            r = SimplifyPort.Expr_builder.Expr build
                            /\ forall g (e0 : expr),
                                 if_returns (g ac')
                                   (fun tr =>
                                      match tr with
                                      | T3 re _ no =>
                                        rebuilt_reads X re e0
                                        /\ names_read U no
                                             (free_variables_of_expr e0)
                                      end) ->
                                 if_returns (build g)
                                   (fun tr =>
                                      match tr with
                                      | T3 re _ no =>
                                        rebuilt_reads X re
                                          (nest_lets (rev (lets_of lts)) e0)
                                        /\ names_read U no
                                             (free_variables_of_expr
                                                (nest_lets
                                                   (rev (lets_of lts)) e0))
                                      end)))
              (text_eb_rewrite_apply_cont R X W RW uacc rw id ac) _).
    unfold SimplifyPort.Expr_builder.rewrite_apply_cont,
      SimplifyPort.Expr_builder.rewrite_apply_cont0.
    eapply if_returns_bind;
      [exact (rat_ret _ _ _ (ac_import_args R X W RW ac)) | ].
    intros a Ha. cbv beta in Ha. rewrite Hp in Ha. cbn in Ha. subst a.
    repeat m_assoc. m_any u0. m_any mw.
    eapply if_returns_bind;
      [exact (make_rewrite_lets R X U W I PRp PRt IM RW LX LT rw mask
                extra_mask mw id args eas ms lts Hrw Hfind Hitems) | ].
    intros r (ss & bs & -> & Hss & Hbs). cbv beta iota.
    eapply if_returns_bind;
      [exact (ac_import_update_args R X W RW ac (keep mask args ++ ss)) | ].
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
    intros ac2 ->. cbv iota.
    destruct bs as [ | bi bs].
    - m_ret. exists ac1, ss. split; [exact Hac1 | split; [exact Hss | ]].
      left. split; [ | reflexivity].
      assert (Hn : rev (lets_of lts) = []) by (inversion Hbs; reflexivity).
      apply (f_equal (@rev _)) in Hn. rewrite rev_involutive in Hn.
      exact Hn.
    - m_ret. exists ac1, ss. split; [exact Hac1 | split; [exact Hss | ]].
      right. eexists. split; [reflexivity | ].
      intros g e0 Hg. cbv beta.
      eapply if_returns_bind; [exact Hg | ].
      intros [body cm fnb] (Hb & Hn). cbv beta iota.
      eapply if_returns_bind;
        [exact (rat_if_returns _ _ _ _ (text_ua_are_rebuilding_terms X IT uacc)
                  Hreb) | ].
      intros art Hart. cbv beta in Hart.
      exact (re_bind_lets X U I PRp PRt LT art (bi :: bs) body cm fnb
               (rev (lets_of lts)) e0 Hart Hbs Hb Hn). }
  intros r (ac' & ss & Hac' & Hss & Hcase).
  exists ac', ss. split; [exact Hac' | split; [exact Hss | ]].
  destruct Hcase as [[Hn Hr] | (build & Hr & Hb)].
  - left. split; [exact Hn | ].
    destruct r; cbn in Hr; try discriminate. injection Hr as ->. reflexivity.
  - right. destruct r; cbn in Hr; try discriminate. injection Hr as ->.
    eexists. split; [reflexivity | exact Hb].
Qed.

(* ======================================================================== *)
(* The way up                                                               *)
(* ======================================================================== *)

Theorem rebuild_apply_cont_extra_lets : rebuild_apply_cont_extra_lets_statement.
Proof.
  intros R X U W I PRp PRt C A T TM IT IM RW LX LT good tenv tenv_in after
    metadata mask extra_mask passes names ac_m ac args id uacc rw extra_m lets
    after_rebuild Q Hdesc Htrap Hspec Hsc Hrwk Hrwr
    (eas & lts & Hfind & Hl1 & Hl2 & Hn & ->) Hstays Hreb Hlen Hlene Hchain
    Hcanon Hfresh Hpasses Hnames Hafter.
  assert (Hitems : items_read R I PRp eas extra_m lts extra_mask)
    by (apply items_of_nth; auto; congruence).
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
    [exact (eb_rewrite_lets R X U W I PRp PRt C T TM IT IM RW LX LT uacc rw
              mask extra_mask id ac2 cont args eas extra_m lts Hrwr Hfind
              Hitems Hac2 Hsc Hreb) | ].
  intros r (t & ss & Hac3 & Hss & Hcase). cbv beta iota.
  set (lets := lets_of lts) in *.
  set (ac_m2 := Apply_cont_expr (ac_continuation ac_m)
                  (keep mask args_m' ++ keep extra_mask extra_m)
                  (ac_trap_action ac_m)).
  assert (Hreads2 : apply_cont_reads R X t ac_m2).
  { unfold apply_cont_reads. rewrite Hac3. cbn. rewrite Htrap.
    split; [exact Hk | split; [ | exact Logic.I]].
    apply Forall2_app; [exact (Forall2_keep _ mask _ _ Hargs) | exact Hss]. }
  assert (Has : Forall2 (simple_as good tenv_in) (ac_args ac_m) args_m').
  { clear - Hcan Hcanon. induction Hcan; constructor; auto. }
  set (masked :=
         answers_masked_at (ac_continuation ac_m) metadata (Some mask)
           (places_of mask extra_mask) (Some extra_mask) passes after).
  assert (Hmasked_in :
            rebuilt_under good tenv_in masked (Apply_cont ac_m)
              (Apply_cont ac_m2)).
  { assert (Hl1' : length args_m' = length mask)
      by (rewrite <- (Forall2_length Has); exact Hlen).
    pose proof (apply_cont_masked_at_as good tenv_in after metadata (Some mask)
                  (places_of mask extra_mask) (Some extra_mask) passes ac_m
                  args_m' (keep extra_mask extra_m) Has Hpasses) as H.
    assert (Hat :
              at_places (places_of mask extra_mask) (keep mask args_m')
                (keep extra_mask extra_m)
              = keep mask args_m' ++ keep extra_mask extra_m).
    { unfold places_of.
      rewrite <- (length_keep mask args_m' Hl1'),
        <- (length_keep extra_mask extra_m Hlene).
      apply at_places_app. }
    cbn [keep_all_or] in H. rewrite Hat in H. exact H. }
  assert (Hmasked :
            rebuilt_under good tenv masked (Apply_cont ac_m)
              (nest_lets (rev lets) (Apply_cont ac_m2))).
  { apply (nest_lets_rebuilt good masked (Apply_cont ac_m) (Apply_cont ac_m2)
             (rev lets) tenv tenv_in Hchain); [ | exact Hmasked_in].
    intros x kind d Hin. apply in_rev in Hin.
    destruct (Hfresh x kind d Hin) as (Hx & Hps & Has').
    split; [exact Hx | ].
    exact (masked_at_stable [x] (ac_continuation ac_m) metadata (Some mask)
             (places_of mask extra_mask) (Some extra_mask) passes after Hps
             Has'). }
  eapply (if_returns_bind _ _
            (fun tr =>
               match tr with
               | T3 re cm no =>
                 exists e' : expr,
                   rebuilt_reads X re e'
                   /\ rebuilt_under good tenv masked (Apply_cont ac_m) e'
                   /\ names_read U no (free_variables_of_expr e')
               end)).
  { (* The application rebuilt, where [k] stays: its term and free
       names read. *)
    destruct Hcase as [[Hnil ->] | (build & -> & Hbuild)]; cbv iota.
    - (* No [Let]. *)
      rewrite Hnil in Hmasked. cbn in Hmasked.
      repeat m_assoc.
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
        (split; [exact Hre | split; [exact Hmasked | exact Hno]]).
    - (* The [Let]s around the application. *)
      eapply if_returns_weaken.
      { apply (Hbuild _ (Apply_cont ac_m2)). cbv beta.
        repeat m_assoc.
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
          - exact (rat_ret _ _ _
                     (cmap_find_found R X U TM _ cont _ cie Ecie)).
          - intros u. apply if_returns_never. intros n s a s'.
            apply fatal_errorf_args_never_returns.
          - intros a Ha. m_ret. exact Ha. }
        intros c Hc. cbv beta in Hc. subst c.
        destruct cie; try contradiction; cbv iota;
          m_any is_cold'; m_with (ac_free_names R X U TM t ac_m2 Hreads2)
            as no Hno; m_any size; m_any cm;
          m_with (re_create_apply_cont R X U TM is_cold' t ac_m2 Hreads2)
            as re Hre;
          m_ret; (split; [exact Hre | exact Hno]). }
      intros [re cm no] (Hre & Hno).
      exists (nest_lets (rev lets) (Apply_cont ac_m2)).
      split; [exact Hre | split; [exact Hmasked | exact Hno]]. }
  intros [re cm no] (e' & Hre & Hreb' & Hno). cbv beta iota.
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
  apply (Hafter re uacc2 e' Hre Hreb').
  - unfold ue_of. rewrite Hu2, Hu1. reflexivity.
  - rewrite Hc2, Hc1. reflexivity.
  - unfold uacc_names, names_read. rewrite Hn2. exact Hn1.
Qed.
