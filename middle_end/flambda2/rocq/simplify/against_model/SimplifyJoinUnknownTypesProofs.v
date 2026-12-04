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

(* The proof of the statement of SimplifyJoinUnknownTypesSpec.v.
   Nothing here needs review but that the theorem has the statement of
   its name. Nothing is assumed in this file: the readings, the groups
   of contracts and the premises of the statement are premises of the
   theorem.

   THE ORDER. 1. Lists. 2. The parameters typed, one after the other,
   in the model. 3. The type of one parameter, from the claims, and
   the types that the calls may return. 4. The statement: the call
   that makes the modes and the calls that make the types, then the
   fold over the parameters and the types. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaMapSpec FlambdaMapProofs FlambdaValueSpec FlambdaSemanticsSpec
  FlambdaClosuresSpec FlambdaSubkindSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaTypeWellFormedSpec FlambdaBindingTime
  FlambdaTypingEnv FlambdaTypingEnvSpec FlambdaTypingEnvInvariantSpec
  FlambdaMeetSpec FlambdaMeetKeepsSpec.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.env.Downwards_env.
From SimplifyPort.decl Require Alloc_mode Bound_name Bound_parameter
  Bound_parameters Bound_var Downwards_env Flambda2_types Flambda_kind List
  ListLabels Name Name_mode Target_system.
From SimplifyPortAgainstModel Require Import FlambdaPortIntArithInvalidSpec
  FlambdaPortIntArithInvalidProofs FlambdaPortIntArithInvalidTermProofs
  SimplifyTactics SimplifyDefineVariableLemmas SimplifyJoinEquationsProofs
  SimplifyJoinDefineProofs SimplifyJoinUseEnvProofs
  SimplifyJoinUnknownTypesSpec.
Import ListNotations.

Module DEt := SimplifyPort.env.Downwards_env.

(* ======================================================================== *)
(* 1. Lists                                                                 *)
(* ======================================================================== *)

(* What holds of the pairs of two lists of one length and of a third
   list, and speaks of the first of each pair only, holds of the first
   list and the third. *)
Lemma pairs_left {A B C : Type} (Q : A -> C -> Prop) :
  forall (la : list A) (lb : list B) (lc : list C),
    Datatypes.length la = Datatypes.length lb ->
    Forall2 (fun ab c => Q (fst ab) c) (combine la lb) lc ->
    Forall2 Q la lc.
Proof.
  induction la as [ | a la IH]; intros [ | b lb] lc Hlen H; simpl in Hlen;
    try discriminate Hlen.
  - inversion H; subst. constructor.
  - cbn [combine] in H. inversion H as [ | ab c l l' Hq Hrest]; subst.
    constructor; [exact Hq | ].
    apply (IH lb l'); [injection Hlen as Hlen; exact Hlen | exact Hrest].
Qed.

(* The values and what is stated of them, one more of each. *)
Lemma values_of_subkinds_last (statics : static_env) :
  forall (sks : list param_subkind) (vs : list value) (sk : param_subkind)
    (v : value),
    Datatypes.length vs = Datatypes.length sks ->
    values_of_subkinds statics (vs ++ [v]) (sks ++ [sk]) = true ->
    values_of_subkinds statics vs sks = true /\ value_at statics sk v = true.
Proof.
  induction sks as [ | ps sks IH]; intros [ | w vs] sk v Hlen H;
    simpl in Hlen; try discriminate Hlen.
  - cbn [app values_of_subkinds] in H. apply andb_prop in H.
    split; [reflexivity | exact (proj1 H)].
  - cbn [app values_of_subkinds] in H |- *. apply andb_prop in H.
    destruct H as [Hw H].
    destruct (IH vs sk v (eq_add_S _ _ Hlen) H) as [Hvs Hv].
    split; [rewrite Hw, Hvs; reflexivity | exact Hv].
Qed.

(* ======================================================================== *)
(* 2. The parameters typed, one after the other                             *)
(* ======================================================================== *)

Lemma params_typed_nil (tenv : Typing_env.t) :
  typing_env_fits tenv -> params_typed tenv [] [] tenv.
Proof.
  intro Hfits. split; [exact (kept_refl tenv Hfits) | ]. split; [ | split].
  - intro n. split; [intro H; right; exact H | ].
    intros [(x & [] & _) | H]. exact H.
  - intro s. split; [intro H; right; exact H | ].
    intros [(x & [] & _) | H]. exact H.
  - intros statics valuation valuation' vs _ Hsat Htags _ _ Hbind.
    destruct vs; simpl in Hbind; [ | discriminate Hbind].
    injection Hbind as <-. exists valuation.
    split; [intros x _; reflexivity | split; [exact Hsat | exact Htags]].
Qed.

(* One more parameter: its definition, then the equation of a type
   that every value of its kind and subkind has, and that has no name
   under a relation of the tag. The equation defines no name. *)
Lemma params_typed_last (tenv tenv1 tenv_d tenv2 : Typing_env.t)
    (params : list variable) (kinds : list (flambda_kind * param_subkind))
    (x : variable) (k : flambda_kind) (sk : param_subkind)
    (t : flambda_type) :
  typing_env_well_formed tenv1 = true ->
  params_typed tenv params kinds tenv1 ->
  one_defined tenv1 x k tenv_d ->
  shown tenv_d
    (fun statics valuation =>
       exists v : value,
         lookup x valuation = Some v
         /\ type_satisfied statics valuation v t
         /\ type_tags_of_blocks valuation t)
    tenv2 (fun _ _ => True) ->
  no_new_name tenv_d tenv2 ->
  tag_names t = [] ->
  (forall (statics : static_env) (valuation : env) (v : value),
     kind_of_value v = k ->
     value_at statics sk v = true -> type_satisfied statics valuation v t) ->
  params_typed tenv (params ++ [x]) (kinds ++ [(k, sk)]) tenv2.
Proof.
  intros Hwf (Hkept & Hnames & Hterms & Hsem)
    (Hkept1 & Hsem1 & Hterms1 & Hnames1) (Hkept2 & Hterms2 & Hsem2) Hnonew
    Htags_t Hty.
  split;
    [exact
       (kept_trans tenv tenv_d tenv2 (kept_trans tenv tenv1 tenv_d Hkept Hkept1)
          Hkept2)
    | ].
  split; [ | split].
  - intro n. split.
    + intro H. apply Hnonew in H. rewrite (Hnames1 n) in H.
      apply (proj1 (defined_names tenv1 x k n)) in H.
      destruct H as [-> | H].
      * left. exists x.
        split; [apply in_or_app; right; left; reflexivity | reflexivity].
      * apply (proj1 (Hnames n)) in H. destruct H as [(y & Hy & ->) | H].
        -- left. exists y.
           split; [apply in_or_app; left; exact Hy | reflexivity].
        -- right. exact H.
    + intro H. destruct Hkept2 as (_ & _ & _ & Hkeep). apply Hkeep.
      rewrite (Hnames1 n). apply (proj2 (defined_names tenv1 x k n)).
      destruct H as [(y & Hy & ->) | H].
      * apply in_app_or in Hy. destruct Hy as [Hy | [Hy | []]].
        -- right. apply (proj2 (Hnames (Name_var y))). left. exists y.
           split; [exact Hy | reflexivity].
        -- left. rewrite Hy. reflexivity.
      * right. apply (proj2 (Hnames n)). right. exact H.
  - intro s. rewrite (Hterms2 s). split.
    + intro H. rewrite (Hterms1 s) in H.
      apply (proj1 (defined_terms tenv1 x k s Hwf)) in H.
      destruct H as [-> | H].
      * left. exists x.
        split; [apply in_or_app; right; left; reflexivity | reflexivity].
      * apply (proj1 (Hterms s)) in H. destruct H as [(y & Hy & ->) | H].
        -- left. exists y.
           split; [apply in_or_app; left; exact Hy | reflexivity].
        -- right. exact H.
    + intro H. rewrite (Hterms1 s).
      apply (proj2 (defined_terms tenv1 x k s Hwf)).
      destruct H as [(y & Hy & ->) | H].
      * apply in_app_or in Hy. destruct Hy as [Hy | [Hy | []]].
        -- right. apply (proj2 (Hterms (Var y))). left. exists y.
           split; [exact Hy | reflexivity].
        -- left. rewrite Hy. reflexivity.
      * right. apply (proj2 (Hterms s)). right. exact H.
  - intros statics valuation valuation'' vs' Hvalid Hsat Htags Hkinds Hsub
      Hbind.
    destruct (bind_params_snoc params x vs' valuation valuation'' Hbind)
      as (vs & v & valuation' & -> & Hbind' & ->).
    rewrite !map_app in Hkinds. cbn [map fst] in Hkinds.
    apply app_inj_tail in Hkinds. destruct Hkinds as [Hks Hk].
    rewrite map_app in Hsub. cbn [map snd] in Hsub.
    assert (Hlen : Datatypes.length vs = Datatypes.length (map snd kinds)).
    { rewrite <- (length_map kind_of_value vs), Hks, !length_map.
      reflexivity. }
    destruct (values_of_subkinds_last statics (map snd kinds) vs sk v Hlen Hsub)
      as [Hsubs Hat].
    destruct (Hsem statics valuation valuation' vs Hvalid Hsat Htags Hks Hsubs
                Hbind')
      as (valuation1 & Hext1 & Hsat1 & Htags1).
    destruct (Hsem1 statics valuation1 v Hsat1 Hk) as [Hsat_d Htags_d].
    destruct
      (Hsem2 statics ((x, v) :: valuation1) Hvalid Hsat_d (Htags_d Htags1))
      as (valuation2 & Hext2 & Hsat2 & Htags2 & _).
    { exists v. split; [apply lookup_head | ].
      split; [exact (Hty statics _ v Hk Hat) | exact (no_tags _ t Htags_t)]. }
    exists valuation2. split; [ | split; [exact Hsat2 | exact Htags2]].
    intros y Hy. pose proof (Hnonew (Name_var y) Hy) as Hyd.
    rewrite (Hext2 y Hyd). rewrite !lookup_cons.
    destruct (Pos.eqb_spec y x) as [-> | Hne]; [reflexivity | ].
    apply Hext1. rewrite (Hnames1 (Name_var y)) in Hyd.
    apply (proj1 (defined_names tenv1 x k (Name_var y))) in Hyd.
    destruct Hyd as [Heq | Hyd]; [ | exact Hyd].
    injection Heq as Heq. contradiction (Hne Heq).
Qed.

(* ======================================================================== *)
(* 3. The type of one parameter, from the claims                            *)
(* ======================================================================== *)

(* What the claims say of the type made for a parameter. *)
Definition type_made (R : readings) (X : expr_readings) (J : join_readings)
    (bp : SimplifyPort.decl.Bound_parameter.t) (ty : T.t) : Prop :=
  exists (k : flambda_kind) (sk : param_subkind) (t : flambda_type),
    subkind_of X (snd (param_parts J bp)) = Some (k, sk)
    /\ type_reads R ty t
    /\ FlambdaTypeGrammar.kind t = k
    /\ names_nothing t
    /\ type_well_formed t = true
    /\ forall (statics : static_env) (valuation : env) (v : value),
         kind_of_value v = k ->
         value_at statics sk v = true -> type_satisfied statics valuation v t.

Lemma type_made_shown (R : readings) (X : expr_readings) (J : join_readings)
    (HE : environments R (name_of J) (subkind_of X)) (HP : parameters R X J)
    (bps : list SimplifyPort.decl.Bound_parameter.t)
    (kinds : list (flambda_kind * param_subkind))
    (bp : SimplifyPort.decl.Bound_parameter.t)
    (alloc_mode : SimplifyPort.decl.Alloc_mode.For_types.t) :
  Forall2 (fun p k => subkind_of X (snd (param_parts J p)) = Some k) bps
    kinds ->
  In bp bps ->
  if_returns (SimplifyPort.decl.Bound_parameter.kind bp)
    (fun ks =>
       if_returns
         (T.unknown_with_subkind (Some alloc_mode)
            SimplifyPort.decl.Target_system.Machine_width.mk_Sixty_four ks)
         (type_made R X J bp)).
Proof.
  intros Hkinds Hin.
  destruct (Forall2_in_left _ bps kinds bp Hkinds Hin) as ([k sk] & _ & Hk).
  m_weaken (param_kind R X J HP bp) as ks Hks. cbv beta in Hks. subst ks.
  m_weaken
    (if_returns_both _ _ _
       (subkind_type_reads R (name_of J) (subkind_of X) HE (Some alloc_mode) _
          k sk Hk)
       (subkind_type_ok R (name_of J) (subkind_of X) HE (Some alloc_mode) _ k
          sk Hk))
    as ty [[t Ht] Hok].
  destruct (Hok t Ht) as (Hkind & _ & Hnn & Hwf & Hval).
  exists k, sk, t. split; [exact Hk | split; [exact Ht | ]].
  split; [exact Hkind | split; [exact Hnn | split; [exact Hwf | exact Hval]]].
Qed.

(* A TYPE THAT THE TWO CALLS FOR ONE PARAMETER MAY RETURN: it has
   every property that holds of what the second call returns,
   wherever the first returns and then the second. *)
Definition type_answered
    (width : SimplifyPort.decl.Target_system.Machine_width.t)
    (bp : SimplifyPort.decl.Bound_parameter.t)
    (alloc_mode : SimplifyPort.decl.Alloc_mode.For_types.t) (ty : T.t)
    : Prop :=
  forall Q : T.t -> Prop,
    if_returns (SimplifyPort.decl.Bound_parameter.kind bp)
      (fun ks =>
         if_returns (T.unknown_with_subkind (Some alloc_mode) width ks) Q) ->
    Q ty.

(* What a computation returns has every property that holds of what
   it returns, wherever it returns. *)
Lemma if_returns_every {A : Type} (m : M A) :
  if_returns m (fun a => forall Q : A -> Prop, if_returns m Q -> Q a).
Proof.
  intros n s. unfold wp, ends.
  destruct (run m n s) as [a s' | e s' | ] eqn:E; [ | exact I | exact I].
  intros Q HQ. specialize (HQ n s). unfold wp, ends in HQ. rewrite E in HQ.
  exact HQ.
Qed.

(* The same of a step and the rest: what they return has every
   property that holds of what the rest returns, wherever the step
   returns and then the rest. *)
Lemma if_returns_every_bind {A B : Type} (m : M A) (k : A -> M B) :
  if_returns (bind m k)
    (fun b =>
       forall Q : B -> Prop,
         if_returns m (fun a => if_returns (k a) Q) -> Q b).
Proof.
  m_with (if_returns_every m) as a Ha.
  m_weaken (if_returns_every (k a)) as b Hb.
  intros Q HQ. exact (Hb Q (Ha _ HQ)).
Qed.

(* What is asked of the types made ([types_ask]) holds of types that
   the calls may return, pair by pair. *)
Lemma types_asked
    (width : SimplifyPort.decl.Target_system.Machine_width.t) :
  forall (bps : list SimplifyPort.decl.Bound_parameter.t)
    (modes : list SimplifyPort.decl.Alloc_mode.For_types.t) (tys : list T.t)
    (asked : list T.t -> Prop),
    Datatypes.length bps = Datatypes.length modes ->
    Forall2 (fun ab ty => type_answered width (fst ab) (snd ab) ty)
      (combine bps modes) tys ->
    types_ask width bps modes asked -> asked tys.
Proof.
  induction bps as [ | bp bps IH]; intros [ | mode modes] tys asked Hlen H
    Hask; simpl in Hlen; try discriminate Hlen.
  - inversion H; subst. exact Hask.
  - cbn [combine] in H. inversion H as [ | ab ty l tys' Hty Hrest]; subst.
    cbn [types_ask] in Hask. cbn [fst snd] in Hty.
    exact
      (IH modes tys' (fun tys => asked (ty :: tys)) (eq_add_S _ _ Hlen) Hrest
         (Hty _ Hask)).
Qed.

(* ======================================================================== *)
(* 4. The statement                                                         *)
(* ======================================================================== *)

Theorem add_parameters_unknown_types : add_parameters_unknown_types_statement.
Proof.
  intros R X J HE HP HD HV HT HL extra denv params' tenv params kinds Hread
    [Hparams Hkinds] Hfits Hnodup Hfresh Hwidth Hasks.
  apply
    (via_text _ (de_text X) _
       (fun t' =>
          exists tenv' : Typing_env.t,
            env_reads R (DEt.typing_env t') tenv'
            /\ params_typed tenv params kinds tenv')
       (text_de_add_parameters_with_unknown_types X HT extra None None denv
          params')).
  unfold DEt.add_parameters_with_unknown_types. cbv zeta.
  m_with (params_to_list R X J HP params') as bps Hbps.
  cbv beta in Hbps. subst bps. subst params.
  unfold unknown_types_asks in Hasks.
  (* The call that makes the modes, then the types: each type is one
     that the two calls for its parameter may return. *)
  m_with Hasks as modes Hasks1.
  eapply if_returns_bind;
    [apply
       (map2_inv HL _ _ _ _ (params_of J params') modes
          (fun a b ty =>
             type_made R X J a ty
             /\ type_answered (DEt.machine_width (de_text X denv)) a b ty))
    | intros tys [Hlen Htys]].
  { intros a b Hin. cbv beta. unfold type_answered.
    apply if_returns_both; [ | apply if_returns_every_bind].
    rewrite Hwidth.
    - eapply if_returns_bind;
        [exact
           (type_made_shown R X J HE HP (params_of J params') kinds a b
              Hkinds (in_combine_l _ _ _ _ Hin))
        | intros ks H; exact H].
    - intro Hnil. apply map_eq_nil in Hnil. rewrite Hnil in Hin.
      exact Hin. }
  assert (Htys' : Forall2 (type_made R X J) (params_of J params') tys).
  { apply (pairs_left _ _ _ _ Hlen). revert Htys. apply Forall2_impl.
    intros ab ty H. exact (proj1 H). }
  assert
    (Hasks2 :
       fold_asks R (denv_typing_env X denv) (params_of J params') tys).
  { apply
      (types_asked (DEt.machine_width (de_text X denv)) _ modes _
         (fun tys' =>
            fold_asks R (denv_typing_env X denv) (params_of J params') tys')
         Hlen);
      [ | exact Hasks1].
    revert Htys. apply Forall2_impl. intros ab ty H. exact (proj2 H). }
  clear Htys Hlen Hasks Hasks1 modes.
  (* The fold. *)
  unfold DEt.add_parameters. cbv zeta.
  m_with (params_to_list R X J HP params') as bps Hbps.
  cbv beta in Hbps. subst bps.
  unfold seq. m_assoc. m_any tmp1.
  destruct (int_neq tmp1 _).
  { m_assoc. m_any tmp2.
    eapply if_returns_bind;
      [apply (if_returns_never _ (fun _ => False)); intros n s a s';
       apply fatal_errorf_args_never_returns
      | intros u []]. }
  m_pure.
  eapply if_returns_weaken;
    [apply
       (fold_left2_inv HL _ _ _ _ (de_text X denv) (params_of J params') tys
          (fun pa pb t' =>
             exists tenv' : Typing_env.t,
               env_reads R (DEt.typing_env t') tenv'
               /\ (forall ks : list (flambda_kind * param_subkind),
                     Forall2
                       (fun p k =>
                          subkind_of X (snd (param_parts J p)) = Some k)
                       pa ks ->
                     params_typed tenv (map (param_var J) pa) ks tenv')
               /\ forall (ra : list SimplifyPort.decl.Bound_parameter.t)
                    (rb : list T.t),
                    params_of J params' = pa ++ ra ->
                    tys = pb ++ rb ->
                    Forall2 (type_made R X J) ra rb
                    /\ fold_asks R (DEt.typing_env t') ra rb))
    | intros t' [_ (tenv' & Hte' & Htyped & _)]; exists tenv';
      split; [exact Hte' | exact (Htyped kinds Hkinds)]].
  - (* No parameter yet. *)
    exists tenv. split; [exact Hread | split].
    + intros ks Hks. inversion Hks; subst.
      exact (params_typed_nil tenv Hfits).
    + intros ra rb Hra Hrb. cbn [app] in Hra, Hrb. subst ra rb.
      split; [exact Htys' | exact Hasks2].
  - (* One more parameter. *)
    intros pa ra pb rb a b t1 Hsplit Hsplit' _
      (tenv1 & Hte1 & Htyped1 & Hrest).
    destruct (Hrest (a :: ra) (b :: rb) Hsplit Hsplit') as [Hmade Hasks_a].
    inversion Hmade as [ | a0 b0 ra0 rb0 Hmade_a Hmade_r]; subst a0 b0 ra0 rb0.
    destruct Hmade_a as (km & sk & t & Hka & Ht & Hkt & Hnn & Hwf & Hval).
    rewrite Hsplit in Hkinds, Hnodup, Hfresh.
    destruct (Forall2_app_inv_l _ _ Hkinds)
      as (ks1 & ks2 & Hks1 & Hks2 & _).
    pose proof (Htyped1 ks1 Hks1) as Htyped.
    assert (Hfits1 : typing_env_fits tenv1) by exact (proj1 (proj1 Htyped)).
    assert
      (Hfresh1 : Typing_env.mem None tenv1 (Name_var (param_var J a)) = false).
    { destruct (Typing_env.mem None tenv1 (Name_var (param_var J a))) eqn:E;
        [exfalso | reflexivity].
      destruct Htyped as (_ & Hnames & _).
      apply (proj1 (Hnames _)) in E. destruct E as [(y & Hy & Heq) | E].
      - injection Heq as Heq. rewrite <- Heq in Hy.
        rewrite map_app in Hnodup. cbn [map] in Hnodup.
        apply NoDup_remove_2 in Hnodup. apply Hnodup.
        apply in_or_app. left. exact Hy.
      - rewrite map_app in Hfresh. cbn [map] in Hfresh.
        apply Forall_app in Hfresh. destruct Hfresh as [_ Hfresh].
        inversion Hfresh as [ | x xs Hx _]; subst.
        rewrite Hx in E. discriminate E. }
    cbn [fold_asks] in Hasks_a. cbv zeta in Hasks_a.
    (* The variable of the parameter, and the bound variable. *)
    m_with (if_returns_both _ _ _ (param_var_and_uid J HV a) Hasks_a)
      as var_and_uid [Hvar Hasks1].
    destruct var_and_uid as [v uid]. cbn [fst snd] in Hvar, Hasks1.
    cbv beta iota.
    m_with
      (if_returns_both _ _ _ (bound_variable_created R _ _ _ HD v uid) Hasks1)
      as bv [Hbv Hasks2'].
    assert (Hbv' : bound_variable_reads (var_of J) bv (param_var J a)).
    { unfold param_var. rewrite <- Hvar. exact Hbv. }
    (* The kind of the type, and the definition. *)
    unfold DEt.add_variable0. m_assoc.
    m_with (if_returns_both _ _ _ (kind_of_type R _ _ _ HD b t Ht) Hasks2')
      as k [Hk Hasks3].
    cbv beta in Hk. rewrite Hkt in Hk.
    assert
      (Hasked :
         definition_asked R (var_of J) (DEt.typing_env t1) bv tenv1
           (param_var J a)).
    { split; [exact Hte1 | split; [exact Hbv' | exact Hfresh1]]. }
    m_with
      (define_variable0_typing_env extra t1 bv k _
         (if_returns2_both _ _ _ _
            (definition_shown R (name_of J) (var_of J) kind_of HD
               (DEt.typing_env t1) bv k tenv1 (param_var J a) Hasked Hfits1)
            Hasks3))
      as t2 [(tenv_d & Hte_d & Hone) Hasks4].
    rewrite Hk in Hone.
    (* The name of the variable, and the equation. *)
    m_with (if_returns_both _ _ _ (proj1 Hbv') Hasks4) as v' [Hv' Hasks5].
    cbv beta in Hv'.
    m_with
      (if_returns_both _ _ _ (variable_name R _ _ _ HD v') Hasks5)
      as nm [Hnm (Hkeeps & Hno & Hasks6)].
    cbv beta in Hnm. rewrite Hv' in Hnm.
    assert (Hfits_d : typing_env_fits tenv_d) by exact (proj1 (proj1 Hone)).
    m_with
      (if_returns_both _ _ _
         (equation_shown R X J HE (DEt.typing_env t2) nm b tenv_d
            (param_var J a) t Hte_d Hnm Ht Hfits_d
            (names_nothing_fits tenv_d t Hnn Hwf) Hkeeps)
         (if_returns_both _ _ _ Hno Hasks6))
      as te' [(tenv2 & Hte2 & Hshown) [Hno' Hasks7]].
    m_ret. exists tenv2. split; [exact Hte2 | split].
    + intros ks' Hks'.
      destruct (Forall2_app_inv_l _ _ Hks') as (k1 & k2 & Hk1 & Hk2 & ->).
      inversion Hk2 as [ | a1 k' rest1 krest1 Hk' Hnil]; subst.
      inversion Hnil; subst.
      rewrite Hka in Hk'. injection Hk' as <-.
      destruct Hnn as (_ & _ & Htagn & _).
      rewrite map_app. cbn [map].
      exact
        (params_typed_last tenv tenv1 tenv_d tenv2 (map (param_var J) pa) k1
           (param_var J a) (FlambdaTypeGrammar.kind t) sk t
           (proj1 (proj1 Hfits1)) (Htyped1 k1 Hk1) Hone Hshown
           (Hno' tenv_d tenv2 Hte_d Hte2) Htagn Hval).
    + intros ra' rb' Hra' Hrb'.
      rewrite Hsplit in Hra'. rewrite Hsplit' in Hrb'.
      rewrite <- app_assoc in Hra', Hrb'. cbn [app] in Hra', Hrb'.
      apply app_inv_head in Hra'. apply app_inv_head in Hrb'.
      injection Hra' as <-. injection Hrb' as <-.
      split; [exact Hmade_r | exact Hasks7].
Qed.
