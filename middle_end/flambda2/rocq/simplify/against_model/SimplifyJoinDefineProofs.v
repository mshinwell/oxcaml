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

(* The proof of the statement of SimplifyJoinDefineSpec.v. Nothing here
   needs review but that the theorem has the statement of its name.
   Nothing is assumed in this file: the readings, the groups of
   contracts and the premises of the statement are premises of the
   theorem.

   THE ORDER. 1. Rules of the monad. 2. The model's definition of a
   variable: the names that it knows and the simples in terms. 3. The
   definitions of the parameters, one after the other. 4. One
   definition, from the claims. 5. The statement: the fold over the
   parameters. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaMapSpec FlambdaMapProofs FlambdaValueSpec FlambdaSemanticsSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaBindingTime FlambdaEnvAliasesProofs
  FlambdaTypingEnv FlambdaTypingEnvSpec FlambdaTypingEnvProofs
  FlambdaTypingEnvInvariantSpec FlambdaTypingEnvInvariantProofs
  FlambdaTypingEnvRefinementProofs FlambdaMeetSpec FlambdaMeetKeepsSpec.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.env.Downwards_env.
From SimplifyPort.decl Require Bound_name Bound_parameter Bound_parameters
  Bound_var Downwards_env Flambda2_types Flambda_kind.
From SimplifyPortAgainstModel Require Import FlambdaPortIntArithInvalidSpec
  FlambdaPortIntArithInvalidProofs FlambdaPortIntArithInvalidTermProofs
  SimplifyTactics SimplifyDefineVariableLemmas SimplifyJoinEquationsProofs
  SimplifyJoinDefineSpec.
Import ListNotations.

Module DEt := SimplifyPort.env.Downwards_env.

(* ======================================================================== *)
(* 1. Rules of the monad                                                    *)
(* ======================================================================== *)

(* A declared function that runs as a text: what the text returns says
   what the function returns. *)
Lemma via_text {A C : Type} (m : M A) (read : A -> C) (text : M C)
    (Q : C -> Prop) :
  runs_as_text m read text -> if_returns text Q ->
  if_returns m (fun a => Q (read a)).
Proof.
  intros H HQ n s. specialize (HQ n s). specialize (H n s).
  unfold wp, ends in *. rewrite <- H in HQ. rewrite run_bind in HQ.
  destruct (run m n s) as [a s' | e s' | ]; [ | exact I | exact I].
  rewrite run_ret in HQ. exact HQ.
Qed.

(* Two facts about a call after a call. *)
Lemma if_returns2_both {A B : Type} (m : M A) (k : A -> M B)
    (P Q : B -> Prop) :
  if_returns m (fun a => if_returns (k a) P) ->
  if_returns m (fun a => if_returns (k a) Q) ->
  if_returns m (fun a => if_returns (k a) (fun b => P b /\ Q b)).
Proof.
  intros HP HQ. m_weaken (if_returns_both _ _ _ HP HQ) as a [Ha Hb].
  exact (if_returns_both _ _ _ Ha Hb).
Qed.

(* ======================================================================== *)
(* 2. The model's definition of a variable                                  *)
(* ======================================================================== *)

(* The names that it knows. *)
Lemma defined_names (tenv : Typing_env.t) (x : variable) (kind : flambda_kind)
    (n : name) :
  Typing_env.mem None (variable_defined tenv x kind) n = true
  <-> n = Name_var x \/ Typing_env.mem None tenv n = true.
Proof.
  unfold variable_defined. destruct n as [y | sym].
  - destruct (Pos.eq_dec y x) as [-> | Hne].
    + split; [intros _; left; reflexivity | intros _].
      rewrite mem_var_is_bound. unfold Keyed.is_bound.
      rewrite add_variable_definition_lookup, name_eqb_refl. reflexivity.
    + rewrite
        (mem_add_variable_definition tenv x kind
           FlambdaBindingTime.Name_mode.normal y Hne).
      split; [intro H; right; exact H | ].
      intros [H | H]; [injection H as H; contradiction (Hne H) | exact H].
  - split; [intro H; right; exact H | ].
    intros [H | H]; [discriminate H | exact H].
Qed.

(* The simples that may occur in terms. *)
Lemma defined_terms (tenv : Typing_env.t) (x : variable) (kind : flambda_kind)
    (s : simple) :
  typing_env_well_formed tenv = true ->
  (Typing_env.mem_simple (Some FlambdaBindingTime.Name_mode.normal)
     (variable_defined tenv x kind) s
   = true
   <-> s = Var x
       \/ Typing_env.mem_simple (Some FlambdaBindingTime.Name_mode.normal)
            tenv s
          = true).
Proof.
  intros Hwf. unfold variable_defined. destruct s as [y | sym | c].
  - change
      (in_scope_in_terms
         (Typing_env.add_variable_definition tenv x kind
            FlambdaBindingTime.Name_mode.normal)
         y
       <-> Var y = Var x \/ in_scope_in_terms tenv y).
    rewrite (add_variable_definition_in_scope tenv x kind y Hwf). split.
    + intros [-> | [_ H]]; [left; reflexivity | right; exact H].
    + intros [H | H]; [injection H as ->; left; reflexivity | ].
      destruct (Pos.eq_dec y x) as [-> | Hne]; [left; reflexivity | ].
      right. split; [exact Hne | exact H].
  - split; [intro H; right; exact H | ].
    intros [H | H]; [discriminate H | exact H].
  - split; [intro H; right; reflexivity | intros _; reflexivity].
Qed.

(* ======================================================================== *)
(* 3. The definitions of the parameters, one after the other                *)
(* ======================================================================== *)

(* What the claims say of one definition, from [tenv] to [tenv']. *)
Definition one_defined (tenv : Typing_env.t) (x : variable)
    (kind : flambda_kind) (tenv' : Typing_env.t) : Prop :=
  typing_env_kept tenv tenv'
  /\ (forall (statics : static_env) (valuation : env) (v : value),
        typing_env_satisfied_strictly statics valuation tenv ->
        kind_of_value v = kind ->
        typing_env_satisfied_strictly statics ((x, v) :: valuation) tenv'
        /\ (tags_of_blocks valuation tenv ->
            tags_of_blocks ((x, v) :: valuation) tenv'))
  /\ (forall s : simple,
        Typing_env.mem_simple (Some FlambdaBindingTime.Name_mode.normal)
          tenv' s
        = Typing_env.mem_simple (Some FlambdaBindingTime.Name_mode.normal)
            (variable_defined tenv x kind) s)
  /\ (forall n : name,
        Typing_env.mem None tenv' n
        = Typing_env.mem None (variable_defined tenv x kind) n).

Lemma bind_params_snoc (params : list variable) (x : variable) :
  forall (vs' : list value) (valuation valuation'' : env),
    bind_params (params ++ [x]) vs' valuation = Some valuation'' ->
    exists (vs : list value) (v : value) (valuation' : env),
      vs' = vs ++ [v]
      /\ bind_params params vs valuation = Some valuation'
      /\ valuation'' = (x, v) :: valuation'.
Proof.
  induction params as [ | y params IH]; intros vs' valuation valuation'' H.
  - destruct vs' as [ | v [ | w vs']]; simpl in H; try discriminate H.
    injection H as <-. exists [], v, valuation. repeat split.
  - destruct vs' as [ | w vs']; simpl in H; [discriminate H | ].
    destruct (IH vs' ((y, w) :: valuation) valuation'' H)
      as (vs & v & valuation' & -> & Hbind & ->).
    exists (w :: vs), v, valuation'. repeat split. exact Hbind.
Qed.

Lemma params_defined_nil (tenv : Typing_env.t) :
  typing_env_fits tenv -> params_defined tenv [] [] tenv.
Proof.
  intro Hfits. split; [exact (kept_refl tenv Hfits) | ]. split; [ | split].
  - intro n. split; [intro H; right; exact H | ].
    intros [(x & [] & _) | H]. exact H.
  - intro s. split; [intro H; right; exact H | ].
    intros [(x & [] & _) | H]. exact H.
  - intros statics valuation valuation' vs Hsat Hkinds Hbind.
    destruct vs; simpl in Hbind; [ | discriminate Hbind].
    injection Hbind as <-. split; [exact Hsat | intro H; exact H].
Qed.

Lemma params_defined_snoc (tenv tenv1 tenv2 : Typing_env.t)
    (params : list variable) (kinds : list flambda_kind) (x : variable)
    (kind : flambda_kind) :
  typing_env_well_formed tenv1 = true ->
  params_defined tenv params kinds tenv1 ->
  one_defined tenv1 x kind tenv2 ->
  params_defined tenv (params ++ [x]) (kinds ++ [kind]) tenv2.
Proof.
  intros Hwf (Hkept & Hnames & Hterms & Hsem)
    (Hkept' & Hsem' & Hterms' & Hnames').
  split; [exact (kept_trans tenv tenv1 tenv2 Hkept Hkept') | ].
  split; [ | split].
  - intro n. split.
    + intro H. rewrite (Hnames' n) in H.
      apply (proj1 (defined_names tenv1 x kind n)) in H.
      destruct H as [-> | H].
      * left. exists x.
        split; [apply in_or_app; right; left; reflexivity | reflexivity].
      * apply (proj1 (Hnames n)) in H. destruct H as [(y & Hy & ->) | H].
        -- left. exists y.
           split; [apply in_or_app; left; exact Hy | reflexivity].
        -- right. exact H.
    + intro H. rewrite (Hnames' n).
      apply (proj2 (defined_names tenv1 x kind n)).
      destruct H as [(y & Hy & ->) | H].
      * apply in_app_or in Hy. destruct Hy as [Hy | [Hy | []]].
        -- right. apply (proj2 (Hnames (Name_var y))). left. exists y.
           split; [exact Hy | reflexivity].
        -- left. rewrite Hy. reflexivity.
      * right. apply (proj2 (Hnames n)). right. exact H.
  - intro s. split.
    + intro H. rewrite (Hterms' s) in H.
      apply (proj1 (defined_terms tenv1 x kind s Hwf)) in H.
      destruct H as [-> | H].
      * left. exists x.
        split; [apply in_or_app; right; left; reflexivity | reflexivity].
      * apply (proj1 (Hterms s)) in H. destruct H as [(y & Hy & ->) | H].
        -- left. exists y.
           split; [apply in_or_app; left; exact Hy | reflexivity].
        -- right. exact H.
    + intro H. rewrite (Hterms' s).
      apply (proj2 (defined_terms tenv1 x kind s Hwf)).
      destruct H as [(y & Hy & ->) | H].
      * apply in_app_or in Hy. destruct Hy as [Hy | [Hy | []]].
        -- right. apply (proj2 (Hterms (Var y))). left. exists y.
           split; [exact Hy | reflexivity].
        -- left. rewrite Hy. reflexivity.
      * right. apply (proj2 (Hterms s)). right. exact H.
  - intros statics valuation valuation'' vs' Hsat Hkinds Hbind.
    destruct (bind_params_snoc params x vs' valuation valuation'' Hbind)
      as (vs & v & valuation' & -> & Hbind' & ->).
    rewrite map_app in Hkinds. cbn [map] in Hkinds.
    apply app_inj_tail in Hkinds. destruct Hkinds as [Hks Hk].
    destruct (Hsem statics valuation valuation' vs Hsat Hks Hbind')
      as [Hsat1 Htags1].
    destruct (Hsem' statics valuation' v Hsat1 Hk) as [Hsat2 Htags2].
    split; [exact Hsat2 | intro H; exact (Htags2 (Htags1 H))].
Qed.

(* ======================================================================== *)
(* 4. One definition, from the claims                                       *)
(* ======================================================================== *)

Lemma definition_shown (R : readings)
    (name_of : SimplifyPort.decl.Name.t -> option name)
    (var_of : SimplifyPort.decl.Variable_.t -> variable)
    (kind_of : K.t -> flambda_kind)
    (HD : definitions R name_of var_of kind_of) (te : T.Typing_env.t)
    (x : SimplifyPort.decl.Bound_var.t) (k : K.t) (tenv : Typing_env.t)
    (x_m : variable) :
  definition_asked R var_of te x tenv x_m ->
  typing_env_fits tenv ->
  if_returns (SimplifyPort.decl.Bound_name.create_var x)
    (fun the_name =>
       if_returns (T.Typing_env.add_definition te the_name k)
         (fun te' =>
            exists tenv' : Typing_env.t,
              env_reads R te' tenv'
              /\ one_defined tenv x_m (kind_of k) tenv')).
Proof.
  intros Hasked Hfits.
  pose proof
    (definition_answer_reads R name_of var_of kind_of HD te x k tenv x_m
       Hasked) as H1.
  pose proof
    (definition_ok R name_of var_of kind_of HD te x k tenv x_m Hasked) as H2.
  pose proof
    (definition_terms R name_of var_of kind_of HD te x k tenv x_m Hasked)
    as H3.
  pose proof
    (definition_names R name_of var_of kind_of HD te x k tenv x_m Hasked)
    as H4.
  pose proof
    (definition_kept R name_of var_of kind_of HD te x k tenv x_m Hasked)
    as H5.
  m_weaken
    (if_returns2_both _ _ _ _ H1
       (if_returns2_both _ _ _ _ H2
          (if_returns2_both _ _ _ _ H3 (if_returns2_both _ _ _ _ H4 H5))))
    as the_name Hbn.
  m_weaken Hbn as te' ([tenv' Hte'] & Hok & Hterms & Hnames & Hkept).
  exists tenv'. split; [exact Hte' | ].
  split; [exact (Hkept tenv' Hte' Hfits) | ].
  split; [exact (Hok tenv' Hte') | ].
  split; [exact (Hterms tenv' Hte') | exact (Hnames tenv' Hte')].
Qed.

(* ======================================================================== *)
(* 5. The statement                                                         *)
(* ======================================================================== *)

Theorem define_parameters : define_parameters_statement.
Proof.
  intros R X J HD HP HV HT HF extra denv params' tenv params kinds Hread
    [Hparams Hkinds] Hfits Hnodup Hfresh.
  apply
    (via_text _ (de_text X) _
       (fun t' =>
          exists tenv' : Typing_env.t,
            env_reads R (DEt.typing_env t') tenv'
            /\ params_defined tenv params (map fst kinds) tenv')
       (text_de_define_parameters X HT extra denv params')).
  unfold DEt.define_parameters.
  m_with (params_to_list R X J HP params') as bps Hbps.
  rewrite <- Hbps in Hparams, Hkinds. clear Hbps. subst params.
  apply
    (if_returns_weaken _
       (fun t' =>
          exists tenv' : Typing_env.t,
            env_reads R (DEt.typing_env t') tenv'
            /\ forall ks : list (flambda_kind * param_subkind),
                 Forall2
                   (fun p k =>
                      subkind_of X (snd (param_parts J p)) = Some k)
                   bps ks ->
                 params_defined tenv (map (param_var J) bps) (map fst ks)
                   tenv')
       _);
    [ | intros t' (tenv' & Hte' & Hdefined); exists tenv';
        split; [exact Hte' | exact (Hdefined kinds Hkinds)]].
  apply
    (fold_left_inv HF _ _ _ (de_text X denv) bps
       (fun pre t' =>
          exists tenv' : Typing_env.t,
            env_reads R (DEt.typing_env t') tenv'
            /\ forall ks : list (flambda_kind * param_subkind),
                 Forall2
                   (fun p k =>
                      subkind_of X (snd (param_parts J p)) = Some k)
                   pre ks ->
                 params_defined tenv (map (param_var J) pre) (map fst ks)
                   tenv')).
  - (* No parameter yet. *)
    exists tenv. split; [exact Hread | ].
    intros ks Hks. inversion Hks; subst. exact (params_defined_nil tenv Hfits).
  - (* One more parameter. *)
    intros pre rest a t1 Hsplit (tenv1 & Hte1 & Hdefined1).
    rewrite Hsplit in Hkinds, Hnodup, Hfresh.
    destruct (Forall2_app_inv_l _ _ Hkinds)
      as (ks1 & ks2 & Hks1 & Hks2 & _).
    inversion Hks2 as [ | a0 ka rest0 krest Hka _]; subst.
    destruct ka as [km sk].
    pose proof (Hdefined1 ks1 Hks1) as Hdef1.
    assert (Hfits1 : typing_env_fits tenv1) by exact (proj1 (proj1 Hdef1)).
    assert
      (Hfresh1 : Typing_env.mem None tenv1 (Name_var (param_var J a)) = false).
    { destruct (Typing_env.mem None tenv1 (Name_var (param_var J a))) eqn:E;
        [exfalso | reflexivity].
      destruct Hdef1 as (_ & Hnames & _).
      apply (proj1 (Hnames _)) in E. destruct E as [(y & Hy & Heq) | E].
      - injection Heq as Heq. rewrite <- Heq in Hy.
        rewrite map_app in Hnodup. cbn [map] in Hnodup.
        apply NoDup_remove_2 in Hnodup. apply Hnodup.
        apply in_or_app. left. exact Hy.
      - rewrite map_app in Hfresh. cbn [map] in Hfresh.
        apply Forall_app in Hfresh. destruct Hfresh as [_ Hfresh].
        inversion Hfresh as [ | x xs Hx _]; subst.
        rewrite Hx in E. discriminate E. }
    m_with (param_var_and_uid J HV a) as var_and_uid Hvar.
    destruct var_and_uid as [v uid]. cbn [fst] in Hvar. cbv beta iota.
    m_with (bound_variable_created R _ _ _ HD v uid) as bv Hbv.
    m_with (param_kind R X J HP a) as ks Hks. cbv beta in Hks. subst ks.
    m_with (subkind_kind R X J HP _ km sk Hka) as k Hk. cbv beta in Hk.
    assert
      (Hasked :
         definition_asked R (var_of J) (DEt.typing_env t1) bv tenv1
           (param_var J a)).
    { split; [exact Hte1 | split; [ | exact Hfresh1]].
      unfold param_var. rewrite <- Hvar. exact Hbv. }
    m_weaken
      (define_variable0_typing_env extra t1 bv k _
         (definition_shown R (name_of J) (var_of J) kind_of HD
            (DEt.typing_env t1) bv k tenv1 (param_var J a) Hasked Hfits1))
      as t2 (tenv2 & Hte2 & Hone).
    exists tenv2. split; [exact Hte2 | ].
    intros ks' Hks'.
    destruct (Forall2_app_inv_l _ _ Hks') as (k1 & k2 & Hk1 & Hk2 & ->).
    inversion Hk2 as [ | a1 k' rest1 krest1 Hk' Hnil]; subst.
    inversion Hnil; subst.
    rewrite Hka in Hk'. injection Hk' as <-.
    rewrite !map_app. cbn [map fst].
    apply
      (params_defined_snoc tenv tenv1 tenv2 (map (param_var J) pre)
         (map fst k1) (param_var J a) (kind_of k)
         (proj1 (proj1 Hfits1)) (Hdefined1 k1 Hk1)).
    exact Hone.
Qed.
