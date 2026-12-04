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

(* The proofs of the two statements of SimplifyJoinUseEnvSpec.v. Nothing
   here needs review but that each theorem has the statement of its
   name. Nothing is assumed in this file: the readings, the groups of
   contracts and the premises of each statement are premises of its
   theorem.

   THE ORDER. 1. The loop, with the names: the proof of the first
   statement of the loop (SimplifyJoinEquationsProofs.v), with the
   second thing asked of each call carried beside the first. 2. The
   parameters bound, in the model. 3. The use is shown. 4. A text. 5.
   The statement of the environment of a use. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaMapSpec FlambdaMapProofs FlambdaValueSpec FlambdaSemanticsSpec
  FlambdaPrimitiveSpec FlambdaClosuresSpec FlambdaSubkindSpec
  FlambdaRangeSpec.
From OxCamlFlambda2 Require Import FlambdaPrimitiveLawsSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaTypeMeaningProofs FlambdaTypeWellFormedSpec
  FlambdaBindingTime FlambdaTypingEnv FlambdaTypingEnvSpec
  FlambdaTypingEnvKindedSpec FlambdaMeetSpec FlambdaMeetKeepsSpec
  FlambdaJoinSpec FlambdaJoinProofs.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Join_points SimplifyPort.env.Downwards_env
  SimplifyPort.env.One_continuation_use.
From SimplifyPort.decl Require Bound_parameter Bound_parameters
  Downwards_env Flambda2_types Flambda_kind Name One_continuation_use
  Or_bottom Replay_history Target_system.
From SimplifyPortAgainstModel Require Import FlambdaPortIntArithInvalidSpec
  FlambdaPortIntArithInvalidProofs FlambdaPortIntArithInvalidTermProofs
  SimplifyTactics SimplifyJoinEquationsProofs SimplifyJoinDefineProofs
  FlambdaModelExitsSpec SimplifyJoinUseEnvSpec.
Import ListNotations.

Module DEt := SimplifyPort.env.Downwards_env.

(* ======================================================================== *)
(* 1. The loop, with the names                                              *)
(* ======================================================================== *)

(* The equation of a step of the loop ([equation_step] of
   SimplifyJoinEquationsProofs.v), with the names: the environment
   that it answers knows no name that the environment of the start of
   the step did not. *)
Lemma equation_step_names (R : readings) (X : expr_readings)
    (J : join_readings) (HE : environments R (name_of J) (subkind_of X))
    (bps : list SimplifyPort.decl.Bound_parameter.t) (tys : list T.t)
    (te1 : T.Typing_env.t) (nm : SimplifyPort.decl.Name.t) (ty1 : T.t)
    (tenv tenv1 : Typing_env.t) (i : item) (t1 : flambda_type) :
  env_reads R te1 tenv1 ->
  name_of J nm = Some (Name_var (fst (fst i))) ->
  type_reads R ty1 t1 ->
  typing_env_fits tenv1 ->
  type_fits tenv1 t1 ->
  shown tenv (fun statics valuation => item_holds statics valuation i) tenv1
    (fun statics valuation =>
       exists v : value,
         lookup (fst (fst i)) valuation = Some v
         /\ type_satisfied statics valuation v t1
         /\ type_tags_of_blocks valuation t1) ->
  no_new_name tenv tenv1 ->
  equation_keeps R te1 nm ty1
  /\ if_returns (T.Typing_env.add_equation te1 nm ty1)
       (fun te' => loop_asks R te' bps tys) ->
  equation_adds_no_name R te1 nm ty1
  /\ if_returns (T.Typing_env.add_equation te1 nm ty1)
       (fun te' => loop_adds_no_name R te' bps tys) ->
  if_returns (T.Typing_env.add_equation te1 nm ty1)
    (fun te' =>
       exists tenv' : Typing_env.t,
         env_reads R te' tenv'
         /\ shown tenv (fun statics valuation => item_holds statics valuation i)
              tenv' (fun _ _ => True)
         /\ loop_asks R te' bps tys
         /\ no_new_name tenv tenv'
         /\ loop_adds_no_name R te' bps tys).
Proof.
  intros Hte1 Hnm Hty1 Hfits Htfits Hbefore Hnn Hkeeps [Hno Hrest].
  m_weaken
    (if_returns_both _ _ _
       (equation_step R X J HE bps tys te1 nm ty1 tenv tenv1 i t1 Hte1 Hnm
          Hty1 Hfits Htfits Hbefore Hkeeps)
       (if_returns_both _ _ _ Hno Hrest))
    as te' [(tenv' & Hte' & Hshown & Hasks) [Hno' Hnames']].
  exists tenv'. split; [exact Hte' | split; [exact Hshown | ]].
  split; [exact Hasks | split; [ | exact Hnames']].
  intros n Hn. exact (Hnn n (Hno' tenv1 tenv' Hte1 Hte' n Hn)).
Qed.

Theorem add_equations_on_params_names : add_equations_on_params_names_statement.
Proof.
  intros R X J HE HP te is_recursive params' tys tenv params kinds args
    Hte [Hparams Hkinds] Hargs (Hfits & Hknown & Htys) Hasks Hadds.
  destruct (arg_types_split R tys args Hargs) as (ts & Hts & Halias).
  unfold SimplifyPort.Join_points.add_equations_on_params.
  m_with (params_to_list R X J HP params') as bps Hbps.
  cbv zeta.
  rewrite <- Hbps in Hparams, Hkinds, Hasks, Hadds. clear Hbps. subst params.
  (* The parameters with the types of their arguments fit. *)
  assert
    (Hitems :
       Forall (item_fits tenv) (items_of (map (param_var J) bps) kinds ts)).
  { clear Hasks Hadds Hargs Hte Hkinds.
    revert kinds tys ts Hknown Htys Hts Halias.
    generalize args.
    induction bps as [ | p bps IH];
      intros args0 kinds tys0 ts Hknown Htys Hts Halias; [constructor | ].
    destruct kinds as [ | k kinds]; [constructor | ].
    destruct ts as [ | t ts]; [constructor | ].
    inversion Hts as [ | ty t0 tys1 ts0 Ht Hts']; subst.
    inversion Htys as [ | ty0 k0 tys2 kinds0 Hty Htys']; subst.
    inversion Halias as [ | t1 s ts1 args1 Hs Halias']; subst.
    cbn [map] in Hknown. inversion Hknown as [ | x xs Hx Hknown']; subst.
    cbn [map items_of]. constructor.
    - destruct (Hty t Ht) as [Htfits Hkind].
      split; [exact Hx | split; [exact Htfits | split; [exact Hkind | ]]].
      exact (alias_no_tags t s Hs).
    - exact (IH args1 kinds tys1 ts Hknown' Htys' Hts' Halias'). }
  apply
    (if_returns_weaken _
       (fun te' =>
          exists tenv' : Typing_env.t,
            env_reads R te' tenv'
            /\ added tenv (items_of (map (param_var J) bps) kinds ts) tenv'
            /\ no_new_name tenv tenv')
       _);
    [ | intros te' (tenv' & Hte' & Hadded & Hnn); exists tenv';
        split; [exact Hte' | split; [ | exact Hnn]];
        exact
          (added_equations_added tenv tenv' _ kinds ts args Halias Hitems
             Hadded)].
  clear Hknown Htys Halias Hargs.
  match goal with
  | |- if_returns (?F _ _ _) _ => set (loop := F)
  end.
  revert te tenv kinds ts Hte Hfits Hkinds Hts Hitems Hasks Hadds.
  generalize tys.
  induction bps as [ | p bps IH];
    intros tys1 te tenv kinds ts Hte Hfits Hkinds Hts Hitems Hasks Hadds.
  - (* No parameter is left. *)
    unfold loop. cbv beta iota. unfold seq.
    m_any u. m_ret. exists tenv. split; [exact Hte | ].
    split; [exact (added_nil tenv Hfits) | intros n Hn; exact Hn].
  - unfold loop. cbv beta iota. fold loop.
    destruct tys1 as [ | ty tys1].
    + (* More parameters than types: the function stops. *)
      m_any tmp1. apply if_returns_never. intros n s a s'.
      apply fatal_errorf_args_never_returns.
    + inversion Hkinds as [ | p0 k bps0 kinds' Hk Hkinds']; subst.
      inversion Hts as [ | ty0 t tys0 ts' Ht Hts']; subst.
      cbn [map items_of] in Hitems |- *.
      inversion Hitems as [ | i items Hi Hitems']; subst.
      cbn [loop_asks] in Hasks. cbv beta zeta in Hasks.
      cbn [loop_adds_no_name] in Hadds. cbv beta zeta in Hadds.
      destruct k as [k sk].
      m_with
        (if_returns_both _ _ _ (param_name R X J HP p)
           (if_returns_both _ _ _ Hasks Hadds))
        as nm [Hnm [Hasks1 Hadds1]].
      m_with
        (if_returns_both _ _ _ (param_kind R X J HP p)
           (if_returns_both _ _ _ Hasks1 Hadds1))
        as ks [Hks [Hasks2 Hadds2]].
      subst ks.
      apply
        (if_returns_bind _ _
           (fun te1 =>
              exists tenv1 : Typing_env.t,
                env_reads R te1 tenv1
                /\ shown tenv
                     (fun statics valuation =>
                        item_holds statics valuation
                          (param_var J p, (k, sk), t))
                     tenv1 (fun _ _ => True)
                /\ loop_asks R te1 bps tys1
                /\ no_new_name tenv tenv1
                /\ loop_adds_no_name R te1 bps tys1)).
      * (* The step on the parameter. *)
        m_with (if_returns_both _ _ _ Hasks2 Hadds2)
          as useful [Hasks3 Hadds3].
        destruct Hi as (Hknown & Htfits & Hkind & Htags).
        cbn [fst snd] in Hknown, Htfits, Hkind, Htags.
        destruct useful.
        -- (* Its subkind says something: a meet, then an equation. *)
           m_with
             (if_returns_both _ _ _
                (subkind_kind R X J HP (snd (param_parts J p)) k sk Hk)
                (if_returns_both _ _ _ Hasks3 Hadds3))
             as raw_kind [Hraw [Hasks4 Hadds4]].
           m_assoc.
           m_with (if_returns_both _ _ _ Hasks4 Hadds4)
             as width [[Hwidth Hasks5] Hadds5].
           subst width.
           m_with
             (if_returns_both _ _ _
                (subkind_type_reads R (name_of J) (subkind_of X) HE None
                   (snd (param_parts J p)) k sk Hk)
                (if_returns_both _ _ _
                   (subkind_type_ok R (name_of J) (subkind_of X) HE None
                      (snd (param_parts J p)) k sk Hk)
                   (if_returns_both _ _ _ Hasks5 Hadds5)))
             as ty_kind ([t1 Ht1] & Hok & (Hmk & Hasks6) & (Hmn & Hadds6)).
           destruct (Hok t1 Ht1) as (Hkind1 & _ & Hnames & Hwf1 & Hvalues).
           assert (Hasked : meet_asked R te ty_kind ty tenv t1 t).
           { split; [exact Hte | split; [exact Ht1 | split; [exact Ht | ]]].
             split; [exact Hfits | ].
             split; [exact (names_nothing_fits tenv t1 Hnames Hwf1) | ].
             split; [exact Htfits | ]. rewrite Hkind1, Hkind. reflexivity. }
           m_with
             (if_returns_both _ _ _
                (meet_shown R X J HE te ty_kind ty tenv t1 t (param_var J p)
                   Hasked Hknown Hmk)
                (if_returns_both _ _ _ Hasks6
                   (if_returns_both _ _ _ Hmn Hadds6)))
             as answer [Hans [Hasks7 [Hmn' Hadds7]]].
           destruct answer as [[meet_ty te1] | ];
             cbv beta iota in Hans, Hasks7, Hadds7.
           ++ destruct Hans as (t' & tenv1 & Ht' & Hte1 & Hfits' & Hshown).
              apply
                (equation_step_names R X J HE bps tys1 te1 nm meet_ty tenv
                   tenv1 (param_var J p, (k, sk), t) t' Hte1 Hnm Ht'
                   (proj1 (proj1 Hshown)) Hfits');
                [ | exact (Hmn' meet_ty te1 tenv tenv1 eq_refl Hte Hte1)
                  | exact Hasks7 | exact Hadds7].
              refine (shown_weaken tenv tenv1 _ _ _ _ _ _ Hshown).
              ** intros statics valuation _ _ _ (v & Hv & Hvk & Hat & Hvt).
                 exists v. split; [exact Hv | ].
                 split; [exact (Hvalues statics valuation v Hvk Hat) | ].
                 split; [exact Hvt | ].
                 destruct Hnames as (_ & _ & Hnotags & _).
                 split; [exact (no_tags valuation t1 Hnotags) | ].
                 exact (no_tags valuation t Htags).
              ** intros statics valuation H. exact H.
           ++ (* The meet is bottom: no valuation is as asked. *)
              m_with
                (if_returns_both _ _ _ (bottom_reads R X J HP raw_kind)
                   (if_returns_both _ _ _ Hasks7 Hadds7))
                as ty_bottom [Hbot [Hasks8 Hadds8]].
              apply
                (equation_step_names R X J HE bps tys1 te nm ty_bottom tenv
                   tenv (param_var J p, (k, sk), t) (bottom (kind_of raw_kind))
                   Hte Hnm Hbot Hfits (bottom_fits tenv _));
                [ | intros n Hn; exact Hn | exact Hasks8 | exact Hadds8].
              apply
                (shown_weaken tenv tenv (fun _ _ => False) _
                   (fun _ _ => False) _);
                [ | intros statics valuation H; destruct H
                  | exact (shown_same tenv (fun _ _ => False) Hfits)].
              intros statics valuation Hvalid Hsat Htagsv
                (v & Hv & Hvk & Hat & Hvt).
              apply (Hans statics valuation v).
              ** destruct Hnames as (_ & _ & Hnotags & _).
                 split; [exact Hvalid | split; [exact Hsat | ]].
                 split; [exact Htagsv | ].
                 split; [exact (no_tags valuation t1 Hnotags) | ].
                 exact (no_tags valuation t Htags).
              ** split; [exact (Hvalues statics valuation v Hvk Hat) | ].
                 exact Hvt.
        -- (* Its subkind says nothing: the equation. *)
           apply
             (equation_step_names R X J HE bps tys1 te nm ty tenv tenv
                (param_var J p, (k, sk), t) t Hte Hnm Ht Hfits Htfits);
             [ | intros n Hn; exact Hn | exact Hasks3 | exact Hadds3].
           refine
             (shown_weaken tenv tenv _ _ _ _ _ _
                (shown_same tenv
                   (fun statics valuation =>
                      item_holds statics valuation
                        (param_var J p, (k, sk), t))
                   Hfits)).
           ++ intros statics valuation _ _ _ H. exact H.
           ++ intros statics valuation (v & Hv & _ & _ & Hvt).
              exists v. split; [exact Hv | split; [exact Hvt | ]].
              exact (no_tags valuation t Htags).
      * (* The rest of the loop, from the environment of the step. *)
        intros te1 (tenv1 & Hte1 & Hstep & Hasks' & Hnn1 & Hadds').
        m_weaken
          (IH tys1 te1 tenv1 kinds' ts' Hte1 (proj1 (proj1 Hstep)) Hkinds'
             Hts'
             (Forall_weaken _ _ _
                (fun i Hi => item_fits_kept tenv tenv1 i (proj1 Hstep) Hi)
                Hitems')
             Hasks' Hadds')
          as te' (tenv' & Hte' & Hadded & Hnn').
        exists tenv'. split; [exact Hte' | ].
        split;
          [exact (added_cons tenv tenv1 tenv' _ _ Hitems' Hstep Hadded) | ].
        intros n Hn. exact (Hnn1 n (Hnn' n Hn)).
Qed.

(* ======================================================================== *)
(* 2. The parameters bound, in the model                                    *)
(* ======================================================================== *)

(* A variable that is no parameter keeps its value. *)
Lemma bind_params_out (params : list variable) :
  forall (vs : list value) (vars bound : env) (x : variable),
    ~ In x params ->
    bind_params params vs vars = Some bound ->
    lookup x bound = lookup x vars.
Proof.
  induction params as [ | p params IH]; intros [ | v vs] vars bound x Hx Hbind;
    simpl in Hbind; try discriminate Hbind.
  - injection Hbind as <-. reflexivity.
  - rewrite (IH vs _ bound x (fun H => Hx (or_intror H)) Hbind).
    rewrite lookup_cons.
    destruct (Pos.eqb_spec x p) as [-> | _]; [ | reflexivity].
    exfalso. apply Hx. left. reflexivity.
Qed.

(* Distinct parameters hold the values that they are bound to. *)
Lemma bind_params_in (params : list variable) :
  forall (vs : list value) (vars bound : env),
    NoDup params ->
    bind_params params vs vars = Some bound ->
    Forall2 (fun x v => lookup x bound = Some v) params vs.
Proof.
  induction params as [ | p params IH]; intros [ | v vs] vars bound Hnodup
    Hbind; simpl in Hbind; try discriminate Hbind.
  - constructor.
  - inversion Hnodup as [ | p0 ps Hp Hnodup']; subst.
    constructor; [ | exact (IH vs _ bound Hnodup' Hbind)].
    rewrite (bind_params_out params vs _ bound p Hp Hbind).
    apply lookup_head.
Qed.

Lemma Forall2_in_left {A B : Type} (P : A -> B -> Prop) (l : list A)
    (l' : list B) (a : A) :
  Forall2 P l l' -> In a l -> exists b : B, In b l' /\ P a b.
Proof.
  intro H. induction H as [ | a0 b0 l l' Hab _ IH]; intros Hin;
    [destruct Hin | ].
  destruct Hin as [-> | Hin].
  - exists b0. split; [left; reflexivity | exact Hab].
  - destruct (IH Hin) as (b & Hb & HP). exists b.
    split; [right; exact Hb | exact HP].
Qed.

(* Simples that have the same values under two environments. *)
Lemma eval_simples_same (vars vars' : env) (args : list simple) :
  Forall (fun s => eval_simple vars' s = eval_simple vars s) args ->
  eval_simples vars' args = eval_simples vars args.
Proof.
  intro H. induction H as [ | s args Hs _ IH]; [reflexivity | ].
  cbn [eval_simples]. rewrite Hs, IH. reflexivity.
Qed.

(* The arguments of a use have, in the valuation with the parameters
   bound, the values that the machine gives them: they may occur in
   terms under the environment of the use, which knows no
   parameter. *)
Lemma args_bound (tenv_use : Typing_env.t) (params : list variable)
    (args : list simple) (vs : list value)
    (vars_use valuation valuation' : env) :
  Forall (fun x => Typing_env.mem None tenv_use (Name_var x) = false) params ->
  Forall
    (fun s =>
       Typing_env.mem_simple (Some FlambdaBindingTime.Name_mode.normal)
         tenv_use s
       = true)
    args ->
  agrees_in_terms tenv_use valuation vars_use ->
  bind_params params vs valuation = Some valuation' ->
  eval_simples valuation' args = eval_simples vars_use args.
Proof.
  intros Hfresh Hargs Hagrees Hbind. apply eval_simples_same.
  refine (Forall_weaken _ _ _ _ Hargs).
  intros s Hs. destruct s as [x | sym | c]; [ | reflexivity | reflexivity].
  change (in_scope_in_terms tenv_use x) in Hs. simpl.
  rewrite (bind_params_out params vs valuation valuation' x);
    [exact (Hagrees x Hs) | | exact Hbind].
  intro Hin. pose proof (in_scope_in_terms_knows tenv_use x Hs) as Hk.
  unfold knows in Hk. rewrite Forall_forall in Hfresh.
  rewrite (Hfresh x Hin) in Hk. discriminate Hk.
Qed.

(* The range, where the parameters are defined and bound to values in
   range. *)
Lemma range_params_defined (tenv_use tenv1 : Typing_env.t)
    (params : list variable) (statics : static_env) (valuation valuation' : env)
    (vs : list value) :
  (forall n : name,
     Typing_env.mem None tenv1 n = true <->
     (exists x : variable, In x params /\ n = Name_var x)
     \/ Typing_env.mem None tenv_use n = true) ->
  NoDup params ->
  bind_params params vs valuation = Some valuation' ->
  forallb value_in_range vs = true ->
  known_in_range tenv_use statics valuation ->
  known_in_range tenv1 statics valuation'.
Proof.
  intros Hnames Hnodup Hbind Hvs [Hstatics Hknown].
  split; [exact Hstatics | ].
  intros x Hx. destruct (in_dec Pos.eq_dec x params) as [Hin | Hout].
  - destruct
      (Forall2_in_left _ params vs x
         (bind_params_in params vs valuation valuation' Hnodup Hbind) Hin)
      as (v & Hv & Hlookup).
    exists v. split; [exact Hlookup | ].
    rewrite forallb_forall in Hvs. exact (Hvs v Hv).
  - apply (proj1 (Hnames (Name_var x))) in Hx.
    destruct Hx as [(y & Hy & Heq) | Hx].
    + injection Heq as ->. contradiction (Hout Hy).
    + destruct (Hknown x Hx) as (v & Hv & Hrange).
      exists v. split; [ | exact Hrange].
      rewrite (bind_params_out params vs valuation valuation' x Hout Hbind).
      exact Hv.
Qed.

(* ======================================================================== *)
(* 3. The use is shown                                                      *)
(* ======================================================================== *)

(* From the environment of a use, through the parameters defined, to
   the environment after the equations, which knows no new name. *)
Lemma use_shown_made (good : Typing_env.t -> static_env -> env -> Prop)
    (tenv_use tenv1 tenv' : Typing_env.t) (params : list variable)
    (kinds : list (flambda_kind * param_subkind)) (args : list simple)
    (metadata : handler_metadata) :
  (forall (tenv : Typing_env.t) (statics : static_env) (valuation : env),
     good tenv statics valuation -> use_good tenv statics valuation) ->
  NoDup params ->
  Forall (fun x => Typing_env.mem None tenv_use (Name_var x) = false) params ->
  Forall
    (fun s =>
       Typing_env.mem_simple (Some FlambdaBindingTime.Name_mode.normal)
         tenv_use s
       = true)
    args ->
  params_defined tenv_use params (map fst kinds) tenv1 ->
  equations_added tenv1 params kinds args tenv' ->
  no_new_name tenv1 tenv' ->
  hm_params_kinds metadata = map fst kinds ->
  hm_params_subkinds metadata = map snd kinds ->
  use_shown good use_good params metadata (tenv_use, args) tenv'.
Proof.
  intros Hgood Hnodup Hfresh Hargs (Hkept1 & Hnames1 & Hterms1 & Hsem1)
    (Hkept2 & Hterms2 & Hsem2) Hnonew Hmk Hmsk statics vars_use valuation vs
    valuation' [Hbound [Hsat [Hagrees Hg]]] Heval Hkinds Hsubkinds Hrange
    Hbind.
  cbn [fst snd] in *.
  destruct (Hgood tenv_use statics valuation Hg) as (Hvalid & Htags & Hkr).
  rewrite Hmk in Hkinds. rewrite Hmsk in Hsubkinds.
  destruct (Hsem1 statics valuation valuation' vs Hsat Hkinds Hbind)
    as [Hsat1 Htags1].
  assert (Hhold : params_hold statics valuation' params kinds args).
  { exists vs. split.
    - rewrite
        (args_bound tenv_use params args vs vars_use valuation valuation'
           Hfresh Hargs Hagrees Hbind).
      exact Heval.
    - split;
        [exact (bind_params_in params vs valuation valuation' Hnodup Hbind) | ].
      split; [exact Hkinds | exact Hsubkinds]. }
  destruct (Hsem2 statics valuation' Hvalid Hsat1 (Htags1 Htags) Hhold)
    as (valuation_use & Hext & Hsat2 & Htags2).
  exists valuation_use. split; [ | split; [exact Hsat2 | ]].
  - intros x Hx. apply Hext. apply (proj2 (Hnames1 (Name_var x))).
    destruct Hx as [Hx | Hx]; [right; exact Hx | left].
    exists x. split; [exact (proj1 (among_In x params) Hx) | reflexivity].
  - split; [exact Hvalid | split; [exact Htags2 | ]].
    pose proof
      (range_params_defined tenv_use tenv1 params statics valuation valuation'
         vs Hnames1 Hnodup Hbind Hrange Hkr)
      as [Hstatics Hk1].
    split; [exact Hstatics | ]. intros x Hx.
    destruct (Hk1 x (Hnonew (Name_var x) Hx)) as (v & Hv & Hr).
    exists v. split; [ | exact Hr].
    rewrite (Hext x (Hnonew (Name_var x) Hx)). exact Hv.
Qed.

(* ======================================================================== *)
(* 4. A text                                                                *)
(* ======================================================================== *)

(* The text of [with_replay_history] returns a record with the typing
   environment of the record given. *)
Lemma with_replay_history_typing_env
    (replay : option (SimplifyPort.decl.Replay_history.t * bool))
    (t : DEt.t) :
  if_returns (DEt.with_replay_history replay t)
    (fun t' => DEt.typing_env t' = DEt.typing_env t).
Proof.
  unfold DEt.with_replay_history. m_any replay_history. m_ret. reflexivity.
Qed.

(* ======================================================================== *)
(* 5. The statement of the environment of a use                             *)
(* ======================================================================== *)

Theorem compute_use_env_with_ids : compute_use_env_with_ids_statement.
Proof.
  intros R X J HE HP HD HV HT HF HU HUD good Hgood replay is_recursive params'
    use tenv_use args params kinds [Hread Hargs_read] Hparams
    (Hfits & Hnodup & Hfresh & Hargs & Htys) Hasks.
  cbn [fst snd] in Hread, Hargs_read.
  unfold use_asks in Hasks.
  unfold SimplifyPort.Join_points.compute_use_env_with_ids. cbv zeta.
  apply
    (if_returns_bind _ _
       (fun denv' =>
          exists tenv' : Typing_env.t,
            env_reads R (denv_typing_env X denv') tenv'
            /\ use_made good tenv_use params kinds args tenv')).
  - (* The environment. *)
    m_assoc.
    m_with (use_env_at_use X HU use) as denv0 Hdenv0.
    cbv beta in Hdenv0. subst denv0.
    m_with
      (if_returns_both _ _ _
         (via_text _ (de_text X) _
            (fun t' =>
               DEt.typing_env t'
               = DEt.typing_env
                   (de_text X
                      (SimplifyPort.env.One_continuation_use.env
                         (ocu_text X use))))
            (text_de_with_replay_history X HUD replay _)
            (with_replay_history_typing_env replay _))
         Hasks)
      as denv1 [Hte1 Hasks1].
    cbv beta in Hte1.
    assert (Hread1 : env_reads R (denv_typing_env X denv1) tenv_use).
    { unfold denv_typing_env. rewrite Hte1. exact Hread. }
    m_with
      (if_returns_both _ _ _
         (define_parameters R X J HD HP HV HT HF false denv1 params' tenv_use
            params kinds Hread1 Hparams Hfits Hnodup Hfresh)
         Hasks1)
      as denv2 [(tenv1 & Hte2 & Hdefined) [Hloop Hnames]].
    apply
      (via_text _ (de_text X) _
         (fun t' =>
            exists tenv' : Typing_env.t,
              env_reads R (DEt.typing_env t') tenv'
              /\ use_made good tenv_use params kinds args tenv')
         (text_de_map_typing_env X HUD denv2 _)).
    unfold DEt.map_typing_env. cbv beta.
    m_assoc.
    m_with (use_arg_types X HU use) as tys Htys'.
    cbv beta in Htys'. subst tys.
    assert
      (Hinputs :
         equations_inputs_fit R tenv1 params kinds
           (SimplifyPort.env.One_continuation_use.arg_types (ocu_text X use))).
    { destruct Hdefined as ((Hfits1 & Htyfits & _ & _) & Hnames1 & _).
      split; [exact Hfits1 | ]. split.
      - rewrite Forall_forall. intros x Hx.
        apply (proj2 (Hnames1 (Name_var x))). left. exists x.
        split; [exact Hx | reflexivity].
      - refine (Forall2_impl _ _ Htys).
        intros ty k H t Ht. destruct (H t Ht) as [Hf Hk].
        split; [exact (Htyfits t Hf) | exact Hk]. }
    m_with
      (add_equations_on_params_names R X J HE HP (denv_typing_env X denv2)
         is_recursive params' _ tenv1 params kinds args Hte2 Hparams
         Hargs_read Hinputs Hloop Hnames)
      as te' (tenv' & Hte' & Hadded & Hnonew).
    unfold DEt.with_typing_env. m_ret.
    exists tenv'. split; [exact Hte' | ].
    pose proof Hdefined as (Hkept1 & Hnames1 & Hterms1 & _).
    pose proof Hadded as (Hkept2 & Hterms2 & _).
    split; [exact (kept_trans tenv_use tenv1 tenv' Hkept1 Hkept2) | ].
    split; [ | split].
    + intro n. split.
      * intro Hn. exact (proj1 (Hnames1 n) (Hnonew n Hn)).
      * intro Hn. destruct Hkept2 as (_ & _ & _ & Hkeep).
        exact (Hkeep n (proj2 (Hnames1 n) Hn)).
    + intro s. rewrite (Hterms2 s). exact (Hterms1 s).
    + intros metadata Hmk Hmsk.
      exact
        (use_shown_made good tenv_use tenv1 tenv' params kinds args metadata
           Hgood Hnodup Hfresh Hargs Hdefined Hadded Hnonew Hmk Hmsk).
  - (* The identifier and the kind of the use. *)
    intros denv' H. m_any tmp1. m_any tmp2. m_ret. exact H.
Qed.
