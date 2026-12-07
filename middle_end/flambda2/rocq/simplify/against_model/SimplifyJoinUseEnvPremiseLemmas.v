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


(* THE COMPOSITION OF THE
   ENVIRONMENT OF A USE WITH THE EQUATIONS ON THE PARAMETERS, OVER A
   MACHINE, PROVED ([guse_gives_equations_premise_statement],
   SimplifyJoinUseEnvPremiseSpec.v): the caller's whole premise at
   the state of its call gives the whole premise of the second
   statement of the equations at the state at which the equations
   are called.

   HOW EACH PART OF THE PREMISE OF THE EQUATIONS IS GOT.
   - THE GROUPS: handed on; they are a part of the caller's groups.
   - [gok] OF THE STATE: by the keeping of the four calls, one after
     the other, from [gok] of the caller's state.
   - THE HELD FRAME. The types: the answer of the call of the types
     of the arguments, by its keeping. The parameters: held at the
     caller's state, and what is held stays held along the four
     calls. THE ENVIRONMENT: the typing environment of the text of
     the environment that the definition of the parameters answered
     is held by A LAW OF THE TEXTS ([g_de_te_held]), not by a call.
   - THE READINGS.
     * The environment reads, at the state of the equations, as the
       environment of the model that THE OWED STATEMENT OF THE
       DEFINITION OF THE PARAMETERS gives at the state after the
       definition; it is carried one state on by the law of the
       readings. To use that statement, the typing environment of
       the text of the environment before the definition must read
       as the environment of the use: by the claim of the
       environment of a use, by [gwith_replay_keeps_te], by the law
       that the text of an environment held follows the states, and
       by the law of the readings.
     * The parameters read: from the caller's start, by the law of
       the view of the variables.
     * The readings of the types are aliases of the arguments: the types
       answered are those of the text of the use (the claim of the
       types of a use, and the law that they follow the states); as
       the text of a use held gives types held, their readings are
       carried from the caller's state by the law of the readings.
     * The inputs fit: the environment of the model fits, has the
       parameters, and a type that fits the environment of the use
       fits it: all three from [params_defined], which the owed
       statement gives; the kinds from the caller's start.
   - THE TWO NESTS: THEY ARE NOT ESTABLISHED. They are the innermost
     level of the caller's nest, which the four runs open one level
     after the other; each level is asked at the very state that its
     anchor is (reflexivity of [gstays]).
   The transitivity of [gstays] is used to carry readings from the
   caller's state, not for an anchor.

   THE SECOND THEOREM ([guse_site_gives_equations_premise]), of the
   call that is given the function: the state after the definition
   of the parameters has [gok] and holds the parameters, the use and
   the environment that the definition answered (by the keeping of
   the three calls before); so the guarded part of the claim of text
   ([guse_map_runs_function]) is used there, ONCE, and gives the
   run of the types of the arguments and the run of the equations.
   The first theorem is then of that run of the types.

   This file follows no file of the compiler. *)

From Stdlib Require Import ZArith Bool List.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec FlambdaValueSpec FlambdaSemanticsSpec FlambdaClosuresSpec
  FlambdaSubkindSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaBindingTime FlambdaTypingEnv
  FlambdaTypingEnvSpec FlambdaMeetSpec FlambdaMeetKeepsSpec.
From Simplify Require Import Port_monad.
From Simplify.decl Require Or_bottom.
From SimplifyAgainstModel Require Import SimplifyJoinDefineSpec
  SimplifyMachineSpec SimplifyCodesSpec SimplifyMachineReadingsSpec
  SimplifyStateLawsMachineSpec SimplifyEquationClaimsSpec
  SimplifyEnvironmentsMachineSpec SimplifyJoinParametersMachineSpec
  SimplifyJoinEquationsMachineSpec SimplifyJoinEquationsPremiseSpec
  SimplifyJoinUseEnvPremiseSpec.
Import ListNotations.

Section Composition.

  Variable O : Type.
  Variable El_o : O -> Type.
  Variable O1 : Type.
  Variable El_o1 : O1 -> Type -> Type.
  Variable MC : machine.

  #[local] Abbreviation code := (SimplifyCodesSpec.code O O1).
  #[local] Abbreviation El := (SimplifyCodesSpec.El El_o El_o1).
  #[local] Abbreviation gstates :=
    (@SimplifyCodesSpec.gstates O El_o O1 El_o1 MC).

  Variable St : gstates.
  Variables te_c ty_c bps_c bp_c nm_c ks_c kd_c mw_c am_c : code.
  Variables dacc_c smp_c bvar_c : code.
  (* The codes of an environment, of a use and of a replay history. *)
  Variables denv_c use_c rh_c : code.
  Variables V Dv Dn : Type.
  Variable Rs :
    m_state MC ->
    greadings (El dacc_c) (El te_c) (El ty_c) (El smp_c) (El bvar_c).
  Variable Jr : gparam_readings (El bps_c) (El bp_c) V (El ks_c).
  Variable tv : gtable_view MC V Dv.
  Variable vr : Dv -> variable -> Prop.
  Variable tn : gtable_view MC (El nm_c) Dn.
  Variable nr : Dn -> FlambdaTypeGrammar.name -> Prop.
  Variable subkind_of : El ks_c -> option (flambda_kind * param_subkind).
  Variable kind_of : El kd_c -> flambda_kind.
  (* The readings of a text, each of a state. *)
  Variable de_te : m_state MC -> El denv_c -> El te_c.
  Variable u_env : m_state MC -> El use_c -> El denv_c.
  Variable u_tys : m_state MC -> El use_c -> list (El ty_c).
  (* The calls of the equations. *)
  Variable to_list : El bps_c -> m_comp MC (list (El bp_c)).
  Variable name : El bp_c -> m_comp MC (El nm_c).
  Variable kind : El bp_c -> m_comp MC (El ks_c).
  Variable has_useful_subkind_info : El ks_c -> m_comp MC bool.
  Variable kind_of_subkind : El ks_c -> m_comp MC (El kd_c).
  Variable machine_width : El te_c -> m_comp MC (El mw_c).
  Variable mw64 : El mw_c.
  Variable unknown_with_subkind :
    option (El am_c) -> El mw_c -> El ks_c -> m_comp MC (El ty_c).
  Variable meet :
    El te_c -> El ty_c -> El ty_c ->
    m_comp MC (Simplify.decl.Or_bottom.t (El ty_c * El te_c)).
  Variable bottom : El kd_c -> m_comp MC (El ty_c).
  Variable add_equation :
    El te_c -> El nm_c -> El ty_c -> m_comp MC (El te_c).
  (* The calls of the caller before the equations. *)
  Variable env_at_use : El use_c -> m_comp MC (El denv_c).
  Variable arg_types : El use_c -> m_comp MC (list (El ty_c)).
  Variable with_replay_history :
    option (El rh_c * bool) -> El denv_c -> m_comp MC (El denv_c).
  Variable define_parameters :
    bool -> El denv_c -> El bps_c -> m_comp MC (El denv_c).
  (* The call that is given the function (at the text:
     [DE.map_typing_env], given the function of the text, on whether
     the continuation is recursive, the parameters, the use and the
     environment), and the equations (at the text:
     [add_equations_on_params]). *)
  Variable map_site :
    bool -> El bps_c -> El use_c -> El denv_c -> m_comp MC (El denv_c).
  Variable add_eqs :
    El te_c -> bool -> El bps_c -> list (El ty_c) -> m_comp MC (El te_c).

  (* What the parameters read as at a state, they read as at a later
     state: by the law of the view of the variables. *)
  Lemma params_read_later (s s' : m_state MC) (params' : El bps_c)
      (params : list variable)
      (kinds : list (flambda_kind * param_subkind)) :
    gview_follows St tv -> gstays St s s' ->
    gparams_read_at O El_o O1 El_o1 MC bps_c bp_c ks_c V Dv Jr tv vr
      subkind_of s params' params kinds ->
    gparams_read_at O El_o O1 El_o1 MC bps_c bp_c ks_c V Dv Jr tv vr
      subkind_of s' params' params kinds.
  Proof.
    intros FV Hst [Hp Hk]. split; [ | exact Hk]. clear Hk.
    induction Hp as [ | p x l l' [d [Hd Hx]] _ IH]; [constructor | ].
    constructor; [ | exact IH].
    exists d. split; [exact (FV s s' Hst _ d Hd) | exact Hx].
  Qed.

  (* The types of a list held read, at a later state, as the aliases
     that they read as: by the law of the reading of a type. *)
  Lemma arg_types_read_later (s s' : m_state MC) (tys : list (El ty_c))
      (args : list simple) :
    (forall (s1 s2 : m_state MC) (t : El ty_c),
       gstays St s1 s2 -> gheld St s1 t ->
       r_type (Rs s2) t = r_type (Rs s1) t) ->
    gstays St s s' -> gheld St s tys ->
    garg_types_read O El_o O1 El_o1 MC te_c ty_c dacc_c smp_c bvar_c Rs s
      tys args ->
    garg_types_read O El_o O1 El_o1 MC te_c ty_c dacc_c smp_c bvar_c Rs s'
      tys args.
  Proof.
    intros F Hst Hh H. unfold garg_types_read in *.
    induction H as [ | ty a tys args (t & Ht & Ha) _ IH]; [constructor | ].
    destruct Hh as [Hty Htys].
    constructor; [ | exact (IH Htys)].
    exists t. split; [rewrite (F s s' ty Hst Hty); exact Ht | exact Ha].
  Qed.

  (* If every type that fits [tenv] fits [tenv1], and the readings at a
     state of the types of a list held fit [tenv], their readings at a
     later state fit [tenv1]. *)
  Lemma types_fit_later (s s' : m_state MC) (tenv tenv1 : Typing_env.t)
      (tys : list (El ty_c))
      (kinds : list (flambda_kind * param_subkind)) :
    (forall (s1 s2 : m_state MC) (t : El ty_c),
       gstays St s1 s2 -> gheld St s1 t ->
       r_type (Rs s2) t = r_type (Rs s1) t) ->
    gstays St s s' -> gheld St s tys ->
    (forall t : flambda_type, type_fits tenv t -> type_fits tenv1 t) ->
    Forall2
      (fun ty k =>
         forall t : flambda_type,
           r_type (Rs s) ty = Some t ->
           type_fits tenv t /\ FlambdaTypeGrammar.kind t = fst k)
      tys kinds ->
    Forall2
      (fun ty k =>
         forall t : flambda_type,
           r_type (Rs s') ty = Some t ->
           type_fits tenv1 t /\ FlambdaTypeGrammar.kind t = fst k)
      tys kinds.
  Proof.
    intros F Hst Hh Hfit H.
    induction H as [ | ty k tys kinds Hty _ IH]; [constructor | ].
    destruct Hh as [Hhty Hhtys]. constructor; [ | exact (IH Hhtys)].
    intros t Ht. rewrite (F s s' ty Hst Hhty) in Ht.
    destruct (Hty t Ht) as [Hf Hk]. split; [exact (Hfit t Hf) | exact Hk].
  Qed.

  Lemma guse_gives_equations_premise :
    guse_gives_equations_premise_statement O El_o O1 El_o1 MC St te_c ty_c
      bps_c bp_c nm_c ks_c kd_c mw_c am_c dacc_c smp_c bvar_c denv_c use_c
      rh_c V Dv Dn Rs Jr tv vr tn nr subkind_of kind_of de_te u_env u_tys
      to_list name kind has_useful_subkind_info kind_of_subkind
      machine_width mw64 unknown_with_subkind meet bottom add_equation
      env_at_use arg_types with_replay_history define_parameters.
  Proof.
    intros L (Kenv & Ktys & Krh & Kdef) replay params' use tenv_use args
      params kinds s0 (G & Hok0 & Hheld0 & Hstart) n0 n1 n2 n3 denv0 denv1
      denv2 tys s1 s2 s3 s4 E0 E1 E2 E3.
    destruct G
      as (Geq & [Cenv Ctys] & [Fte Ftys Hte Henv Htys] & Greplay & Gdefine).
    destruct Hstart as (Hread & Hargs & Hparams & Hfit & Hnest).
    pose proof Geq as ([Ftype Fenvr] & FV & _).
    assert (Hreplay0 : gheld St s0 replay) by exact (proj1 (proj1 Hheld0)).
    assert (Hparams0 : gheld St s0 params') by exact (proj2 (proj1 Hheld0)).
    assert (Huse0 : gheld St s0 use) by exact (proj2 Hheld0).
    (* The environment of the use, from the caller's state. *)
    pose proof (Kenv use n0 s0 Hok0 Huse0) as K0.
    unfold gwp in K0. rewrite E0 in K0.
    destruct K0 as (Hok1 & Hdenv0 & Hg01 & Hst01).
    pose proof (Cenv use n0 s0 Hok0 Huse0) as C0.
    unfold gwp in C0. rewrite E0 in C0. cbv beta iota in C0.
    pose proof (Hnest n0 s0 Hok0 (cstays_refl St L s0) Huse0) as N1.
    unfold gwp in N1. rewrite E0 in N1. cbv beta iota in N1.
    subst denv0.
    assert (Hdenv0s0 : gheld St s0 (u_env s0 use))
      by exact (Henv s0 use Hok0 Huse0).
    assert (Hte0s0 : gheld St s0 (de_te s0 (u_env s0 use)))
      by exact (Hte s0 _ Hok0 Hdenv0s0).
    (* The replay history, from the state after. *)
    assert (Hrd1 : gheld St s1 (replay, u_env s0 use)).
    { split; [ | exact Hdenv0].
      exact (Hg01 (c_option (c_pair rh_c c_bool)) replay Hreplay0). }
    pose proof (Krh replay (u_env s0 use) n1 s1 Hok1 Hrd1) as K1.
    unfold gwp in K1. rewrite E1 in K1.
    destruct K1 as (Hok2 & Hdenv1 & Hg12 & Hst12).
    pose proof (Greplay replay (u_env s0 use) n1 s1 Hok1 Hrd1) as C1.
    unfold gwp in C1. rewrite E1 in C1. cbv beta iota in C1.
    pose proof (N1 n1 s1 Hok1 (cstays_refl St L s1) Hrd1) as N2.
    unfold gwp in N2. rewrite E1 in N2. cbv beta iota in N2.
    assert (Hst02 : gstays St s0 s2)
      by exact (cstays_trans St L _ _ _ Hst01 Hst12).
    assert (Hte2 : de_te s2 denv1 = de_te s0 (u_env s0 use)).
    { rewrite C1. exact (Fte s0 s1 (u_env s0 use) Hst01 Hdenv0s0). }
    assert (Hread2 : r_env (Rs s2) (de_te s2 denv1) tenv_use).
    { rewrite Hte2.
      exact (proj2 (Fenvr s0 s2 _ tenv_use Hst02 Hte0s0) Hread). }
    pose proof (params_read_later s0 s2 params' params kinds FV Hst02 Hparams)
      as Hparams2.
    (* The definition of the parameters, from the state after. *)
    assert (Hdp2 : gheld St s2 (denv1, params')).
    { split; [exact Hdenv1 | ].
      exact (Hg12 bps_c params' (Hg01 bps_c params' Hparams0)). }
    destruct Hfit as (Hfits & Hnodup & Hfresh & Hargsmem & Htysfit).
    pose proof (Kdef denv1 params' n2 s2 Hok2 Hdp2) as K2.
    unfold gwp in K2. rewrite E2 in K2.
    destruct K2 as (Hok3 & Hdenv2 & Hg23 & Hst23).
    pose proof
      (Gdefine denv1 params' tenv_use params kinds Hfits Hnodup Hfresh n2 s2
         Hok2 (conj Hread2 Hparams2) Hdp2)
      as C2.
    unfold gwp in C2. rewrite E2 in C2. cbv beta iota in C2.
    destruct C2 as (tenv1 & Hread3 & Hdefined).
    pose proof (N2 n2 s2 Hok2 (cstays_refl St L s2) Hdp2) as N3.
    unfold gwp in N3. rewrite E2 in N3. cbv beta iota in N3.
    (* The types of the arguments, from the state after: the state at
       which the function given to [DE.map_typing_env] is called. *)
    assert (Huse3 : gheld St s3 use)
      by exact (Hg23 use_c use (Hg12 use_c use (Hg01 use_c use Huse0))).
    pose proof (Ktys use n3 s3 Hok3 Huse3) as K3.
    unfold gwp in K3. rewrite E3 in K3.
    destruct K3 as (Hok4 & Htys4 & Hg34 & Hst34).
    pose proof (Ctys use n3 s3 Hok3 Huse3) as C3.
    unfold gwp in C3. rewrite E3 in C3. cbv beta iota in C3.
    pose proof (N3 n3 s3 Hok3 (cstays_refl St L s3) Huse3) as N4.
    unfold gwp in N4. rewrite E3 in N4. cbv beta iota in N4.
    destruct N4 as [Nasks Nadds].
    assert (Hst03 : gstays St s0 s3)
      by exact (cstays_trans St L _ _ _ Hst02 Hst23).
    assert (Hst04 : gstays St s0 s4)
      by exact (cstays_trans St L _ _ _ Hst03 Hst34).
    assert (Etys : tys = u_tys s0 use).
    { rewrite C3. exact (Ftys s0 s3 use Hst03 Huse0). }
    assert (Htys0 : gheld St s0 (u_tys s0 use))
      by exact (Htys s0 use Hok0 Huse0).
    assert (Hte3 : gheld St s3 (de_te s3 denv2))
      by exact (Hte s3 denv2 Hok3 Hdenv2).
    (* The premise of the equations, at the state after. *)
    exists tenv1. split; [exact Hdefined | ].
    destruct Hdefined as ((Hfits1 & Htyfits & _ & _) & Hnames1 & _ & _).
    split; [exact Geq | ].
    split; [exact Hok4 | ].
    split.
    { split; [split | exact Htys4].
      - exact (Hg34 te_c _ Hte3).
      - exact
          (Hg34 bps_c params'
             (Hg23 bps_c params'
                (Hg12 bps_c params' (Hg01 bps_c params' Hparams0)))). }
    split; [ | exact Nadds].
    split; [exact (proj2 (Fenvr s3 s4 _ tenv1 Hst34 Hte3) Hread3) | ].
    split;
      [exact (params_read_later s0 s4 params' params kinds FV Hst04 Hparams)
      | ].
    split.
    { rewrite Etys.
      exact (arg_types_read_later s0 s4 _ args Ftype Hst04 Htys0 Hargs). }
    split; [ | exact Nasks].
    split; [exact Hfits1 | ].
    split.
    { rewrite Forall_forall. intros x Hx.
      apply (proj2 (Hnames1 (Name_var x))). left. exists x.
      split; [exact Hx | reflexivity]. }
    rewrite Etys.
    exact
      (types_fit_later s0 s4 tenv_use tenv1 _ kinds Ftype Hst04 Htys0
         Htyfits Htysfit).
  Qed.

  (* THE SAME AT THE CALL THAT IS GIVEN THE FUNCTION: the call runs the
     function, so the types of the arguments were answered from the
     state after the definition of the parameters, and the theorem
     above is of that run. *)
  Lemma guse_site_gives_equations_premise :
    guse_site_gives_equations_premise_statement O El_o O1 El_o1 MC St te_c
      ty_c bps_c bp_c nm_c ks_c kd_c mw_c am_c dacc_c smp_c bvar_c denv_c
      use_c rh_c V Dv Dn Rs Jr tv vr tn nr subkind_of kind_of de_te u_env
      u_tys to_list name kind has_useful_subkind_info kind_of_subkind
      machine_width mw64 unknown_with_subkind meet bottom add_equation
      env_at_use arg_types with_replay_history define_parameters map_site
      add_eqs.
  Proof.
    intros L HK HM replay is_recursive params' use tenv_use args params
      kinds s0 Hprem n0 n1 n2 n3 denv0 denv1 denv2 denv3 s1 s2 s3 s5 E0 E1
      E2 E3.
    (* The state after the definition has [gok] and holds the inputs
       of the call that is given the function. *)
    pose proof HK as (Kenv & _ & Krh & Kdef).
    pose proof Hprem as (_ & Hok0 & Hheld0 & _).
    assert (Hreplay0 : gheld St s0 replay) by exact (proj1 (proj1 Hheld0)).
    assert (Hparams0 : gheld St s0 params') by exact (proj2 (proj1 Hheld0)).
    assert (Huse0 : gheld St s0 use) by exact (proj2 Hheld0).
    pose proof (Kenv use n0 s0 Hok0 Huse0) as K0.
    unfold gwp in K0. rewrite E0 in K0.
    destruct K0 as (Hok1 & Hdenv0 & Hg01 & _).
    assert (Hrd1 : gheld St s1 (replay, denv0)).
    { split; [ | exact Hdenv0].
      exact (Hg01 (c_option (c_pair rh_c c_bool)) replay Hreplay0). }
    pose proof (Krh replay denv0 n1 s1 Hok1 Hrd1) as K1.
    unfold gwp in K1. rewrite E1 in K1.
    destruct K1 as (Hok2 & Hdenv1 & Hg12 & _).
    assert (Hdp2 : gheld St s2 (denv1, params')).
    { split; [exact Hdenv1 | ].
      exact (Hg12 bps_c params' (Hg01 bps_c params' Hparams0)). }
    pose proof (Kdef denv1 params' n2 s2 Hok2 Hdp2) as K2.
    unfold gwp in K2. rewrite E2 in K2.
    destruct K2 as (Hok3 & Hdenv2 & Hg23 & _).
    assert (Hin3 : gheld St s3 (params', use, denv2)).
    { split; [split | exact Hdenv2].
      - exact (Hg23 bps_c params' (proj2 Hdp2)).
      - exact (Hg23 use_c use (Hg12 use_c use (Hg01 use_c use Huse0))). }
    destruct (HM is_recursive params' use denv2 denv3 n3 s3 s5 Hok3 Hin3 E3)
      as (tys & s4 & te' & Etys & Eeqs & Ete).
    destruct
      (guse_gives_equations_premise L HK replay params' use tenv_use args
         params kinds s0 Hprem n0 n1 n2 n3 denv0 denv1 denv2 tys s1 s2 s3 s4
         E0 E1 E2 Etys)
      as (tenv1 & Hdefined & Hcallee).
    exists tys, s4, tenv1.
    split; [exact Etys | ]. split; [rewrite Ete; exact Eeqs | ].
    split; [exact Hdefined | exact Hcallee].
  Qed.

End Composition.
