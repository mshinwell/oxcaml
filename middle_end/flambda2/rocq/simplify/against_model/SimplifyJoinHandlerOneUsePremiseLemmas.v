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


(* THE STATEMENT OF SECTION 4 OF
   SimplifyJoinHandlerOneUseMachineSpec.v, PROVED, over any machine:
   what the environment of a use takes holds at a later state
   ([guse_env_premise_later]). NOTHING IS ASSUMED IN THIS FILE.

   THE PROOF. The groups of the laws and of the claims are of no
   state. Of the start, at the later state:
   - the environment of the text of the use is the same (the law of
     the statement), it is held at the first state (a law of the
     texts), so the typing environment of its text is the same and
     is held at the first state (two laws of the texts), and it
     has the readings that it had (the law of the readings of an
     environment);
   - the types of the text of the use are the same and are held at
     the first state (two laws of the texts), so their readings are
     the same aliases, and they fit as they fitted (the law of
     the reading of a type;
     the lemmas [arg_types_read_later] and [types_fit_later] of
     SimplifyJoinUseEnvPremiseLemmas.v);
   - the parameters keep their readings (the law of the view of the
     variables; [params_read_later] of the same file);
   - the nest is asked from the states after the later state, which
     are states after the first (the transitivity of [gstays]).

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
From SimplifyAgainstModel Require Import SimplifyMachineSpec
  SimplifyCodesSpec SimplifyMachineReadingsSpec SimplifyStateLawsMachineSpec
  SimplifyEquationClaimsSpec SimplifyEnvironmentsMachineSpec
  SimplifyJoinParametersMachineSpec SimplifyJoinEquationsMachineSpec
  SimplifyJoinEquationsPremiseSpec SimplifyJoinUseEnvPremiseSpec
  SimplifyJoinUseEnvPremiseLemmas SimplifyDefinitionsMachineSpec
  SimplifyReturnsAsTextSpec SimplifyJoinDefineMachineSpec
  SimplifyJoinUseEnvDefinePremiseSpec SimplifyJoinHandlerOneUseMachineSpec.
Import ListNotations.

Section Use_premise_later.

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
  (* The codes of the record of the text of an environment, of a
     variable, of a debugging identifier and of a bound name. *)
  Variables det_c var_c uid_c bname_c : code.
  Variables Dv Dn Mode : Type.
  Variable Rs :
    m_state MC ->
    greadings (El dacc_c) (El te_c) (El ty_c) (El smp_c) (El bvar_c).
  Variable Jr : gparam_readings (El bps_c) (El bp_c) (El var_c) (El ks_c).
  Variable tv : gtable_view MC (El var_c) Dv.
  Variable vr : Dv -> variable -> Prop.
  Variable tn : gtable_view MC (El nm_c) Dn.
  Variable nr : Dn -> FlambdaTypeGrammar.name -> Prop.
  Variable Vs : m_state MC -> El var_c -> variable.
  Variable subkind_of : El ks_c -> option (flambda_kind * param_subkind).
  Variable kind_of : El kd_c -> flambda_kind.
  Variable normal : Mode.
  (* The readings of a text. *)
  Variable de_text : m_state MC -> El denv_c -> El det_c.
  Variable det_te : El det_c -> El te_c.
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
  (* The calls of the definition of the parameters. *)
  Variable var_and_uid : El bp_c -> m_comp MC (El var_c * El uid_c).
  Variable bv_create :
    El var_c -> El uid_c -> Mode -> m_comp MC (El bvar_c).
  Variable bv_var : El bvar_c -> m_comp MC (El var_c).
  Variable bv_name_mode : El bvar_c -> m_comp MC Mode.
  Variable create_var : El bvar_c -> m_comp MC (El bname_c).
  Variable add_definition :
    El te_c -> El bname_c -> El kd_c -> m_comp MC (El te_c).
  (* The text of the definition, the fold of the text and the fold
     from the first element. *)
  Variable define_text :
    bool -> El det_c -> El bps_c -> m_comp MC (El det_c).
  Variable fold :
    bool -> El det_c -> list (El bp_c) -> m_comp MC (El det_c).
  Variable fold_text :
    bool -> El det_c -> list (El bp_c) -> m_comp MC (El det_c).

  Lemma guse_env_premise_later :
    guse_env_premise_later_statement O El_o O1 El_o1 MC St te_c ty_c bps_c
      bp_c nm_c ks_c kd_c mw_c am_c dacc_c smp_c bvar_c denv_c use_c rh_c
      det_c var_c uid_c bname_c Dv Dn Mode Rs Jr tv vr tn nr Vs subkind_of
      kind_of normal de_text det_te u_env u_tys to_list name kind
      has_useful_subkind_info kind_of_subkind machine_width mw64
      unknown_with_subkind meet bottom add_equation env_at_use arg_types
      with_replay_history define_parameters var_and_uid bv_create bv_var
      bv_name_mode create_var add_definition define_text fold fold_text.
  Proof.
    intros L Fuenv replay params' use tenv_use args params kinds s s'
      (G & Hok & Hheld & Hstart) Hst Hok' Hheld'.
    split; [exact G | split; [exact Hok' | split; [exact Hheld' | ]]].
    destruct G as (Geq & _ & [Fte Ftys Hte Henv Htys] & _ & _).
    destruct Geq as ([Ftype Fenvr] & FV & _).
    destruct Hstart as (Hread & Hargs & Hparams & Hfit & Hnest).
    assert (Huse : gheld St s use) by exact (proj2 Hheld).
    assert (Hdenv : gheld St s (u_env s use)) by exact (Henv s use Hok Huse).
    assert (Htys0 : gheld St s (u_tys s use))
      by exact (Htys s use Hok Huse).
    split.
    { rewrite (Fuenv s s' use Hst Huse).
      rewrite (Fte s s' (u_env s use) Hst Hdenv).
      exact
        (proj2
           (Fenvr s s' _ tenv_use Hst (Hte s (u_env s use) Hok Hdenv))
           Hread). }
    split.
    { rewrite (Ftys s s' use Hst Huse).
      eapply arg_types_read_later;
        [exact Ftype | exact Hst | exact Htys0 | exact Hargs]. }
    split.
    { eapply params_read_later; [exact FV | exact Hst | exact Hparams]. }
    split.
    { destruct Hfit as (Hfits & Hnodup & Hfresh & Hargsmem & Htysfit).
      split; [exact Hfits | split; [exact Hnodup | ]].
      split; [exact Hfresh | split; [exact Hargsmem | ]].
      rewrite (Ftys s s' use Hst Huse).
      eapply types_fit_later;
        [exact Ftype | exact Hst | exact Htys0 | | exact Htysfit].
      intros t Ht. exact Ht. }
    intros n s1 Hok1 Hst1 Hx.
    exact (Hnest n s1 Hok1 (cstays_trans St L s s' s1 Hst Hst1) Hx).
  Qed.

End Use_premise_later.
