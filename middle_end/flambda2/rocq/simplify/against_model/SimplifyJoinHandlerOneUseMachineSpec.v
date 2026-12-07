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

(* CR mshinwell: [gone_use_asks_calls] asks three calls of
   [compute_handler_env] in the order of the compiler's text. It is a
   predicate of these proofs, and not a transcription of that text as a
   function (PROVENANCE.md has the row). This file has the MIT header of
   an original file: are more credits owed? *)


(* This file defines, over a machine and over codes, the whole premise
   ([ghandler_one_use_premise]) of the statement about [compute_handler_env]
   (Join_points.v) in the case where the continuation is not recursive and
   has one use, which is inlinable. It also states
   [guse_env_premise_later_statement], proved in
   SimplifyJoinHandlerOneUsePremiseLemmas.v. The instance at the machine of
   the text, the premise in the form of the states and the statement about
   the function are in SimplifyJoinHandlerOneUseStatesSpec.v. README.md
   explains the terms over a machine, held, reading, nest of premises on
   calls and the form of the states, and says which join and which meet
   are meant.

   In this case the function takes the environment from the answer of
   [compute_use_env_with_ids]. It takes its typing environment, adds to it
   the extra parameters and arguments and sets it again, adds the constants
   lifted after the fork, and sets four fields from the environment at the
   fork.

   The premise holds the premise of [compute_use_env_with_ids] unchanged;
   eight unproved claims about the calls of these steps ([gone_use_claims]);
   the law that the environment of the text of a held use is the same at
   later states; that the state of the call holds the environment at the
   fork, the lifted constants and the extra parameters and arguments; and
   three conditions on the caller. This file follows no file of the
   compiler. *)

From Stdlib Require Import ZArith Bool List.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec FlambdaValueSpec FlambdaSemanticsSpec FlambdaClosuresSpec
  FlambdaSubkindSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaBindingTime FlambdaTypingEnv
  FlambdaTypingEnvSpec FlambdaMeetSpec FlambdaMeetKeepsSpec.
From Simplify Require Import Port_monad.
From Simplify.decl Require Or_bottom.
From SimplifyAgainstModel Require Export SimplifyMachineSpec
  SimplifyCodesSpec SimplifyMachineReadingsSpec SimplifyStateLawsMachineSpec
  SimplifyEquationClaimsSpec SimplifyEnvironmentsMachineSpec
  SimplifyJoinParametersMachineSpec SimplifyJoinEquationsMachineSpec
  SimplifyJoinEquationsPremiseSpec SimplifyJoinUseEnvPremiseSpec
  SimplifyDefinitionsMachineSpec SimplifyReturnsAsTextSpec
  SimplifyJoinDefineMachineSpec SimplifyJoinUseEnvDefinePremiseSpec.
Import ListNotations.

Section HandlerOneUse.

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
  (* The codes of the extra parameters and arguments, of the lifted
     constants, of an inlining state, of a tracker of the inlining
     history, of the kind of a use and of an extra argument. *)
  Variables epa_c lcs_c ist_c iht_c ukind_c earg_c : code.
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

  (* The call that is given the function, and the equations (as in
     SimplifyJoinUseEnvPremiseSpec.v). *)
  Variable map_site :
    bool -> El bps_c -> El use_c -> El denv_c -> m_comp MC (El denv_c).
  Variable add_eqs :
    El te_c -> bool -> El bps_c -> list (El ty_c) -> m_comp MC (El te_c).
  (* The calls of the steps after the environment of the use. *)
  Variable de_typing_env : El denv_c -> m_comp MC (El te_c).
  Variable with_typing_env : El denv_c -> El te_c -> m_comp MC (El denv_c).
  Variable set_inlining_state :
    El denv_c -> El ist_c -> m_comp MC (El denv_c).
  Variable set_inlining_history_tracker :
    El iht_c -> El denv_c -> m_comp MC (El denv_c).
  Variable set_inlined_debuginfo :
    El denv_c -> El denv_c -> m_comp MC (El denv_c).
  Variable set_at_unit_toplevel_state :
    El denv_c -> bool -> m_comp MC (El denv_c).
  Variable add_definitions_of_params :
    El te_c -> El bps_c -> m_comp MC (El te_c).
  (* The fold of the extra arguments over no parameter; at the text, the
     declared [List.fold_left2] at the function of the text, with an empty
     list of parameters. *)
  Variable extra_args_of_no_param :
    El te_c -> list (El earg_c) -> m_comp MC (El te_c).
  (* The addition of the lifted constants, which may be defined
     already. *)
  Variable add_lifted : El denv_c -> El lcs_c -> m_comp MC (El denv_c).
  (* The getters of the conditions: of the extra parameters given and of
     the kind of a use; and the inlinable kind. *)
  Variable extra_params : El epa_c -> m_comp MC (El bps_c).
  Variable use_kind : El use_c -> m_comp MC (El ukind_c).
  Variable inlinable : El ukind_c.
  (* The environment of a use, at a continuation that is not
     recursive: what it answers, and the environment of the answer. *)
  Variable Use3 : Type.
  Variable use3_env : Use3 -> El denv_c.
  Variable compute_use_env :
    option (El rh_c * bool) -> El bps_c -> El use_c -> m_comp MC Use3.

  (* The typing environment of the text of an environment at a state, as
     [guse_de_te] (SimplifyJoinUseEnvDefinePremiseSpec.v). *)
  Definition ghandler_de_te (s : m_state MC) (denv : El denv_c) : El te_c :=
    det_te (de_text s denv).

  (* ====================================================================== *)
  (* 1. The eight claims                                                    *)
  (* ====================================================================== *)

  (* Each claim is asked from the states with [gok] that hold the inputs of
     the call, where the call returns ([gif_returns_ok]). *)
  Record gone_use_claims : Prop := {
    (* The call answers the typing environment of the text of the
       environment at the state of the call. At the text this follows from
       [text_de_typing_env] (SimplifyJoinHandlerOneUseContractsSpec.v). *)
    g_de_typing_env :
      forall denv : El denv_c,
        gif_returns_ok St denv (de_typing_env denv)
          (fun s te _ => te = ghandler_de_te s denv);
    (* The call answers an environment whose text has, at the state after,
       the typing environment given. At the text this follows from
       [text_de_with_typing_env] and the law that the text of an environment
       held follows the states. *)
    g_de_with_typing_env :
      forall (denv : El denv_c) (te : El te_c),
        gif_returns_ok St (denv, te) (with_typing_env denv te)
          (fun _ denv' s' => ghandler_de_te s' denv' = te);
    (* Each of the four setters answers an environment whose text has, at
       the state after, the typing environment of the text of the one given
       at the state of the call. At the text each follows from the claim of
       its setter (SimplifyJoinHandlerOneUseContractsSpec.v) and the law that
       the text of an environment held follows the states. *)
    g_set_inlining_state :
      forall (denv : El denv_c) (inlining_state : El ist_c),
        gif_returns_ok St (denv, inlining_state)
          (set_inlining_state denv inlining_state)
          (fun s denv' s' =>
             ghandler_de_te s' denv' = ghandler_de_te s denv);
    g_set_inlining_history_tracker :
      forall (tracker : El iht_c) (denv : El denv_c),
        gif_returns_ok St (tracker, denv)
          (set_inlining_history_tracker tracker denv)
          (fun s denv' s' =>
             ghandler_de_te s' denv' = ghandler_de_te s denv);
    g_set_inlined_debuginfo :
      forall denv from : El denv_c,
        gif_returns_ok St (denv, from) (set_inlined_debuginfo denv from)
          (fun s denv' s' =>
             ghandler_de_te s' denv' = ghandler_de_te s denv);
    g_set_at_unit_toplevel_state :
      forall (denv : El denv_c) (at_unit_toplevel : bool),
        gif_returns_ok St (denv, at_unit_toplevel)
          (set_at_unit_toplevel_state denv at_unit_toplevel)
          (fun s denv' s' =>
             ghandler_de_te s' denv' = ghandler_de_te s denv);
    (* Adding the definitions of parameters whose reading by [Jr] is the
       empty list answers the typing environment given: the claim
       [definitions_of_no_param] (SimplifyJoinHandlerOneUseContractsSpec.v)
       with a guard. *)
    g_definitions_of_no_param :
      forall (te : El te_c) (params' : El bps_c),
        r_params Jr params' = [] ->
        gif_returns_ok St (te, params')
          (add_definitions_of_params te params') (fun _ te' _ => te' = te);
    (* The fold of the extra arguments over no parameter answers the typing
       environment given, and the state after is the state of the call
       (stdlib/list.ml lines 164 to 168). The call is in no list of record:
       this claim makes the state after it a state of record. *)
    g_extra_args_of_no_param :
      forall (te : El te_c) (extra_args : list (El earg_c)),
        gif_returns_ok St (te, extra_args)
          (extra_args_of_no_param te extra_args)
          (fun s te' s' => te' = te /\ s' = s)
  }.

  (* ====================================================================== *)
  (* 2. The three conditions on the caller                                  *)
  (* ====================================================================== *)

  (* A condition on the caller: from the states after [s0] that have [gok]
     and hold the use, the getter of its kind, where it returns, answers the
     inlinable kind. *)
  Definition guse_inlinable_from (use : El use_c) (s0 : m_state MC) : Prop :=
    glater_ok St s0 use (use_kind use) (fun _ kind _ => kind = inlinable).

  (* A condition on the caller: from the states after [s0] that have [gok]
     and hold [extra], the getter of its extra parameters, where it returns,
     answers parameters whose reading by [Jr] is the empty list. *)
  Definition gno_extra_params_from (extra : El epa_c) (s0 : m_state MC)
      : Prop :=
    glater_ok St s0 extra (extra_params extra)
      (fun _ extra_params' _ => r_params Jr extra_params' = []).

  (* A condition on the caller, as a nest of premises on calls from the
     states after [s0] that have [gok]: where [compute_use_env] returns,
     then [with_typing_env] sets the typing environment of its text, then
     [add_lifted] adds the lifted constants, each reading of the typing
     environment of the text before the addition, at the state of the
     addition, is one of the typing environment after it, at the state
     after. It does not say that a call returns. *)
  Definition gone_use_asks_calls (replay : option (El rh_c * bool))
      (params' : El bps_c) (use : El use_c) (lifted : El lcs_c)
      (s0 : m_state MC) : Prop :=
    glater_ok St s0 (replay, params', use, lifted)
      (compute_use_env replay params' use)
      (fun _ answer s1 =>
         forall te : El te_c,
           glater_ok St s1 (use3_env answer, te, lifted)
             (with_typing_env (use3_env answer) te)
             (fun s denv2 s2 =>
                te = ghandler_de_te s (use3_env answer) ->
                glater_ok St s2 (denv2, lifted) (add_lifted denv2 lifted)
                  (fun s3 denv3 s' =>
                     forall tenv : Typing_env.t,
                       r_env (Rs s3) (ghandler_de_te s3 denv2) tenv ->
                       r_env (Rs s') (ghandler_de_te s' denv3) tenv))).

  (* ====================================================================== *)
  (* 3. The whole premise                                                   *)
  (* ====================================================================== *)

  (* The whole premise, at the inputs of a call and at its state [s]. The
     law [creading_follows] of [u_env] is assumed; at the text it follows
     from [ocu_text_follows] of [expr_state_laws]
     (SimplifyExprStateLawsSpec.v). *)
  Definition ghandler_one_use_premise (replay : option (El rh_c * bool))
      (params' : El bps_c) (use : El use_c) (env_at_fork : El denv_c)
      (lifted : El lcs_c) (extra : El epa_c) (tenv_use : Typing_env.t)
      (args : list simple) (params : list variable)
      (kinds : list (flambda_kind * param_subkind)) (s : m_state MC)
      : Prop :=
    guse_map_runs_function O El_o O1 El_o1 MC St te_c ty_c bps_c denv_c
      use_c ghandler_de_te arg_types map_site add_eqs
    /\ guse_env_premise_with_definition O El_o O1 El_o1 MC St te_c ty_c
         bps_c bp_c nm_c ks_c kd_c mw_c am_c dacc_c smp_c bvar_c denv_c
         use_c rh_c det_c var_c uid_c bname_c Dv Dn Mode Rs Jr tv vr tn nr
         Vs subkind_of kind_of normal de_text det_te u_env u_tys to_list
         name kind has_useful_subkind_info kind_of_subkind machine_width
         mw64 unknown_with_subkind meet bottom add_equation env_at_use
         arg_types with_replay_history define_parameters var_and_uid
         bv_create bv_var bv_name_mode create_var add_definition
         define_text fold fold_text replay params' use tenv_use args
         params kinds s
    /\ gone_use_claims
    /\ creading_follows St use_c u_env
    /\ gheld St s (env_at_fork, lifted, extra)
    (* CR-someday mshinwell: At every state after [s] that has [gok] and
       holds the use, any return of the kind getter must be inlinable,
       not just its return in this handler call. *)
    /\ guse_inlinable_from use s
    (* CR-someday mshinwell: [gno_extra_params_from] leaves out the runs in
       which the continuation has extra parameters: [g_definitions_of_no_param]
       and [g_extra_args_of_no_param] speak only of no parameter. *)
    /\ gno_extra_params_from extra s
    (* CR-someday mshinwell: [gone_use_asks_calls] leaves out the runs in which
       adding the constants lifted after the fork loses a reading of the typing
       environment; SimplifyJoinHandlerOneUseSpec.v lists this case as not
       covered. *)
    /\ gone_use_asks_calls replay params' use lifted s.

  (* ====================================================================== *)
  (* 4. What the environment of a use takes, at a later state               *)
  (* ====================================================================== *)

  (* Under [cstays_laws] and the law that the environment of the text of a
     held use follows the states: if [guse_env_premise_with_definition]
     holds at a state [s], it holds of the same inputs at every state [s']
     after [s] that has [gok] and holds the three inputs. *)
  Definition guse_env_premise_later_statement : Prop :=
    cstays_laws St ->
    creading_follows St use_c u_env ->
    forall (replay : option (El rh_c * bool)) (params' : El bps_c)
      (use : El use_c) (tenv_use : Typing_env.t) (args : list simple)
      (params : list variable)
      (kinds : list (flambda_kind * param_subkind)) (s s' : m_state MC),
      guse_env_premise_with_definition O El_o O1 El_o1 MC St te_c ty_c
        bps_c bp_c nm_c ks_c kd_c mw_c am_c dacc_c smp_c bvar_c denv_c
        use_c rh_c det_c var_c uid_c bname_c Dv Dn Mode Rs Jr tv vr tn nr
        Vs subkind_of kind_of normal de_text det_te u_env u_tys to_list
        name kind has_useful_subkind_info kind_of_subkind machine_width
        mw64 unknown_with_subkind meet bottom add_equation env_at_use
        arg_types with_replay_history define_parameters var_and_uid
        bv_create bv_var bv_name_mode create_var add_definition
        define_text fold fold_text replay params' use tenv_use args
        params kinds s ->
      gstays St s s' ->
      gok St s' ->
      gheld St s' (replay, params', use) ->
      guse_env_premise_with_definition O El_o O1 El_o1 MC St te_c ty_c
        bps_c bp_c nm_c ks_c kd_c mw_c am_c dacc_c smp_c bvar_c denv_c
        use_c rh_c det_c var_c uid_c bname_c Dv Dn Mode Rs Jr tv vr tn nr
        Vs subkind_of kind_of normal de_text det_te u_env u_tys to_list
        name kind has_useful_subkind_info kind_of_subkind machine_width
        mw64 unknown_with_subkind meet bottom add_equation env_at_use
        arg_types with_replay_history define_parameters var_and_uid
        bv_create bv_var bv_name_mode create_var add_definition
        define_text fold fold_text replay params' use tenv_use args
        params kinds s'.

End HandlerOneUse.
