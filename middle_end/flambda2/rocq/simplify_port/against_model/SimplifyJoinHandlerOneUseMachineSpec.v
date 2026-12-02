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


(* THE ENVIRONMENT OF A HANDLER FOR
   ONE INLINABLE USE ([compute_handler_env] of Simplify, Join_points.v,
   in the case where the continuation is not recursive and has one
   use, which is inlinable): ITS WHOLE PREMISE AS ONE DEFINITION OVER A
   MACHINE AND OVER CODES ([ghandler_one_use_premise]), AND ONE
   STATEMENT OVER A MACHINE: what the environment of a use takes
   holds at a later state ([guse_env_premise_later_statement];
   proved in SimplifyJoinHandlerOneUsePremiseLemmas.v). NOTHING IS
   PROVED HERE. The instance at the machine of Simplify's Rocq text,
   the same premise in the form of the states, and the statement of
   the function: SimplifyJoinHandlerOneUseStatesSpec.v.

   THE CASE. The function calls the environment of a use
   ([compute_use_env_with_ids]) and what that answers becomes the
   environment of the handler, after steps that are to keep its
   typing environment: the typing environment of the environment is
   taken, and the extra parameters and arguments are brought into
   it (none here); it is set again in the environment; the
   constants lifted after the fork are added; four fields are set
   from the environment of the fork.

   WHAT THE PREMISE HAS.
   - WHAT THE ENVIRONMENT OF A USE TAKES, the two definitions of
     which its packaged premise is made
     ([guse_map_runs_function], SimplifyJoinUseEnvPremiseSpec.v, and
     [guse_env_premise_with_definition],
     SimplifyJoinUseEnvDefinePremiseSpec.v), of the same inputs and
     the same state. NOTHING OF IT IS CHANGED. So this premise takes
     the premise of the equations on the parameters IN THE FORM OVER
     A MACHINE THAT THE ENVIRONMENT OF A USE TAKES: the four groups
     of claims of [gequations_groups] and the two nests relayed by
     the start. REACH IS NOT GAINED BY GOING UP: parts of that
     premise are recorded as false of the compiler in the landed
     form (the head of the landed statement of this case,
     SimplifyJoinHandlerOneUseSpec.v, names [equation_terms]; the
     second nest asks of a meet what is known false of some meets).
     The second is a premise here as it was there. Of the first,
     THE GROUPS HERE SAY NOTHING: that an equation and a meet keep
     the simples at the normal name mode is asked of the calls of
     the first nest only, of every reading
     ([gequation_terms_calls], [gmeet_terms_calls],
     SimplifyTermsCallsSpec.v), and nothing shows it of those calls
     in a run of the compiler (a count on runs was made, and is not
     the premise: the head of SimplifyJoinEquationsMachineSpec.v, at
     the words WHAT A COUNT ON RUNS FOUND AT THE CALLS OF THE LOOP).
   - EIGHT NEW CLAIMS ([gone_use_claims]), each ASSUMED, each IN THE
     GUARDED FORM: asked from the states with [gok] that hold the
     inputs of the call, and only where the call returns.
     1. [g_de_typing_env]: the call that takes the typing
        environment of an environment answers the typing
        environment of its text, read at the state of the call.
     2. [g_de_with_typing_env]: the call that sets it answers an
        environment whose typing environment of the text, read at
        the state after, is the one given.
     3 to 6. [g_set_inlining_state],
        [g_set_inlining_history_tracker], [g_set_inlined_debuginfo],
        [g_set_at_unit_toplevel_state]: each setter answers an
        environment whose typing environment of the text, read at
        the state after, is that of the environment given, read at
        the state of the call.
     7. [g_definitions_of_no_param]: the definitions of parameters
        that read as none answer the typing environment given.
     8. [g_extra_args_of_no_param]: the fold of the extra arguments
        over no parameter answers the typing environment given, AT
        THE STATE OF THE CALL. (At the text the call is given a
        function and is in no list of record: the claim says that
        the state after is the state of the call.)
   - ONE NEW LAW OF A READING, ASSUMED: THE ENVIRONMENT OF THE TEXT OF A
     USE HELD FOLLOWS THE STATES (it is the same at a later state).
     WHY IT IS NEEDED: the function asks the kind of the use before it
     calls the environment of a use, so the state at which the
     environment of a use is called is a later state than the state
     of this call; its premise is asked at the state of this call
     and is carried to the later one, and its start reads the
     environment of the text of the use. (The environment of a use
     alone did not need this law: its first call is made at the
     state of its call.)
   - THREE CONDITIONS ON THE CALLER, which are no claims about a
     function of the compiler: each is of the inputs of this call,
     asked from the states after the state of the call.
     c. [guse_inlinable_from]: THE USE IS INLINABLE: the getter of
        the kind of the use, where it returns, answers the inlinable
        kind.
     d. [gno_extra_params_from]: THERE IS NO EXTRA PARAMETER: the
        getter of the extra parameters of what was given, where it
        returns, answers parameters that read as none.
     e. [gone_use_asks_calls]: THE ADDITION OF THE LIFTED CONSTANTS
        LOSES NO READING. RELAYED, AS A NEST: where the environment
        of the use returns; where the setting of its own typing
        environment then returns; where the addition of the
        constants lifted after the fork then returns: the typing
        environment of the text reads, at the state after, as every
        environment of the model that it read as before the
        addition. One way. It does not say that a call returns.
   - That the state of the call holds the environment of the fork,
     the lifted constants and the extra parameters and arguments.

   WHAT IS NOT IN IT: any claim of the getter of the extra arguments,
   of the lookup of the use in them, and of the three getters of the
   fork. Nothing is supposed of what they answer; that they keep the
   states is of a list of record, and is no part of a premise over a
   machine. (That the list of the extra parameters is the reading of
   them is a claim of the group of the parameters, which the
   equations take.)

   This file follows no file of the compiler.

   WHICH JOIN AND WHICH MEET are meant in this file: README.md of this
   folder, at those words. *)

From Stdlib Require Import ZArith Bool List.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaMapSpec FlambdaValueSpec FlambdaSemanticsSpec FlambdaClosuresSpec
  FlambdaSubkindSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaBindingTime FlambdaTypingEnv
  FlambdaTypingEnvSpec FlambdaMeetSpec FlambdaMeetKeepsSpec.
From SimplifyPort Require Import Port_monad.
From SimplifyPort.decl Require Or_bottom.
From SimplifyPortAgainstModel Require Export SimplifyMachineSpec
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
    m_comp MC (SimplifyPort.decl.Or_bottom.t (El ty_c * El te_c)).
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
  (* The fold of the extra arguments over no parameter (at the text:
     the declared [List.fold_left2] at the function of the text, the
     list of the parameters empty). *)
  Variable extra_args_of_no_param :
    El te_c -> list (El earg_c) -> m_comp MC (El te_c).
  (* The addition of the lifted constants, which may be defined
     already. *)
  Variable add_lifted : El denv_c -> El lcs_c -> m_comp MC (El denv_c).
  (* The getters of the conditions: the extra parameters of what was
     given; the kind of a use, and the inlinable kind. *)
  Variable extra_params : El epa_c -> m_comp MC (El bps_c).
  Variable use_kind : El use_c -> m_comp MC (El ukind_c).
  Variable inlinable : El ukind_c.
  (* The environment of a use, at a continuation that is not
     recursive: what it answers, and the environment of the answer. *)
  Variable Use3 : Type.
  Variable use3_env : Use3 -> El denv_c.
  Variable compute_use_env :
    option (El rh_c * bool) -> El bps_c -> El use_c -> m_comp MC Use3.

  (* THE TYPING ENVIRONMENT OF THE TEXT OF AN ENVIRONMENT, at a state:
     the projection of the record of the text ([guse_de_te],
     SimplifyJoinUseEnvDefinePremiseSpec.v). *)
  Definition ghandler_de_te (s : m_state MC) (denv : El denv_c) : El te_c :=
    det_te (de_text s denv).

  (* ====================================================================== *)
  (* 1. The eight claims                                                    *)
  (* ====================================================================== *)

  (* EACH IS IN THE GUARDED FORM: from a state with [gok] that holds
     the inputs of the call, where the call returns. *)
  Record gone_use_claims : Prop := {
    (* The call answers the typing environment of the text of the
       environment, read at the state of the call. *)
    (* ASSUMED. At Simplify's Rocq text it is what the landed claim
       [text_de_typing_env] (SimplifyJoinHandlerOneUseContractsSpec.v:
       the call runs as the projection of the field) says of a run
       that returns. The evidence and the limits are those of that
       claim, and are not repeated here. *)
    g_de_typing_env :
      forall denv : El denv_c,
        gif_returns_ok St denv (de_typing_env denv)
          (fun s te _ => te = ghandler_de_te s denv);
    (* The call answers an environment whose typing environment of the
       text, read at the state after, is the one given. *)
    (* ASSUMED. At Simplify's Rocq text it comes from the landed claim
       [text_de_with_typing_env] (the same file: the call runs as its
       text), which is asked at every fuel and from every state, with
       the law that the text of an environment held follows the
       states. The evidence and the limits are those of that claim. *)
    g_de_with_typing_env :
      forall (denv : El denv_c) (te : El te_c),
        gif_returns_ok St (denv, te) (with_typing_env denv te)
          (fun _ denv' s' => ghandler_de_te s' denv' = te);
    (* EACH OF THE FOUR SETTERS answers an environment whose typing
       environment of the text, read at the state after, is that of
       the environment given, read at the state of the call. *)
    (* ASSUMED, each. At Simplify's Rocq text each comes from the
       landed claim of its setter ([text_de_set_inlining_state],
       [text_de_set_inlining_history_tracker],
       [text_de_set_inlined_debuginfo],
       [text_de_set_at_unit_toplevel_state],
       SimplifyJoinHandlerOneUseContractsSpec.v: the call runs as its
       text, and the text does not write the typing environment), with
       the law that the text of an environment held follows the
       states. The evidence and the limits are those of those claims:
       a test of each on inputs built by hand, IN WHICH THE STATE AFTER
       IS NOT COMPARED. *)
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
    (* The definitions of parameters that read as none answer the
       typing environment given. *)
    (* ASSUMED. The landed [definitions_of_no_param]
       (SimplifyJoinHandlerOneUseContractsSpec.v), asked with a guard.
       The evidence and the limits are those of that claim. *)
    g_definitions_of_no_param :
      forall (te : El te_c) (params' : El bps_c),
        r_params Jr params' = [] ->
        gif_returns_ok St (te, params')
          (add_definitions_of_params te params') (fun _ te' _ => te' = te);
    (* The fold of the extra arguments over no parameter answers the
       typing environment given, AT THE STATE OF THE CALL. *)
    (* ASSUMED. Read: stdlib/list.ml 136 to 146 (of two empty lists the
       fold answers its start; of an empty list and one that is not,
       it raises). The landed claim of the fold
       ([fold_left2_inv], SimplifyJoinUnknownTypesContractsSpec.v) is
       of every function and says nothing of the state after; THIS ONE
       SAYS THAT THE STATE AFTER IS THE STATE OF THE CALL, which no
       test of that claim compared. The call is given a function and
       is in no list of record: without this, nothing says that the
       state after it is a state of record. *)
    g_extra_args_of_no_param :
      forall (te : El te_c) (extra_args : list (El earg_c)),
        gif_returns_ok St (te, extra_args)
          (extra_args_of_no_param te extra_args)
          (fun s te' s' => te' = te /\ s' = s)
  }.

  (* ====================================================================== *)
  (* 2. The three conditions on the caller                                  *)
  (* ====================================================================== *)

  (* THE USE IS INLINABLE: A CONDITION ON THE CALLER, of the use given.
     From the states after [s0] that hold the use, the getter of its
     kind, where it returns, answers the inlinable kind. *)
  Definition guse_inlinable_from (use : El use_c) (s0 : m_state MC) : Prop :=
    glater_ok St s0 use (use_kind use) (fun _ kind _ => kind = inlinable).

  (* THERE IS NO EXTRA PARAMETER: A CONDITION ON THE CALLER, of the extra
     parameters and arguments given. From the states after [s0] that
     hold them, the getter of their parameters, where it returns,
     answers parameters that read as none. *)
  Definition gno_extra_params_from (extra : El epa_c) (s0 : m_state MC)
      : Prop :=
    glater_ok St s0 extra (extra_params extra)
      (fun _ extra_params' _ => r_params Jr extra_params' = []).

  (* THE ADDITION OF THE LIFTED CONSTANTS LOSES NO READING: A CONDITION ON
     THE CALLER, RELAYED AS A NEST. IT IS NO RECORD OF ONE RUN. From the
     states after [s0]: where the environment of the use returns an
     answer; from the states after, where the setting of a typing
     environment in the environment of that answer returns, the
     typing environment being that of the text of that environment
     at the state of the setting; from the states after, where the
     addition of the lifted constants then returns: the typing
     environment of the text of what it answers reads, at the state
     after, as every environment of the model that the one before
     the addition read as, at the state of the addition. ONE WAY. It
     does not say that a call returns. *)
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

  (* THE WHOLE PREMISE, of the inputs of a call and of the state [s] of
     that call: the two definitions of the packaged premise of the
     environment of a use, of the same inputs and state; the eight
     claims; the law that the environment of the text of a use held
     follows the states; that the state holds the environment of the
     fork, the lifted constants and the extra parameters and
     arguments; the three conditions on the caller, from that
     state. *)
  (* THE LAW IS ASSUMED. At Simplify's Rocq text it comes from the kit's
     law that the text of a use held follows the states
     ([ocu_text_follows] of [expr_state_laws],
     SimplifyExprStateLawsSpec.v). *)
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
    /\ guse_inlinable_from use s
    /\ gno_extra_params_from extra s
    /\ gone_use_asks_calls replay params' use lifted s.

  (* ====================================================================== *)
  (* 4. What the environment of a use takes, at a later state               *)
  (* ====================================================================== *)

  (* WHAT THE ENVIRONMENT OF A USE TAKES HOLDS AT A LATER STATE. Over any
     machine and record of states whose [gstays] is reflexive and
     transitive ([cstays_laws]), where the environment of the text of
     a use held follows the states ([creading_follows]): the premise
     of the environment of a use up to the equations, with what the
     definition takes ([guse_env_premise_with_definition]), of some
     inputs and of a state [s], holds of the same inputs and of
     every state [s'] that comes after [s], has [gok] and holds the
     three inputs ([gheld]). (The readings of its start are carried
     by the laws that the premise has and by that law; its nest is
     asked from the states after [s'], which are states after
     [s].) *)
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
