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

(* CR mshinwell: [guse_asks_calls] asks the calls of
   [compute_use_env_with_ids] before the equations in the order of the
   compiler's text. It is a predicate of these proofs, and not a
   transcription of that text as a function (PROVENANCE.md has the row).
   This file has the MIT header of an original file: are more credits
   owed? *)


(* THE CALLER OF THE UNIT OF THE
   EQUATIONS ON THE PARAMETERS OF A CONTINUATION: THE ENVIRONMENT OF A
   USE ([compute_use_env_with_ids], Join_points.v 441 to 458 of
   Simplify's Rocq text; the compiler's join_points.ml 305 to 315).
   THE WHOLE PREMISE OF THE CALLER, UP TO THE CALL OF THE EQUATIONS,
   AS ONE DEFINITION OVER A MACHINE AND OVER CODES
   ([guse_env_premise]), and THE STATEMENT OF THE COMPOSITION
   ([guse_gives_equations_premise_statement]): the caller's premise,
   at the state of the caller's call, gives the whole premise of the
   second statement of the equations ([gequations_names_premise],
   SimplifyJoinEquationsPremiseSpec.v, which has that of the first)
   AT THE STATE AT WHICH THE EQUATIONS ARE CALLED. NOTHING IS PROVED
   HERE (SimplifyJoinUseEnvPremiseLemmas.v).

   A DRAFT, FOR THESE REASONS.
   - THE STATEMENT OF THE CALLER ITSELF IS NOT IN THIS FILE: what it
     concludes of the environment that it answers, and its proof at
     the machine of the text, are in SimplifyJoinUseEnvPortSpec.v and
     SimplifyJoinUseEnvPortProofs.v. This file has the part that ends
     where the equations start.
   - ONE PREMISE STANDS FOR A UNIT ([gdefine_params_gives]): the
     statement of the definition of the parameters
     ([DE.define_parameters]). It is taken here in one definition,
     as what that unit's theorem has to give. (IN THE UNITS IN WHICH
     THIS FILE WAS SEALED FIRST, use-env-codes-1 to use-env-codes-3,
     that unit was owed: it was not on the kit of codes. It is on
     this kit since the unit define-params-codes-1: at the machine
     of Simplify's Rocq text and the states of record its theorem
     [define_params_gives], SimplifyJoinDefineStatesProofs.v, gives
     this statement from the laws and the claims that the
     definition takes.)
   - WHERE THE EQUATIONS ARE CALLED IS NOT SAID BY A CALL OF THE LIST:
     the text gives [DE.map_typing_env] a function, and that function
     calls the types of the arguments of the use and then the
     equations. A walk does not step into a declared call. That the
     declared call runs that function, from the state of its call,
     on the typing environment of the text of the environment given,
     is a CLAIM OF TEXT of [DE.map_typing_env], asked at every fuel
     and every state (SimplifyJoinUseEnvTextsSpec.v). The statement
     of the composition is OF that state and of that environment: it
     takes the runs of the four calls before the equations as given,
     and the claim of text is not among its premises.
     THE SECOND STATEMENT
     ([guse_site_gives_equations_premise_statement]) is of the call
     that is given the function. In place of the run of the types
     of the arguments it takes the run of that call, and, AS A
     PREMISE, THE PART OF THE CLAIM OF TEXT THAT IT USES, WITH A GUARD
     ([guse_map_runs_function]: asked only from the states with
     [gok] that hold the inputs, and only where the call returns).
     It gives the same, and that the equations returned, at the
     state after the call, the typing environment of the text of
     the environment that the call answered.

   WHAT "THE COMPOSITION" MEANS HERE, IN THREE LISTS. THE CONDITIONS
   THAT THE EQUATIONS ASK OF THEIR CALLS ARE NOT DISCHARGED BY THE
   CALLER: THEY ARE RELAYED.
   1. WHAT THE CALLER GIVES THE EQUATIONS BY ITS OWN WALK (from its
      own start and the keeping of its four calls):
      - [gok] of the state at which the equations are called;
      - that the parameters and the types answered are held there,
        and that the environment that the definition answered is
        held at the state after the definition;
      - that the parameters read there (with the law of the view of
        the variables, a field of the groups);
      - that the types answered read there as aliases of the
        arguments (with the claim of the types of a use and the
        laws of the texts, below);
      - the kinds of the types, among the inputs that fit.
   2. WHAT IT GIVES ONLY THROUGH A NAMED PREMISE:
      - through THE OWED STATEMENT OF THE DEFINITION OF THE PARAMETERS
        ([gdefine_params_gives]): that the typing environment given
        to the equations reads as an environment of the model; that
        this environment fits and has the parameters; that the
        types fit it;
      - through THE KEEPING OF THE TYPING ENVIRONMENT BY THE REPLAY
        HISTORY ([gwith_replay_keeps_te]) and the claim of the
        environment of a use ([g_use_env_at_use]): the start of that
        owed statement;
      - through THE FIVE LAWS OF THE TEXTS ([guse_text_laws]): that
        the typing environment of the text of an environment held is
        held (the held frame of the equations has it), and that the
        readings of a text follow the states or give values held;
      - through the claim of the types of a use ([g_use_arg_types]):
        that the types answered are those of the text of the use.
   3. WHAT IT ONLY HANDS ON TO ITS OWN CALLER:
      - THE GROUPS of the equations ([gequations_groups]: the law of
        the readings, the two laws of the views, the four groups of
        claims), a part of the caller's groups;
      - THE TWO NESTS OF THE EQUATIONS, the innermost level of the
        caller's own nest: every condition that the equations ask
        of a meet, of an equation and of their other calls.
   THE FIRST STATEMENT IS ABOUT SUPPLIED RETURNS: it takes four runs
   that return, each with its own fuel, and the states between
   them. It is not a completed execution of the caller. That the
   four calls keep the states, and that [gstays] is reflexive and
   transitive, are premises of the statements BESIDE
   [guse_env_premise]; so is, for the second statement, the guarded
   part of the claim of text. NEITHER STATEMENT APPLIES THE THEOREM OF
   THE EQUATIONS. The premise that each argument may occur in terms
   under the environment of the use (in [guse_inputs_fit]) is not
   used by the two theorems of the composition; the caller's own
   statement uses it (SimplifyJoinUseEnvPortSpec.v).

   THE CALLS BEFORE THE EQUATIONS, in the order of the text: the
   environment of the use ([env_at_use]); the replay history is set
   ([with_replay_history]); the parameters are defined
   ([define_parameters]); then, inside the function given to
   [DE.map_typing_env], the types of the arguments of the use
   ([arg_types]). The equations are then called on the typing
   environment of the text of the environment that the definition of
   the parameters answered, READ AT THE STATE AFTER THAT DEFINITION
   ([de_te s3 denv2]), on the parameters, and on the types answered.

   THE READINGS OF A TEXT, each of a state: [de_te], the typing
   environment of the text of an environment; [u_env] and [u_tys],
   the environment and the types of the arguments of the text of a
   use. THEIR ANSWERS ARE VALUES OF THE MACHINE.

   WHAT THE CALLER'S PREMISE IS MADE OF ([guse_env_premise]).
   - [guse_env_groups]:
     * [gequations_groups], what the equations take of the laws and
       of the claims, handed on unchanged;
     * [guse_parts_claims]: the two calls on a use answer the parts
       of its text, read at the state of the call;
     * [guse_text_laws]: five laws of the three readings of a text
       (two follow the states; three give a value held);
     * [gwith_replay_keeps_te]: the call that sets the replay
       history answers an environment whose text, read at the state
       after, has the typing environment of the text of the
       environment given, read at the state of the call;
     * [gdefine_params_gives]: THE OWED STATEMENT of the definition
       of the parameters.
   - Of the state [s] of the caller's call: [gok], that it holds the
     history given, the parameters and the use, and THE START
     CONDITION ([guse_env_start]): the typing environment of the
     text of the environment of the text of the use reads; the types
     of the text of the use read as aliases of the arguments; the
     parameters read; the inputs fit ([guse_inputs_fit]: the text of
     the landed [use_inputs_fit], SimplifyJoinUseEnvSpec.v, with the
     readings over a machine); and THE NEST ([guse_asks_calls]).
   THE NEST: each of the four calls asked by [glater_ok] from the
   states that follow the state after the call before, the first
   from those that follow [s]; AT ITS INNERMOST LEVEL THE TWO NESTS OF
   THE EQUATIONS ([gloop_asks_calls], [gloop_adds_no_name_calls]),
   anchored at the state after the types of the arguments were
   answered. THE CALLER DOES NOT ESTABLISH THE NESTS OF THE EQUATIONS:
   they are premises on calls (of every reading), and the caller's
   start carries them to the equations.

   NO RUN OF A CALL IS ASKED AT EVERY STATE WITHOUT A GUARD IN THIS
   FILE: the claims are asked from the states with [gok] that hold
   the inputs ([guse_map_runs_function] too), the levels of the nest
   from the states that follow an anchor. The laws of the readings
   of a text are of a value held; the laws of the views have no such
   guard.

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
From SimplifyPortAgainstModel Require Import SimplifyJoinDefineSpec.
From SimplifyPortAgainstModel Require Export SimplifyMachineSpec
  SimplifyCodesSpec SimplifyMachineReadingsSpec SimplifyStateLawsMachineSpec
  SimplifyEquationClaimsSpec SimplifyEnvironmentsMachineSpec
  SimplifyJoinParametersMachineSpec SimplifyJoinEquationsMachineSpec
  SimplifyJoinEquationsPremiseSpec.
Import ListNotations.

Section UsePremise.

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
  (* The call that is given the function (at the text:
     [DE.map_typing_env], given the function of the text, on whether
     the continuation is recursive, the parameters, the use and the
     environment), and the equations (at the text:
     [add_equations_on_params]). *)
  Variable map_site :
    bool -> El bps_c -> El use_c -> El denv_c -> m_comp MC (El denv_c).
  Variable add_eqs :
    El te_c -> bool -> El bps_c -> list (El ty_c) -> m_comp MC (El te_c).

  (* ====================================================================== *)
  (* 1. The claims and the laws that the caller adds                        *)
  (* ====================================================================== *)

  (* THE TWO PARTS OF A USE: each of the two calls on a use, from a
     state with [gok] that holds the use, answers the part of the
     text of the use, READ AT THE STATE OF THE CALL. *)
  (* ASSUMED, each. The evidence is that of the fields [use_env_at_use]
     and [use_arg_types] of the landed group [use_texts]
     (SimplifyJoinUseEnvContractsSpec.v), with their limits, and is
     not repeated here. *)
  Record guse_parts_claims : Prop := {
    g_use_env_at_use :
      forall use : El use_c,
        gif_returns_ok St use (env_at_use use)
          (fun s denv _ => denv = u_env s use);
    g_use_arg_types :
      forall use : El use_c,
        gif_returns_ok St use (arg_types use)
          (fun s tys _ => tys = u_tys s use)
  }.

  (* THE LAWS OF THE THREE READINGS OF A TEXT THAT THE COMPOSITION USES.
     The typing environment of the text of an environment held, and
     the types of the arguments of the text of a use held, are the
     same at a later state. The typing environment of the text of an
     environment held, and the environment and the types of the
     arguments of the text of a use held, are held. *)
  (* ASSUMED, each. At Simplify's Rocq text they come from the kit's
     groups of the readings of expressions that follow and of the
     texts held, with a projection of the text that is a value of
     the list. *)
  Record guse_text_laws : Prop := {
    g_de_te_follows : creading_follows St denv_c de_te;
    g_u_tys_follows : creading_follows St use_c u_tys;
    g_de_te_held : creading_held St denv_c te_c de_te;
    g_u_env_held : creading_held St use_c denv_c u_env;
    g_u_tys_held : creading_held St use_c (c_list ty_c) u_tys
  }.

  (* THE CALL THAT SETS THE REPLAY HISTORY KEEPS THE TYPING ENVIRONMENT
     OF THE TEXT: from a state with [gok] that holds the history
     given and the environment, the text of the environment answered,
     read at the state after, has the typing environment of the text
     of the environment given, read at the state of the call. *)
  (* ASSUMED. At Simplify's Rocq text it comes from the claim of text
     of [DE.with_replay_history] (SimplifyJoinUseEnvTextsSpec.v),
     which is asked at every fuel and state, with the law that the
     text of an environment held follows the states. *)
  Definition gwith_replay_keeps_te : Prop :=
    forall (replay : option (El rh_c * bool)) (denv : El denv_c),
      gif_returns_ok St (replay, denv) (with_replay_history replay denv)
        (fun s denv' s' => de_te s' denv' = de_te s denv).

  (* THE OWED STATEMENT OF THE DEFINITION OF THE PARAMETERS, in one
     definition: what the theorem of that unit will have to give, for
     this composition and for the rest of the caller. From a state
     with [gok] that holds the environment and the parameters, at
     which the typing environment of the text of the environment
     reads as [tenv] and the parameters read: if the call returns,
     the typing environment of the text of the environment answered
     READS, AT THE STATE AFTER, as an environment of the model in
     which the parameters are defined ([params_defined],
     SimplifyJoinDefineSpec.v). The premises on the model's side are
     those of the landed statement [define_parameters_statement]. *)
  (* A PREMISE THAT STANDS FOR A UNIT: NOT A CLAIM ABOUT ONE CALL OF THE
     COMPILER. (In the units use-env-codes-1 to use-env-codes-3 the
     unit of the definition of the parameters was on the kit before
     the codes, define-params-states-2, and not on this kit. It is
     on this kit since the unit define-params-codes-1.) *)
  Definition gdefine_params_gives : Prop :=
    forall (denv : El denv_c) (params' : El bps_c) (tenv : Typing_env.t)
      (params : list variable)
      (kinds : list (flambda_kind * param_subkind)),
      typing_env_fits tenv ->
      NoDup params ->
      Forall (fun x => Typing_env.mem None tenv (Name_var x) = false)
        params ->
      gif_returns_okp St
        (fun s =>
           r_env (Rs s) (de_te s denv) tenv
           /\ gparams_read_at O El_o O1 El_o1 MC bps_c bp_c ks_c V Dv Jr tv
                vr subkind_of s params' params kinds)
        (denv, params') (define_parameters false denv params')
        (fun _ denv2 s' =>
           exists tenv1 : Typing_env.t,
             r_env (Rs s') (de_te s' denv2) tenv1
             /\ params_defined tenv params (map fst kinds) tenv1).

  (* ====================================================================== *)
  (* 2. The start of the caller                                             *)
  (* ====================================================================== *)

  (* THE PREMISES ON THE INPUTS: the text of the landed [use_inputs_fit]
     (SimplifyJoinUseEnvSpec.v), with the readings over a machine. The
     environment of the use fits; the parameters are distinct, and it
     knows none of them; each argument may occur in terms under it;
     and each type, as it reads at the state, fits it and is of the
     kind of the parameter at its place. *)
  Definition guse_inputs_fit (s : m_state MC) (tenv_use : Typing_env.t)
      (params : list variable)
      (kinds : list (flambda_kind * param_subkind)) (args : list simple)
      (tys : list (El ty_c)) : Prop :=
    typing_env_fits tenv_use
    /\ NoDup params
    /\ Forall (fun x => Typing_env.mem None tenv_use (Name_var x) = false)
         params
    /\ Forall
         (fun a =>
            Typing_env.mem_simple (Some FlambdaBindingTime.Name_mode.normal)
              tenv_use a
            = true)
         args
    /\ Forall2
         (fun ty k =>
            forall t : flambda_type,
              r_type (Rs s) ty = Some t ->
              type_fits tenv_use t /\ FlambdaTypeGrammar.kind t = fst k)
         tys kinds.

  (* THE NEST OF THE CALLER, UP TO THE EQUATIONS, asked from the states
     that follow [s0]: the environment of the use; the replay history
     set on what it answered; the parameters defined in what that
     answered; the types of the arguments of the use; and then THE
     TWO NESTS OF THE EQUATIONS, on the typing environment of the text
     of the environment that the definition answered, READ AT THE
     STATE AFTER THE DEFINITION, on the parameters and on the types
     answered, anchored at the state after the types were answered.
     IT IS NO RECORD OF ONE RUN, and it does not say that a call
     returns. *)
  Definition guse_asks_calls (replay : option (El rh_c * bool))
      (params' : El bps_c) (use : El use_c) (s0 : m_state MC) : Prop :=
    glater_ok St s0 use (env_at_use use)
      (fun _ denv0 s1 =>
         glater_ok St s1 (replay, denv0) (with_replay_history replay denv0)
           (fun _ denv1 s2 =>
              glater_ok St s2 (denv1, params')
                (define_parameters false denv1 params')
                (fun _ denv2 s3 =>
                   glater_ok St s3 use (arg_types use)
                     (fun _ tys s4 =>
                        gloop_asks_calls O El_o O1 El_o1 MC St te_c ty_c
                          bp_c nm_c ks_c kd_c mw_c am_c (El dacc_c)
                          (El smp_c) (El bvar_c) Rs name kind
                          has_useful_subkind_info kind_of_subkind
                          machine_width mw64 unknown_with_subkind meet
                          bottom add_equation (de_te s3 denv2)
                          (r_params Jr params') tys s4
                        /\ gloop_adds_no_name_calls O El_o O1 El_o1 MC St
                             te_c ty_c bp_c nm_c ks_c kd_c mw_c am_c
                             (El dacc_c) (El smp_c) (El bvar_c) Rs name kind
                             has_useful_subkind_info kind_of_subkind
                             machine_width unknown_with_subkind meet bottom
                             add_equation (de_te s3 denv2)
                             (r_params Jr params') tys s4)))).

  (* THE START CONDITION OF THE CALLER, of the state [s] of its call:
     the use reads (the typing environment of the text of its
     environment as [tenv_use], the types of its text as aliases of
     the arguments [args]); the parameters read; the inputs fit; and
     the nest, asked from the states that follow [s]. *)
  Definition guse_env_start (replay : option (El rh_c * bool))
      (params' : El bps_c) (use : El use_c) (tenv_use : Typing_env.t)
      (args : list simple) (params : list variable)
      (kinds : list (flambda_kind * param_subkind)) (s : m_state MC)
      : Prop :=
    r_env (Rs s) (de_te s (u_env s use)) tenv_use
    /\ garg_types_read O El_o O1 El_o1 MC te_c ty_c dacc_c smp_c bvar_c Rs s
         (u_tys s use) args
    /\ gparams_read_at O El_o O1 El_o1 MC bps_c bp_c ks_c V Dv Jr tv vr
         subkind_of s params' params kinds
    /\ guse_inputs_fit s tenv_use params kinds args (u_tys s use)
    /\ guse_asks_calls replay params' use s.

  (* ====================================================================== *)
  (* 3. The whole premise of the caller, up to the equations                *)
  (* ====================================================================== *)

  (* WHAT THE CALLER TAKES OF THE LAWS AND OF THE CLAIMS: what the
     equations take, and what the caller adds. *)
  Definition guse_env_groups : Prop :=
    gequations_groups O El_o O1 El_o1 MC St te_c ty_c bps_c bp_c nm_c ks_c
      kd_c mw_c am_c dacc_c smp_c bvar_c V Dv Dn Rs Jr tv vr tn nr
      subkind_of kind_of to_list name kind kind_of_subkind mw64
      unknown_with_subkind meet bottom add_equation
    /\ guse_parts_claims
    /\ guse_text_laws
    /\ gwith_replay_keeps_te
    /\ gdefine_params_gives.

  (* THE WHOLE PREMISE OF THE CALLER, UP TO THE EQUATIONS, of the inputs
     of a call of the caller and of the state [s] of that call. *)
  Definition guse_env_premise (replay : option (El rh_c * bool))
      (params' : El bps_c) (use : El use_c) (tenv_use : Typing_env.t)
      (args : list simple) (params : list variable)
      (kinds : list (flambda_kind * param_subkind)) (s : m_state MC)
      : Prop :=
    guse_env_groups
    /\ gok St s
    /\ gheld St s (replay, params', use)
    /\ guse_env_start replay params' use tenv_use args params kinds s.

  (* ====================================================================== *)
  (* 4. The composition                                                     *)
  (* ====================================================================== *)

  (* THE FOUR CALLS BEFORE THE EQUATIONS KEEP THE STATES. Not a premise
     of the caller at the states of record, where each is a call of
     the list; over a machine it is a premise of the statement
     below. *)
  Definition guse_calls_keep : Prop :=
    (forall use : El use_c, gcall_keeps St use (env_at_use use))
    /\ (forall use : El use_c, gcall_keeps St use (arg_types use))
    /\ (forall (replay : option (El rh_c * bool)) (denv : El denv_c),
          gcall_keeps St (replay, denv) (with_replay_history replay denv))
    /\ (forall (denv : El denv_c) (params' : El bps_c),
          gcall_keeps St (denv, params')
            (define_parameters false denv params')).

  (* THE COMPOSITION: THE CALLER'S PREMISE GIVES THE PREMISE OF THE
     EQUATIONS AT THE STATE AT WHICH THEY ARE CALLED. Over any machine
     and record of states whose [gstays] is reflexive and transitive
     and whose four calls keep: where the caller's whole premise
     holds at [s0], and the four calls return one after the other
     (the environment of the use from [s0]; the replay history from
     the state after; the definition of the parameters from the
     state after that; the types of the arguments from the state
     after that, [s3], which is the state at which the text of
     [DE.map_typing_env] calls the function given), THERE IS an
     environment [tenv1] of the model in which the parameters are
     defined, and THE WHOLE PREMISE OF THE SECOND STATEMENT OF THE
     EQUATIONS HOLDS, of the typing environment of the text of the
     environment that the definition answered, read at [s3], of the
     parameters and of the types answered, AT THE STATE [s4] AFTER
     THE TYPES WERE ANSWERED. *)
  Definition guse_gives_equations_premise_statement : Prop :=
    cstays_laws St ->
    guse_calls_keep ->
    forall (replay : option (El rh_c * bool)) (params' : El bps_c)
      (use : El use_c) (tenv_use : Typing_env.t) (args : list simple)
      (params : list variable)
      (kinds : list (flambda_kind * param_subkind)) (s0 : m_state MC),
      guse_env_premise replay params' use tenv_use args params kinds s0 ->
      forall (n0 n1 n2 n3 : nat) (denv0 denv1 denv2 : El denv_c)
        (tys : list (El ty_c)) (s1 s2 s3 s4 : m_state MC),
        m_run MC _ (env_at_use use) n0 s0 = GReturned denv0 s1 ->
        m_run MC _ (with_replay_history replay denv0) n1 s1
        = GReturned denv1 s2 ->
        m_run MC _ (define_parameters false denv1 params') n2 s2
        = GReturned denv2 s3 ->
        m_run MC _ (arg_types use) n3 s3 = GReturned tys s4 ->
        exists tenv1 : Typing_env.t,
          params_defined tenv_use params (map fst kinds) tenv1
          /\ gequations_names_premise O El_o O1 El_o1 MC St te_c ty_c bps_c
               bp_c nm_c ks_c kd_c mw_c am_c dacc_c smp_c bvar_c V Dv Dn Rs
               Jr tv vr tn nr subkind_of kind_of to_list name kind
               has_useful_subkind_info kind_of_subkind machine_width mw64
               unknown_with_subkind meet bottom add_equation
               (de_te s3 denv2) params' tys tenv1 params kinds args s4.

  (* ====================================================================== *)
  (* 5. Where the equations are called                                      *)
  (* ====================================================================== *)

  (* THE CALL THAT IS GIVEN THE FUNCTION RUNS THE FUNCTION: from a state
     with [gok] that holds its inputs, WHERE IT RETURNS, the types of
     the arguments of the use were answered from the state of the
     call, the equations then returned, from the state after, on the
     typing environment of the text of the environment given (read
     at the state of the call), and the typing environment of the
     text of the environment answered, read at the state after, is
     what the equations answered; the state after the call is the
     state after the equations. At every fuel, the same for the three
     runs. *)
  (* ASSUMED. THIS IS THE PART OF A CLAIM OF TEXT THAT THE COMPOSITION
     USES. At Simplify's Rocq text it comes from the claim that
     [DE.map_typing_env] runs as its text at the function that the
     text gives it ([use_map_typing_env_text],
     SimplifyJoinUseEnvTextsSpec.v), which is asked at every fuel and
     every state, with the law that the text of an environment held
     follows the states. It says nothing of a run that raises or
     runs out of fuel, nor of the other fields of the text. *)
  Definition guse_map_runs_function : Prop :=
    forall (is_recursive : bool) (params' : El bps_c) (use : El use_c)
      (denv denv' : El denv_c) (n : nat) (s s' : m_state MC),
      gok St s -> gheld St s (params', use, denv) ->
      m_run MC _ (map_site is_recursive params' use denv) n s
      = GReturned denv' s' ->
      exists (tys : list (El ty_c)) (s4 : m_state MC) (te' : El te_c),
        m_run MC _ (arg_types use) n s = GReturned tys s4
        /\ m_run MC _ (add_eqs (de_te s denv) is_recursive params' tys) n s4
           = GReturned te' s'
        /\ de_te s' denv' = te'.

  (* THE COMPOSITION, AT THE CALL THAT IS GIVEN THE FUNCTION. Where the
     caller's whole premise holds at [s0], the first three calls
     return one after the other, and the call that is given the
     function returns from the state after the definition of the
     parameters: THE EQUATIONS WERE CALLED, on the typing environment
     of the text of the environment that the definition answered, at
     a state [s4] AT WHICH THEIR WHOLE PREMISE HOLDS, and they
     returned what the typing environment of the text of the
     environment answered is. *)
  Definition guse_site_gives_equations_premise_statement : Prop :=
    cstays_laws St ->
    guse_calls_keep ->
    guse_map_runs_function ->
    forall (replay : option (El rh_c * bool)) (is_recursive : bool)
      (params' : El bps_c) (use : El use_c) (tenv_use : Typing_env.t)
      (args : list simple) (params : list variable)
      (kinds : list (flambda_kind * param_subkind)) (s0 : m_state MC),
      guse_env_premise replay params' use tenv_use args params kinds s0 ->
      forall (n0 n1 n2 n3 : nat) (denv0 denv1 denv2 denv3 : El denv_c)
        (s1 s2 s3 s5 : m_state MC),
        m_run MC _ (env_at_use use) n0 s0 = GReturned denv0 s1 ->
        m_run MC _ (with_replay_history replay denv0) n1 s1
        = GReturned denv1 s2 ->
        m_run MC _ (define_parameters false denv1 params') n2 s2
        = GReturned denv2 s3 ->
        m_run MC _ (map_site is_recursive params' use denv2) n3 s3
        = GReturned denv3 s5 ->
        exists (tys : list (El ty_c)) (s4 : m_state MC)
          (tenv1 : Typing_env.t),
          m_run MC _ (arg_types use) n3 s3 = GReturned tys s4
          /\ m_run MC _
               (add_eqs (de_te s3 denv2) is_recursive params' tys) n3 s4
             = GReturned (de_te s5 denv3) s5
          /\ params_defined tenv_use params (map fst kinds) tenv1
          /\ gequations_names_premise O El_o O1 El_o1 MC St te_c ty_c bps_c
               bp_c nm_c ks_c kd_c mw_c am_c dacc_c smp_c bvar_c V Dv Dn Rs
               Jr tv vr tn nr subkind_of kind_of to_list name kind
               has_useful_subkind_info kind_of_subkind machine_width mw64
               unknown_with_subkind meet bottom add_equation
               (de_te s3 denv2) params' tys tenv1 params kinds args s4.

End UsePremise.
