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


(* This file is about [compute_use_env_with_ids] (Join_points.v lines 441 to 458
   of the Rocq text of Simplify; join_points.ml lines 305 to 315), which
   computes the environment of a use of a continuation, passing to
   [DE.map_typing_env] a function that calls [add_equations_on_params], the
   equations on the parameters. README.md explains the terms reading, contract,
   Rocq text of Simplify, over a machine, the machine of the text, codes, held,
   [stays], nest of premises on calls, anchored, keeps the states and states of
   record.

   [guse_env_premise] is the premise of the caller up to the call of the
   equations, over a machine and over codes; its claims are unproved, and
   [gdefine_params_gives] stands for the statement of [DE.define_parameters].
   Two statements, proved in SimplifyJoinUseEnvPremiseLemmas.v, say that this
   premise at the state of the caller's call gives the whole premise of the
   second statement of the equations, [gequations_names_premise]
   (SimplifyJoinEquationsPremiseSpec.v), where the equations are called. Both
   assume that the four calls before the equations keep the states and that
   [gstays] is reflexive and transitive.
   [guse_gives_equations_premise_statement] takes four runs of these calls that
   return; [guse_site_gives_equations_premise_statement] takes the run of the
   call of [DE.map_typing_env] in place of the last and assumes
   [guse_map_runs_function]. The caller passes on the nests of premises of the
   equations and does not establish them. Its own statement is in
   SimplifyJoinUseEnvPortSpec.v. [guse_asks_calls] states the calls of those
   lines in order; the rest follows no file of the compiler. *)

From Stdlib Require Import ZArith Bool List.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec FlambdaValueSpec FlambdaSemanticsSpec FlambdaClosuresSpec
  FlambdaSubkindSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaBindingTime FlambdaTypingEnv
  FlambdaTypingEnvSpec FlambdaMeetSpec FlambdaMeetKeepsSpec.
From Simplify Require Import Port_monad.
From Simplify.decl Require Or_bottom.
From SimplifyAgainstModel Require Import SimplifyJoinDefineSpec.
From SimplifyAgainstModel Require Export SimplifyMachineSpec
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
  (* The text of a declared environment or use is the Rocq record that stands
     for it at a state. [de_te] gives the typing environment of the text of an
     environment; [u_env] and [u_tys] give the environment and the argument
     types of the text of a use. *)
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
  (* At the Rocq text, [map_site] is [DE.map_typing_env] given the function of
     the text, on the recursion flag, the parameters, the use and the
     environment, and [add_eqs] is [add_equations_on_params]. *)
  Variable map_site :
    bool -> El bps_c -> El use_c -> El denv_c -> m_comp MC (El denv_c).
  Variable add_eqs :
    El te_c -> bool -> El bps_c -> list (El ty_c) -> m_comp MC (El te_c).

  (* ====================================================================== *)
  (* 1. The claims and the laws that the caller adds                        *)
  (* ====================================================================== *)

  (* From a state with [gok] that holds the use, each of the two calls on a use,
     if it returns, answers the part of the text of the use at the state of the
     call. The evidence is that of [use_env_at_use] and [use_arg_types]
     (SimplifyJoinUseEnvContractsSpec.v). *)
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

  (* For an environment or a use held at a state, the typing environment of the
     text of the environment and the argument types of the text of the use are
     the same at a later state; at a state with [gok], these and the environment
     of the text of the use are held. *)
  Record guse_text_laws : Prop := {
    g_de_te_follows : creading_follows St denv_c de_te;
    g_u_tys_follows : creading_follows St use_c u_tys;
    g_de_te_held : creading_held St denv_c te_c de_te;
    g_u_env_held : creading_held St use_c denv_c u_env;
    g_u_tys_held : creading_held St use_c (c_list ty_c) u_tys
  }.

  (* From a state with [gok] that holds the history and the environment, if the
     call that sets the replay history returns, the typing environment of the
     text of its answer at the state after is that of the text of the
     environment given at the state of the call. At the states of record it
     follows from [with_replay_history_text] and [expr_state_laws]
     (SimplifyJoinUseEnvTextsSpec.v). *)
  Definition gwith_replay_keeps_te : Prop :=
    forall (replay : option (El rh_c * bool)) (denv : El denv_c),
      gif_returns_ok St (replay, denv) (with_replay_history replay denv)
        (fun s denv' s' => de_te s' denv' = de_te s denv).

  (* Suppose [typing_env_fits] holds of [tenv], the parameters are distinct and
     [tenv] binds none of them. The starting state must have [gok], hold [denv]
     and [params'], and give their typing environment and parameters the stated
     readings. If [define_parameters false denv params'] returns, the typing
     environment of its answer has a reading [tenv1] at the return state such
     that [params_defined tenv params (map fst kinds) tenv1] holds
     (SimplifyJoinDefineSpec.v). [define_params_gives]
     (SimplifyJoinDefineStatesProofs.v) proves it at the machine of the text and
     the states of record, assuming [port_define_groups]. *)
  (* CR-someday mshinwell: [gdefine_params_gives] is a premise over an
     arbitrary machine: no statement of this folder derives it there from
     [gdefine_groups] (SimplifyJoinDefineMachineSpec.v). *)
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

  (* The premises on the inputs, as in [use_inputs_fit]
     (SimplifyJoinUseEnvSpec.v) but over a machine: the environment of the use
     satisfies [typing_env_fits] and binds none of the parameters, which are
     distinct; [Typing_env.mem_simple] holds of each argument at the normal name
     mode; and each reading of a type at [s] satisfies [type_fits] and has the
     kind of its parameter. *)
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

  (* The nest of the caller up to the equations, anchored at [s0]: the
     environment at the use, [denv0]; the replay history set on [denv0], giving
     [denv1]; the parameters defined in [denv1], giving [denv2]; the argument
     types of the use; then the two nests of the equations, anchored at the
     state after the argument types, on the typing environment of the text of
     [denv2] at the state after the definition. *)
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

  (* The start condition of the caller at the state [s] of its call: a reading
     [tenv_use] of the typing environment of the use, readings of the argument
     types of the use that are aliases of [args], readings of the parameters,
     [guse_inputs_fit], and the nest anchored at [s]. *)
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

  (* The claims and laws that the caller takes: those of the equations, and
     [guse_parts_claims], [guse_text_laws], [gwith_replay_keeps_te] and
     [gdefine_params_gives]. *)
  Definition guse_env_groups : Prop :=
    gequations_groups O El_o O1 El_o1 MC St te_c ty_c bps_c bp_c nm_c ks_c
      kd_c mw_c am_c dacc_c smp_c bvar_c V Dv Dn Rs Jr tv vr tn nr
      subkind_of kind_of to_list name kind kind_of_subkind mw64
      unknown_with_subkind meet bottom add_equation
    /\ guse_parts_claims
    /\ guse_text_laws
    /\ gwith_replay_keeps_te
    /\ gdefine_params_gives.

  (* The whole premise of the caller up to the equations, at the state [s] of
     its call. *)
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

  (* The four calls before the equations keep the states. At the states of
     record each is a call of the list of record; over a machine the statements
     below assume it. *)
  Definition guse_calls_keep : Prop :=
    (forall use : El use_c, gcall_keeps St use (env_at_use use))
    /\ (forall use : El use_c, gcall_keeps St use (arg_types use))
    /\ (forall (replay : option (El rh_c * bool)) (denv : El denv_c),
          gcall_keeps St (replay, denv) (with_replay_history replay denv))
    /\ (forall (denv : El denv_c) (params' : El bps_c),
          gcall_keeps St (denv, params')
            (define_parameters false denv params')).

  (* If the caller's whole premise holds at [s0] and the four calls before the
     equations return one after the other, then for some [tenv1] in which the
     parameters are defined, the whole premise of the second statement of the
     equations holds at the state [s4] after the argument types, of the typing
     environment of the text of the definition's answer at [s3], the state where
     the run of the argument types starts. *)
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

  (* From a state with [gok] that holds its inputs, if the call given the
     function returns at a fuel, then at that fuel [arg_types] returns from the
     same state and the equations then return, on the typing environment of the
     text of the environment given; the call ends where they end, and the typing
     environment of the text of its answer is theirs. At the states of record it
     follows from [use_map_typing_env_text] and [expr_state_laws]
     (SimplifyJoinUseEnvTextsSpec.v). *)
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

  (* As [guse_gives_equations_premise_statement], with the run of the call given
     the function in place of that of the argument types: the argument types
     return at a state [s4] at which the whole premise of the second statement
     of the equations holds, and the equations, called there, return the typing
     environment of the text of the answer of the call. *)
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
