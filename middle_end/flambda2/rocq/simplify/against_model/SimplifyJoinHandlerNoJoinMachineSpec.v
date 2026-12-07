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

(* CR mshinwell: [gno_join_asks_calls] asks two calls of
   [compute_handler_env] in the order of the compiler's text. It is a
   predicate of these proofs, and not a transcription of that text as a
   function (PROVENANCE.md has the row). This file has the MIT header of
   an original file: are more credits owed? *)


(* This file defines [ghandler_no_join_premise], over a machine and over
   codes: the whole premise of the theorem about [compute_handler_env]
   (Join_points.v) for a continuation with two uses or more when the flag
   [join_points] is off, so that no join is made. The theorem is stated at
   the Rocq text of Simplify in SimplifyJoinHandlerNoJoinStatesSpec.v and
   proved, as [handler_no_join_machine], in
   SimplifyJoinHandlerNoJoinStatesProofs.v. README.md explains the terms
   over a machine, codes, contract, nest of premises on calls, and which
   join and which meet are meant.

   In this case the function makes the environment of each use, sets the
   replay history of the environment at the fork, adds the constants lifted
   after the fork and reads the flag. It then gives each parameter, and each
   extra parameter, the unknown type of its kind and subkind
   ([DE.add_parameters_with_unknown_types]), sets the join analysis to none,
   asks whether every use is cold and marks the environment cold if the
   answer is true, and asks whether a use escapes.

   The premise assumes the groups [gunknown_types_groups]
   (SimplifyJoinUnknownTypesMachineSpec.v), the law [creading_follows] of
   [de_text], the claim [gwith_replay_keeps_te] and the three claims
   [gno_join_claims]; these are unproved claims. It asks that there are two
   uses or more; that [gjoin_flag_off_from], [gno_extra_params_from] and
   [gno_join_asks_calls] hold; and that the state of the call has [gok],
   holds the inputs and satisfies [gno_join_start]. *)

From Stdlib Require Import ZArith Bool List.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec FlambdaValueSpec FlambdaSemanticsSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaBindingTime FlambdaTypingEnv
  FlambdaTypingEnvSpec FlambdaMeetSpec FlambdaMeetKeepsSpec.
From Simplify Require Import Port_monad.
From SimplifyAgainstModel Require Export SimplifyMachineSpec
  SimplifyCodesSpec SimplifyMachineReadingsSpec SimplifyStateLawsMachineSpec
  SimplifyEquationClaimsSpec SimplifyEnvironmentsMachineSpec
  SimplifyJoinParametersMachineSpec SimplifyJoinEquationsMachineSpec
  SimplifyJoinEquationsPremiseSpec SimplifyJoinUseEnvPremiseSpec
  SimplifyDefinitionsMachineSpec SimplifyNameKindMachineSpec
  SimplifyReturnsAsTextSpec SimplifyJoinDefineMachineSpec
  SimplifyJoinHandlerOneUseMachineSpec SimplifyJoinUnknownTypesMachineSpec.
Import ListNotations.

Section HandlerNoJoin.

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
  (* The codes of an environment and of its text, of a variable, of a
     debugging identifier and of a bound name. *)
  Variables denv_c det_c var_c uid_c bname_c : code.
  (* The codes of a use, of a replay history, of the extra parameters and
     arguments, and of the lifted constants. *)
  Variables use_c rh_c epa_c lcs_c : code.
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
  Variable mw64 : El mw_c.
  (* The Rocq record of the text of an environment at a state, and its
     typing environment and machine width. *)
  Variable de_text : m_state MC -> El denv_c -> El det_c.
  Variable det_te : El det_c -> El te_c.
  Variable det_mw : El det_c -> El mw_c.
  (* The calls that give the parameters unknown types, as in
     SimplifyJoinUnknownTypesMachineSpec.v. *)
  Variable to_list : El bps_c -> m_comp MC (list (El bp_c)).
  Variable name : El bp_c -> m_comp MC (El nm_c).
  Variable kind : El bp_c -> m_comp MC (El ks_c).
  Variable kind_of_subkind : El ks_c -> m_comp MC (El kd_c).
  Variable bottom : El kd_c -> m_comp MC (El ty_c).
  Variable var_and_uid : El bp_c -> m_comp MC (El var_c * El uid_c).
  Variable bv_create :
    El var_c -> El uid_c -> Mode -> m_comp MC (El bvar_c).
  Variable bv_var : El bvar_c -> m_comp MC (El var_c).
  Variable bv_name_mode : El bvar_c -> m_comp MC Mode.
  Variable create_var : El bvar_c -> m_comp MC (El bname_c).
  Variable add_definition :
    El te_c -> El bname_c -> El kd_c -> m_comp MC (El te_c).
  Variable name_var : El var_c -> m_comp MC (El nm_c).
  Variable type_kind : El ty_c -> m_comp MC (El kd_c).
  Variable add_equation :
    El te_c -> El nm_c -> El ty_c -> m_comp MC (El te_c).
  Variable unknown_with_subkind :
    option (El am_c) -> El mw_c -> El ks_c -> m_comp MC (El ty_c).
  Variable mode_unknown : unit -> m_comp MC (El am_c).
  Variable add_unknown :
    bool -> El denv_c -> El bps_c -> m_comp MC (El denv_c).
  Variable add_unknown_text :
    bool -> El det_c -> El bps_c -> m_comp MC (El det_c).
  Variable modes_map : list (El bp_c) -> m_comp MC (list (El am_c)).
  Variable modes_map_text : list (El bp_c) -> m_comp MC (list (El am_c)).
  Variable types_map2 :
    El mw_c -> list (El bp_c) -> list (El am_c) ->
    m_comp MC (list (El ty_c)).
  Variable types_map2_text :
    El mw_c -> list (El bp_c) -> list (El am_c) ->
    m_comp MC (list (El ty_c)).
  Variable typed_fold :
    bool -> El det_c -> list (El bp_c) -> list (El ty_c) ->
    m_comp MC (El det_c).
  Variable typed_fold_text :
    bool -> El det_c -> list (El bp_c) -> list (El ty_c) ->
    m_comp MC (El det_c).
  (* The calls of this case: setting the replay history, adding the lifted
     constants, reading the flag, getting the extra parameters, setting no
     join analysis and marking an environment cold. *)
  Variable with_replay_history :
    option (El rh_c * bool) -> El denv_c -> m_comp MC (El denv_c).
  Variable add_lifted : El denv_c -> El lcs_c -> m_comp MC (El denv_c).
  Variable join_points : unit -> m_comp MC bool.
  Variable extra_params : El epa_c -> m_comp MC (El bps_c).
  Variable with_no_join_analysis : El denv_c -> m_comp MC (El denv_c).
  Variable mark_as_cold : El denv_c -> m_comp MC (El denv_c).
  (* The map that makes the environments of the uses, and the type of what
     it makes of one use. At the Rocq text of Simplify it is the declared
     [List.map] at the function that makes the environment of a use, given
     whether the continuation is recursive and the parameters. *)
  Variable Use3 : Type.
  Variable use_envs_map :
    bool -> El bps_c -> list (El use_c) -> m_comp MC (list Use3).

  (* The typing environment of the text of an environment at a state. *)
  Definition gno_join_de_te (s : m_state MC) (denv : El denv_c) : El te_c :=
    det_te (de_text s denv).

  (* ====================================================================== *)
  (* 1. The three claims                                                    *)
  (* ====================================================================== *)

  (* Three claims about calls of this case. Each is asked from the states
     with [gok] that hold the inputs of the call, and constrains the answer
     only if the call returns ([gif_returns_ok]). *)
  Record gno_join_claims : Prop := {
    (* If the call that sets no join analysis returns an environment, the
       typing environment of its text at the state after is that of the
       environment given at the state of the call. At the Rocq text of
       Simplify this follows from [text_de_with_join_analysis]
       (SimplifyJoinHandlerContractsSpec.v), that the call runs as its text,
       and from the law that the text of a held environment is the same at
       later states. Evidence: env/Downwards_env.v lines 1935 to 1938 write
       the field of the analysis, not the typing environment. *)
    g_no_join_analysis_keeps_te :
      forall denv : El denv_c,
        gif_returns_ok St denv (with_no_join_analysis denv)
          (fun s denv' s' => gno_join_de_te s' denv' = gno_join_de_te s denv);
    (* The call that marks an environment cold keeps the typing environment
       of the text in the same way. At the Rocq
       text of Simplify it follows from [text_de_mark_as_cold] (the same
       file) and the same law. Evidence: env/Downwards_env.v lines 2234 to
       2238 do not write the typing environment. *)
    g_mark_as_cold_keeps_te :
      forall denv : El denv_c,
        gif_returns_ok St denv (mark_as_cold denv)
          (fun s denv' s' => gno_join_de_te s' denv' = gno_join_de_te s denv);
    (* If the map that makes the environments of the uses returns, from a
       state with [gok] that holds the parameters and the uses, its result
       list has the same length as the list of uses. At the Rocq text of
       Simplify this is what [map_inv] (SimplifyJoinHandlerContractsSpec.v)
       says of the length, at the functions that the text gives the map.
       Evidence: stdlib/list.ml lines 86 to 94. *)
    g_use_envs_as_many :
      forall (is_recursive : bool) (params' : El bps_c)
        (uses : list (El use_c)),
        gif_returns_ok St (is_recursive, params', uses)
          (use_envs_map is_recursive params' uses)
          (fun _ use_envs _ =>
             Datatypes.length use_envs = Datatypes.length uses)
  }.

  (* ====================================================================== *)
  (* 2. The conditions on the caller                                        *)
  (* ====================================================================== *)

  (* The flag [join_points] is off, a condition on the caller about the
     configuration: from each state after [s0] with [gok], the call that
     reads the flag answers [false] if it returns. *)
  Definition gjoin_flag_off_from (s0 : m_state MC) : Prop :=
    glater_ok St s0 tt (join_points tt) (fun _ flag _ => flag = false).

  (* What the premise asks of the calls, a nest of premises on calls; it
     does not say that a call returns. Each call is asked from each later
     state with [gok] that holds its inputs: setting the replay history of
     the environment at the fork, after [s0], then adding the lifted
     constants, after the first call returns. If the addition returns, each
     reading of the typing environment of the text before it is a reading
     of that of its answer; if there is a parameter, the machine width of
     the text answered is the 64-bit one; and [gunknown_types_asks_calls]
     (SimplifyJoinUnknownTypesMachineSpec.v) holds from the state after. *)
  Definition gno_join_asks_calls (replay : option (El rh_c * bool))
      (env_at_fork : El denv_c) (lifted : El lcs_c) (params' : El bps_c)
      (s0 : m_state MC) : Prop :=
    glater_ok St s0 (replay, env_at_fork)
      (with_replay_history replay env_at_fork)
      (fun _ denv1 s1 =>
         glater_ok St s1 (denv1, lifted) (add_lifted denv1 lifted)
           (fun s denv2 s' =>
              (forall tenv : Typing_env.t,
                 r_env (Rs s) (gno_join_de_te s denv1) tenv ->
                 r_env (Rs s') (gno_join_de_te s' denv2) tenv)
              (* CR-someday mshinwell: This conjunct leaves out runs with a
                 parameter in which the machine width is not 64 bits. *)
              /\ (r_params Jr params' <> [] ->
                  det_mw (de_text s' denv2) = mw64)
              /\ gunknown_types_asks_calls O El_o O1 El_o1 MC St te_c ty_c
                   bps_c bp_c nm_c ks_c kd_c mw_c am_c dacc_c smp_c bvar_c
                   denv_c det_c var_c uid_c bname_c Mode Rs Jr normal
                   de_text det_te det_mw kind var_and_uid bv_create bv_var
                   create_var add_definition name_var type_kind add_equation
                   unknown_with_subkind mode_unknown denv2 params' s')).

  (* ====================================================================== *)
  (* 3. The whole premise                                                   *)
  (* ====================================================================== *)

  (* The start, at the state [s] of the call: the typing environment of the
     text of the environment at the fork has [tenv] as a reading; the
     parameters have the readings [params] and [kinds] at [s]
     ([gparams_read_at]); [tenv] satisfies [typing_env_fits] and binds none
     of the parameters; and the parameters are distinct. *)
  Definition gno_join_start (env_at_fork : El denv_c) (params' : El bps_c)
      (tenv : Typing_env.t) (params : list variable)
      (kinds : list (flambda_kind * param_subkind)) (s : m_state MC)
      : Prop :=
    r_env (Rs s) (gno_join_de_te s env_at_fork) tenv
    /\ gparams_read_at O El_o O1 El_o1 MC bps_c bp_c ks_c (El var_c) Dv Jr
         tv vr subkind_of s params' params kinds
    /\ typing_env_fits tenv
    /\ NoDup params
    /\ Forall (fun x => Typing_env.mem None tenv (Name_var x) = false)
         params.

  (* The laws and claims that the premise assumes: [gunknown_types_groups];
     the law that the text of a held environment is the same at later
     states ([creading_follows]); [gwith_replay_keeps_te], that setting the
     replay history keeps the typing environment of the text; and
     [gno_join_claims]. At the Rocq text of Simplify the law is
     [de_text_follows] of [expr_state_laws] (SimplifyExprStateLawsSpec.v). *)
  Definition gno_join_groups : Prop :=
    gunknown_types_groups O El_o O1 El_o1 MC St te_c ty_c bps_c bp_c nm_c
      ks_c kd_c mw_c am_c dacc_c smp_c bvar_c denv_c det_c var_c uid_c
      bname_c Dv Dn Mode Rs Jr tv vr tn nr Vs subkind_of kind_of normal
      mw64 de_text to_list name kind kind_of_subkind bottom var_and_uid
      bv_create bv_var bv_name_mode create_var add_definition name_var
      type_kind add_equation unknown_with_subkind add_unknown
      add_unknown_text modes_map modes_map_text types_map2 types_map2_text
      typed_fold typed_fold_text
    /\ creading_follows St denv_c de_text
    /\ gwith_replay_keeps_te O El_o O1 El_o1 MC St te_c denv_c rh_c
         gno_join_de_te with_replay_history
    /\ gno_join_claims.

  (* The whole premise, of the inputs of a call and its state [s]:
     [gno_join_groups]; [s] has [gok] and holds the inputs; there are two
     uses or more; the other conditions on the caller, from [s]; and
     [gno_join_start]. *)
  Definition ghandler_no_join_premise (replay : option (El rh_c * bool))
      (uses : list (El use_c)) (env_at_fork : El denv_c) (lifted : El lcs_c)
      (params' : El bps_c) (extra : El epa_c) (tenv : Typing_env.t)
      (params : list variable)
      (kinds : list (flambda_kind * param_subkind)) (s : m_state MC)
      : Prop :=
    gno_join_groups
    /\ gok St s
    /\ gheld St s (replay, uses, env_at_fork, lifted, params', extra)
    /\ 2 <= Datatypes.length uses
    /\ gjoin_flag_off_from s
    /\ gno_extra_params_from O El_o O1 El_o1 MC St bps_c bp_c ks_c var_c
         epa_c Jr extra_params extra s
    /\ gno_join_asks_calls replay env_at_fork lifted params' s
    /\ gno_join_start env_at_fork params' tenv params kinds s.

End HandlerNoJoin.
