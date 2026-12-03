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


(* THE ENVIRONMENT OF A HANDLER,
   WHERE NO JOIN IS MADE ([compute_handler_env] of
   Simplify, Join_points.v, for a continuation with two uses or more
   where the flag of the join at join points is off): ITS WHOLE
   PREMISE AS ONE DEFINITION OVER A MACHINE AND OVER CODES
   ([ghandler_no_join_premise]). NOTHING IS PROVED HERE, AND NO
   STATEMENT IS IN THIS FILE: the statement is of Simplify's Rocq
   text (SimplifyJoinHandlerNoJoinStatesSpec.v; PROVED,
   [handler_no_join_machine],
   SimplifyJoinHandlerNoJoinStatesProofs.v), because its proof
   walks the text of the function; over a machine there is
   the premise only, so that an Example can show the whole of it at
   one toy machine. NO SUCH EXAMPLE IS BUILT.

   THE PREMISE WAS THAT OF THE FIRST STOP OF THIS UNIT (the folder
   handler-no-join-codes-1), NOT CHANGED: the proof walked the text
   with it, and no part of it was changed. TWO DEFINITIONS THAT IT
   NAMES WERE CHANGED AFTER THAT PROOF
   (SimplifyJoinUnknownTypesMachineSpec.v: the claim of an equation
   is taken without its part on the simples at the normal name
   mode, and the nest of the parameters given the unknown types
   asks that part of each of its equations). No definition of this
   file was changed for that; the statement is proved with them,
   by the same text of proof. (The unit before the
   codes, handler-no-join-states-1, is a record only: its text was
   compiled with the keeping of three calls as variables of a
   section.)

   THE CASE. The function makes the environment of every use, which
   this case does not read; it sets the replay history in the
   environment of the fork and adds the constants lifted after the
   fork; it reads the flag; and, the flag off and the environments
   made two or more, it gives each parameter the unknown type of
   its kind and subkind ([DE.add_parameters_with_unknown_types]),
   and the same for the extra parameters, which are none. Then it
   sets the analysis of the join (there is none), asks whether
   every use is cold and marks the environment cold if so, and asks
   whether a use escapes.

   WHAT THE PREMISE HAS.
   - THE ELEVEN PARTS OF WHAT THE PARAMETERS GIVEN THE UNKNOWN TYPES TAKE
     ([gunknown_types_groups],
     SimplifyJoinUnknownTypesMachineSpec.v), AS THAT FILE HAS THEM:
     the laws and the claims of that unit, whole (its claim of an
     equation says nothing of what may occur in terms). The
     function calls that one twice.
   - ONE LAW MORE, ASSUMED: THE RECORD OF THE TEXT OF AN ENVIRONMENT HELD
     FOLLOWS THE STATES ([creading_follows], of the kit, of
     [de_text]). WHY IT IS HERE: the function makes calls between
     the calls whose environments are read (the environments of the
     uses before the replay history is set; the flag before the
     parameters are added; the getter of the extra parameters
     before they are added; the two questions on the uses at the
     end), so what the text of an environment reads as at one state
     has to be had at a later state. THE UNIT OF THE PARAMETERS GIVEN
     THE UNKNOWN TYPES DID NOT NEED IT: there every reading of the
     text is taken at the state of the call.
   - ONE CLAIM OF THE UNIT OF THE ENVIRONMENT OF A USE, NOT CHANGED
     ([gwith_replay_keeps_te], SimplifyJoinUseEnvPremiseSpec.v): the
     call that sets the replay history keeps the typing environment
     of the text. NOTHING ELSE OF THAT UNIT IS TAKEN: not its
     statement, not its premise.
   - THREE NEW CLAIMS ([gno_join_claims]), each ASSUMED, each IN THE
     GUARDED FORM (asked from the states with [gok] that hold the
     inputs of the call, and only where the call returns):
     1. [g_no_join_analysis_keeps_te]: the call that sets the
        analysis of the join, GIVEN NO ANALYSIS, answers an
        environment whose typing environment of the text, read at
        the state after, is that of the environment given, read at
        the state of the call.
     2. [g_mark_as_cold_keeps_te]: the same of the call that marks
        an environment cold.
     3. [g_use_envs_as_many]: the map that makes the environments
        of the uses answers as many as there are uses. NOTHING ELSE
        IS SUPPOSED OF WHAT IT ANSWERS.
     THE RECORD BEFORE THE CODES (handler-no-join-states-1) TOOK A
     CLAIM OF TEXT FOR EACH OF THE FIRST TWO (the call runs as its
     text); THIS FORM IS ENOUGH, AND ASKS LESS OF A CALLER, because
     the walk reads, of the environment that each call answers,
     only the typing environment of its text (there the form was
     derived from the claim of text; that derivation is not made on
     this kit).
   - FOUR CONDITIONS ON THE CALLER, which are no claims about a
     function of the compiler:
     a. THERE ARE TWO USES OR MORE: of the input alone.
     b. [gjoin_flag_off_from]: THE FLAG IS OFF. From the states after
        the state of the call, the function that reads the flag,
        where it returns, answers [false]. ABOUT THE CONFIGURATION.
     c. [gno_extra_params_from]
        (SimplifyJoinHandlerOneUseMachineSpec.v, not changed): THERE
        IS NO EXTRA PARAMETER.
     d. [gno_join_asks_calls]: WHAT IS ASKED OF THE CALLS, A NEST. IT
        IS NO RECORD OF ONE RUN. Where the setting of the replay
        history returns, and where the addition of the lifted
        constants then returns: no earlier reading of the typing
        environment is lost by the addition (one way); if there is
        a parameter, the width of the machine is the 64-bit one;
        and THE NEST OF THE PARAMETERS GIVEN THE UNKNOWN TYPES
        ([gunknown_types_asks_calls]) is asked from the states after
        the addition. THAT NEST ASKS OF EACH OF ITS EQUATIONS THAT IT
        KEEPS THE SIMPLES AT THE NORMAL NAME MODE: the head of
        SimplifyJoinUnknownTypesMachineSpec.v says what README.md
        records of that premise, and that nothing shows it of a run
        of the compiler. FOR THE EXTRA PARAMETERS THAT NEST ASKS
        NOTHING (of no parameter it is true), so it is asked once.
   - Of the state [s] of the call: [gok]; that it holds the replay
     history given, the uses, the environment of the fork, the
     lifted constants, the parameters and the extra parameters and
     arguments; and THE START ([gno_join_start]): the typing
     environment of the text of the environment of the fork reads
     as [tenv]; the parameters read; of the model alone, [tenv]
     fits, the parameters are distinct, and [tenv] knows none of
     them.

   WHAT IS NOT IN IT: anything of [cut_after] and of whether the
   continuation is recursive, which this case does not read; any
   claim of the function that reads the flag, of the two questions
   on the uses, or of the getter of the extra parameters beside the
   condition c; the statement or the premise of the environment of
   a use. That each call keeps the states is of a list of record,
   and is no part of a premise over a machine.

   NOT IN THIS FILE: the instances at Simplify's Rocq text and the
   statement (SimplifyJoinHandlerNoJoinStatesSpec.v); an Example.

   This file follows no file of the compiler.

   WHICH JOIN AND WHICH MEET are meant in this file: README.md of this
   folder, at those words. *)

From Stdlib Require Import ZArith Bool List.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaMapSpec FlambdaValueSpec FlambdaSemanticsSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaBindingTime FlambdaTypingEnv
  FlambdaTypingEnvSpec FlambdaMeetSpec FlambdaMeetKeepsSpec.
From SimplifyPort Require Import Port_monad.
From SimplifyPortAgainstModel Require Export SimplifyMachineSpec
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
  (* The codes of an environment and of the record of its text; of a
     variable, of a debugging identifier and of a bound name. *)
  Variables denv_c det_c var_c uid_c bname_c : code.
  (* The codes of a use, of a replay history, of the extra parameters
     and arguments and of the lifted constants. *)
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
  (* The readings of the text. *)
  Variable de_text : m_state MC -> El denv_c -> El det_c.
  Variable det_te : El det_c -> El te_c.
  Variable det_mw : El det_c -> El mw_c.
  (* The calls of the parameters given the unknown types, as in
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
  (* The calls of this case. The setting of the replay history; the
     addition of the lifted constants (at the text: not said to be
     defined already); the reading of the flag; the getter of the
     extra parameters; the setting of the analysis of the join, given
     no analysis; the marking of an environment as cold. *)
  Variable with_replay_history :
    option (El rh_c * bool) -> El denv_c -> m_comp MC (El denv_c).
  Variable add_lifted : El denv_c -> El lcs_c -> m_comp MC (El denv_c).
  Variable join_points : unit -> m_comp MC bool.
  Variable extra_params : El epa_c -> m_comp MC (El bps_c).
  Variable with_no_join_analysis : El denv_c -> m_comp MC (El denv_c).
  Variable mark_as_cold : El denv_c -> m_comp MC (El denv_c).
  (* The map that makes the environments of the uses (at the text: the
     declared [List.map] at the environment of a use, given whether
     the continuation is recursive and the parameters), and the type
     of what it makes of one use. *)
  Variable Use3 : Type.
  Variable use_envs_map :
    bool -> El bps_c -> list (El use_c) -> m_comp MC (list Use3).

  (* THE TYPING ENVIRONMENT OF THE TEXT OF AN ENVIRONMENT, at a state:
     the projection of the record of the text. *)
  Definition gno_join_de_te (s : m_state MC) (denv : El denv_c) : El te_c :=
    det_te (de_text s denv).

  (* ====================================================================== *)
  (* 1. The three claims                                                    *)
  (* ====================================================================== *)

  (* EACH IS IN THE GUARDED FORM: from a state with [gok] that holds
     the inputs of the call, where the call returns. *)
  Record gno_join_claims : Prop := {
    (* The call that sets the analysis of the join, GIVEN NO ANALYSIS,
       answers an environment whose typing environment of the text,
       read at the state after, is that of the environment given,
       read at the state of the call. *)
    (* ASSUMED. At Simplify's Rocq text it comes from the landed claim
       [text_de_with_join_analysis]
       (SimplifyJoinHandlerContractsSpec.v: the call runs as its
       text, env/Downwards_env.v 1935 to 1938, which writes the
       field of the analysis and not the typing environment), which
       is asked at every fuel and from every state, with the law
       that the text of an environment held follows the states. The
       evidence and the limits are those of that claim: a test on 4
       inputs built by hand, WITH NO ANALYSIS ONLY, WITH NO CONTROL,
       in which the state after is not compared. *)
    g_no_join_analysis_keeps_te :
      forall denv : El denv_c,
        gif_returns_ok St denv (with_no_join_analysis denv)
          (fun s denv' s' => gno_join_de_te s' denv' = gno_join_de_te s denv);
    (* The call that marks an environment cold: the same. *)
    (* ASSUMED. At Simplify's Rocq text it comes from the landed claim
       [text_de_mark_as_cold] (the same file: the call runs as its
       text, env/Downwards_env.v 2234 to 2238, which does not write
       the typing environment), with the same law. The evidence and
       the limits are those of that claim: a test on 11 inputs, in
       which the state after is not compared. *)
    g_mark_as_cold_keeps_te :
      forall denv : El denv_c,
        gif_returns_ok St denv (mark_as_cold denv)
          (fun s denv' s' => gno_join_de_te s' denv' = gno_join_de_te s denv);
    (* The map that makes the environments of the uses, where it
       returns from a state that holds the parameters and the uses,
       answers as many as there are uses. *)
    (* ASSUMED. Read: stdlib/list.ml 86 to 94. At Simplify's Rocq text
       it is what the landed claim [map_inv]
       (SimplifyJoinHandlerContractsSpec.v, of every function, at
       every fuel and from every state) says of the length, at the
       one family of functions that the text gives the map. That
       claim was tested on 6 lists; a control differs on 4 of 4. THE
       WORDS OF THAT TEST DO NOT SAY THAT THE FUNCTION OF THE TEXT WAS
       AMONG THOSE TESTED. *)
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

  (* THE FLAG OF THE JOIN AT JOIN POINTS IS OFF: A CONDITION ON THE CALLER,
     ABOUT THE CONFIGURATION. From the states after [s0], the function
     that reads the flag, where it returns, answers [false]. *)
  Definition gjoin_flag_off_from (s0 : m_state MC) : Prop :=
    glater_ok St s0 tt (join_points tt) (fun _ flag _ => flag = false).

  (* WHAT IS ASKED OF THE CALLS: A CONDITION ON THE CALLER, A NEST. IT IS NO
     RECORD OF ONE RUN, and it does not say that a call returns. From
     the states after [s0], where the setting of the replay history
     returns on the environment of the fork; from the states after,
     where the addition of the constants lifted after the fork then
     returns on what that answered:
     - the typing environment of the text of what is answered reads,
       at the state after, as every environment of the model that the
       one before the addition read as, at the state of the addition
       (NO EARLIER READING IS LOST BY THE ADDITION; one way);
     - if there is a parameter, the width of the machine of the record
       of the text of what is answered, read at the state after, is
       the 64-bit one;
     - the calls for the parameters, from what is answered, are asked
       the nest of the parameters given the unknown types
       ([gunknown_types_asks_calls],
       SimplifyJoinUnknownTypesMachineSpec.v), from the states after
       the state after, the record of the text read at that state. *)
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

  (* THE START, of the state [s] of the call: the typing environment of
     the text of the environment of the fork reads as [tenv]; the
     parameters read as [params] and [kinds] (the variable of each
     through the view, at that state); and, of the model alone,
     [tenv] fits, the parameters are distinct, and [tenv] knows none
     of them. *)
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

  (* THE LAWS AND THE CLAIMS: the eleven parts of what the parameters
     given the unknown types take; the law that the record of the
     text of an environment held follows the states; the claim that
     the setting of the replay history keeps the typing environment
     of the text; the three claims of this file. *)
  (* THE LAW IS ASSUMED. At Simplify's Rocq text it is a field of the
     kit's group of the laws of the readings of expressions
     ([de_text_follows] of [expr_state_laws],
     SimplifyExprStateLawsSpec.v). *)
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

  (* THE WHOLE PREMISE, of the inputs of a call and of the state [s] of
     that call: the laws and the claims; that the state has [gok] and
     holds the replay history given, the uses, the environment of
     the fork, the lifted constants, the parameters and the extra
     parameters and arguments; that there are two uses or more; the
     three other conditions on the caller, from that state; and the
     start. *)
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
