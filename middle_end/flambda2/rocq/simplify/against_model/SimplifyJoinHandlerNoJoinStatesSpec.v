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

(* CR mshinwell: [use_envs_map] writes out one map of the text of
   [compute_handler_env], and [no_join_asks_calls] asks two of its calls
   in the order of the compiler's text. (PROVENANCE.md has the row.)
   This file has the MIT header of an original file: are more credits
   owed? *)


(* THE ENVIRONMENT OF A HANDLER,
   WHERE NO JOIN IS MADE ([compute_handler_env] of
   Join_points.v, for a continuation with two uses or more where
   the flag of the join at join points is off) AT THE MACHINE OF
   SIMPLIFY'S ROCQ TEXT: THE STATEMENT, AND ITS WHOLE PREMISE. NOTHING
   IS PROVED HERE. THE STATEMENT
   ([handler_no_join_machine_statement]) IS PROVED IN
   SimplifyJoinHandlerNoJoinStatesProofs.v
   ([handler_no_join_machine]), WITH THE PREMISE AS IT WAS WRITTEN
   BEFORE THE PROOF: no definition of this file or of
   SimplifyJoinHandlerNoJoinMachineSpec.v was changed for the
   proof; two definitions of the
   parameters given the unknown types, which it names, were changed
   after the proof was first made (the head of
   SimplifyJoinHandlerNoJoinMachineSpec.v).
   Proved in the first part of
   SimplifyJoinHandlerNoJoinStatesProofs.v: that each instance over
   a machine is the form of the states, and that the map written
   here is the first call of the text in this case.

   THE STATEMENT, IN ONE SENTENCE: at the states of record, from a
   state at which the whole premise holds, IF THE FUNCTION RETURNS,
   the result says that it is not the case of one inlinable use and
   has the extra parameters and arguments that were given; and the
   typing environment of the text of its environment for the
   handler reads, AT THE STATE AFTER, as an environment [target] of
   the model that has [handler_made] (the landed definition,
   SimplifyJoinHandlerNoJoinSpec.v, not changed): it keeps the
   environment of the fork as read; the names that it knows are
   those of that environment and the parameters, and no other; the
   simples that may occur in terms are those that could and the
   parameters; and it is shown as a target for every handler whose
   kinds and subkinds are those read ([target_shown],
   FlambdaModelJoinExitsSpec.v, from the property [use_good] at the
   environment of the fork as read to [use_good] at [target]). IT
   STATES AGAIN, in the form of the codes, the landed
   [compute_handler_env_no_join_statement] of
   SimplifyJoinHandlerNoJoinSpec.v: THE CONCLUSION IS THE LANDED ONE,
   read at the state after;
   THE PREMISE IS THE CODED ONE, and no theorem here derives it from
   the landed premises.

   WHAT IT TAKES OF THE OTHER UNITS OF THE JOIN.
   - OF THE PARAMETERS GIVEN THE UNKNOWN TYPES (the statement
     [unknown_types_machine_statement],
     SimplifyJoinUnknownTypesStatesSpec.v): ITS WHOLE PREMISE, in
     pieces. Its eleven laws and claims are taken as they are
     ([unknown_types_groups]); its start is not a premise here, but
     what the proof makes at the state of each of the two
     calls: its nest is asked by the nest of this file after the
     addition of the lifted constants, its width there, its
     readings from the start of this file through the calls
     between.
   - OF THE ENVIRONMENT OF A USE: ONE CLAIM
     ([port_with_replay_keeps_te], SimplifyJoinUseEnvTextsSpec.v)
     AND NOTHING ELSE. The function
     makes the environment of every use and this case does not read
     them: no premise of the statement of the environment of a use
     is taken, and nothing is said of what the map answers but how
     many.

   WHAT IS HERE.
   - THE TEXT (section 1). The map that makes the environments of
     the uses is written here ([use_envs_map]: a copy of the text,
     Join_points.v 475), so that a claim can name it. THAT IT IS THE
     FIRST CALL OF THE TEXT, of two uses or more, IS CHECKED BY ROCQ
     ([no_join_text_begins_statement]; proved by computation).
   - THE THREE CLAIMS IN THE FORM OF THE STATES ([no_join_claims]),
     their instance over a machine ([port_no_join_claims]), and that
     THE TWO ARE ONE ([port_no_join_claims_iff_statement]).
   - THE CONDITIONS ON THE CALLER IN THE FORM OF THE STATES
     ([join_flag_off_from], [no_join_asks_calls]; the one of no
     extra parameter is [no_extra_params_from],
     SimplifyJoinHandlerOneUseStatesSpec.v), their instances, and
     that EACH INSTANCE IS THE CONDITION
     ([port_no_join_conditions_iff_statement]).
   - THE WHOLE PREMISE ([port_handler_no_join_premise], the instance
     of [ghandler_no_join_premise],
     SimplifyJoinHandlerNoJoinMachineSpec.v), and THE SAME PART BY
     PART, IN THE FORM OF THE STATES
     ([port_handler_no_join_premise_parts_statement]).

   WHAT A FORM BEFORE THE CODES HAD AND THIS HAS NOT (this tree has
   not that form): the nest asked from
   every state of record (there the second call was asked from
   every state that holds the answer of the first; here each call
   is asked from the states after
   the call before it); the flag off from every state of record
   (here from the states after the state of the call); the two
   calls on the analysis of the join and on the cold mark as claims
   of text (here each says only that the typing environment of the
   text is kept);
   the claim of the map of every function (here of the one family
   that the text gives it); a companion statement that the state
   after is of the record and holds the result (NOT STATED HERE).

   THE FORM BEFORE THE CODES TOOK A CLAIM OF TEXT FOR EACH OF THE TWO
   CALLS ON THE ANALYSIS OF THE JOIN AND ON THE COLD MARK (the call
   runs as its text); THE FORM HERE IS ENOUGH, AND ASKS LESS OF A
   CALLER, because the walk reads, of the environment that each
   call answers, only the typing environment of its text (there the
   form was derived from the claim of text; that derivation is not
   made on this kit).

   REACH IS NOT GAINED BY GOING UP. The premise has the claim of an
   equation without the simples and the claims of a definition, the
   three properties asked of each equation, and THE CONDITION ON THE
   FLAG. THAT AN EQUATION KEEPS THE SIMPLES AT THE NORMAL NAME MODE
   is one of the three: it is asked of the equations of the nest of
   the parameters given the unknown types, of every reading, and
   no group here says it (the head of
   SimplifyJoinUnknownTypesStatesSpec.v: what README.md records of
   that premise; nothing shows it of a run of the compiler; a count
   on runs found no call against it where it asked it, and is not
   the premise). The head of the landed
   statement says of its own premise on the flag that it holds of
   no compiler in which some state has the flag set. This one is
   asked from the states after the state of the call only; it is
   still about the configuration, and nothing here shows it of a
   run.

   NOT SAID: that the function returns (it makes the environment of
   every use first: if that stops for one use, the function stops);
   anything of an exception; at which kind [target] has each
   parameter; anything of the other fields of the environment for
   the handler (so not whether it is marked cold) or of the field
   [escapes] of the result.

   This file follows no file of the compiler.

   WHICH JOIN AND WHICH MEET are meant in this file: README.md of this
   folder, at those words. *)

From Stdlib Require Import ZArith List String.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaMapSpec FlambdaValueSpec FlambdaSemanticsSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaBindingTime FlambdaTypingEnv
  FlambdaTypingEnvSpec FlambdaMeetSpec FlambdaMeetKeepsSpec.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Join_points SimplifyPort.env.Downwards_env.
From SimplifyPort.decl Require Alloc_mode Apply_cont_rewrite_id Bound_name
  Bound_parameter Bound_parameters Bound_var
  Continuation_extra_params_and_args Continuation_use_kind Downwards_acc
  Downwards_env Flambda2_types Flambda_debug_uid Flambda_features
  Flambda_kind Lifted_constant_state List ListLabels Name Name_mode
  One_continuation_use Replay_history Scope Simple Target_system Variable_.
From SimplifyPortAgainstModel Require Export SimplifyJoinHandlerNoJoinSpec
  SimplifyMachineSpec SimplifyCodesSpec SimplifyCodesDecl SimplifyStatesSpec
  SimplifyStateLawsMachineSpec SimplifyReachedSpec SimplifyTextCallsSpec
  SimplifyJoinUseEnvTextsSpec SimplifyJoinDefineStatesSpec
  SimplifyJoinHandlerOneUseStatesSpec SimplifyJoinUnknownTypesStatesSpec
  SimplifyJoinHandlerNoJoinMachineSpec.
Import ListNotations.

Module RHd := SimplifyPort.decl.Replay_history.
Module MWd := SimplifyPort.decl.Target_system.Machine_width.

(* What the text makes of a use: its environment, its identifier and
   its kind. *)
#[local] Abbreviation use3_t := (tuple3 DEd.t ARI.t CUK.t).

(* ======================================================================== *)
(* 1. The text                                                              *)
(* ======================================================================== *)

(* THE MAP THAT MAKES THE ENVIRONMENTS OF THE USES: the declared
   [List.map] at the function of this file of the text that makes
   the environment of a use, given no replay history, whether the
   continuation is recursive, and the parameters (Join_points.v
   475). A COPY OF THE TEXT. *)
Definition use_envs_map (is_recursive : bool) (params' : BPsd.t)
    (uses : list Ud.t) : M (list use3_t) :=
  SimplifyPort.decl.List.map
    (SimplifyPort.Join_points.compute_use_env_with_ids None is_recursive
       params')
    uses.

(* OF TWO USES OR MORE, THE TEXT OF THE FUNCTION BEGINS WITH THAT MAP:
   it is the map, then a computation of what the map answers. *)
Definition no_join_text_begins_statement : Prop :=
  forall (replay : option (RHd.t * bool))
    (cut_after : option SimplifyPort.decl.Scope.t) (use1 use2 : Ud.t)
    (rest : list Ud.t) (is_recursive : bool) (env_at_fork : DEd.t)
    (lifted : LCS.t) (params' : BPsd.t) (extra : EPA.t),
    exists k : list use3_t -> M SimplifyPort.Join_points.result,
      SimplifyPort.Join_points.compute_handler_env replay cut_after
        (use1 :: use2 :: rest) is_recursive env_at_fork lifted params' extra
      = bind (use_envs_map is_recursive params' (use1 :: use2 :: rest)) k.

(* ======================================================================== *)
(* 2. The three claims, in the form of the states                           *)
(* ======================================================================== *)

(* THE CLAIMS ARE ASSUMED, NOT PROVED. Each is asked from the states
   with [ok] that hold the inputs of the call, and only where the
   call returns. *)
Record no_join_claims (St : states) (Xs : ocaml_state -> expr_readings)
    : Prop := {
  (* [DE.with_join_analysis], GIVEN NO ANALYSIS, answers an environment
     whose typing environment of the text, read at the state after,
     is that of the environment given, read at the state of the
     call. *)
  (* ASSUMED. It comes from the landed claim
     [text_de_with_join_analysis]
     (SimplifyJoinHandlerContractsSpec.v: the call runs as its text,
     env/Downwards_env.v 1935 to 1938, with the update of the
     record, 1899 to 1932, which writes the field of the analysis
     and not the typing environment; the original:
     simplify/env/downwards_env.ml 769), which is asked at every fuel
     and from every state, with the law that the text of an
     environment held follows the states. Tested, of that claim,
     outside this tree (test 61, 27 November 2026, on inputs built
     by hand): the same outcome on 4 inputs, WITH NO ANALYSIS ONLY;
     THE TEST HAS NO CONTROL FOR THIS CLAIM; the state after is not
     compared. EVERY TEST WAS OF ONE STATE AND ONE READING: none read
     the answer by a reading of the state after. *)
  no_join_analysis_keeps_te :
    forall denv : DEd.t,
      if_returns_ok St denv (DEd.with_join_analysis None denv)
        (fun s denv' s' => port_de_te Xs s' denv' = port_de_te Xs s denv);
  (* [DE.mark_as_cold]: the same. *)
  (* ASSUMED. It comes from the landed claim [text_de_mark_as_cold]
     (the same file: the call runs as its text, env/Downwards_env.v
     2234 to 2238, with the update of the record, 2199 to 2231,
     which does not write the typing environment; the original:
     simplify/env/downwards_env.ml 880), with the same law. Tested,
     of that claim, outside this tree: 11 inputs, none against it.
     EVERY TEST WAS OF ONE STATE AND ONE READING. *)
  mark_as_cold_keeps_te :
    forall denv : DEd.t,
      if_returns_ok St denv (DEd.mark_as_cold denv)
        (fun s denv' s' => port_de_te Xs s' denv' = port_de_te Xs s denv);
  (* The declared [List.map], AT THE FUNCTION OF THE TEXT, where it
     returns from a state that holds the parameters and the uses,
     answers as many environments as there are uses. *)
  (* ASSUMED. Read: stdlib/list.ml 86 to 94. It is what the landed
     claim [map_inv] (SimplifyJoinHandlerContractsSpec.v, of every
     function, at every fuel and from every state) says of the
     length, at this one family of functions. Tested, of that claim,
     outside this tree (test 61): it holds on 6 lists; a control
     differs on 4 of 4. THE WORDS OF THAT TEST DO NOT SAY THAT THIS
     FUNCTION WAS AMONG THOSE TESTED. *)
  use_envs_as_many :
    forall (is_recursive : bool) (params' : BPsd.t) (uses : list Ud.t),
      if_returns_ok St (is_recursive, params', uses)
        (use_envs_map is_recursive params' uses)
        (fun _ use_envs _ =>
           Datatypes.length use_envs = Datatypes.length uses)
}.

(* The instance of the form over a machine of the three claims. *)
Definition port_no_join_claims (St : states)
    (Xs : ocaml_state -> expr_readings) : Prop :=
  gno_join_claims opaque0 El_o0 opaque1 El_o1 port_machine St
    (dcode_of T.Typing_env.t) (dcode_of BPsd.t) (dcode_of DEd.t)
    (dcode_of SimplifyPort.env.Downwards_env.t) (dcode_of Ud.t)
    (port_de_text Xs) SimplifyPort.env.Downwards_env.typing_env
    (fun denv => DEd.with_join_analysis None denv) DEd.mark_as_cold use3_t
    use_envs_map.

(* THE INSTANCE IS THE GROUP IN THE FORM OF THE STATES. *)
Definition port_no_join_claims_iff_statement : Prop :=
  forall (St : states) (Xs : ocaml_state -> expr_readings),
    port_no_join_claims St Xs <-> no_join_claims St Xs.

(* ======================================================================== *)
(* 3. The conditions on the caller, in the form of the states               *)
(* ======================================================================== *)

(* THE FLAG OF THE JOIN AT JOIN POINTS IS OFF: A CONDITION ON THE CALLER,
   ABOUT THE CONFIGURATION, NO CLAIM. From the states after [s0], the
   function that reads the flag, where it returns, answers [false].
   (The landed [join_flag_off] asks it with every fuel and from every
   state, and so holds of no compiler in which some state has the
   flag set. This asks less. The flag is mutable: it is false where
   a state after [s0] has the flag set.) *)
Definition join_flag_off_from (St : states) (s0 : ocaml_state) : Prop :=
  later_ok St s0 tt (SimplifyPort.decl.Flambda_features.join_points tt)
    (fun _ flag _ => flag = false).

(* WHAT IS ASKED OF THE CALLS: A CONDITION ON THE CALLER, A NEST, NO CLAIM.
   IT IS NO RECORD OF ONE RUN, and it does not say that a call
   returns. The landed [no_join_asks]
   (SimplifyJoinHandlerNoJoinSpec.v), each call asked from the states
   that follow the state in which the call before it ended and that
   hold its input: from the states after [s0], where
   [DE.with_replay_history] returns on the environment of the fork;
   from the states after, where [DE.add_lifted_constant_state] then
   returns on what it answered, with the constants lifted after the
   fork (not said to be defined already):
   - the typing environment of the text of what is answered reads, at
     the state after, as every environment of the model that the one
     before the addition read as, at the state of the addition (NO
     EARLIER READING IS LOST BY THE ADDITION; one way);
   - if there is a parameter, the width of the machine of the record
     of the text of what is answered, read at the state after, is
     the 64-bit one;
   - the calls for the parameters, from what is answered, are asked
     the nest of the parameters given the unknown types
     ([unknown_types_asks_calls],
     SimplifyJoinUnknownTypesStatesSpec.v), from the states after the
     state after, the record of the text read at that state. *)
Definition no_join_asks_calls (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings) (J : join_readings)
    (replay : option (RHd.t * bool)) (env_at_fork : DEd.t) (lifted : LCS.t)
    (params' : BPsd.t) (s0 : ocaml_state) : Prop :=
  later_ok St s0 (replay, env_at_fork)
    (DEd.with_replay_history replay env_at_fork)
    (fun _ denv1 s1 =>
       later_ok St s1 (denv1, lifted)
         (DEd.add_lifted_constant_state None denv1 lifted)
         (fun s denv2 s' =>
            (forall tenv : Typing_env.t,
               env_reads (Rs s) (port_de_te Xs s denv1) tenv ->
               env_reads (Rs s') (port_de_te Xs s' denv2) tenv)
            /\ (SimplifyJoinReadingsSpec.params_of J params' <> [] ->
                SimplifyPort.env.Downwards_env.machine_width
                  (port_de_text Xs s' denv2)
                = MWd.mk_Sixty_four)
            /\ unknown_types_asks_calls St Rs Xs J denv2 params' s')).

(* The instances of the two conditions over a machine. *)
Definition port_join_flag_off_from (St : states) (s0 : ocaml_state) : Prop :=
  gjoin_flag_off_from opaque0 El_o0 opaque1 El_o1 port_machine St
    SimplifyPort.decl.Flambda_features.join_points s0.

Definition port_no_join_asks_calls (St : states)
    (Rs : ocaml_state -> readings) (Xs : ocaml_state -> expr_readings)
    (J : join_readings) (replay : option (RHd.t * bool))
    (env_at_fork : DEd.t) (lifted : LCS.t) (params' : BPsd.t)
    (s0 : ocaml_state) : Prop :=
  gno_join_asks_calls opaque0 El_o0 opaque1 El_o1 port_machine St
    (dcode_of T.Typing_env.t) (dcode_of T.t) (dcode_of BPsd.t)
    (dcode_of BPd.t) (dcode_of SimplifyPort.decl.Name.t)
    (dcode_of K.With_subkind.t) (dcode_of K.t) (dcode_of MWd.t)
    (dcode_of SimplifyPort.decl.Alloc_mode.For_types.t)
    (dcode_of SimplifyPort.decl.Downwards_acc.t)
    (dcode_of SimplifyPort.decl.Simple.t)
    (dcode_of SimplifyPort.decl.Bound_var.t) (dcode_of DEd.t)
    (dcode_of SimplifyPort.env.Downwards_env.t)
    (dcode_of SimplifyPort.decl.Variable_.t)
    (dcode_of SimplifyPort.decl.Flambda_debug_uid.t)
    (dcode_of SimplifyPort.decl.Bound_name.t) (dcode_of RHd.t)
    (dcode_of LCS.t) SimplifyPort.decl.Name_mode.t
    (fun st => port_readings (Rs st)) (port_param_readings J)
    SimplifyPort.decl.Name_mode.normal MWd.mk_Sixty_four (port_de_text Xs)
    SimplifyPort.env.Downwards_env.typing_env
    SimplifyPort.env.Downwards_env.machine_width
    SimplifyPort.decl.Bound_parameter.kind
    SimplifyPort.decl.Bound_parameter.var_and_uid
    SimplifyPort.decl.Bound_var.create SimplifyPort.decl.Bound_var.var
    SimplifyPort.decl.Bound_name.create_var T.Typing_env.add_definition
    SimplifyPort.decl.Name.var T.kind T.Typing_env.add_equation
    T.unknown_with_subkind SimplifyPort.decl.Alloc_mode.For_types.unknown
    DEd.with_replay_history (DEd.add_lifted_constant_state None) replay
    env_at_fork lifted params' s0.

(* EACH INSTANCE IS THE CONDITION IN THE FORM OF THE STATES; and so is
   the instance of the condition that there is no extra parameter
   ([port_no_extra_params_from], [no_extra_params_from],
   SimplifyJoinHandlerOneUseStatesSpec.v), stated here again for an
   input of this case. *)
Definition port_no_join_conditions_iff_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings) (J : join_readings)
    (replay : option (RHd.t * bool)) (env_at_fork : DEd.t) (lifted : LCS.t)
    (params' : BPsd.t) (extra : EPA.t) (s0 : ocaml_state),
    (port_join_flag_off_from St s0 <-> join_flag_off_from St s0)
    /\ (port_no_extra_params_from St J extra s0
        <-> no_extra_params_from St J extra s0)
    /\ (port_no_join_asks_calls St Rs Xs J replay env_at_fork lifted params'
          s0
        <-> no_join_asks_calls St Rs Xs J replay env_at_fork lifted params'
              s0).

(* ======================================================================== *)
(* 4. The whole premise, at the machine of the text                         *)
(* ======================================================================== *)

(* THE LAW THAT THE RECORD OF THE TEXT OF AN ENVIRONMENT HELD FOLLOWS THE
   STATES, at the machine of the text. ASSUMED: it is a field of the
   kit's group of the laws of the readings of expressions
   ([de_text_follows] of [expr_state_laws],
   SimplifyExprStateLawsSpec.v). *)
Definition port_de_text_follows (St : states)
    (Xs : ocaml_state -> expr_readings) : Prop :=
  creading_follows St (dcode_of DEd.t) (port_de_text Xs).

(* THE START, in the form of the states, of the state [s] of the call:
   the typing environment of the text of the environment of the fork
   reads as [tenv]; the parameters read as [params] and [kinds]; of
   the model alone, [tenv] fits, the parameters are distinct, and
   [tenv] knows none of them. *)
Definition no_join_start (Rs : ocaml_state -> readings) (X : expr_readings)
    (Xs : ocaml_state -> expr_readings) (J : join_readings) {Dv : Type}
    (tv : table_view SimplifyPort.decl.Variable_.t Dv)
    (vr : Dv -> variable -> Prop) (env_at_fork : DEd.t) (params' : BPsd.t)
    (tenv : Typing_env.t) (params : list variable)
    (kinds : list (flambda_kind * param_subkind)) (s : ocaml_state) : Prop :=
  env_reads (Rs s) (port_de_te Xs s env_at_fork) tenv
  /\ params_read_at X J tv vr s params' params kinds
  /\ typing_env_fits tenv
  /\ NoDup params
  /\ Forall (fun x => Typing_env.mem None tenv (Name_var x) = false) params.

(* THE LAWS AND THE CLAIMS, BY THEIR NAMES AT THE MACHINE OF THE TEXT:
   the eleven parts of what the parameters given the unknown types
   take ([unknown_types_groups],
   SimplifyJoinUnknownTypesStatesSpec.v); the law of the text above;
   the claim that the setting of the replay history keeps the typing
   environment of the text ([port_with_replay_keeps_te],
   SimplifyJoinUseEnvTextsSpec.v); the three claims of this file. *)
Definition no_join_groups (St : states) (Rs : ocaml_state -> readings)
    (X : expr_readings) (Xs : ocaml_state -> expr_readings)
    (J : join_readings) {Dv Dn : Type}
    (tv : table_view SimplifyPort.decl.Variable_.t Dv)
    (vr : Dv -> variable -> Prop)
    (tnm : table_view SimplifyPort.decl.Name.t Dn) (nmr : Dn -> name -> Prop)
    (Vs : ocaml_state -> SimplifyPort.decl.Variable_.t -> variable) : Prop :=
  unknown_types_groups St Rs X Xs J tv vr tnm nmr Vs
  /\ port_de_text_follows St Xs
  /\ port_with_replay_keeps_te St Xs
  /\ no_join_claims St Xs.

(* THE WHOLE PREMISE, AT THE MACHINE OF THE TEXT: the instance of
   [ghandler_no_join_premise] (SimplifyJoinHandlerNoJoinMachineSpec.v)
   at the codes of the declared types, the readings of each state,
   and the declared calls; of the inputs of a call and of the state
   [s] of that call. The addition of the lifted constants is at
   [None] (they are not said to be defined already); the setting of
   the analysis of the join is given no analysis; the map is the
   declared [List.map] at the environment of a use. *)
Definition port_handler_no_join_premise (St : states)
    (Rs : ocaml_state -> readings) (X : expr_readings)
    (Xs : ocaml_state -> expr_readings) (J : join_readings) {Dv Dn : Type}
    (tv : table_view SimplifyPort.decl.Variable_.t Dv)
    (vr : Dv -> variable -> Prop)
    (tnm : table_view SimplifyPort.decl.Name.t Dn) (nmr : Dn -> name -> Prop)
    (Vs : ocaml_state -> SimplifyPort.decl.Variable_.t -> variable)
    (replay : option (RHd.t * bool)) (uses : list Ud.t)
    (env_at_fork : DEd.t) (lifted : LCS.t) (params' : BPsd.t)
    (extra : EPA.t) (tenv : Typing_env.t) (params : list variable)
    (kinds : list (flambda_kind * param_subkind)) (s : ocaml_state) : Prop :=
  ghandler_no_join_premise opaque0 El_o0 opaque1 El_o1 port_machine St
    (dcode_of T.Typing_env.t) (dcode_of T.t) (dcode_of BPsd.t)
    (dcode_of BPd.t) (dcode_of SimplifyPort.decl.Name.t)
    (dcode_of K.With_subkind.t) (dcode_of K.t) (dcode_of MWd.t)
    (dcode_of SimplifyPort.decl.Alloc_mode.For_types.t)
    (dcode_of SimplifyPort.decl.Downwards_acc.t)
    (dcode_of SimplifyPort.decl.Simple.t)
    (dcode_of SimplifyPort.decl.Bound_var.t) (dcode_of DEd.t)
    (dcode_of SimplifyPort.env.Downwards_env.t)
    (dcode_of SimplifyPort.decl.Variable_.t)
    (dcode_of SimplifyPort.decl.Flambda_debug_uid.t)
    (dcode_of SimplifyPort.decl.Bound_name.t) (dcode_of Ud.t)
    (dcode_of RHd.t) (dcode_of EPA.t) (dcode_of LCS.t) Dv Dn
    SimplifyPort.decl.Name_mode.t (fun st => port_readings (Rs st))
    (port_param_readings J) tv vr tnm nmr Vs (subkind_of X) kind_of
    SimplifyPort.decl.Name_mode.normal MWd.mk_Sixty_four (port_de_text Xs)
    SimplifyPort.env.Downwards_env.typing_env
    SimplifyPort.env.Downwards_env.machine_width
    SimplifyPort.decl.Bound_parameters.to_list
    SimplifyPort.decl.Bound_parameter.name
    SimplifyPort.decl.Bound_parameter.kind K.With_subkind.kind T.bottom
    SimplifyPort.decl.Bound_parameter.var_and_uid
    SimplifyPort.decl.Bound_var.create SimplifyPort.decl.Bound_var.var
    SimplifyPort.decl.Bound_var.name_mode
    SimplifyPort.decl.Bound_name.create_var T.Typing_env.add_definition
    SimplifyPort.decl.Name.var T.kind T.Typing_env.add_equation
    T.unknown_with_subkind SimplifyPort.decl.Alloc_mode.For_types.unknown
    (fun extra denv params =>
       SimplifyPort.decl.Downwards_env.add_parameters_with_unknown_types
         extra None None denv params)
    (fun extra t params =>
       SimplifyPort.env.Downwards_env.add_parameters_with_unknown_types
         extra None None t params)
    unknown_modes_map unknown_modes_map_text unknown_types_map2
    unknown_types_map2_text unknown_typed_fold unknown_typed_fold_text
    DEd.with_replay_history (DEd.add_lifted_constant_state None)
    SimplifyPort.decl.Flambda_features.join_points EPA.extra_params
    (fun denv => DEd.with_join_analysis None denv) DEd.mark_as_cold use3_t
    use_envs_map replay uses env_at_fork lifted params' extra tenv params
    kinds s.

(* THE WHOLE PREMISE, PART BY PART, IN THE FORM OF THE STATES: the laws
   and the claims by their names; that the state of the call has
   [ok] and holds the replay history given, the uses, the
   environment of the fork, the lifted constants, the parameters and
   the extra parameters and arguments; that there are two uses or
   more; the three other conditions on the caller, from the state
   of the call; and the start. *)
Definition port_handler_no_join_premise_parts_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings) (X : expr_readings)
    (Xs : ocaml_state -> expr_readings) (J : join_readings) (Dv Dn : Type)
    (tv : table_view SimplifyPort.decl.Variable_.t Dv)
    (vr : Dv -> variable -> Prop)
    (tnm : table_view SimplifyPort.decl.Name.t Dn) (nmr : Dn -> name -> Prop)
    (Vs : ocaml_state -> SimplifyPort.decl.Variable_.t -> variable)
    (replay : option (RHd.t * bool)) (uses : list Ud.t)
    (env_at_fork : DEd.t) (lifted : LCS.t) (params' : BPsd.t)
    (extra : EPA.t) (tenv : Typing_env.t) (params : list variable)
    (kinds : list (flambda_kind * param_subkind)) (s : ocaml_state),
    port_handler_no_join_premise St Rs X Xs J tv vr tnm nmr Vs replay uses
      env_at_fork lifted params' extra tenv params kinds s
    <-> (no_join_groups St Rs X Xs J tv vr tnm nmr Vs
         /\ ok St s
         /\ held St s (replay, uses, env_at_fork, lifted, params', extra)
         /\ 2 <= Datatypes.length uses
         /\ join_flag_off_from St s
         /\ no_extra_params_from St J extra s
         /\ no_join_asks_calls St Rs Xs J replay env_at_fork lifted params' s
         /\ no_join_start Rs X Xs J tv vr env_at_fork params' tenv params
              kinds s).

(* ======================================================================== *)
(* 5. The statement                                                         *)
(* ======================================================================== *)

(* THE STATEMENT OF THE FUNCTION WHERE NO JOIN IS MADE, AT THE STATES OF
   RECORD, WITH ITS WHOLE PREMISE AS ITS ONE PREMISE, whether the
   continuation is recursive or not and whatever [cut_after] is.
   From a state at which the premise holds, IF THE FUNCTION RETURNS:
   the result says that it is not the case of one inlinable use; it
   has the extra parameters and arguments that were given; and the
   typing environment of the text of its environment for the handler
   reads, AT THE STATE AFTER, as an environment of the model that
   has [handler_made] (SimplifyJoinHandlerNoJoinSpec.v). PROVED:
   [handler_no_join_machine],
   SimplifyJoinHandlerNoJoinStatesProofs.v. *)
Definition handler_no_join_machine_statement : Prop :=
  forall (starts : run_start -> Prop) (Rs : ocaml_state -> readings)
    (X : expr_readings) (Xs : ocaml_state -> expr_readings)
    (J : join_readings) (Dv Dn : Type)
    (tv : table_view SimplifyPort.decl.Variable_.t Dv)
    (vr : Dv -> variable -> Prop)
    (tnm : table_view SimplifyPort.decl.Name.t Dn) (nmr : Dn -> name -> Prop)
    (Vs : ocaml_state -> SimplifyPort.decl.Variable_.t -> variable)
    (replay : option (RHd.t * bool))
    (cut_after : option SimplifyPort.decl.Scope.t) (uses : list Ud.t)
    (is_recursive : bool) (env_at_fork : DEd.t) (lifted : LCS.t)
    (params' : BPsd.t) (extra : EPA.t) (tenv : Typing_env.t)
    (params : list variable) (kinds : list (flambda_kind * param_subkind))
    (n : nat) (s : ocaml_state),
    port_handler_no_join_premise (record_states starts) Rs X Xs J tv vr tnm
      nmr Vs replay uses env_at_fork lifted params' extra tenv params kinds
      s ->
    wp
      (SimplifyPort.Join_points.compute_handler_env replay cut_after uses
         is_recursive env_at_fork lifted params' extra)
      (fun result s' =>
         SimplifyPort.Join_points.is_single_inlinable_use result = false
         /\ SimplifyPort.Join_points.extra_params_and_args result = extra
         /\ exists target : Typing_env.t,
              env_reads (Rs s')
                (port_de_te Xs s'
                   (SimplifyPort.Join_points.handler_env result))
                target
              /\ handler_made tenv params kinds target)
      any_exn n s.
