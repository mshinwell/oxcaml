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


(* This file states the theorem about [compute_handler_env] (Join_points.v)
   at the machine of the Rocq text of Simplify, for two uses or more when the
   flag for join points is off, so that no join is made; the proofs are in
   SimplifyJoinHandlerNoJoinStatesProofs.v. README.md explains the terms
   reading, contract, model, Rocq text of Simplify, states of record, form
   of the states and over a machine, and which join and which meet are meant.

   At a state [s], [port_de_te Xs s denv] is the typing environment of the
   Rocq record that the readings [Xs s] give the declared environment [denv].
   [handler_no_join_machine_statement] starts at a state of record at which
   [port_handler_no_join_premise] holds. If the function returns, its result
   is not the case of one inlinable use and has the extra parameters and
   arguments given, and at the state after, the typing environment of the
   text of its handler environment has a reading [target] with
   [handler_made] (SimplifyJoinHandlerNoJoinSpec.v): [target] keeps [tenv],
   binds exactly the old names and the parameters. At normal name mode its
   simples are exactly the old ones and the parameters. It satisfies
   [target_shown] for metadata matching [kinds]. This is the conclusion of
   [compute_handler_env_no_join_statement], in the form of the states.

   The premise assumes [unknown_types_groups], [port_de_text_follows],
   [port_with_replay_keeps_te] and [no_join_claims], which are unproved laws
   and claims, and asks three conditions on the caller and a start.
   [use_envs_map] is a copy of the map of Join_points.v line 475, with which
   the function begins ([no_join_text_begins_statement]). *)

From Stdlib Require Import ZArith List String.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec FlambdaValueSpec FlambdaSemanticsSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaBindingTime FlambdaTypingEnv
  FlambdaTypingEnvSpec FlambdaMeetSpec FlambdaMeetKeepsSpec.
From Simplify Require Import Port_monad Kit_laws.
Require Simplify.Join_points Simplify.env.Downwards_env.
From Simplify.decl Require Alloc_mode Apply_cont_rewrite_id Bound_name
  Bound_parameter Bound_parameters Bound_var
  Continuation_extra_params_and_args Continuation_use_kind Downwards_acc
  Downwards_env Flambda2_types Flambda_debug_uid Flambda_features
  Flambda_kind Lifted_constant_state List ListLabels Name Name_mode
  One_continuation_use Replay_history Scope Simple Target_system Variable_.
From SimplifyAgainstModel Require Export SimplifyJoinHandlerNoJoinSpec
  SimplifyMachineSpec SimplifyCodesSpec SimplifyCodesDecl SimplifyStatesSpec
  SimplifyStateLawsMachineSpec SimplifyReachedSpec SimplifyTextCallsSpec
  SimplifyJoinUseEnvTextsSpec SimplifyJoinDefineStatesSpec
  SimplifyJoinHandlerOneUseStatesSpec SimplifyJoinUnknownTypesStatesSpec
  SimplifyJoinHandlerNoJoinMachineSpec.
Import ListNotations.

Module RHd := Simplify.decl.Replay_history.
Module MWd := Simplify.decl.Target_system.Machine_width.

(* What the text makes of a use: its environment, its identifier and
   its kind. *)
#[local] Abbreviation use3_t := (tuple3 DEd.t ARI.t CUK.t).

(* ======================================================================== *)
(* 1. The text                                                              *)
(* ======================================================================== *)

(* A copy of the text at Join_points.v line 475, which makes the environment
   of each use: the declared [List.map] at [compute_use_env_with_ids], given
   no replay history, the recursion flag and the parameters. *)
Definition use_envs_map (is_recursive : bool) (params' : BPsd.t)
    (uses : list Ud.t) : M (list use3_t) :=
  Simplify.decl.List.map
    (Simplify.Join_points.compute_use_env_with_ids None is_recursive
       params')
    uses.

(* With two uses or more, the text of the function is [use_envs_map]
   followed by a computation on its answer. *)
Definition no_join_text_begins_statement : Prop :=
  forall (replay : option (RHd.t * bool))
    (cut_after : option Simplify.decl.Scope.t) (use1 use2 : Ud.t)
    (rest : list Ud.t) (is_recursive : bool) (env_at_fork : DEd.t)
    (lifted : LCS.t) (params' : BPsd.t) (extra : EPA.t),
    exists k : list use3_t -> M Simplify.Join_points.result,
      Simplify.Join_points.compute_handler_env replay cut_after
        (use1 :: use2 :: rest) is_recursive env_at_fork lifted params' extra
      = bind (use_envs_map is_recursive params' (use1 :: use2 :: rest)) k.

(* ======================================================================== *)
(* 2. The three claims, in the form of the states                           *)
(* ======================================================================== *)

(* Three claims on declared calls, each in the form [if_returns_ok]: it is
   asked from the states with [ok] that hold the inputs of the call. *)
Record no_join_claims (St : states) (Xs : ocaml_state -> expr_readings)
    : Prop := {
  (* [DE.with_join_analysis] given no analysis answers an environment whose
     text has, at the state after, the typing environment that the text of
     the environment given has at the state of the call. The evidence is the
     claim [text_de_with_join_analysis] (SimplifyJoinHandlerContractsSpec.v)
     that the call runs as its text, with the law that the text of a held
     environment follows the states. The text is env/Downwards_env.v 1935 to
     1938; its update of the record, at 1899 to 1932, writes the field of the
     analysis and not the typing environment. The original is
     simplify/env/downwards_env.ml 769. *)
  no_join_analysis_keeps_te :
    forall denv : DEd.t,
      if_returns_ok St denv (DEd.with_join_analysis None denv)
        (fun s denv' s' => port_de_te Xs s' denv' = port_de_te Xs s denv);
  (* [DE.mark_as_cold] keeps the typing environment of the text in the same
     way. The evidence is the claim [text_de_mark_as_cold] of the same file,
     with the same law. The text is env/Downwards_env.v 2234 to 2238; its
     update of the record, at 2199 to 2231, does not write the typing
     environment. The original is simplify/env/downwards_env.ml 880. *)
  mark_as_cold_keeps_te :
    forall denv : DEd.t,
      if_returns_ok St denv (DEd.mark_as_cold denv)
        (fun s denv' s' => port_de_te Xs s' denv' = port_de_te Xs s denv);
  (* Where the declared [List.map] at the function of the text returns, it
     answers as many environments as there are uses (stdlib/list.ml 86 to
     94). This is what the claim [map_inv] (SimplifyJoinHandlerContractsSpec.v)
     says of the length, at this family of functions. *)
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
    (dcode_of Simplify.env.Downwards_env.t) (dcode_of Ud.t)
    (port_de_text Xs) Simplify.env.Downwards_env.typing_env
    (fun denv => DEd.with_join_analysis None denv) DEd.mark_as_cold use3_t
    use_envs_map.

(* The instance is equivalent to the group in the form of the states. *)
Definition port_no_join_claims_iff_statement : Prop :=
  forall (St : states) (Xs : ocaml_state -> expr_readings),
    port_no_join_claims St Xs <-> no_join_claims St Xs.

(* ======================================================================== *)
(* 3. The conditions on the caller, in the form of the states               *)
(* ======================================================================== *)

(* A condition on the caller about the configuration: from the states with
   [ok] after [s0], wherever the function that reads the flag for join points
   returns, it answers [false]. [join_flag_off]
   (SimplifyJoinHandlerNoJoinSpec.v) asks this from every state. No statement
   of the tree gives this condition of a run of the compiler. *)
Definition join_flag_off_from (St : states) (s0 : ocaml_state) : Prop :=
  later_ok St s0 tt (Simplify.decl.Flambda_features.join_points tt)
    (fun _ flag _ => flag = false).

(* A condition on the caller: [no_join_asks] (SimplifyJoinHandlerNoJoinSpec.v)
   as a nest of premises on calls. Each call is asked from the states with
   [ok] that hold its inputs: [DE.with_replay_history] on the environment of
   the fork from those after [s0], and [DE.add_lifted_constant_state] on its
   answer from those after the end of the first call. The nest asks that, at
   the state after the second call, the typing environment of its answer has
   every reading that the typing environment of the first answer has at the
   state of the second call; that the machine width is 64 bits if there is a
   parameter; and [unknown_types_asks_calls]
   (SimplifyJoinUnknownTypesStatesSpec.v). *)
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
                Simplify.env.Downwards_env.machine_width
                  (port_de_text Xs s' denv2)
                = MWd.mk_Sixty_four)
            /\ unknown_types_asks_calls St Rs Xs J denv2 params' s')).

(* The instances of the two conditions over a machine. *)
Definition port_join_flag_off_from (St : states) (s0 : ocaml_state) : Prop :=
  gjoin_flag_off_from opaque0 El_o0 opaque1 El_o1 port_machine St
    Simplify.decl.Flambda_features.join_points s0.

Definition port_no_join_asks_calls (St : states)
    (Rs : ocaml_state -> readings) (Xs : ocaml_state -> expr_readings)
    (J : join_readings) (replay : option (RHd.t * bool))
    (env_at_fork : DEd.t) (lifted : LCS.t) (params' : BPsd.t)
    (s0 : ocaml_state) : Prop :=
  gno_join_asks_calls opaque0 El_o0 opaque1 El_o1 port_machine St
    (dcode_of T.Typing_env.t) (dcode_of T.t) (dcode_of BPsd.t)
    (dcode_of BPd.t) (dcode_of Simplify.decl.Name.t)
    (dcode_of K.With_subkind.t) (dcode_of K.t) (dcode_of MWd.t)
    (dcode_of Simplify.decl.Alloc_mode.For_types.t)
    (dcode_of Simplify.decl.Downwards_acc.t)
    (dcode_of Simplify.decl.Simple.t)
    (dcode_of Simplify.decl.Bound_var.t) (dcode_of DEd.t)
    (dcode_of Simplify.env.Downwards_env.t)
    (dcode_of Simplify.decl.Variable_.t)
    (dcode_of Simplify.decl.Flambda_debug_uid.t)
    (dcode_of Simplify.decl.Bound_name.t) (dcode_of RHd.t)
    (dcode_of LCS.t) Simplify.decl.Name_mode.t
    (fun st => port_readings (Rs st)) (port_param_readings J)
    Simplify.decl.Name_mode.normal MWd.mk_Sixty_four (port_de_text Xs)
    Simplify.env.Downwards_env.typing_env
    Simplify.env.Downwards_env.machine_width
    Simplify.decl.Bound_parameter.kind
    Simplify.decl.Bound_parameter.var_and_uid
    Simplify.decl.Bound_var.create Simplify.decl.Bound_var.var
    Simplify.decl.Bound_name.create_var T.Typing_env.add_definition
    Simplify.decl.Name.var T.kind T.Typing_env.add_equation
    T.unknown_with_subkind Simplify.decl.Alloc_mode.For_types.unknown
    DEd.with_replay_history (DEd.add_lifted_constant_state None) replay
    env_at_fork lifted params' s0.

(* Each instance is equivalent to its condition in the form of the states.
   The same holds of [port_no_extra_params_from] and [no_extra_params_from]
   (SimplifyJoinHandlerOneUseStatesSpec.v), at the inputs of this case. *)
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

(* At the machine of the text, the law that the record of the text of a held
   environment follows the states: the field [de_text_follows] of
   [expr_state_laws] (SimplifyExprStateLawsSpec.v). *)
Definition port_de_text_follows (St : states)
    (Xs : ocaml_state -> expr_readings) : Prop :=
  creading_follows St (dcode_of DEd.t) (port_de_text Xs).

(* The start at the state [s] of the call: the typing environment of the
   text of the environment of the fork has the reading [tenv], the
   parameters have the readings [params] and [kinds], [tenv] satisfies
   [typing_env_fits], and the parameters are distinct and not bound in
   [tenv]. *)
Definition no_join_start (Rs : ocaml_state -> readings) (X : expr_readings)
    (Xs : ocaml_state -> expr_readings) (J : join_readings) {Dv : Type}
    (tv : table_view Simplify.decl.Variable_.t Dv)
    (vr : Dv -> variable -> Prop) (env_at_fork : DEd.t) (params' : BPsd.t)
    (tenv : Typing_env.t) (params : list variable)
    (kinds : list (flambda_kind * param_subkind)) (s : ocaml_state) : Prop :=
  env_reads (Rs s) (port_de_te Xs s env_at_fork) tenv
  /\ params_read_at X J tv vr s params' params kinds
  /\ typing_env_fits tenv
  /\ NoDup params
  /\ Forall (fun x => Typing_env.mem None tenv (Name_var x) = false) params.

(* The laws and claims that the premise assumes: [unknown_types_groups]
   (SimplifyJoinUnknownTypesStatesSpec.v), the law above,
   [port_with_replay_keeps_te] (SimplifyJoinUseEnvTextsSpec.v), by which
   setting the replay history keeps the typing environment of the text, and
   the three claims of this file. *)
Definition no_join_groups (St : states) (Rs : ocaml_state -> readings)
    (X : expr_readings) (Xs : ocaml_state -> expr_readings)
    (J : join_readings) {Dv Dn : Type}
    (tv : table_view Simplify.decl.Variable_.t Dv)
    (vr : Dv -> variable -> Prop)
    (tnm : table_view Simplify.decl.Name.t Dn) (nmr : Dn -> name -> Prop)
    (Vs : ocaml_state -> Simplify.decl.Variable_.t -> variable) : Prop :=
  unknown_types_groups St Rs X Xs J tv vr tnm nmr Vs
  /\ port_de_text_follows St Xs
  /\ port_with_replay_keeps_te St Xs
  /\ no_join_claims St Xs.

(* The whole premise: the instance of [ghandler_no_join_premise]
   (SimplifyJoinHandlerNoJoinMachineSpec.v) at the codes of the declared
   types, the readings at each state and the declared calls, for the inputs
   of a call and its state [s]. The lifted constants are added at [None],
   the join analysis is set to none, and the map is [use_envs_map]. *)
Definition port_handler_no_join_premise (St : states)
    (Rs : ocaml_state -> readings) (X : expr_readings)
    (Xs : ocaml_state -> expr_readings) (J : join_readings) {Dv Dn : Type}
    (tv : table_view Simplify.decl.Variable_.t Dv)
    (vr : Dv -> variable -> Prop)
    (tnm : table_view Simplify.decl.Name.t Dn) (nmr : Dn -> name -> Prop)
    (Vs : ocaml_state -> Simplify.decl.Variable_.t -> variable)
    (replay : option (RHd.t * bool)) (uses : list Ud.t)
    (env_at_fork : DEd.t) (lifted : LCS.t) (params' : BPsd.t)
    (extra : EPA.t) (tenv : Typing_env.t) (params : list variable)
    (kinds : list (flambda_kind * param_subkind)) (s : ocaml_state) : Prop :=
  ghandler_no_join_premise opaque0 El_o0 opaque1 El_o1 port_machine St
    (dcode_of T.Typing_env.t) (dcode_of T.t) (dcode_of BPsd.t)
    (dcode_of BPd.t) (dcode_of Simplify.decl.Name.t)
    (dcode_of K.With_subkind.t) (dcode_of K.t) (dcode_of MWd.t)
    (dcode_of Simplify.decl.Alloc_mode.For_types.t)
    (dcode_of Simplify.decl.Downwards_acc.t)
    (dcode_of Simplify.decl.Simple.t)
    (dcode_of Simplify.decl.Bound_var.t) (dcode_of DEd.t)
    (dcode_of Simplify.env.Downwards_env.t)
    (dcode_of Simplify.decl.Variable_.t)
    (dcode_of Simplify.decl.Flambda_debug_uid.t)
    (dcode_of Simplify.decl.Bound_name.t) (dcode_of Ud.t)
    (dcode_of RHd.t) (dcode_of EPA.t) (dcode_of LCS.t) Dv Dn
    Simplify.decl.Name_mode.t (fun st => port_readings (Rs st))
    (port_param_readings J) tv vr tnm nmr Vs (subkind_of X) kind_of
    Simplify.decl.Name_mode.normal MWd.mk_Sixty_four (port_de_text Xs)
    Simplify.env.Downwards_env.typing_env
    Simplify.env.Downwards_env.machine_width
    Simplify.decl.Bound_parameters.to_list
    Simplify.decl.Bound_parameter.name
    Simplify.decl.Bound_parameter.kind K.With_subkind.kind T.bottom
    Simplify.decl.Bound_parameter.var_and_uid
    Simplify.decl.Bound_var.create Simplify.decl.Bound_var.var
    Simplify.decl.Bound_var.name_mode
    Simplify.decl.Bound_name.create_var T.Typing_env.add_definition
    Simplify.decl.Name.var T.kind T.Typing_env.add_equation
    T.unknown_with_subkind Simplify.decl.Alloc_mode.For_types.unknown
    (fun extra denv params =>
       Simplify.decl.Downwards_env.add_parameters_with_unknown_types
         extra None None denv params)
    (fun extra t params =>
       Simplify.env.Downwards_env.add_parameters_with_unknown_types
         extra None None t params)
    unknown_modes_map unknown_modes_map_text unknown_types_map2
    unknown_types_map2_text unknown_typed_fold unknown_typed_fold_text
    DEd.with_replay_history (DEd.add_lifted_constant_state None)
    Simplify.decl.Flambda_features.join_points EPA.extra_params
    (fun denv => DEd.with_join_analysis None denv) DEd.mark_as_cold use3_t
    use_envs_map replay uses env_at_fork lifted params' extra tenv params
    kinds s.

(* The whole premise is equivalent to its parts in the form of the
   states. *)
Definition port_handler_no_join_premise_parts_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings) (X : expr_readings)
    (Xs : ocaml_state -> expr_readings) (J : join_readings) (Dv Dn : Type)
    (tv : table_view Simplify.decl.Variable_.t Dv)
    (vr : Dv -> variable -> Prop)
    (tnm : table_view Simplify.decl.Name.t Dn) (nmr : Dn -> name -> Prop)
    (Vs : ocaml_state -> Simplify.decl.Variable_.t -> variable)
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

(* The theorem, proved as [handler_no_join_machine] in
   SimplifyJoinHandlerNoJoinStatesProofs.v. It holds whether or not the
   continuation is recursive, and whatever [cut_after] is. *)
Definition handler_no_join_machine_statement : Prop :=
  forall (starts : run_start -> Prop) (Rs : ocaml_state -> readings)
    (X : expr_readings) (Xs : ocaml_state -> expr_readings)
    (J : join_readings) (Dv Dn : Type)
    (tv : table_view Simplify.decl.Variable_.t Dv)
    (vr : Dv -> variable -> Prop)
    (tnm : table_view Simplify.decl.Name.t Dn) (nmr : Dn -> name -> Prop)
    (Vs : ocaml_state -> Simplify.decl.Variable_.t -> variable)
    (replay : option (RHd.t * bool))
    (cut_after : option Simplify.decl.Scope.t) (uses : list Ud.t)
    (is_recursive : bool) (env_at_fork : DEd.t) (lifted : LCS.t)
    (params' : BPsd.t) (extra : EPA.t) (tenv : Typing_env.t)
    (params : list variable) (kinds : list (flambda_kind * param_subkind))
    (n : nat) (s : ocaml_state),
    port_handler_no_join_premise (record_states starts) Rs X Xs J tv vr tnm
      nmr Vs replay uses env_at_fork lifted params' extra tenv params kinds
      s ->
    wp
      (Simplify.Join_points.compute_handler_env replay cut_after uses
         is_recursive env_at_fork lifted params' extra)
      (fun result s' =>
         Simplify.Join_points.is_single_inlinable_use result = false
         /\ Simplify.Join_points.extra_params_and_args result = extra
         /\ exists target : Typing_env.t,
              env_reads (Rs s')
                (port_de_te Xs s'
                   (Simplify.Join_points.handler_env result))
                target
              /\ handler_made tenv params kinds target)
      any_exn n s.
