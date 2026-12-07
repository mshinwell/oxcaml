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

(* CR mshinwell: [one_use_asks_calls] asks three calls of
   [compute_handler_env] in the order of the compiler's text. It is a
   predicate of these proofs, and not a transcription of that text as a
   function (PROVENANCE.md has the row). And [extra_arg_step] copies the
   callback of [fold_left2] of Join_points.v, lines 86 to 96
   (join_points.ml, lines 40 to 47). That text is Join_points.v of the Rocq
   text, which follows middle_end/flambda2/simplify/join_points.ml (Git
   blob dc788b485510b01a33423d68b383ec7f2e63c6f4), a file under the
   compiler's licence. The words of its head that this file follows no file
   of the compiler, or writes out no function of it, are of the file as a
   whole, and not of these parts. This file has the MIT header of an
   original file: are more credits owed? *)


(* This file states the theorem about [compute_handler_env] (Join_points.v,
   lines 463 to 614) in the case of lines 547 to 611: the continuation is not
   recursive and has one use, which is inlinable. The proofs are in
   SimplifyJoinHandlerOneUseStatesProofs.v. README.md explains the terms
   reading, contract, model and Rocq text of Simplify.

   The statements use [states] (SimplifyStatesSpec.v), which says which states
   of the machine of the Rocq text are [ok], what they hold and which follow
   others. At a state [s], the text of a declared environment [denv] is the Rocq
   record that the readings [Xs s] give it, and [port_de_te Xs s denv] is the
   typing environment of that record.

   [handler_one_use_statement] starts at a state of record, one reached from the
   starts of Simplify by the calls of [list_of_record] ([record_states],
   SimplifyTextCallsSpec.v), at which its premise holds, and assumes that [good]
   implies [use_good]. If the function returns, the result is the case of one
   inlinable use with the extra parameters and arguments given, and the typing
   environment of the text of its handler environment has, at the state after, a
   reading with [one_use_made] (SimplifyJoinHandlerOneUseSpec.v). Its premise
   [port_handler_one_use_premise] is the instance at the machine of the Rocq
   text of [ghandler_one_use_premise] (SimplifyJoinHandlerOneUseMachineSpec.v).
   [port_handler_one_use_premise_parts_statement] lists its parts, among them
   the unproved claims of [one_use_claims] and three conditions on the caller.
   Two more statements state that the instances of the claims and conditions are
   equivalent to their forms here. *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec FlambdaValueSpec FlambdaSemanticsSpec FlambdaClosuresSpec
  FlambdaSubkindSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaBindingTime FlambdaTypingEnv
  FlambdaTypingEnvSpec FlambdaMeetSpec FlambdaMeetKeepsSpec.
From Simplify Require Import Port_monad Kit_laws.
Require Simplify.Join_points Simplify.env.Downwards_env
  Simplify.env.One_continuation_use.
From Simplify.decl Require Alloc_mode Apply_cont_rewrite_id Bound_name
  Bound_parameter Bound_parameters Bound_var
  Continuation_extra_params_and_args Continuation_use_kind Downwards_env
  Flambda2_types Flambda_debug_uid Flambda_kind Inlining_history
  Inlining_state Int_ids Lifted_constant_state List Name Name_mode
  One_continuation_use Or_bottom Replay_history Scope Simple Target_system
  Variable_.
From SimplifyAgainstModel Require Import SimplifyJoinHandlerOneUseSpec.
From SimplifyAgainstModel Require Export SimplifyJoinUseEnvSpec
  SimplifyJoinUseEnvPremiseSpec SimplifyJoinUseEnvTextsSpec
  SimplifyJoinUseEnvPortSpec SimplifyJoinDefineMachineSpec
  SimplifyJoinDefineStatesSpec SimplifyJoinUseEnvDefinePremiseSpec
  SimplifyJoinUseEnvDefinePortSpec SimplifyJoinHandlerOneUseMachineSpec.
Import ListNotations.

Module DEd := Simplify.decl.Downwards_env.
Module TEd := Simplify.decl.Flambda2_types.Typing_env.
Module EPA := Simplify.decl.Continuation_extra_params_and_args.
Module Ud := Simplify.decl.One_continuation_use.
Module BPd := Simplify.decl.Bound_parameter.
Module BPsd := Simplify.decl.Bound_parameters.
Module CUK := Simplify.decl.Continuation_use_kind.
Module ARI := Simplify.decl.Apply_cont_rewrite_id.
Module LCS := Simplify.decl.Lifted_constant_state.

(* ======================================================================== *)
(* 1. The texts                                                             *)
(* ======================================================================== *)

(* A copy of the function that the text gives the declared [List.fold_left2] in
   [introduce_extra_params_in_use_env] (Join_points.v, lines 85 to 96). For an
   extra argument already in scope it adds an equation between the parameter's
   name and the argument's alias type; otherwise it returns the typing
   environment given. *)
Definition extra_arg_step (tenv_at_use : TEd.t) (param : BPd.t)
    (arg : EPA.Extra_arg.t) : M TEd.t :=
  match arg with
  | EPA.Extra_arg.Already_in_scope s =>
    let! tmp3 := BPd.kind param in
    let! tmp4 := Simplify.decl.Flambda_kind.With_subkind.kind tmp3 in
    let! tmp5 := Simplify.decl.Flambda2_types.alias_type_of tmp4 s in
    let! tmp6 := BPd.name param in
    TEd.add_equation tenv_at_use tmp6 tmp5
  | EPA.Extra_arg.New_let_binding _ _
  | EPA.Extra_arg.New_let_binding_with_named_args _ _ => ret tenv_at_use
  end.

(* The declared [List.fold_left2] at [extra_arg_step], with no
   parameter. *)
Definition extra_args_of_no_param (te : TEd.t)
    (extra_args : list EPA.Extra_arg.t) : M TEd.t :=
  Simplify.decl.List.fold_left2 extra_arg_step te [] extra_args.

(* The environment in an answer of [compute_use_env_with_ids]. *)
Definition use3_env (answer : tuple3 DEd.t ARI.t CUK.t) : DEd.t :=
  match answer with T3 denv _ _ => denv end.

(* ======================================================================== *)
(* 2. The eight claims, in the form of the states                           *)
(* ======================================================================== *)

(* Each claim is in the form [if_returns_ok] (SimplifyStatesSpec.v): from
   every state with [ok] that holds the inputs of the declared call, if the
   call returns, its answer and the state after satisfy the property. *)
Record one_use_claims (St : states) (Xs : ocaml_state -> expr_readings)
    (J : join_readings) : Prop := {
  (* [DE.typing_env] returns the typing environment of the text of the
     environment at the state of the call, the answer that the claim
     [text_de_typing_env] (SimplifyJoinHandlerOneUseContractsSpec.v) specifies.
     Text: env/Downwards_env.v, lines 186 to 200; the original:
     simplify/env/downwards_env.ml, line 284. *)
  de_typing_env_answers :
    forall denv : DEd.t,
      if_returns_ok St denv (DEd.typing_env denv)
        (fun s te _ => te = port_de_te Xs s denv);
  (* [DE.with_typing_env] returns an environment whose text has, at the
     state after, the typing environment given. Text: env/Downwards_env.v,
     lines 1166 to 1169; the original: simplify/env/downwards_env.ml, line
     542. It comes from the claim [text_de_with_typing_env] (the same file),
     with the law that the text of an environment held is the same at later
     states. *)
  de_with_typing_env_sets :
    forall (denv : DEd.t) (te : TEd.t),
      if_returns_ok St (denv, te) (DEd.with_typing_env denv te)
        (fun _ denv' s' => port_de_te Xs s' denv' = te);
  (* Each of the four setters returns an environment whose text has, at the
     state after, the typing environment that the text of the environment
     given has at the state of the call. Texts: env/Downwards_env.v, lines
     659 to 661, 706 to 709, 1646 to 1648 and 610 to 612; the originals:
     simplify/env/downwards_env.ml, lines 316, 323 to 324, 670 to 671 and
     307. Each comes from the claim of its setter
     ([text_de_set_inlining_state], [text_de_set_inlining_history_tracker],
     [text_de_set_inlined_debuginfo], [text_de_set_at_unit_toplevel_state],
     SimplifyJoinHandlerOneUseContractsSpec.v), with the same law. *)
  set_inlining_state_keeps_te :
    forall (denv : DEd.t)
      (inlining_state : Simplify.decl.Inlining_state.t),
      if_returns_ok St (denv, inlining_state)
        (DEd.set_inlining_state denv inlining_state)
        (fun s denv' s' => port_de_te Xs s' denv' = port_de_te Xs s denv);
  set_inlining_history_tracker_keeps_te :
    forall (tracker : Simplify.decl.Inlining_history.Tracker.t)
      (denv : DEd.t),
      if_returns_ok St (tracker, denv)
        (DEd.set_inlining_history_tracker tracker denv)
        (fun s denv' s' => port_de_te Xs s' denv' = port_de_te Xs s denv);
  set_inlined_debuginfo_keeps_te :
    forall denv from : DEd.t,
      if_returns_ok St (denv, from) (DEd.set_inlined_debuginfo denv from)
        (fun s denv' s' => port_de_te Xs s' denv' = port_de_te Xs s denv);
  set_at_unit_toplevel_state_keeps_te :
    forall (denv : DEd.t) (at_unit_toplevel : bool),
      if_returns_ok St (denv, at_unit_toplevel)
        (DEd.set_at_unit_toplevel_state denv at_unit_toplevel)
        (fun s denv' s' => port_de_te Xs s' denv' = port_de_te Xs s denv);
  (* [TE.add_definitions_of_params], of parameters to which [J] gives no
     parameter of the model, returns the typing environment given. Read:
     types/env/typing_env.ml, lines 896 to 904. It is the claim
     [definitions_of_no_param] (SimplifyJoinHandlerOneUseContractsSpec.v)
     in this form, with a guard. *)
  definitions_of_no_param_keep :
    forall (te : TEd.t) (params' : BPsd.t),
      SimplifyJoinReadingsSpec.params_of J params' = [] ->
      if_returns_ok St (te, params') (TEd.add_definitions_of_params te params')
        (fun _ te' _ => te' = te);
  (* [extra_args_of_no_param] returns the typing environment given, and the
     state after is the state of the call. Read: stdlib/list.ml, lines 164 to
     168. The claim [fold_left2_inv] (SimplifyJoinUnknownTypesContractsSpec.v)
     constrains only the answer. This field requires the state to be unchanged
     as well: it is [returns_as_text] (SimplifyReturnsAsTextSpec.v) for
     [ret te]. *)
  extra_args_of_no_param_answer :
    forall (te : TEd.t) (extra_args : list EPA.Extra_arg.t),
      if_returns_ok St (te, extra_args) (extra_args_of_no_param te extra_args)
        (fun s te' s' => te' = te /\ s' = s)
}.

(* ======================================================================== *)
(* 3. The three conditions on the caller, in the form of the states         *)
(* ======================================================================== *)

(* From every [ok] state after [s0] that holds [use], if [Ud.use_kind use]
   returns, it returns [Inlinable]. A condition on the caller, not a claim;
   [use_inlinable] (SimplifyJoinHandlerOneUseSpec.v) is the same from every
   state. *)
Definition use_inlinable_from (St : states) (use : Ud.t) (s0 : ocaml_state)
    : Prop :=
  later_ok St s0 use (Ud.use_kind use) (fun _ kind _ => kind = CUK.Inlinable).

(* From every [ok] state after [s0] that holds [extra], if
   [EPA.extra_params extra] returns, [params_of J] maps its answer to the empty
   list. A condition on the caller, not a claim; [no_extra_params]
   (SimplifyJoinHandlerNoJoinSpec.v) is the same from every state. *)
Definition no_extra_params_from (St : states) (J : join_readings)
    (extra : EPA.t) (s0 : ocaml_state) : Prop :=
  later_ok St s0 extra (EPA.extra_params extra)
    (fun _ extra_params _ =>
       SimplifyJoinReadingsSpec.params_of J extra_params = []).

(* A condition on the caller, not a claim, stated as a nest of [later_ok]: each
   call ranges over the [ok] states that hold its inputs and follow [s0] or the
   state after the call before. If [compute_use_env_with_ids] returns,
   [DE.with_typing_env] returns on its environment and on the typing environment
   of that environment's text, and [DE.add_lifted_constant_state] returns on the
   result with [lifted], then every reading of the typing environment of the
   text of its input, at the state of the addition, is a reading of that of its
   answer at the state after. [one_use_asks] is this nest at one reading, from
   every state. *)
Definition one_use_asks_calls (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (replay : option (Simplify.decl.Replay_history.t * bool))
    (params' : BPsd.t) (use : Ud.t) (lifted : LCS.t) (s0 : ocaml_state)
    : Prop :=
  later_ok St s0 (replay, params', use, lifted)
    (Simplify.Join_points.compute_use_env_with_ids replay false params'
       use)
    (fun _ answer s1 =>
       forall te : TEd.t,
         later_ok St s1 (use3_env answer, te, lifted)
           (DEd.with_typing_env (use3_env answer) te)
           (fun s denv2 s2 =>
              te = port_de_te Xs s (use3_env answer) ->
              later_ok St s2 (denv2, lifted)
                (DEd.add_lifted_constant_state (Some tt) denv2 lifted)
                (fun s3 denv3 s' =>
                   forall tenv : Typing_env.t,
                     env_reads (Rs s3) (port_de_te Xs s3 denv2) tenv ->
                     env_reads (Rs s') (port_de_te Xs s' denv3) tenv))).

(* ======================================================================== *)
(* 4. The instances at the machine of the text                              *)
(* ======================================================================== *)

(* The instance of [gone_use_claims] at the machine of the text. *)
Definition port_one_use_claims (St : states)
    (Xs : ocaml_state -> expr_readings) (J : join_readings) : Prop :=
  gone_use_claims opaque0 El_o0 opaque1 El_o1 port_machine St
    (dcode_of TEd.t) (dcode_of BPsd.t) (dcode_of BPd.t)
    (dcode_of Simplify.decl.Flambda_kind.With_subkind.t)
    (dcode_of DEd.t) (dcode_of Simplify.env.Downwards_env.t)
    (dcode_of Simplify.decl.Variable_.t)
    (dcode_of Simplify.decl.Inlining_state.t)
    (dcode_of Simplify.decl.Inlining_history.Tracker.t)
    (dcode_of EPA.Extra_arg.t) (port_param_readings J) (port_de_text Xs)
    Simplify.env.Downwards_env.typing_env DEd.typing_env
    DEd.with_typing_env DEd.set_inlining_state
    DEd.set_inlining_history_tracker DEd.set_inlined_debuginfo
    DEd.set_at_unit_toplevel_state TEd.add_definitions_of_params
    extra_args_of_no_param.

(* The instance is equivalent to [one_use_claims]. *)
Definition port_one_use_claims_iff_statement : Prop :=
  forall (St : states) (Xs : ocaml_state -> expr_readings)
    (J : join_readings),
    port_one_use_claims St Xs J <-> one_use_claims St Xs J.

(* The environment of the text of a use held at a state is the same at every
   later state; it comes from [ocu_text_follows] of [expr_state_laws]
   (SimplifyExprStateLawsSpec.v). It is needed because the function asks the
   kind of the use before it calls [compute_use_env_with_ids]. *)
Definition port_u_env_follows (St : states)
    (Xs : ocaml_state -> expr_readings) : Prop :=
  creading_follows St (dcode_of Ud.t) (port_u_env Xs).

(* The instances of the three conditions at the machine of the text. *)
Definition port_use_inlinable_from (St : states) (use : Ud.t)
    (s0 : ocaml_state) : Prop :=
  guse_inlinable_from opaque0 El_o0 opaque1 El_o1 port_machine St
    (dcode_of Ud.t) (dcode_of CUK.t) Ud.use_kind CUK.Inlinable use s0.

Definition port_no_extra_params_from (St : states) (J : join_readings)
    (extra : EPA.t) (s0 : ocaml_state) : Prop :=
  gno_extra_params_from opaque0 El_o0 opaque1 El_o1 port_machine St
    (dcode_of BPsd.t) (dcode_of BPd.t)
    (dcode_of Simplify.decl.Flambda_kind.With_subkind.t)
    (dcode_of Simplify.decl.Variable_.t) (dcode_of EPA.t)
    (port_param_readings J) EPA.extra_params extra s0.

Definition port_one_use_asks_calls (St : states)
    (Rs : ocaml_state -> readings) (Xs : ocaml_state -> expr_readings)
    (replay : option (Simplify.decl.Replay_history.t * bool))
    (params' : BPsd.t) (use : Ud.t) (lifted : LCS.t) (s0 : ocaml_state)
    : Prop :=
  gone_use_asks_calls opaque0 El_o0 opaque1 El_o1 port_machine St
    (dcode_of TEd.t) (dcode_of Simplify.decl.Flambda2_types.t)
    (dcode_of BPsd.t) (dcode_of Simplify.decl.Downwards_acc.t)
    (dcode_of Simplify.decl.Simple.t)
    (dcode_of Simplify.decl.Bound_var.t) (dcode_of DEd.t) (dcode_of Ud.t)
    (dcode_of Simplify.decl.Replay_history.t)
    (dcode_of Simplify.env.Downwards_env.t) (dcode_of LCS.t)
    (fun st => port_readings (Rs st)) (port_de_text Xs)
    Simplify.env.Downwards_env.typing_env DEd.with_typing_env
    (DEd.add_lifted_constant_state (Some tt)) (tuple3 DEd.t ARI.t CUK.t)
    use3_env
    (fun replay params' use =>
       Simplify.Join_points.compute_use_env_with_ids replay false params'
         use)
    replay params' use lifted s0.

(* Each instance is equivalent to the condition of section 3. *)
Definition port_one_use_conditions_iff_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings) (J : join_readings)
    (replay : option (Simplify.decl.Replay_history.t * bool))
    (params' : BPsd.t) (use : Ud.t) (lifted : LCS.t) (extra : EPA.t)
    (s0 : ocaml_state),
    (port_use_inlinable_from St use s0 <-> use_inlinable_from St use s0)
    /\ (port_no_extra_params_from St J extra s0
        <-> no_extra_params_from St J extra s0)
    /\ (port_one_use_asks_calls St Rs Xs replay params' use lifted s0
        <-> one_use_asks_calls St Rs Xs replay params' use lifted s0).

(* The whole premise: the instance of [ghandler_one_use_premise]
   (SimplifyJoinHandlerOneUseMachineSpec.v) at this machine, for the inputs of a
   call and its state [s]. [DE.map_typing_env] is given [add_or_meet],
   [compute_use_env_with_ids] is called for a continuation that is not
   recursive, and the lifted constants are added at [Some tt], so they may be
   defined already. *)
Definition port_handler_one_use_premise (St : states)
    (Rs : ocaml_state -> readings) (X : expr_readings)
    (Xs : ocaml_state -> expr_readings) (J : join_readings) {Dv Dn : Type}
    (tv : table_view Simplify.decl.Variable_.t Dv)
    (vr : Dv -> variable -> Prop)
    (tnm : table_view Simplify.decl.Name.t Dn) (nmr : Dn -> name -> Prop)
    (Vs : ocaml_state -> Simplify.decl.Variable_.t -> variable)
    (replay : option (Simplify.decl.Replay_history.t * bool))
    (params' : BPsd.t) (use : Ud.t) (env_at_fork : DEd.t) (lifted : LCS.t)
    (extra : EPA.t) (tenv_use : Typing_env.t) (args : list simple)
    (params : list variable) (kinds : list (flambda_kind * param_subkind))
    (s : ocaml_state) : Prop :=
  ghandler_one_use_premise opaque0 El_o0 opaque1 El_o1 port_machine St
    (dcode_of T.Typing_env.t) (dcode_of T.t)
    (dcode_of Simplify.decl.Bound_parameters.t)
    (dcode_of Simplify.decl.Bound_parameter.t)
    (dcode_of Simplify.decl.Name.t) (dcode_of K.With_subkind.t)
    (dcode_of K.t)
    (dcode_of Simplify.decl.Target_system.Machine_width.t)
    (dcode_of Simplify.decl.Alloc_mode.For_types.t)
    (dcode_of Simplify.decl.Downwards_acc.t)
    (dcode_of Simplify.decl.Simple.t)
    (dcode_of Simplify.decl.Bound_var.t)
    (dcode_of Simplify.decl.Downwards_env.t)
    (dcode_of Simplify.decl.One_continuation_use.t)
    (dcode_of Simplify.decl.Replay_history.t)
    (dcode_of Simplify.env.Downwards_env.t)
    (dcode_of Simplify.decl.Variable_.t)
    (dcode_of Simplify.decl.Flambda_debug_uid.t)
    (dcode_of Simplify.decl.Bound_name.t) (dcode_of EPA.t)
    (dcode_of LCS.t) (dcode_of Simplify.decl.Inlining_state.t)
    (dcode_of Simplify.decl.Inlining_history.Tracker.t)
    (dcode_of CUK.t) (dcode_of EPA.Extra_arg.t) Dv Dn
    Simplify.decl.Name_mode.t (fun st => port_readings (Rs st))
    (port_param_readings J) tv vr tnm nmr Vs (subkind_of X) kind_of
    Simplify.decl.Name_mode.normal (port_de_text Xs)
    Simplify.env.Downwards_env.typing_env (port_u_env Xs)
    (port_u_tys Xs) Simplify.decl.Bound_parameters.to_list
    Simplify.decl.Bound_parameter.name
    Simplify.decl.Bound_parameter.kind
    K.With_subkind.has_useful_subkind_info K.With_subkind.kind
    T.Typing_env.machine_width
    Simplify.decl.Target_system.Machine_width.mk_Sixty_four
    T.unknown_with_subkind T.meet T.bottom T.Typing_env.add_equation
    Simplify.decl.One_continuation_use.env_at_use
    Simplify.decl.One_continuation_use.arg_types
    Simplify.decl.Downwards_env.with_replay_history
    Simplify.decl.Downwards_env.define_parameters
    Simplify.decl.Bound_parameter.var_and_uid
    Simplify.decl.Bound_var.create Simplify.decl.Bound_var.var
    Simplify.decl.Bound_var.name_mode
    Simplify.decl.Bound_name.create_var T.Typing_env.add_definition
    Simplify.env.Downwards_env.define_parameters define_fold
    define_fold_text
    (fun is_recursive params' use denv =>
       Simplify.decl.Downwards_env.map_typing_env denv
         (Use_env_sites.add_or_meet is_recursive params' use))
    Simplify.Join_points.add_equations_on_params DEd.typing_env
    DEd.with_typing_env DEd.set_inlining_state
    DEd.set_inlining_history_tracker DEd.set_inlined_debuginfo
    DEd.set_at_unit_toplevel_state TEd.add_definitions_of_params
    extra_args_of_no_param (DEd.add_lifted_constant_state (Some tt))
    EPA.extra_params Ud.use_kind CUK.Inlinable (tuple3 DEd.t ARI.t CUK.t)
    use3_env
    (fun replay params' use =>
       Simplify.Join_points.compute_use_env_with_ids replay false params'
         use)
    replay params' use env_at_fork lifted extra tenv_use args params kinds
    s.

(* The whole premise is equivalent to its parts over [states]: the premise of
   the environment of a use with the definition
   ([port_use_env_whole_premise_with_definition],
   SimplifyJoinUseEnvDefinePortSpec.v), [one_use_claims], [port_u_env_follows],
   the fact that the state of the call holds the environment of the fork, the
   lifted constants and [extra], and the three conditions on the caller from
   that state. *)
Definition port_handler_one_use_premise_parts_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings) (X : expr_readings)
    (Xs : ocaml_state -> expr_readings) (J : join_readings) (Dv Dn : Type)
    (tv : table_view Simplify.decl.Variable_.t Dv)
    (vr : Dv -> variable -> Prop)
    (tnm : table_view Simplify.decl.Name.t Dn) (nmr : Dn -> name -> Prop)
    (Vs : ocaml_state -> Simplify.decl.Variable_.t -> variable)
    (replay : option (Simplify.decl.Replay_history.t * bool))
    (params' : BPsd.t) (use : Ud.t) (env_at_fork : DEd.t) (lifted : LCS.t)
    (extra : EPA.t) (tenv_use : Typing_env.t) (args : list simple)
    (params : list variable) (kinds : list (flambda_kind * param_subkind))
    (s : ocaml_state),
    port_handler_one_use_premise St Rs X Xs J tv vr tnm nmr Vs replay params'
      use env_at_fork lifted extra tenv_use args params kinds s
    <-> (port_use_env_whole_premise_with_definition St Rs X Xs J tv vr tnm
           nmr Vs replay params' use tenv_use args params kinds s
         /\ one_use_claims St Xs J
         /\ port_u_env_follows St Xs
         /\ held St s (env_at_fork, lifted, extra)
         /\ use_inlinable_from St use s
         /\ no_extra_params_from St J extra s
         /\ one_use_asks_calls St Rs Xs replay params' use lifted s).

(* ======================================================================== *)
(* 5. The statement                                                         *)
(* ======================================================================== *)

(* The theorem that the head describes, proved as [handler_one_use] in
   SimplifyJoinHandlerOneUseStatesProofs.v. [target] is a reading of the typing
   environment of the text of the handler's environment at the state after. *)
Definition handler_one_use_statement : Prop :=
  forall (starts : run_start -> Prop) (Rs : ocaml_state -> readings)
    (X : expr_readings) (Xs : ocaml_state -> expr_readings)
    (J : join_readings) (Dv Dn : Type)
    (tv : table_view Simplify.decl.Variable_.t Dv)
    (vr : Dv -> variable -> Prop)
    (tnm : table_view Simplify.decl.Name.t Dn) (nmr : Dn -> name -> Prop)
    (Vs : ocaml_state -> Simplify.decl.Variable_.t -> variable)
    (good : Typing_env.t -> static_env -> env -> Prop),
    (forall (tenv : Typing_env.t) (statics : static_env) (valuation : env),
       good tenv statics valuation -> use_good tenv statics valuation) ->
    forall (replay : option (Simplify.decl.Replay_history.t * bool))
      (cut_after : option Simplify.decl.Scope.t) (use : Ud.t)
      (env_at_fork : DEd.t) (lifted : LCS.t) (params' : BPsd.t)
      (extra : EPA.t) (tenv_use : Typing_env.t) (args : list simple)
      (params : list variable)
      (kinds : list (flambda_kind * param_subkind)) (n : nat)
      (s : ocaml_state),
      (* CR-someday mshinwell: Through [no_extra_params_from], this premise
         leaves out uses whose extra parameters are, under [J], a nonempty list
         of parameters of the model. *)
      (* CR-someday mshinwell: Through [one_use_asks_calls], this premise
         excludes additions of lifted constants when a new symbol in the result
         prevents it from having an earlier reading. See
         SimplifyJoinHandlerOneUseMadeWithSpec.v. *)
      port_handler_one_use_premise (record_states starts) Rs X Xs J tv vr
        tnm nmr Vs replay params' use env_at_fork lifted extra tenv_use args
        params kinds s ->
      wp
        (Simplify.Join_points.compute_handler_env replay cut_after [use]
           false env_at_fork lifted params' extra)
        (fun result s' =>
           Simplify.Join_points.is_single_inlinable_use result = true
           /\ Simplify.Join_points.extra_params_and_args result = extra
           /\ exists target : Typing_env.t,
                env_reads (Rs s')
                  (port_de_te Xs s'
                     (Simplify.Join_points.handler_env result))
                  target
                /\ one_use_made good tenv_use params kinds args target)
        any_exn n s.
