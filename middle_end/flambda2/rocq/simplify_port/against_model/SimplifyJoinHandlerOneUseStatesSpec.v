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


(* THE ENVIRONMENT OF A HANDLER FOR
   ONE INLINABLE USE ([compute_handler_env], Join_points.v 463 to 614,
   in the case of the lines 547 to 611: the continuation is not
   recursive and has one use, which is inlinable) AT THE MACHINE OF
   SIMPLIFY'S ROCQ TEXT: THE STATEMENT, AND ITS WHOLE PREMISE. NOTHING
   IS PROVED HERE. The proofs of the three statements "the instance
   is the form of the states": the first part of
   SimplifyJoinHandlerOneUseStatesProofs.v.
   The proof of the statement of the function
   ([handler_one_use_statement]), at the states of record:
   SimplifyJoinHandlerOneUseStatesProofs.v.

   WHAT IS HERE.
   - THE EIGHT NEW CLAIMS IN THE FORM OF THE STATES ([one_use_claims],
     a record of eight fields), each in the guarded form: from a
     state with [ok] that holds the inputs of the declared call, and
     only where the call returns. Its instance over a machine is
     [port_one_use_claims], and THE TWO ARE ONE
     ([port_one_use_claims_iff_statement]).
   - THE THREE CONDITIONS ON THE CALLER IN THE FORM OF THE STATES, each
     asked from the states after the state of the call:
     [use_inlinable_from] (the use is inlinable),
     [no_extra_params_from] (there is no extra parameter),
     [one_use_asks_calls] (relayed, a nest: the addition of the
     lifted constants loses no reading). THEY ARE NO CLAIMS about a
     function of the compiler: each is of the inputs of this call.
     Their instances over a machine are these
     ([port_one_use_conditions_iff_statement]).
   - THE WHOLE PREMISE: [port_handler_one_use_premise], the instance
     of [ghandler_one_use_premise]
     (SimplifyJoinHandlerOneUseMachineSpec.v) at the codes of the
     declared types, the readings of each state and the declared
     calls; and THE SAME IN THE FORM OF THE STATES, part by part
     ([port_handler_one_use_premise_parts_statement]): the packaged
     premise of the environment of a use with the definition
     ([port_use_env_whole_premise_with_definition],
     SimplifyJoinUseEnvDefinePortSpec.v), the eight claims, the law
     that the environment of the text of a use held follows the
     states ([port_u_env_follows]), what the state of the call
     holds, and the three conditions.
   - THE STATEMENT ([handler_one_use_statement]): at the states of
     record, from a state at which the whole premise holds, with the
     separate hypothesis of the model alone (good gives use_good),
     IF THE FUNCTION RETURNS: the result says that it is the case of
     one inlinable use, it has the extra parameters and arguments
     that were given, and the typing environment of the text of its
     environment for the handler reads, AT THE STATE AFTER, as an
     environment of the model that has [one_use_made] (the landed
     conclusion, SimplifyJoinHandlerOneUseSpec.v, not changed).

   REACH IS NOT GAINED BY GOING UP. The premise has the packaged
   premise of the environment of a use, and so the premise of the
   equations on the parameters IN THE FORM THAT THE ENVIRONMENT OF A
   USE TAKES ON THIS KIT (the instances at the machine of the text of
   the four groups of claims and of the two nests,
   SimplifyJoinEquationsStatesSpec.v). Parts of that premise are
   recorded as false of the compiler in the landed form: the head of
   the landed statement of this case names [equation_terms]; the
   second nest asks of a meet what is known false of some meets.
   The second is a premise here as it was there. Of the first, THE
   GROUPS HERE SAY NOTHING: that an equation and a meet keep the
   simples at the normal name mode is asked of the calls of the
   first nest only, of every reading ([equation_terms_calls],
   [meet_terms_calls], SimplifyTermsCallsPortSpec.v), and nothing
   shows it of those calls in a run of the compiler (a count on
   runs was made, and is not the premise: the head of
   SimplifyJoinEquationsMachineSpec.v, at the words WHAT A COUNT ON
   RUNS FOUND AT THE CALLS OF THE LOOP).

   THE TEXT OF THE FUNCTION THAT THE DECLARED [List.fold_left2] IS
   GIVEN ([extra_arg_step]) is a copy of the function of the text
   (Join_points.v 85 to 96), so that the claim of the fold can name
   it. THAT IT IS THE FUNCTION OF THE TEXT IS CHECKED BY ROCQ: the proof
   of the statement uses the claim of the fold at the call of the
   text, and the two are one by computation.

   NOT SAID: that the function returns; anything of an exception;
   anything of the other fields of the environment answered, so not
   of the four that are taken from the environment of the fork;
   anything of [cut_after], which this case does not read.

   This file follows no file of the compiler.

   WHICH JOIN AND WHICH MEET are meant in this file: README.md of this
   folder, at those words. *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaMapSpec FlambdaValueSpec FlambdaSemanticsSpec FlambdaClosuresSpec
  FlambdaSubkindSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaBindingTime FlambdaTypingEnv
  FlambdaTypingEnvSpec FlambdaMeetSpec FlambdaMeetKeepsSpec.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Join_points SimplifyPort.env.Downwards_env
  SimplifyPort.env.One_continuation_use.
From SimplifyPort.decl Require Alloc_mode Apply_cont_rewrite_id Bound_name
  Bound_parameter Bound_parameters Bound_var
  Continuation_extra_params_and_args Continuation_use_kind Downwards_env
  Flambda2_types Flambda_debug_uid Flambda_kind Inlining_history
  Inlining_state Int_ids Lifted_constant_state List Name Name_mode
  One_continuation_use Or_bottom Replay_history Scope Simple Target_system
  Variable_.
From SimplifyPortAgainstModel Require Import SimplifyJoinHandlerOneUseSpec.
From SimplifyPortAgainstModel Require Export SimplifyJoinUseEnvSpec
  SimplifyJoinUseEnvPremiseSpec SimplifyJoinUseEnvTextsSpec
  SimplifyJoinUseEnvPortSpec SimplifyJoinDefineMachineSpec
  SimplifyJoinDefineStatesSpec SimplifyJoinUseEnvDefinePremiseSpec
  SimplifyJoinUseEnvDefinePortSpec SimplifyJoinHandlerOneUseMachineSpec.
Import ListNotations.

Module DEd := SimplifyPort.decl.Downwards_env.
Module TEd := SimplifyPort.decl.Flambda2_types.Typing_env.
Module EPA := SimplifyPort.decl.Continuation_extra_params_and_args.
Module Ud := SimplifyPort.decl.One_continuation_use.
Module BPd := SimplifyPort.decl.Bound_parameter.
Module BPsd := SimplifyPort.decl.Bound_parameters.
Module CUK := SimplifyPort.decl.Continuation_use_kind.
Module ARI := SimplifyPort.decl.Apply_cont_rewrite_id.
Module LCS := SimplifyPort.decl.Lifted_constant_state.

(* ======================================================================== *)
(* 1. The texts                                                             *)
(* ======================================================================== *)

(* THE FUNCTION THAT THE TEXT GIVES THE DECLARED [List.fold_left2] in
   [introduce_extra_params_in_use_env] (Join_points.v 85 to 96): of an
   extra argument that is in scope already, the equation of the name
   of the parameter with the alias of it; of the others, the typing
   environment given. A COPY OF THE TEXT. *)
Definition extra_arg_step (tenv_at_use : TEd.t) (param : BPd.t)
    (arg : EPA.Extra_arg.t) : M TEd.t :=
  match arg with
  | EPA.Extra_arg.Already_in_scope s =>
    let! tmp3 := BPd.kind param in
    let! tmp4 := SimplifyPort.decl.Flambda_kind.With_subkind.kind tmp3 in
    let! tmp5 := SimplifyPort.decl.Flambda2_types.alias_type_of tmp4 s in
    let! tmp6 := BPd.name param in
    TEd.add_equation tenv_at_use tmp6 tmp5
  | EPA.Extra_arg.New_let_binding _ _
  | EPA.Extra_arg.New_let_binding_with_named_args _ _ => ret tenv_at_use
  end.

(* THE FOLD OF THE EXTRA ARGUMENTS OVER NO PARAMETER: the declared
   [List.fold_left2] at that function, the list of the parameters
   empty. *)
Definition extra_args_of_no_param (te : TEd.t)
    (extra_args : list EPA.Extra_arg.t) : M TEd.t :=
  SimplifyPort.decl.List.fold_left2 extra_arg_step te [] extra_args.

(* The environment of what the environment of a use answers. *)
Definition use3_env (answer : tuple3 DEd.t ARI.t CUK.t) : DEd.t :=
  match answer with T3 denv _ _ => denv end.

(* ======================================================================== *)
(* 2. The eight claims, in the form of the states                           *)
(* ======================================================================== *)

(* EACH IS IN THE GUARDED FORM: from a state with [ok] that holds the
   inputs of the declared call, where the call returns. The typing
   environment of the text of an environment is read by [port_de_te]
   (SimplifyJoinUseEnvTextsSpec.v), at the state said. *)
Record one_use_claims (St : states) (Xs : ocaml_state -> expr_readings)
    (J : join_readings) : Prop := {
  (* [DE.typing_env] answers the typing environment of the text of
     the environment, read at the state of the call. *)
  (* ASSUMED. Text: env/Downwards_env.v 186 to 200 (the projection);
     the original: simplify/env/downwards_env.ml 284. It is what the
     landed claim [text_de_typing_env]
     (SimplifyJoinHandlerOneUseContractsSpec.v) says of a run that
     returns; the evidence and the limits are those of that claim. *)
  de_typing_env_answers :
    forall denv : DEd.t,
      if_returns_ok St denv (DEd.typing_env denv)
        (fun s te _ => te = port_de_te Xs s denv);
  (* [DE.with_typing_env] answers an environment whose typing
     environment of the text, read at the state after, is the one
     given. *)
  (* ASSUMED. Text: env/Downwards_env.v 1166 to 1169; the original:
     simplify/env/downwards_env.ml 542. It comes from the landed
     claim [text_de_with_typing_env] (the same file), asked at every
     fuel and from every state, with the law that the text of an
     environment held follows the states; the evidence and the
     limits are those of that claim. *)
  de_with_typing_env_sets :
    forall (denv : DEd.t) (te : TEd.t),
      if_returns_ok St (denv, te) (DEd.with_typing_env denv te)
        (fun _ denv' s' => port_de_te Xs s' denv' = te);
  (* EACH OF THE FOUR SETTERS answers an environment whose typing
     environment of the text, read at the state after, is that of
     the environment given, read at the state of the call. *)
  (* ASSUMED, each. Texts: env/Downwards_env.v 659 to 661, 706 to 709,
     1646 to 1648 and 610 to 612; the originals:
     simplify/env/downwards_env.ml 316, 323 to 324, 670 to 671 and
     307. Each comes from the landed claim of its setter
     ([text_de_set_inlining_state],
     [text_de_set_inlining_history_tracker],
     [text_de_set_inlined_debuginfo],
     [text_de_set_at_unit_toplevel_state],
     SimplifyJoinHandlerOneUseContractsSpec.v), asked at every fuel
     and from every state, with the law that the text of an
     environment held follows the states. The evidence and the
     limits are those of those claims: a test of each outside this
     tree, on inputs built by hand, IN WHICH THE STATE AFTER IS NOT
     COMPARED. *)
  set_inlining_state_keeps_te :
    forall (denv : DEd.t)
      (inlining_state : SimplifyPort.decl.Inlining_state.t),
      if_returns_ok St (denv, inlining_state)
        (DEd.set_inlining_state denv inlining_state)
        (fun s denv' s' => port_de_te Xs s' denv' = port_de_te Xs s denv);
  set_inlining_history_tracker_keeps_te :
    forall (tracker : SimplifyPort.decl.Inlining_history.Tracker.t)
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
  (* [TE.add_definitions_of_params] of parameters that read as none
     answers the typing environment given. *)
  (* ASSUMED. Read: types/env/typing_env.ml 896 to 904. The landed
     [definitions_of_no_param]
     (SimplifyJoinHandlerOneUseContractsSpec.v), asked with a guard;
     the evidence and the limits are those of that claim. *)
  definitions_of_no_param_keep :
    forall (te : TEd.t) (params' : BPsd.t),
      SimplifyJoinReadingsSpec.params_of J params' = [] ->
      if_returns_ok St (te, params') (TEd.add_definitions_of_params te params')
        (fun _ te' _ => te' = te);
  (* The declared [List.fold_left2], AT THE FUNCTION OF THE TEXT AND AT
     NO PARAMETER, answers the typing environment given, AT THE STATE
     OF THE CALL. *)
  (* ASSUMED. Read: stdlib/list.ml 164 to 168 (of two empty lists the
     fold answers its start; of an empty list and one that is not,
     it raises [Invalid_argument]: so it is said only of a run that
     returns). The landed claim of the fold ([fold_left2_inv],
     SimplifyJoinUnknownTypesContractsSpec.v) is of every function
     and says nothing of the state after. THIS ONE SAYS THAT THE STATE
     AFTER IS THE STATE OF THE CALL, which no test of that claim
     compared; THE WORDS OF ITS TEST DO NOT SAY THAT THIS FUNCTION WAS
     AMONG THOSE TESTED. The call is given a function and is in no
     list of record: without this claim nothing says that the state
     after it is a state of record. It is the form "returns as the
     text [ret te]" of the unit of the definition
     ([returns_as_text], SimplifyReturnsAsTextSpec.v), written
     out. *)
  extra_args_of_no_param_answer :
    forall (te : TEd.t) (extra_args : list EPA.Extra_arg.t),
      if_returns_ok St (te, extra_args) (extra_args_of_no_param te extra_args)
        (fun s te' s' => te' = te /\ s' = s)
}.

(* ======================================================================== *)
(* 3. The three conditions on the caller, in the form of the states         *)
(* ======================================================================== *)

(* THE USE IS INLINABLE: A CONDITION ON THE CALLER, of the use given, NO
   CLAIM. From the states after [s0] that hold the use, the getter of
   its kind, where it returns, answers [Inlinable]. (The landed
   [use_inlinable] asks it with every fuel and from every state.) *)
Definition use_inlinable_from (St : states) (use : Ud.t) (s0 : ocaml_state)
    : Prop :=
  later_ok St s0 use (Ud.use_kind use) (fun _ kind _ => kind = CUK.Inlinable).

(* THERE IS NO EXTRA PARAMETER: A CONDITION ON THE CALLER, of the extra
   parameters and arguments given, NO CLAIM. From the states after
   [s0] that hold them, the getter of their parameters, where it
   returns, answers parameters that read as none. (The landed
   [no_extra_params] asks it with every fuel and from every state.) *)
Definition no_extra_params_from (St : states) (J : join_readings)
    (extra : EPA.t) (s0 : ocaml_state) : Prop :=
  later_ok St s0 extra (EPA.extra_params extra)
    (fun _ extra_params _ =>
       SimplifyJoinReadingsSpec.params_of J extra_params = []).

(* THE ADDITION OF THE LIFTED CONSTANTS LOSES NO READING: A CONDITION ON
   THE CALLER, RELAYED AS A NEST, NO CLAIM. IT IS NO RECORD OF ONE RUN.
   From the states after [s0]: where the environment of the use
   returns; from the states after, where [DE.with_typing_env] returns
   on the environment answered and on a typing environment that is
   that of the text of that environment at the state of the call;
   from the states after, where [DE.add_lifted_constant_state] then
   returns, with the constants lifted after the fork, which may be
   defined already: the typing environment of the text of what it
   answers reads, at the state after, as every environment of the
   model that the one before the addition read as, at the state of
   the addition. ONE WAY. It does not say that a call returns. (The
   landed [one_use_asks] is this nest with every fuel and from every
   state, on one reading.) *)
Definition one_use_asks_calls (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (replay : option (SimplifyPort.decl.Replay_history.t * bool))
    (params' : BPsd.t) (use : Ud.t) (lifted : LCS.t) (s0 : ocaml_state)
    : Prop :=
  later_ok St s0 (replay, params', use, lifted)
    (SimplifyPort.Join_points.compute_use_env_with_ids replay false params'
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

(* The instance of the record of the eight claims over a machine. *)
Definition port_one_use_claims (St : states)
    (Xs : ocaml_state -> expr_readings) (J : join_readings) : Prop :=
  gone_use_claims opaque0 El_o0 opaque1 El_o1 port_machine St
    (dcode_of TEd.t) (dcode_of BPsd.t) (dcode_of BPd.t)
    (dcode_of SimplifyPort.decl.Flambda_kind.With_subkind.t)
    (dcode_of DEd.t) (dcode_of SimplifyPort.env.Downwards_env.t)
    (dcode_of SimplifyPort.decl.Variable_.t)
    (dcode_of SimplifyPort.decl.Inlining_state.t)
    (dcode_of SimplifyPort.decl.Inlining_history.Tracker.t)
    (dcode_of EPA.Extra_arg.t) (port_param_readings J) (port_de_text Xs)
    SimplifyPort.env.Downwards_env.typing_env DEd.typing_env
    DEd.with_typing_env DEd.set_inlining_state
    DEd.set_inlining_history_tracker DEd.set_inlined_debuginfo
    DEd.set_at_unit_toplevel_state TEd.add_definitions_of_params
    extra_args_of_no_param.

(* THE INSTANCE IS THE RECORD IN THE FORM OF THE STATES. *)
Definition port_one_use_claims_iff_statement : Prop :=
  forall (St : states) (Xs : ocaml_state -> expr_readings)
    (J : join_readings),
    port_one_use_claims St Xs J <-> one_use_claims St Xs J.

(* THE NEW LAW OF A READING, at the machine of the text: the
   environment of the text of a use held is the same at a later
   state. *)
(* ASSUMED. It comes from the kit's law that the text of a use held
   follows the states ([ocu_text_follows] of [expr_state_laws],
   SimplifyExprStateLawsSpec.v). WHY THE STATEMENT NEEDS IT: the
   function asks the kind of the use before it calls the environment
   of a use, so the premise of the environment of a use, asked at
   the state of this call, is carried to a later state. *)
Definition port_u_env_follows (St : states)
    (Xs : ocaml_state -> expr_readings) : Prop :=
  creading_follows St (dcode_of Ud.t) (port_u_env Xs).

(* The instances of the three conditions over a machine. *)
Definition port_use_inlinable_from (St : states) (use : Ud.t)
    (s0 : ocaml_state) : Prop :=
  guse_inlinable_from opaque0 El_o0 opaque1 El_o1 port_machine St
    (dcode_of Ud.t) (dcode_of CUK.t) Ud.use_kind CUK.Inlinable use s0.

Definition port_no_extra_params_from (St : states) (J : join_readings)
    (extra : EPA.t) (s0 : ocaml_state) : Prop :=
  gno_extra_params_from opaque0 El_o0 opaque1 El_o1 port_machine St
    (dcode_of BPsd.t) (dcode_of BPd.t)
    (dcode_of SimplifyPort.decl.Flambda_kind.With_subkind.t)
    (dcode_of SimplifyPort.decl.Variable_.t) (dcode_of EPA.t)
    (port_param_readings J) EPA.extra_params extra s0.

Definition port_one_use_asks_calls (St : states)
    (Rs : ocaml_state -> readings) (Xs : ocaml_state -> expr_readings)
    (replay : option (SimplifyPort.decl.Replay_history.t * bool))
    (params' : BPsd.t) (use : Ud.t) (lifted : LCS.t) (s0 : ocaml_state)
    : Prop :=
  gone_use_asks_calls opaque0 El_o0 opaque1 El_o1 port_machine St
    (dcode_of TEd.t) (dcode_of SimplifyPort.decl.Flambda2_types.t)
    (dcode_of BPsd.t) (dcode_of SimplifyPort.decl.Downwards_acc.t)
    (dcode_of SimplifyPort.decl.Simple.t)
    (dcode_of SimplifyPort.decl.Bound_var.t) (dcode_of DEd.t) (dcode_of Ud.t)
    (dcode_of SimplifyPort.decl.Replay_history.t)
    (dcode_of SimplifyPort.env.Downwards_env.t) (dcode_of LCS.t)
    (fun st => port_readings (Rs st)) (port_de_text Xs)
    SimplifyPort.env.Downwards_env.typing_env DEd.with_typing_env
    (DEd.add_lifted_constant_state (Some tt)) (tuple3 DEd.t ARI.t CUK.t)
    use3_env
    (fun replay params' use =>
       SimplifyPort.Join_points.compute_use_env_with_ids replay false params'
         use)
    replay params' use lifted s0.

(* EACH INSTANCE IS THE CONDITION IN THE FORM OF THE STATES. *)
Definition port_one_use_conditions_iff_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings) (J : join_readings)
    (replay : option (SimplifyPort.decl.Replay_history.t * bool))
    (params' : BPsd.t) (use : Ud.t) (lifted : LCS.t) (extra : EPA.t)
    (s0 : ocaml_state),
    (port_use_inlinable_from St use s0 <-> use_inlinable_from St use s0)
    /\ (port_no_extra_params_from St J extra s0
        <-> no_extra_params_from St J extra s0)
    /\ (port_one_use_asks_calls St Rs Xs replay params' use lifted s0
        <-> one_use_asks_calls St Rs Xs replay params' use lifted s0).

(* THE WHOLE PREMISE, AT THE MACHINE OF THE TEXT: the instance of
   [ghandler_one_use_premise] (SimplifyJoinHandlerOneUseMachineSpec.v)
   at the codes of the declared types, the readings of each state,
   and the declared calls; of the inputs of a call and of the state
   [s] of that call. The call that is given the function is
   [DE.map_typing_env] at the function of the text; the environment
   of a use is [compute_use_env_with_ids] at a continuation that is
   not recursive; the addition of the lifted constants is at
   [Some tt] (they may be defined already). *)
Definition port_handler_one_use_premise (St : states)
    (Rs : ocaml_state -> readings) (X : expr_readings)
    (Xs : ocaml_state -> expr_readings) (J : join_readings) {Dv Dn : Type}
    (tv : table_view SimplifyPort.decl.Variable_.t Dv)
    (vr : Dv -> variable -> Prop)
    (tnm : table_view SimplifyPort.decl.Name.t Dn) (nmr : Dn -> name -> Prop)
    (Vs : ocaml_state -> SimplifyPort.decl.Variable_.t -> variable)
    (replay : option (SimplifyPort.decl.Replay_history.t * bool))
    (params' : BPsd.t) (use : Ud.t) (env_at_fork : DEd.t) (lifted : LCS.t)
    (extra : EPA.t) (tenv_use : Typing_env.t) (args : list simple)
    (params : list variable) (kinds : list (flambda_kind * param_subkind))
    (s : ocaml_state) : Prop :=
  ghandler_one_use_premise opaque0 El_o0 opaque1 El_o1 port_machine St
    (dcode_of T.Typing_env.t) (dcode_of T.t)
    (dcode_of SimplifyPort.decl.Bound_parameters.t)
    (dcode_of SimplifyPort.decl.Bound_parameter.t)
    (dcode_of SimplifyPort.decl.Name.t) (dcode_of K.With_subkind.t)
    (dcode_of K.t)
    (dcode_of SimplifyPort.decl.Target_system.Machine_width.t)
    (dcode_of SimplifyPort.decl.Alloc_mode.For_types.t)
    (dcode_of SimplifyPort.decl.Downwards_acc.t)
    (dcode_of SimplifyPort.decl.Simple.t)
    (dcode_of SimplifyPort.decl.Bound_var.t)
    (dcode_of SimplifyPort.decl.Downwards_env.t)
    (dcode_of SimplifyPort.decl.One_continuation_use.t)
    (dcode_of SimplifyPort.decl.Replay_history.t)
    (dcode_of SimplifyPort.env.Downwards_env.t)
    (dcode_of SimplifyPort.decl.Variable_.t)
    (dcode_of SimplifyPort.decl.Flambda_debug_uid.t)
    (dcode_of SimplifyPort.decl.Bound_name.t) (dcode_of EPA.t)
    (dcode_of LCS.t) (dcode_of SimplifyPort.decl.Inlining_state.t)
    (dcode_of SimplifyPort.decl.Inlining_history.Tracker.t)
    (dcode_of CUK.t) (dcode_of EPA.Extra_arg.t) Dv Dn
    SimplifyPort.decl.Name_mode.t (fun st => port_readings (Rs st))
    (port_param_readings J) tv vr tnm nmr Vs (subkind_of X) kind_of
    SimplifyPort.decl.Name_mode.normal (port_de_text Xs)
    SimplifyPort.env.Downwards_env.typing_env (port_u_env Xs)
    (port_u_tys Xs) SimplifyPort.decl.Bound_parameters.to_list
    SimplifyPort.decl.Bound_parameter.name
    SimplifyPort.decl.Bound_parameter.kind
    K.With_subkind.has_useful_subkind_info K.With_subkind.kind
    T.Typing_env.machine_width
    SimplifyPort.decl.Target_system.Machine_width.mk_Sixty_four
    T.unknown_with_subkind T.meet T.bottom T.Typing_env.add_equation
    SimplifyPort.decl.One_continuation_use.env_at_use
    SimplifyPort.decl.One_continuation_use.arg_types
    SimplifyPort.decl.Downwards_env.with_replay_history
    SimplifyPort.decl.Downwards_env.define_parameters
    SimplifyPort.decl.Bound_parameter.var_and_uid
    SimplifyPort.decl.Bound_var.create SimplifyPort.decl.Bound_var.var
    SimplifyPort.decl.Bound_var.name_mode
    SimplifyPort.decl.Bound_name.create_var T.Typing_env.add_definition
    SimplifyPort.env.Downwards_env.define_parameters define_fold
    define_fold_text
    (fun is_recursive params' use denv =>
       SimplifyPort.decl.Downwards_env.map_typing_env denv
         (Use_env_sites.add_or_meet is_recursive params' use))
    SimplifyPort.Join_points.add_equations_on_params DEd.typing_env
    DEd.with_typing_env DEd.set_inlining_state
    DEd.set_inlining_history_tracker DEd.set_inlined_debuginfo
    DEd.set_at_unit_toplevel_state TEd.add_definitions_of_params
    extra_args_of_no_param (DEd.add_lifted_constant_state (Some tt))
    EPA.extra_params Ud.use_kind CUK.Inlinable (tuple3 DEd.t ARI.t CUK.t)
    use3_env
    (fun replay params' use =>
       SimplifyPort.Join_points.compute_use_env_with_ids replay false params'
         use)
    replay params' use env_at_fork lifted extra tenv_use args params kinds
    s.

(* THE WHOLE PREMISE, PART BY PART, IN THE FORM OF THE STATES: the
   packaged premise of the environment of a use with the definition
   (the guarded form of the claim of text of [DE.map_typing_env], and
   the premise up to the equations with what the definition takes);
   the eight claims; the law that the environment of the text of a
   use held follows the states; that the state of the call holds the
   environment of the fork, the lifted constants and the extra
   parameters and arguments; the three conditions on the caller,
   from the state of the call. *)
Definition port_handler_one_use_premise_parts_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings) (X : expr_readings)
    (Xs : ocaml_state -> expr_readings) (J : join_readings) (Dv Dn : Type)
    (tv : table_view SimplifyPort.decl.Variable_.t Dv)
    (vr : Dv -> variable -> Prop)
    (tnm : table_view SimplifyPort.decl.Name.t Dn) (nmr : Dn -> name -> Prop)
    (Vs : ocaml_state -> SimplifyPort.decl.Variable_.t -> variable)
    (replay : option (SimplifyPort.decl.Replay_history.t * bool))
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

(* THE STATEMENT OF THE FUNCTION IN THE CASE OF ONE INLINABLE USE, AT THE
   STATES OF RECORD, WITH ITS WHOLE PREMISE AS ITS ONE PREMISE ON THE
   COMPILER'S SIDE, and the separate hypothesis of the model alone.
   From a state at which the premise holds, IF THE FUNCTION RETURNS:
   the result says that it is the case of one inlinable use; it has
   the extra parameters and arguments that were given; and the typing
   environment of the text of its environment for the handler reads,
   AT THE STATE AFTER, as an environment of the model that has
   [one_use_made] (SimplifyJoinHandlerOneUseSpec.v). Proved:
   [handler_one_use], SimplifyJoinHandlerOneUseStatesProofs.v. *)
Definition handler_one_use_statement : Prop :=
  forall (starts : run_start -> Prop) (Rs : ocaml_state -> readings)
    (X : expr_readings) (Xs : ocaml_state -> expr_readings)
    (J : join_readings) (Dv Dn : Type)
    (tv : table_view SimplifyPort.decl.Variable_.t Dv)
    (vr : Dv -> variable -> Prop)
    (tnm : table_view SimplifyPort.decl.Name.t Dn) (nmr : Dn -> name -> Prop)
    (Vs : ocaml_state -> SimplifyPort.decl.Variable_.t -> variable)
    (good : Typing_env.t -> static_env -> env -> Prop),
    (forall (tenv : Typing_env.t) (statics : static_env) (valuation : env),
       good tenv statics valuation -> use_good tenv statics valuation) ->
    forall (replay : option (SimplifyPort.decl.Replay_history.t * bool))
      (cut_after : option SimplifyPort.decl.Scope.t) (use : Ud.t)
      (env_at_fork : DEd.t) (lifted : LCS.t) (params' : BPsd.t)
      (extra : EPA.t) (tenv_use : Typing_env.t) (args : list simple)
      (params : list variable)
      (kinds : list (flambda_kind * param_subkind)) (n : nat)
      (s : ocaml_state),
      port_handler_one_use_premise (record_states starts) Rs X Xs J tv vr
        tnm nmr Vs replay params' use env_at_fork lifted extra tenv_use args
        params kinds s ->
      wp
        (SimplifyPort.Join_points.compute_handler_env replay cut_after [use]
           false env_at_fork lifted params' extra)
        (fun result s' =>
           SimplifyPort.Join_points.is_single_inlinable_use result = true
           /\ SimplifyPort.Join_points.extra_params_and_args result = extra
           /\ exists target : Typing_env.t,
                env_reads (Rs s')
                  (port_de_te Xs s'
                     (SimplifyPort.Join_points.handler_env result))
                  target
                /\ one_use_made good tenv_use params kinds args target)
        any_exn n s.
