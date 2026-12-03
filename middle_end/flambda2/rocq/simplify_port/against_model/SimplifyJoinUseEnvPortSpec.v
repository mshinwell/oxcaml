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



(* THE STATEMENT OF THE
   ENVIRONMENT OF A USE ([compute_use_env_with_ids], Join_points.v 441
   to 458 of Simplify's Rocq text; the compiler's join_points.ml 305
   to 315) AT THE MACHINE OF THE TEXT, WITH ITS WHOLE PREMISE AS ONE
   DEFINITION. Proofs: SimplifyJoinUseEnvPortProofs.v.

   IT IS THE LANDED STATEMENT [compute_use_env_with_ids_statement]
   (SimplifyJoinUseEnvSpec.v), STATED AGAIN in the form of the states
   and over codes. The landed one takes, of one reading of no state,
   the groups [environments], [parameters], [definitions],
   [parameter_variables], [denv_texts], [folds], [use_texts] and
   [use_denv_texts], and the premises [use_reads], [params_read],
   [use_inputs_fit] and [use_asks]; it concludes [use_made] of an
   environment of the model that the typing environment of the text
   of the environment answered reads as. THIS ONE CONCLUDES THE SAME
   ([use_made], not changed), of that typing environment READ AT THE
   STATE AFTER.

   ITS ONE PACKAGED PREMISE ([port_use_env_whole_premise]), of the
   inputs of a call and of the state [s] of that call. "ONE PREMISE"
   MEANS THIS PACKAGE, ON THE COMPILER'S SIDE AND THE START; it is not
   every hypothesis of the statement (see below):
   - [port_use_map_runs_function] (SimplifyJoinUseEnvTextsSpec.v):
     THE GUARDED FORM, USED BY THE PROOF, of the claim of text of
     [DE.map_typing_env] at the function that the text gives it
     (asked only from the states with [ok] that hold the inputs,
     and only where the call returns);
   - [port_use_env_premise]: the instance, at the machine of the
     text, at the codes of the declared types and at the declared
     calls, of the one definition over a machine [guse_env_premise]
     (SimplifyJoinUseEnvPremiseSpec.v): the groups, [ok] of the
     state, that it holds the history given, the parameters and the
     use, and the start condition with the nest. SO THE PACKAGE HAS,
     BESIDE THE NAMED GROUPS: the initial [ok]; the held frame; the
     readings of the use, of its environment, of its arguments and
     of the parameters; the model's side of the start (the
     environment fits, the parameters are distinct and not known,
     the arguments may occur in terms, the types fit); and the
     nest.
   BESIDE THE PACKAGE, A SEPARATE HYPOTHESIS OF THE MODEL ALONE: of
   every environment, statics and valuation, the property [good] of
   the conclusion gives [use_good]. It is not of the state.

   WHAT THE CALLER STILL ASKS, AND OF WHOM (the three lists of the
   head of SimplifyJoinUseEnvPremiseSpec.v, in short). BY ITS OWN
   WALK it has [ok], what is held, and the readings of the
   parameters and of the types at the state of the equations.
   THROUGH NAMED PREMISES, WHICH THIS STATEMENT TAKES AND DOES NOT
   PROVE: the owed statement of the definition of the parameters
   ([gdefine_params_gives]; the theorem of that definition gives
   it at the machine of Simplify's Rocq text and the states of
   record: [define_params_gives],
   SimplifyJoinDefineStatesProofs.v; and
   SimplifyJoinUseEnvDefinePortSpec.v has the statement of the
   caller with what the definition takes in the place of this
   premise), the keeping of the typing environment by the replay
   history, the two claims of the parts of a use, the five laws of
   the readings of a text, and the guarded form of the claim of
   text.
   HANDED ON TO ITS OWN CALLER: the groups of the equations and THE
   TWO NESTS OF THE EQUATIONS, which are the innermost level of the
   nest of this statement. THE CONDITIONS THAT THE EQUATIONS ASK OF
   THEIR CALLS ARE NOT DISCHARGED HERE: THEY ARE RELAYED.

   WHAT THE PROOF DOES (SimplifyJoinUseEnvPortProofs.v): it takes the
   run of the text apart into the runs of its calls, all with the one
   fuel of the run; the theorem of the composition over a machine
   ([guse_site_gives_equations_premise]) gives the whole premise of
   the equations at the state at which the text calls them; THE
   THEOREM OF THE EQUATIONS ([equations_names_machine],
   SimplifyJoinEquationsStatementsProofs.v) IS APPLIED THERE; the
   two calls after
   (the kind and the identifier of the use) keep the states, and the
   reading is carried to the state after them.
   THAT THE CALLS KEEP IS NO PREMISE: each is in the list of record.
   The text makes SIX STEPS: five declared calls (the environment of
   the use, the replay history, the definition of the parameters,
   the kind and the identifier of the use) and its call site. The
   call of the types of the arguments is made by the function given
   at the call site, and is no step of the text; its keeping is one
   of the four of [record_use_calls_keep_statement], which the
   theorem of the composition takes. Seven lemmas of keeping in
   all.

   THE SECOND STATEMENT ([use_env_text_statement]): the same, with the
   claim of text itself ([use_map_typing_env_text], ASKED AT EVERY
   FUEL AND FROM EVERY STATE) and the kit's laws of the readings of
   expressions in place of the guarded form. It follows from the
   first.
   THE THIRD ([use_env_keeps_statement]): the function keeps the
   states of record, where it returns from a state that holds its
   inputs. It has no other premise.

   NOT SAID BY ANY OF THE THREE: that the function returns; anything
   of an exception; WHAT the kind and the identifier of the use that
   the function answers are (the third statement says that they are
   held, and no more).

   This file follows no file of the compiler. *)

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
From SimplifyPort.decl Require Alloc_mode Apply_cont_rewrite_id
  Bound_parameter Bound_parameters Continuation_use_kind Downwards_env
  Flambda2_types Flambda_kind Int_ids Name One_continuation_use Or_bottom
  Replay_history Simple Target_system Variable_.
From SimplifyPortAgainstModel Require Export SimplifyJoinUseEnvSpec
  SimplifyJoinEquationsStatementsSpec SimplifyJoinUseEnvPremiseSpec
  SimplifyJoinUseEnvTextsSpec.
Import ListNotations.

(* ======================================================================== *)
(* 1. The instances at the machine of the text                              *)
(* ======================================================================== *)

(* THE PREMISE OF THE CALLER UP TO THE EQUATIONS, AT THE MACHINE OF THE
   TEXT: the instance of [guse_env_premise]
   (SimplifyJoinUseEnvPremiseSpec.v) at the codes of the declared
   types, the readings of each state, the readings of the parameters
   of the folder, the two views, the three readings of a text
   (SimplifyJoinUseEnvTextsSpec.v) and the declared calls. THE READING
   OF A SUBKIND IS OF NO STATE ([subkind_of X]), as the statements of
   the equations take it. *)
Definition port_use_env_premise (St : states)
    (Rs : ocaml_state -> readings) (X : expr_readings)
    (Xs : ocaml_state -> expr_readings) (J : join_readings) {Dv Dn : Type}
    (tv : table_view SimplifyPort.decl.Variable_.t Dv)
    (vr : Dv -> variable -> Prop)
    (tnm : table_view SimplifyPort.decl.Name.t Dn) (nmr : Dn -> name -> Prop)
    (replay : option (SimplifyPort.decl.Replay_history.t * bool))
    (params' : SimplifyPort.decl.Bound_parameters.t)
    (use : SimplifyPort.decl.One_continuation_use.t)
    (tenv_use : Typing_env.t) (args : list simple) (params : list variable)
    (kinds : list (flambda_kind * param_subkind)) (s : ocaml_state) : Prop :=
  guse_env_premise opaque0 El_o0 opaque1 El_o1 port_machine St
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
    SimplifyPort.decl.Variable_.t Dv Dn
    (fun st => port_readings (Rs st)) (port_param_readings J) tv vr tnm nmr
    (subkind_of X) kind_of (port_de_te Xs) (port_u_env Xs) (port_u_tys Xs)
    SimplifyPort.decl.Bound_parameters.to_list
    SimplifyPort.decl.Bound_parameter.name
    SimplifyPort.decl.Bound_parameter.kind
    K.With_subkind.has_useful_subkind_info K.With_subkind.kind
    T.Typing_env.machine_width
    SimplifyPort.decl.Target_system.Machine_width.mk_Sixty_four
    T.unknown_with_subkind T.meet T.bottom T.Typing_env.add_equation
    SimplifyPort.decl.One_continuation_use.env_at_use
    SimplifyPort.decl.One_continuation_use.arg_types
    SimplifyPort.decl.Downwards_env.with_replay_history
    SimplifyPort.decl.Downwards_env.define_parameters replay params' use
    tenv_use args params kinds s.

(* THE FOUR CALLS BEFORE THE EQUATIONS KEEP, at the machine of the
   text: the instance of [guse_calls_keep]. *)
Definition port_use_calls_keep (St : states) : Prop :=
  guse_calls_keep opaque0 El_o0 opaque1 El_o1 port_machine St
    (dcode_of T.t) (dcode_of SimplifyPort.decl.Bound_parameters.t)
    (dcode_of SimplifyPort.decl.Downwards_env.t)
    (dcode_of SimplifyPort.decl.One_continuation_use.t)
    (dcode_of SimplifyPort.decl.Replay_history.t)
    SimplifyPort.decl.One_continuation_use.env_at_use
    SimplifyPort.decl.One_continuation_use.arg_types
    SimplifyPort.decl.Downwards_env.with_replay_history
    SimplifyPort.decl.Downwards_env.define_parameters.

(* AT THE STATES OF RECORD THEY KEEP: each is a call of the list. *)
Definition record_use_calls_keep_statement : Prop :=
  forall starts : run_start -> Prop,
    port_use_calls_keep (record_states starts).

(* THE STATEMENT OF THE COMPOSITION AT THE CALL THAT IS GIVEN THE
   FUNCTION, AT THE MACHINE OF THE TEXT: the instance of
   [guse_site_gives_equations_premise_statement]
   (SimplifyJoinUseEnvPremiseSpec.v), where the call that is given
   the function is [DE.map_typing_env] at the function of the text
   and the equations are [add_equations_on_params]. *)
Definition port_use_site_gives_statement (St : states)
    (Rs : ocaml_state -> readings) (X : expr_readings)
    (Xs : ocaml_state -> expr_readings) (J : join_readings) {Dv Dn : Type}
    (tv : table_view SimplifyPort.decl.Variable_.t Dv)
    (vr : Dv -> variable -> Prop)
    (tnm : table_view SimplifyPort.decl.Name.t Dn) (nmr : Dn -> name -> Prop)
    : Prop :=
  guse_site_gives_equations_premise_statement opaque0 El_o0 opaque1 El_o1
    port_machine St (dcode_of T.Typing_env.t) (dcode_of T.t)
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
    SimplifyPort.decl.Variable_.t Dv Dn
    (fun st => port_readings (Rs st)) (port_param_readings J) tv vr tnm nmr
    (subkind_of X) kind_of (port_de_te Xs) (port_u_env Xs) (port_u_tys Xs)
    SimplifyPort.decl.Bound_parameters.to_list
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
    (fun is_recursive params' use denv =>
       SimplifyPort.decl.Downwards_env.map_typing_env denv
         (Use_env_sites.add_or_meet is_recursive params' use))
    SimplifyPort.Join_points.add_equations_on_params.

(* THE WHOLE PREMISE OF THE STATEMENT OF THE CALLER: the guarded form
   of the claim of text, and the premise up to the equations. *)
Definition port_use_env_whole_premise (St : states)
    (Rs : ocaml_state -> readings) (X : expr_readings)
    (Xs : ocaml_state -> expr_readings) (J : join_readings) {Dv Dn : Type}
    (tv : table_view SimplifyPort.decl.Variable_.t Dv)
    (vr : Dv -> variable -> Prop)
    (tnm : table_view SimplifyPort.decl.Name.t Dn) (nmr : Dn -> name -> Prop)
    (replay : option (SimplifyPort.decl.Replay_history.t * bool))
    (params' : SimplifyPort.decl.Bound_parameters.t)
    (use : SimplifyPort.decl.One_continuation_use.t)
    (tenv_use : Typing_env.t) (args : list simple) (params : list variable)
    (kinds : list (flambda_kind * param_subkind)) (s : ocaml_state) : Prop :=
  port_use_map_runs_function St Xs
  /\ port_use_env_premise St Rs X Xs J tv vr tnm nmr replay params' use
       tenv_use args params kinds s.

(* ======================================================================== *)
(* 2. The statements                                                        *)
(* ======================================================================== *)

(* WHAT THE FUNCTION ANSWERS: the typing environment of the text of
   the environment answered reads, AT THE STATE AFTER, as an
   environment of the model of which [use_made] holds (the landed
   conclusion, SimplifyJoinUseEnvSpec.v). *)
Definition use_env_answer
    (good : Typing_env.t -> static_env -> env -> Prop)
    (Rs : ocaml_state -> readings) (Xs : ocaml_state -> expr_readings)
    (tenv_use : Typing_env.t) (params : list variable)
    (kinds : list (flambda_kind * param_subkind)) (args : list simple)
    (r : tuple3 SimplifyPort.decl.Downwards_env.t
           SimplifyPort.decl.Apply_cont_rewrite_id.t
           SimplifyPort.decl.Continuation_use_kind.t)
    (s' : ocaml_state) : Prop :=
  match r with
  | T3 denv' _ _ =>
    exists tenv' : Typing_env.t,
      env_reads (Rs s') (port_de_te Xs s' denv') tenv'
      /\ use_made good tenv_use params kinds args tenv'
  end.

(* THE STATEMENT OF THE CALLER, AT THE STATES OF RECORD, WITH ITS WHOLE
   PREMISE AS ITS ONE PREMISE. *)
Definition use_env_machine_statement : Prop :=
  forall (starts : run_start -> Prop) (Rs : ocaml_state -> readings)
    (X : expr_readings) (Xs : ocaml_state -> expr_readings)
    (J : join_readings) (Dv Dn : Type)
    (tv : table_view SimplifyPort.decl.Variable_.t Dv)
    (vr : Dv -> variable -> Prop)
    (tnm : table_view SimplifyPort.decl.Name.t Dn) (nmr : Dn -> name -> Prop)
    (good : Typing_env.t -> static_env -> env -> Prop),
    (forall (tenv : Typing_env.t) (statics : static_env) (valuation : env),
       good tenv statics valuation -> use_good tenv statics valuation) ->
    forall (replay : option (SimplifyPort.decl.Replay_history.t * bool))
      (is_recursive : bool)
      (params' : SimplifyPort.decl.Bound_parameters.t)
      (use : SimplifyPort.decl.One_continuation_use.t)
      (tenv_use : Typing_env.t) (args : list simple)
      (params : list variable)
      (kinds : list (flambda_kind * param_subkind)) (n : nat)
      (s : ocaml_state),
      port_use_env_whole_premise (record_states starts) Rs X Xs J tv vr tnm
        nmr replay params' use tenv_use args params kinds s ->
      wp
        (SimplifyPort.Join_points.compute_use_env_with_ids replay
           is_recursive params' use)
        (use_env_answer good Rs Xs tenv_use params kinds args) any_exn n s.

(* THE SAME FROM THE CLAIM OF TEXT ITSELF, which is asked at every fuel
   and from every state, with the kit's laws of the readings of
   expressions. *)
Definition use_env_text_statement : Prop :=
  forall (starts : run_start -> Prop) (Rs : ocaml_state -> readings)
    (X : expr_readings) (Xs : ocaml_state -> expr_readings)
    (Us : ocaml_state -> up_readings) (Ws : ocaml_state -> rewrite_readings)
    (J : join_readings) (Dv Dn : Type)
    (tv : table_view SimplifyPort.decl.Variable_.t Dv)
    (vr : Dv -> variable -> Prop)
    (tnm : table_view SimplifyPort.decl.Name.t Dn) (nmr : Dn -> name -> Prop)
    (good : Typing_env.t -> static_env -> env -> Prop),
    expr_state_laws (record_states starts) Xs Us Ws ->
    use_map_typing_env_text Xs ->
    (forall (tenv : Typing_env.t) (statics : static_env) (valuation : env),
       good tenv statics valuation -> use_good tenv statics valuation) ->
    forall (replay : option (SimplifyPort.decl.Replay_history.t * bool))
      (is_recursive : bool)
      (params' : SimplifyPort.decl.Bound_parameters.t)
      (use : SimplifyPort.decl.One_continuation_use.t)
      (tenv_use : Typing_env.t) (args : list simple)
      (params : list variable)
      (kinds : list (flambda_kind * param_subkind)) (n : nat)
      (s : ocaml_state),
      port_use_env_premise (record_states starts) Rs X Xs J tv vr tnm nmr
        replay params' use tenv_use args params kinds s ->
      wp
        (SimplifyPort.Join_points.compute_use_env_with_ids replay
           is_recursive params' use)
        (use_env_answer good Rs Xs tenv_use params kinds args) any_exn n s.

(* THE FUNCTION KEEPS THE STATES OF RECORD: where it returns from a
   state with [ok] that holds its inputs, the state after has [ok],
   holds what the state before held, comes after it, and holds the
   three parts of the answer. *)
Definition use_env_keeps_statement : Prop :=
  forall (starts : run_start -> Prop)
    (replay : option (SimplifyPort.decl.Replay_history.t * bool))
    (is_recursive : bool) (params' : SimplifyPort.decl.Bound_parameters.t)
    (use : SimplifyPort.decl.One_continuation_use.t),
    if_returns_ok (record_states starts) (replay, params', use)
      (SimplifyPort.Join_points.compute_use_env_with_ids replay is_recursive
         params' use)
      (fun s r s' =>
         ok (record_states starts) s'
         /\ grows (record_states starts) s s'
         /\ stays (record_states starts) s s'
         /\ match r with
            | T3 denv' id kind =>
              held (record_states starts) s' denv'
              /\ held (record_states starts) s' id
              /\ held (record_states starts) s' kind
            end).
