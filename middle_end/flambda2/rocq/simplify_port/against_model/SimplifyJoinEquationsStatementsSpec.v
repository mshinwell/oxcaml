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


(* A DRAFT, ON THE KIT OF CODES, BASE 5: THE TWO STATEMENTS OF THE UNIT
   OF THE EQUATIONS ON THE PARAMETERS OF A CONTINUATION AT A USE, AT
   THE STATES OF RECORD, AND EACH AGAIN WITH ITS WHOLE PREMISE AS ONE
   DEFINITION OVER A MACHINE. Proved in
   SimplifyJoinEquationsStatementsProofs.v (the first, the second
   and the forms with the one premise, in three parts of that
   file). THE EXAMPLE of the unit is
   SimplifyJoinEquationsJointExample.v: the whole premise of each
   statement holds at a toy machine. Nothing there is of the
   compiler, and the statements are not applied there.

   THE LANDED STATEMENTS THAT THIS UNIT STATES AGAIN, under new names;
   they stay as they are:
   - [add_equations_on_params_statement] (SimplifyJoinEquationsSpec.v),
     stated again as [equations_on_params_states_statement] and
     [equations_on_params_machine_statement];
   - [add_equations_on_params_names_statement]
     (SimplifyJoinUseEnvSpec.v), stated again as
     [equations_names_states_statement] and
     [equations_names_machine_statement].
   What they take is stated again too: of the landed group
   [environments] (SimplifyTypingEnvContractsSpec.v) the claims of a
   meet, of the adding of an equation and of the unknown type of a
   subkind; the landed group [parameters]
   (SimplifyJoinContractsSpec.v); the landed premises [loop_asks]
   (SimplifyJoinEquationsSpec.v) and [loop_adds_no_name]
   (SimplifyJoinUseEnvSpec.v), as the two nests. ONE PART OF THOSE
   CLAIMS IS STATED AGAIN AS A PREMISE OF THE FIRST NEST AND AS NO
   CLAIM: that a meet and an equation keep the simples at the normal
   name mode (the fields [meet_terms] and [equation_terms] of
   [environments]).

   WHAT THEY ARE: the statements of the same two names of the sealed
   unit equations-states-4 (on the kit before the codes), with these
   changes.
   - THE START CONDITION is one definition ([equations_start],
     [equations_names_start], SimplifyJoinEquationsStatesSpec.v), and
     its nests are in the form of a call after another: each call
     asked only from the states that follow its anchor, the first
     from those that follow the state of the call of the text.
   - THE GROUPS are taken in the form of the states ([meet_claims],
     [subkind_claims], SimplifyEnvironmentsPortSpec.v;
     [equation_sound_claims], SimplifyTermsCallsPortSpec.v;
     [parameter_claims], SimplifyJoinParametersPortSpec.v). Each is
     its instance of the form over a machine (proved in the files of
     proofs beside those three). The claim of a meet and the claim
     of the unknown type of a subkind are IN THE FORM OF ONE
     WITNESS. THE GROUP OF A MEET HAS TWO FIELDS: of an answer [Ok],
     that it loses no value AND that in the valuation given back no
     name under a [Get_tag] relation of what is read holds an
     immediate; and what an answer [Bottom] says. The two
     other claims of a meet that the group had (the alias on the
     left; what a meet with the type of one constant keeps) are in a
     group apart ([meet_kept_claims]), which no statement of this
     file takes; [fold_meets_states_statement] of
     SimplifyFoldMeetsStatesSpec.v takes it.
     NEITHER THE GROUP OF A MEET NOR THAT OF AN EQUATION SAYS
     ANYTHING OF THE SIMPLES AT THE NORMAL NAME MODE:
     [meet_witness_ok] had that part and has it no more, and
     [equation_sound_claims] is [equation_claims]
     (SimplifyEquationClaimsPortSpec.v) without it. It is asked of
     the calls of the first nest.
   - THE LAWS. ONE LAW OF THE READINGS IS TAKEN, under the kit's
     name: [type_env_follow] (SimplifyStatesSpec.v), of two parts:
     the reading of a type held, and the readings of an environment
     held, are the same at a later state. The proofs use both, to
     carry a reading along the walk, and no other law of the
     readings. THE KIT'S GROUP [state_laws] GIVES IT
     ([laws_give_type_env_follow_statement], proved), so a caller
     that holds the group can use the statements. [view_follows] of
     the view of the variables and of the view of the names: to
     carry what an identifier reads as to a later state. The laws of
     [stays] and that the calls of the walk keep the states are not
     premises: at the states of record they are proved
     ([reached_stays_laws]; each call is in the list).

   THE FORMS WITH THE ONE PREMISE. [port_equations_premise] and
   [port_equations_names_premise] are the instances, at the machine
   of Simplify's Rocq text, of the one definition over a machine
   ([gequations_premise], [gequations_names_premise],
   SimplifyJoinEquationsPremiseSpec.v): the law, the two views, the
   four groups, [ok] of the state of the call, that it holds the
   inputs, and the start condition. In
   [equations_on_params_machine_statement] and
   [equations_names_machine_statement] that instance is the one
   premise: NO PREMISE IS IN A FORM OVER [M]. Each is the statement
   at the states of record, premise by premise
   ([equations_machine_statement_iff_statement],
   [equations_names_machine_statement_iff_statement], proved). THE
   COMPUTATION AND THE CONCLUSION ARE AT THE MACHINE OF THE TEXT:
   these are not statements of every machine, and the Example shows
   the premise at a toy, not a conclusion.

   NO RUN OF A CALL IS ASKED AT EVERY STATE WITHOUT A GUARD.
   - The claims of the groups are asked from the states with [ok]
     that hold the inputs of the call, at every fuel, where the call
     returns.
   - The nests are asked from the states with [ok] that follow an
     anchor and hold the inputs. What they ask of a meet and of an
     equation ("keeps" and "keeps the simples at the normal name
     mode"; in the second nest "no new name") is OF
     EVERY READING of the environment given at the state of the call
     and OF EVERY READING of the answer at the state after: at those
     states, and at no other. The anchor of the meet is the state
     after the unknown type of the subkind was answered; that of the
     equation, the state after the meet, after the bottom type, or
     after the test of the subkind (the head of
     SimplifyJoinEquationsMachineSpec.v).
   - The law of the readings ([type_env_follow]) is of two states of
     which one follows the other, and of a value held at the first.
     THE TWO LAWS OF THE VIEWS ([view_follows]) HAVE NO SUCH GUARD:
     each is of two states of which one follows the other and of
     EVERY entry that the view reads at the first, held or not, at a
     state with [ok] or not. They ask nothing of the run of a call.
   - The start condition is of the state of the call of the text.
   - TWO READINGS ARE OF NO STATE: [X], of which only [subkind_of] is
     used (what a declared kind with a subkind reads as), and [J]
     (the list of the parameters; the variable and the kind with a
     subkind of a parameter). They are functions of values: no call
     is asked through them.
   THE STATEMENTS TAKE NO GROUP IN ITS LANDED FORM, no premise on the
   width of an accumulator (the width is a level of the nest), no
   reading of an accumulator and no claim of text.

   THE PREMISES HERE AGAINST THOSE OF THE SEALED UNIT. The
   groups ask for one witness where those asked of every reading of
   an answer: that the forms of every reading give the forms of one
   witness is proved over a machine
   (SimplifyEnvironmentsMachineProofs.v). The nests ask of fewer
   states: that the premises of the sealed unit give these nests is
   NOT PROVED. THE FIRST NEST ASKS ONE THING THAT THE GROUPS HERE DO
   NOT SAY: of each meet and each equation of the nest, that it
   keeps the simples at the normal name mode, OF EVERY READING. That
   the claims of every reading of a meet (the form before,
   [gmeet_every_claims]) give that premise of a meet at each anchor
   is proved over a machine ([gmeet_all_give_terms_calls],
   SimplifyTermsCallsProofs.v); that the claim of an equation with
   its three parts ([gequation_claims]) gives that premise of an
   equation is proved under two conditions
   ([gequation_claims_give_terms_calls], the same file), and
   without them it is NOT PROVED.

   WHAT A STATEMENT SAYS. From every state of record that holds the
   environment, the parameters and the types given, and at which the
   start condition holds: if the function returns, THERE IS an
   environment of the model that the environment answered reads as,
   AT THE STATE AFTER, to which the equations were added
   ([equations_added], SimplifyJoinEquationsSpec.v); in the second
   statement, one that also knows no name that the environment
   given did not ([no_new_name], SimplifyJoinUseEnvSpec.v). NEITHER
   SAYS that the function returns, nor anything of another reading
   of the environment answered. A STATEMENT FROM STARTS THAT REACH
   NOTHING SAYS NOTHING. What the nests ask of a meet and of an
   equation are premises of EVERY reading; the second nest asks of a
   meet what is KNOWN FALSE OF SOME MEETS (the head of
   SimplifyJoinEquationsStatesSpec.v): where a premise is not met,
   the statement says nothing. THE FIRST NEST ASKS OF EACH MEET AND
   EACH EQUATION OF THE LOOP THAT IT KEEPS THE SIMPLES AT THE NORMAL
   NAME MODE, which README.md records as not holding of an equation
   and of a meet after the current unit changes (the section
   "Claims that do not hold of the compiler"; the head of
   SimplifyJoinEquationsStatesSpec.v). NOTHING SHOWS IT OF THE
   CALLS OF THE LOOP IN A RUN OF THE COMPILER. Tested: by a count
   on runs, which found no call against it where it asked it and
   which is not the premise: the head of
   SimplifyJoinEquationsMachineSpec.v, at the words WHAT A COUNT ON
   RUNS FOUND AT THE CALLS OF THE LOOP, has the counts and what
   they do not show. OF THE SECOND NEST THE SAME ITEM HAS A SECOND
   COUNT: under the reading of that count a name is added at some
   calls of the equations, and by the compiler's own membership at
   no call.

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
Require SimplifyPort.Join_points.
From SimplifyPort.decl Require Alloc_mode Bound_parameter Bound_parameters
  Flambda2_types Flambda_kind Int_ids Name Or_bottom Simple Target_system
  Variable_.
From SimplifyPortAgainstModel Require Export SimplifyJoinEquationsSpec
  SimplifyStatesSpec SimplifyReachedSpec SimplifyDeclCallsSpec
  SimplifyTextValuesSpec SimplifyTextCallsSpec SimplifyStateLawsSpec
  SimplifyStateLawsMachineSpec SimplifyJoinEquationsStatesSpec.
Import ListNotations.

(* THE KIT'S GROUP OF THE LAWS GIVES THE ONE LAW THAT THE TWO STATEMENTS
   TAKE: two of the five parts of its field [follows]. So a caller
   that holds [state_laws] can use them. *)
Definition laws_give_type_env_follow_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings)
    (tc : table_view SimplifyPort.decl.Simple.t
            SimplifyPort.decl.Int_ids.Const.Descr.t)
    (cr : SimplifyPort.decl.Int_ids.Const.Descr.t -> FlambdaModel.const ->
          Prop)
    (N : Type) (tn : table_view SimplifyPort.decl.Simple.t N)
    (nr : N -> FlambdaModel.variable -> Prop)
    (alias_of : SimplifyPort.decl.Flambda_kind.t ->
                SimplifyPort.decl.Simple.t ->
                M SimplifyPort.decl.Flambda2_types.t),
    state_laws St Rs tc cr tn nr alias_of -> type_env_follow St Rs.

(* THE FIRST STATEMENT: the equations are added. *)
Definition equations_on_params_states_statement : Prop :=
  forall (starts : run_start -> Prop) (Rs : ocaml_state -> readings)
    (X : expr_readings) (J : join_readings) (Dv Dn : Type)
    (tv : table_view SimplifyPort.decl.Variable_.t Dv)
    (vr : Dv -> variable -> Prop)
    (tnm : table_view SimplifyPort.decl.Name.t Dn) (nmr : Dn -> name -> Prop),
    type_env_follow (record_states starts) Rs ->
    view_follows (record_states starts) tv ->
    view_follows (record_states starts) tnm ->
    meet_claims (record_states starts) Rs ->
    equation_sound_claims (record_states starts) Rs tnm nmr ->
    subkind_claims (record_states starts) Rs (subkind_of X) ->
    parameter_claims (record_states starts) Rs X J tv vr tnm nmr ->
    forall (te : T.Typing_env.t) (is_recursive : bool)
      (params' : SimplifyPort.decl.Bound_parameters.t) (tys : list T.t)
      (tenv : Typing_env.t) (params : list variable)
      (kinds : list (flambda_kind * param_subkind)) (args : list simple),
      if_returns_okp (record_states starts)
        (equations_start (record_states starts) Rs X J tv vr te params' tys
           tenv params kinds args)
        (te, params', tys)
        (SimplifyPort.Join_points.add_equations_on_params te is_recursive
           params' tys)
        (fun _ te' s' =>
           exists tenv' : Typing_env.t,
             env_reads (Rs s') te' tenv'
             /\ equations_added tenv params kinds args tenv').

(* THE SECOND STATEMENT: and no name is added. *)
Definition equations_names_states_statement : Prop :=
  forall (starts : run_start -> Prop) (Rs : ocaml_state -> readings)
    (X : expr_readings) (J : join_readings) (Dv Dn : Type)
    (tv : table_view SimplifyPort.decl.Variable_.t Dv)
    (vr : Dv -> variable -> Prop)
    (tnm : table_view SimplifyPort.decl.Name.t Dn) (nmr : Dn -> name -> Prop),
    type_env_follow (record_states starts) Rs ->
    view_follows (record_states starts) tv ->
    view_follows (record_states starts) tnm ->
    meet_claims (record_states starts) Rs ->
    equation_sound_claims (record_states starts) Rs tnm nmr ->
    subkind_claims (record_states starts) Rs (subkind_of X) ->
    parameter_claims (record_states starts) Rs X J tv vr tnm nmr ->
    forall (te : T.Typing_env.t) (is_recursive : bool)
      (params' : SimplifyPort.decl.Bound_parameters.t) (tys : list T.t)
      (tenv : Typing_env.t) (params : list variable)
      (kinds : list (flambda_kind * param_subkind)) (args : list simple),
      if_returns_okp (record_states starts)
        (equations_names_start (record_states starts) Rs X J tv vr te
           params' tys tenv params kinds args)
        (te, params', tys)
        (SimplifyPort.Join_points.add_equations_on_params te is_recursive
           params' tys)
        (fun _ te' s' =>
           exists tenv' : Typing_env.t,
             env_reads (Rs s') te' tenv'
             /\ equations_added tenv params kinds args tenv'
             /\ no_new_name tenv tenv').

(* ======================================================================== *)
(* The statements with the whole premise over a machine                     *)
(* ======================================================================== *)

(* WHAT BOTH STATEMENTS TAKE OF THE LAWS AND OF THE CLAIMS, AT THE
   MACHINE OF THE TEXT: the instance of [gequations_groups]
   (SimplifyJoinEquationsPremiseSpec.v) at the codes of the declared
   types, the readings of each state, the readings of the parameters
   of the folder, the two views and the declared calls. *)
Definition port_equations_groups (St : states)
    (Rs : ocaml_state -> readings) (X : expr_readings) (J : join_readings)
    {Dv Dn : Type} (tv : table_view SimplifyPort.decl.Variable_.t Dv)
    (vr : Dv -> variable -> Prop)
    (tnm : table_view SimplifyPort.decl.Name.t Dn) (nmr : Dn -> name -> Prop)
    : Prop :=
  gequations_groups opaque0 El_o0 opaque1 El_o1 port_machine St
    (dcode_of T.Typing_env.t) (dcode_of T.t)
    (dcode_of SimplifyPort.decl.Bound_parameters.t)
    (dcode_of SimplifyPort.decl.Bound_parameter.t)
    (dcode_of SimplifyPort.decl.Name.t) (dcode_of K.With_subkind.t)
    (dcode_of K.t)
    (dcode_of SimplifyPort.decl.Target_system.Machine_width.t)
    (dcode_of SimplifyPort.decl.Alloc_mode.For_types.t)
    (dcode_of SimplifyPort.decl.Downwards_acc.t)
    (dcode_of SimplifyPort.decl.Simple.t)
    (dcode_of SimplifyPort.decl.Bound_var.t) SimplifyPort.decl.Variable_.t Dv
    Dn
    (fun st => port_readings (Rs st)) (port_param_readings J) tv vr tnm nmr
    (subkind_of X) kind_of SimplifyPort.decl.Bound_parameters.to_list
    SimplifyPort.decl.Bound_parameter.name
    SimplifyPort.decl.Bound_parameter.kind K.With_subkind.kind
    SimplifyPort.decl.Target_system.Machine_width.mk_Sixty_four
    T.unknown_with_subkind T.meet T.bottom T.Typing_env.add_equation.

(* THE INSTANCE IS WHAT THE STATEMENTS AT THE STATES OF RECORD TAKE,
   premise by premise. *)
Definition port_equations_groups_iff_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings) (X : expr_readings)
    (J : join_readings) (Dv Dn : Type)
    (tv : table_view SimplifyPort.decl.Variable_.t Dv)
    (vr : Dv -> variable -> Prop)
    (tnm : table_view SimplifyPort.decl.Name.t Dn) (nmr : Dn -> name -> Prop),
    port_equations_groups St Rs X J tv vr tnm nmr
    <-> type_env_follow St Rs /\ view_follows St tv
        /\ view_follows St tnm /\ meet_claims St Rs
        /\ equation_sound_claims St Rs tnm nmr
        /\ subkind_claims St Rs (subkind_of X)
        /\ parameter_claims St Rs X J tv vr tnm nmr.

(* THE WHOLE PREMISE OF THE FIRST STATEMENT AT THE MACHINE OF THE TEXT:
   the instance of the one definition over a machine
   ([gequations_premise], SimplifyJoinEquationsPremiseSpec.v) at the
   codes of the declared types, the readings of each state, the
   readings of the parameters of the folder, the two views and the
   declared calls. *)
Definition port_equations_premise (St : states)
    (Rs : ocaml_state -> readings) (X : expr_readings) (J : join_readings)
    {Dv Dn : Type} (tv : table_view SimplifyPort.decl.Variable_.t Dv)
    (vr : Dv -> variable -> Prop)
    (tnm : table_view SimplifyPort.decl.Name.t Dn) (nmr : Dn -> name -> Prop)
    (te : T.Typing_env.t) (params' : SimplifyPort.decl.Bound_parameters.t)
    (tys : list T.t) (tenv : Typing_env.t) (params : list variable)
    (kinds : list (flambda_kind * param_subkind)) (args : list simple)
    (s : ocaml_state) : Prop :=
  gequations_premise opaque0 El_o0 opaque1 El_o1 port_machine St
    (dcode_of T.Typing_env.t) (dcode_of T.t)
    (dcode_of SimplifyPort.decl.Bound_parameters.t)
    (dcode_of SimplifyPort.decl.Bound_parameter.t)
    (dcode_of SimplifyPort.decl.Name.t) (dcode_of K.With_subkind.t)
    (dcode_of K.t)
    (dcode_of SimplifyPort.decl.Target_system.Machine_width.t)
    (dcode_of SimplifyPort.decl.Alloc_mode.For_types.t)
    (dcode_of SimplifyPort.decl.Downwards_acc.t)
    (dcode_of SimplifyPort.decl.Simple.t)
    (dcode_of SimplifyPort.decl.Bound_var.t) SimplifyPort.decl.Variable_.t Dv
    Dn
    (fun st => port_readings (Rs st)) (port_param_readings J) tv vr tnm nmr
    (subkind_of X) kind_of SimplifyPort.decl.Bound_parameters.to_list
    SimplifyPort.decl.Bound_parameter.name
    SimplifyPort.decl.Bound_parameter.kind
    K.With_subkind.has_useful_subkind_info K.With_subkind.kind
    T.Typing_env.machine_width
    SimplifyPort.decl.Target_system.Machine_width.mk_Sixty_four
    T.unknown_with_subkind T.meet T.bottom T.Typing_env.add_equation te
    params' tys tenv params kinds args s.

(* THE WHOLE PREMISE OF THE SECOND STATEMENT AT THE MACHINE OF THE
   TEXT: the instance of [gequations_names_premise]. *)
Definition port_equations_names_premise (St : states)
    (Rs : ocaml_state -> readings) (X : expr_readings) (J : join_readings)
    {Dv Dn : Type} (tv : table_view SimplifyPort.decl.Variable_.t Dv)
    (vr : Dv -> variable -> Prop)
    (tnm : table_view SimplifyPort.decl.Name.t Dn) (nmr : Dn -> name -> Prop)
    (te : T.Typing_env.t) (params' : SimplifyPort.decl.Bound_parameters.t)
    (tys : list T.t) (tenv : Typing_env.t) (params : list variable)
    (kinds : list (flambda_kind * param_subkind)) (args : list simple)
    (s : ocaml_state) : Prop :=
  gequations_names_premise opaque0 El_o0 opaque1 El_o1 port_machine St
    (dcode_of T.Typing_env.t) (dcode_of T.t)
    (dcode_of SimplifyPort.decl.Bound_parameters.t)
    (dcode_of SimplifyPort.decl.Bound_parameter.t)
    (dcode_of SimplifyPort.decl.Name.t) (dcode_of K.With_subkind.t)
    (dcode_of K.t)
    (dcode_of SimplifyPort.decl.Target_system.Machine_width.t)
    (dcode_of SimplifyPort.decl.Alloc_mode.For_types.t)
    (dcode_of SimplifyPort.decl.Downwards_acc.t)
    (dcode_of SimplifyPort.decl.Simple.t)
    (dcode_of SimplifyPort.decl.Bound_var.t) SimplifyPort.decl.Variable_.t Dv
    Dn
    (fun st => port_readings (Rs st)) (port_param_readings J) tv vr tnm nmr
    (subkind_of X) kind_of SimplifyPort.decl.Bound_parameters.to_list
    SimplifyPort.decl.Bound_parameter.name
    SimplifyPort.decl.Bound_parameter.kind
    K.With_subkind.has_useful_subkind_info K.With_subkind.kind
    T.Typing_env.machine_width
    SimplifyPort.decl.Target_system.Machine_width.mk_Sixty_four
    T.unknown_with_subkind T.meet T.bottom T.Typing_env.add_equation te
    params' tys tenv params kinds args s.

(* THE FIRST STATEMENT WITH THAT DEFINITION AS ITS ONE PREMISE: no
   premise of it is in a form over [M]. *)
Definition equations_on_params_machine_statement : Prop :=
  forall (starts : run_start -> Prop) (Rs : ocaml_state -> readings)
    (X : expr_readings) (J : join_readings) (Dv Dn : Type)
    (tv : table_view SimplifyPort.decl.Variable_.t Dv)
    (vr : Dv -> variable -> Prop)
    (tnm : table_view SimplifyPort.decl.Name.t Dn) (nmr : Dn -> name -> Prop)
    (te : T.Typing_env.t) (is_recursive : bool)
    (params' : SimplifyPort.decl.Bound_parameters.t) (tys : list T.t)
    (tenv : Typing_env.t) (params : list variable)
    (kinds : list (flambda_kind * param_subkind)) (args : list simple)
    (n : nat) (s : ocaml_state),
    port_equations_premise (record_states starts) Rs X J tv vr tnm nmr te
      params' tys tenv params kinds args s ->
    wp
      (SimplifyPort.Join_points.add_equations_on_params te is_recursive
         params' tys)
      (fun te' s' =>
         exists tenv' : Typing_env.t,
           env_reads (Rs s') te' tenv'
           /\ equations_added tenv params kinds args tenv')
      any_exn n s.

(* The two forms of the first statement are one. *)
Definition equations_machine_statement_iff_statement : Prop :=
  equations_on_params_machine_statement
  <-> equations_on_params_states_statement.

(* THE SECOND STATEMENT WITH ITS WHOLE PREMISE AS ITS ONE PREMISE. *)
Definition equations_names_machine_statement : Prop :=
  forall (starts : run_start -> Prop) (Rs : ocaml_state -> readings)
    (X : expr_readings) (J : join_readings) (Dv Dn : Type)
    (tv : table_view SimplifyPort.decl.Variable_.t Dv)
    (vr : Dv -> variable -> Prop)
    (tnm : table_view SimplifyPort.decl.Name.t Dn) (nmr : Dn -> name -> Prop)
    (te : T.Typing_env.t) (is_recursive : bool)
    (params' : SimplifyPort.decl.Bound_parameters.t) (tys : list T.t)
    (tenv : Typing_env.t) (params : list variable)
    (kinds : list (flambda_kind * param_subkind)) (args : list simple)
    (n : nat) (s : ocaml_state),
    port_equations_names_premise (record_states starts) Rs X J tv vr tnm nmr
      te params' tys tenv params kinds args s ->
    wp
      (SimplifyPort.Join_points.add_equations_on_params te is_recursive
         params' tys)
      (fun te' s' =>
         exists tenv' : Typing_env.t,
           env_reads (Rs s') te' tenv'
           /\ equations_added tenv params kinds args tenv'
           /\ no_new_name tenv tenv')
      any_exn n s.

(* The two forms of the second statement are one. *)
Definition equations_names_machine_statement_iff_statement : Prop :=
  equations_names_machine_statement <-> equations_names_states_statement.
