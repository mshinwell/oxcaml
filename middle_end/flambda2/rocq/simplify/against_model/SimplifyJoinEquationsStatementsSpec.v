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


(* The statements here, proved in SimplifyJoinEquationsStatementsProofs.v,
   are about [add_equations_on_params] (Join_points.v), which adds to a
   typing environment the equations on the parameters of a continuation at
   a use. README.md explains the terms reading, contract, held, states of
   record and nest of premises on calls, and which join and meet are meant.

   [equations_on_params_states_statement] and
   [equations_names_states_statement] are forms, at the states of record, of
   [add_equations_on_params_statement] (SimplifyJoinEquationsSpec.v) and
   [add_equations_on_params_names_statement] (SimplifyJoinUseEnvSpec.v).
   From every state of record that holds the inputs and satisfies the start
   condition, if the function returns an environment, that environment has
   at the state after a reading [tenv'] such that [equations_added] holds
   of [tenv], the reading of the given environment, and [tenv']; in the
   second statement [tenv'] also knows no name that [tenv] does not know
   ([no_new_name]).

   The start condition of the first statement, [equations_start]
   (SimplifyJoinEquationsStatesSpec.v), asks readings of the inputs at the
   call, [equations_inputs_fit] and the nest [loop_asks_calls]; that of the
   second, [equations_names_start], also asks [loop_adds_no_name_calls].
   Both statements also assume [type_env_follow], [view_follows] of both
   views, and the groups of contracts [meet_claims], [subkind_claims],
   [equation_sound_claims] and [parameter_claims]. The two statements at
   the machine of the text take all these premises as one definition. *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec FlambdaValueSpec FlambdaSemanticsSpec FlambdaClosuresSpec
  FlambdaSubkindSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaBindingTime FlambdaTypingEnv
  FlambdaTypingEnvSpec FlambdaMeetSpec FlambdaMeetKeepsSpec.
From Simplify Require Import Port_monad Kit_laws.
Require Simplify.Join_points.
From Simplify.decl Require Alloc_mode Bound_parameter Bound_parameters
  Flambda2_types Flambda_kind Int_ids Name Or_bottom Simple Target_system
  Variable_.
From SimplifyAgainstModel Require Export SimplifyJoinEquationsSpec
  SimplifyStatesSpec SimplifyReachedSpec SimplifyDeclCallsSpec
  SimplifyTextValuesSpec SimplifyTextCallsSpec SimplifyStateLawsSpec
  SimplifyStateLawsMachineSpec SimplifyJoinEquationsStatesSpec.
Import ListNotations.

(* [type_env_follow], the law of the readings that the statements below
   assume, is two of the five parts of the field [follows] of
   [state_laws]. So a caller that has [state_laws] can use them. *)
Definition laws_give_type_env_follow_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings)
    (tc : table_view Simplify.decl.Simple.t
            Simplify.decl.Int_ids.Const.Descr.t)
    (cr : Simplify.decl.Int_ids.Const.Descr.t -> FlambdaIdentifiers.const ->
          Prop)
    (N : Type) (tn : table_view Simplify.decl.Simple.t N)
    (nr : N -> FlambdaIdentifiers.variable -> Prop)
    (alias_of : Simplify.decl.Flambda_kind.t ->
                Simplify.decl.Simple.t ->
                M Simplify.decl.Flambda2_types.t),
    state_laws St Rs tc cr tn nr alias_of -> type_env_follow St Rs.

(* The first statement: the equations are added. *)
Definition equations_on_params_states_statement : Prop :=
  forall (starts : run_start -> Prop) (Rs : ocaml_state -> readings)
    (X : expr_readings) (J : join_readings) (Dv Dn : Type)
    (tv : table_view Simplify.decl.Variable_.t Dv)
    (vr : Dv -> variable -> Prop)
    (tnm : table_view Simplify.decl.Name.t Dn) (nmr : Dn -> name -> Prop),
    type_env_follow (record_states starts) Rs ->
    view_follows (record_states starts) tv ->
    view_follows (record_states starts) tnm ->
    meet_claims (record_states starts) Rs ->
    equation_sound_claims (record_states starts) Rs tnm nmr ->
    subkind_claims (record_states starts) Rs (subkind_of X) ->
    parameter_claims (record_states starts) Rs X J tv vr tnm nmr ->
    forall (te : T.Typing_env.t) (is_recursive : bool)
      (params' : Simplify.decl.Bound_parameters.t) (tys : list T.t)
      (tenv : Typing_env.t) (params : list variable)
      (kinds : list (flambda_kind * param_subkind)) (args : list simple),
      if_returns_okp (record_states starts)
        (equations_start (record_states starts) Rs X J tv vr te params' tys
           tenv params kinds args)
        (te, params', tys)
        (Simplify.Join_points.add_equations_on_params te is_recursive
           params' tys)
        (fun _ te' s' =>
           exists tenv' : Typing_env.t,
             env_reads (Rs s') te' tenv'
             /\ equations_added tenv params kinds args tenv').

(* The second statement: as the first, and no name becomes known. *)
Definition equations_names_states_statement : Prop :=
  forall (starts : run_start -> Prop) (Rs : ocaml_state -> readings)
    (X : expr_readings) (J : join_readings) (Dv Dn : Type)
    (tv : table_view Simplify.decl.Variable_.t Dv)
    (vr : Dv -> variable -> Prop)
    (tnm : table_view Simplify.decl.Name.t Dn) (nmr : Dn -> name -> Prop),
    type_env_follow (record_states starts) Rs ->
    view_follows (record_states starts) tv ->
    view_follows (record_states starts) tnm ->
    meet_claims (record_states starts) Rs ->
    equation_sound_claims (record_states starts) Rs tnm nmr ->
    subkind_claims (record_states starts) Rs (subkind_of X) ->
    parameter_claims (record_states starts) Rs X J tv vr tnm nmr ->
    forall (te : T.Typing_env.t) (is_recursive : bool)
      (params' : Simplify.decl.Bound_parameters.t) (tys : list T.t)
      (tenv : Typing_env.t) (params : list variable)
      (kinds : list (flambda_kind * param_subkind)) (args : list simple),
      if_returns_okp (record_states starts)
        (equations_names_start (record_states starts) Rs X J tv vr te
           params' tys tenv params kinds args)
        (te, params', tys)
        (Simplify.Join_points.add_equations_on_params te is_recursive
           params' tys)
        (fun _ te' s' =>
           exists tenv' : Typing_env.t,
             env_reads (Rs s') te' tenv'
             /\ equations_added tenv params kinds args tenv'
             /\ no_new_name tenv tenv').

(* ======================================================================== *)
(* The statements with the whole premise over a machine                     *)
(* ======================================================================== *)

(* The instance of [gequations_groups] (SimplifyJoinEquationsPremiseSpec.v)
   at the machine of the text: what both statements assume of the laws and
   the contracts. *)
Definition port_equations_groups (St : states)
    (Rs : ocaml_state -> readings) (X : expr_readings) (J : join_readings)
    {Dv Dn : Type} (tv : table_view Simplify.decl.Variable_.t Dv)
    (vr : Dv -> variable -> Prop)
    (tnm : table_view Simplify.decl.Name.t Dn) (nmr : Dn -> name -> Prop)
    : Prop :=
  gequations_groups opaque0 El_o0 opaque1 El_o1 port_machine St
    (dcode_of T.Typing_env.t) (dcode_of T.t)
    (dcode_of Simplify.decl.Bound_parameters.t)
    (dcode_of Simplify.decl.Bound_parameter.t)
    (dcode_of Simplify.decl.Name.t) (dcode_of K.With_subkind.t)
    (dcode_of K.t)
    (dcode_of Simplify.decl.Target_system.Machine_width.t)
    (dcode_of Simplify.decl.Alloc_mode.For_types.t)
    (dcode_of Simplify.decl.Downwards_acc.t)
    (dcode_of Simplify.decl.Simple.t)
    (dcode_of Simplify.decl.Bound_var.t) Simplify.decl.Variable_.t Dv
    Dn
    (fun st => port_readings (Rs st)) (port_param_readings J) tv vr tnm nmr
    (subkind_of X) kind_of Simplify.decl.Bound_parameters.to_list
    Simplify.decl.Bound_parameter.name
    Simplify.decl.Bound_parameter.kind K.With_subkind.kind
    Simplify.decl.Target_system.Machine_width.mk_Sixty_four
    T.unknown_with_subkind T.meet T.bottom T.Typing_env.add_equation.

(* [port_equations_groups] is equivalent to the laws and the groups of
   contracts that the first two statements take. *)
Definition port_equations_groups_iff_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings) (X : expr_readings)
    (J : join_readings) (Dv Dn : Type)
    (tv : table_view Simplify.decl.Variable_.t Dv)
    (vr : Dv -> variable -> Prop)
    (tnm : table_view Simplify.decl.Name.t Dn) (nmr : Dn -> name -> Prop),
    port_equations_groups St Rs X J tv vr tnm nmr
    <-> type_env_follow St Rs /\ view_follows St tv
        /\ view_follows St tnm /\ meet_claims St Rs
        /\ equation_sound_claims St Rs tnm nmr
        /\ subkind_claims St Rs (subkind_of X)
        /\ parameter_claims St Rs X J tv vr tnm nmr.

(* The instance of [gequations_premise] (SimplifyJoinEquationsPremiseSpec.v)
   at the machine of the text: the laws and the groups, [ok] of the state
   [s] of the call, that [s] holds the inputs, and the start condition. *)
Definition port_equations_premise (St : states)
    (Rs : ocaml_state -> readings) (X : expr_readings) (J : join_readings)
    {Dv Dn : Type} (tv : table_view Simplify.decl.Variable_.t Dv)
    (vr : Dv -> variable -> Prop)
    (tnm : table_view Simplify.decl.Name.t Dn) (nmr : Dn -> name -> Prop)
    (te : T.Typing_env.t) (params' : Simplify.decl.Bound_parameters.t)
    (tys : list T.t) (tenv : Typing_env.t) (params : list variable)
    (kinds : list (flambda_kind * param_subkind)) (args : list simple)
    (s : ocaml_state) : Prop :=
  gequations_premise opaque0 El_o0 opaque1 El_o1 port_machine St
    (dcode_of T.Typing_env.t) (dcode_of T.t)
    (dcode_of Simplify.decl.Bound_parameters.t)
    (dcode_of Simplify.decl.Bound_parameter.t)
    (dcode_of Simplify.decl.Name.t) (dcode_of K.With_subkind.t)
    (dcode_of K.t)
    (dcode_of Simplify.decl.Target_system.Machine_width.t)
    (dcode_of Simplify.decl.Alloc_mode.For_types.t)
    (dcode_of Simplify.decl.Downwards_acc.t)
    (dcode_of Simplify.decl.Simple.t)
    (dcode_of Simplify.decl.Bound_var.t) Simplify.decl.Variable_.t Dv
    Dn
    (fun st => port_readings (Rs st)) (port_param_readings J) tv vr tnm nmr
    (subkind_of X) kind_of Simplify.decl.Bound_parameters.to_list
    Simplify.decl.Bound_parameter.name
    Simplify.decl.Bound_parameter.kind
    K.With_subkind.has_useful_subkind_info K.With_subkind.kind
    T.Typing_env.machine_width
    Simplify.decl.Target_system.Machine_width.mk_Sixty_four
    T.unknown_with_subkind T.meet T.bottom T.Typing_env.add_equation te
    params' tys tenv params kinds args s.

(* The same for the second statement: the instance of
   [gequations_names_premise]. *)
Definition port_equations_names_premise (St : states)
    (Rs : ocaml_state -> readings) (X : expr_readings) (J : join_readings)
    {Dv Dn : Type} (tv : table_view Simplify.decl.Variable_.t Dv)
    (vr : Dv -> variable -> Prop)
    (tnm : table_view Simplify.decl.Name.t Dn) (nmr : Dn -> name -> Prop)
    (te : T.Typing_env.t) (params' : Simplify.decl.Bound_parameters.t)
    (tys : list T.t) (tenv : Typing_env.t) (params : list variable)
    (kinds : list (flambda_kind * param_subkind)) (args : list simple)
    (s : ocaml_state) : Prop :=
  gequations_names_premise opaque0 El_o0 opaque1 El_o1 port_machine St
    (dcode_of T.Typing_env.t) (dcode_of T.t)
    (dcode_of Simplify.decl.Bound_parameters.t)
    (dcode_of Simplify.decl.Bound_parameter.t)
    (dcode_of Simplify.decl.Name.t) (dcode_of K.With_subkind.t)
    (dcode_of K.t)
    (dcode_of Simplify.decl.Target_system.Machine_width.t)
    (dcode_of Simplify.decl.Alloc_mode.For_types.t)
    (dcode_of Simplify.decl.Downwards_acc.t)
    (dcode_of Simplify.decl.Simple.t)
    (dcode_of Simplify.decl.Bound_var.t) Simplify.decl.Variable_.t Dv
    Dn
    (fun st => port_readings (Rs st)) (port_param_readings J) tv vr tnm nmr
    (subkind_of X) kind_of Simplify.decl.Bound_parameters.to_list
    Simplify.decl.Bound_parameter.name
    Simplify.decl.Bound_parameter.kind
    K.With_subkind.has_useful_subkind_info K.With_subkind.kind
    T.Typing_env.machine_width
    Simplify.decl.Target_system.Machine_width.mk_Sixty_four
    T.unknown_with_subkind T.meet T.bottom T.Typing_env.add_equation te
    params' tys tenv params kinds args s.

(* The first statement, with [port_equations_premise] as its one
   premise. *)
Definition equations_on_params_machine_statement : Prop :=
  forall (starts : run_start -> Prop) (Rs : ocaml_state -> readings)
    (X : expr_readings) (J : join_readings) (Dv Dn : Type)
    (tv : table_view Simplify.decl.Variable_.t Dv)
    (vr : Dv -> variable -> Prop)
    (tnm : table_view Simplify.decl.Name.t Dn) (nmr : Dn -> name -> Prop)
    (te : T.Typing_env.t) (is_recursive : bool)
    (params' : Simplify.decl.Bound_parameters.t) (tys : list T.t)
    (tenv : Typing_env.t) (params : list variable)
    (kinds : list (flambda_kind * param_subkind)) (args : list simple)
    (n : nat) (s : ocaml_state),
    port_equations_premise (record_states starts) Rs X J tv vr tnm nmr te
      params' tys tenv params kinds args s ->
    wp
      (Simplify.Join_points.add_equations_on_params te is_recursive
         params' tys)
      (fun te' s' =>
         exists tenv' : Typing_env.t,
           env_reads (Rs s') te' tenv'
           /\ equations_added tenv params kinds args tenv')
      any_exn n s.

(* The two forms of the first statement are equivalent. *)
Definition equations_machine_statement_iff_statement : Prop :=
  equations_on_params_machine_statement
  <-> equations_on_params_states_statement.

(* The second statement, with [port_equations_names_premise] as its one
   premise. *)
Definition equations_names_machine_statement : Prop :=
  forall (starts : run_start -> Prop) (Rs : ocaml_state -> readings)
    (X : expr_readings) (J : join_readings) (Dv Dn : Type)
    (tv : table_view Simplify.decl.Variable_.t Dv)
    (vr : Dv -> variable -> Prop)
    (tnm : table_view Simplify.decl.Name.t Dn) (nmr : Dn -> name -> Prop)
    (te : T.Typing_env.t) (is_recursive : bool)
    (params' : Simplify.decl.Bound_parameters.t) (tys : list T.t)
    (tenv : Typing_env.t) (params : list variable)
    (kinds : list (flambda_kind * param_subkind)) (args : list simple)
    (n : nat) (s : ocaml_state),
    port_equations_names_premise (record_states starts) Rs X J tv vr tnm nmr
      te params' tys tenv params kinds args s ->
    wp
      (Simplify.Join_points.add_equations_on_params te is_recursive
         params' tys)
      (fun te' s' =>
         exists tenv' : Typing_env.t,
           env_reads (Rs s') te' tenv'
           /\ equations_added tenv params kinds args tenv'
           /\ no_new_name tenv tenv')
      any_exn n s.

(* The two forms of the second statement are equivalent. *)
Definition equations_names_machine_statement_iff_statement : Prop :=
  equations_names_machine_statement <-> equations_names_states_statement.
