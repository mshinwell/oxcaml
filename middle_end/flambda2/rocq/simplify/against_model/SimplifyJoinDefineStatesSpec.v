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

(* CR mshinwell: [define_step] writes out the function that the text of
   [DE.define_parameters] gives to its fold. (PROVENANCE.md has the
   row.) This file has the MIT header of an original file: are more
   credits owed? *)



(* The theorems here, proved in SimplifyJoinDefineStatesProofs.v, are about the
   declared [DE.define_parameters], which defines the parameters of a
   continuation in a downwards environment, for either value of its flag
   [extra]. Its Rocq text (env/Downwards_env.v, following
   simplify/env/downwards_env.ml 479 to 486) folds a function over the
   parameters; [define_step] is that function of the text, written here.
   README.md explains the common terms.

   [define_params_machine_statement] starts from a state [s] of record that
   holds the environment [denv] and the parameters. There the typing
   environment in [port_de_text Xs s denv], the record of the text of [denv],
   has [tenv] as a reading, and the parameters have the readings [params] and
   [kinds]. If the function returns, the typing environment of the text of its
   answer has, at the state after, a reading [tenv'] in which the parameters
   are defined ([params_defined], SimplifyJoinDefineSpec.v). The theorem
   assumes [port_define_premise]: laws of the states and groups of contracts on
   the calls of the text, including [define_text_claims], whose fields are
   unproved claims. It also assumes the conditions above on [s],
   [typing_env_fits] of [tenv], and distinct parameters not bound by [tenv].

   [define_params_gives_statement] gives the same for the flag false, in the
   form [gdefine_params_gives] (SimplifyJoinUseEnvPremiseSpec.v) that the
   environment of a use takes as a premise. [define_text_gives_statement]
   derives the two claims of text from [expr_state_laws] and claims asked at
   every fuel and state. *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec FlambdaValueSpec FlambdaSemanticsSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaBindingTime FlambdaTypingEnv
  FlambdaTypingEnvSpec FlambdaMeetSpec FlambdaMeetKeepsSpec.
From Simplify Require Import Port_monad Kit_laws.
Require Simplify.env.Downwards_env.
From Simplify.decl Require Bound_name Bound_parameter Bound_parameters
  Bound_var Downwards_acc Downwards_env Flambda2_types Flambda_debug_uid
  Flambda_kind List Name Name_mode Simple Variable_.
From SimplifyAgainstModel Require Import SimplifyContractsSpec
  SimplifyExprContractsSpec SimplifyExprUpReadingsSpec
  SimplifyExprRewriteReadingsSpec SimplifyExprStateLawsSpec.
From SimplifyAgainstModel Require Export SimplifyJoinDefineSpec
  SimplifyExprReadingsSpec SimplifyMachineSpec SimplifyCodesSpec
  SimplifyCodesDecl SimplifyStatesSpec SimplifyStateLawsMachineSpec
  SimplifyReachedSpec SimplifyTextCallsSpec SimplifyJoinParametersPortSpec
  SimplifyJoinUseEnvPremiseSpec SimplifyJoinUseEnvTextsSpec
  SimplifyDefinitionsMachineSpec SimplifyDefinitionsStatesSpec
  SimplifyReturnsAsTextSpec SimplifyJoinDefineMachineSpec.
Import ListNotations.

(* ======================================================================== *)
(* 1. The texts                                                             *)
(* ======================================================================== *)

(* The function that [define_parameters] of env/Downwards_env.v gives the fold:
   it makes the bound variable of the parameter at the normal name mode and
   defines it, at the parameter's kind, in the record of the text. *)
Definition define_step (extra : bool) (t : Simplify.env.Downwards_env.t)
    (param : Simplify.decl.Bound_parameter.t)
    : M Simplify.env.Downwards_env.t :=
  let* '(param_var, param_duid) :=
    Simplify.decl.Bound_parameter.var_and_uid param
  in
  let* var :=
    Simplify.decl.Bound_var.create param_var param_duid
      Simplify.decl.Name_mode.normal
  in
  let! tmp2 := Simplify.decl.Bound_parameter.kind param in
  let! tmp3 := K.With_subkind.kind tmp2 in
  Simplify.env.Downwards_env.define_variable0 extra t var tmp3.

(* The fold of the text is the declared [List.fold_left] of [define_step], from
   a record of the text, over a list of parameters. *)
Definition define_fold (extra : bool) (t : Simplify.env.Downwards_env.t)
    (l : list Simplify.decl.Bound_parameter.t)
    : M Simplify.env.Downwards_env.t :=
  Simplify.decl.List.fold_left (define_step extra) t l.

(* [define_fold_text] is the fold from the first element ([fold_of_list],
   SimplifyContractsSpec.v) of [define_step], with its two arguments in the
   order of that fold. *)
Definition define_fold_text (extra : bool)
    (t : Simplify.env.Downwards_env.t)
    (l : list Simplify.decl.Bound_parameter.t)
    : M Simplify.env.Downwards_env.t :=
  SimplifyContractsSpec.fold_of_list
    (fun param t' => define_step extra t' param) l t.

(* The text of [DE.define_parameters] makes the list of the parameters, then
   runs [define_fold] over it. *)
Definition define_text_is_fold_statement : Prop :=
  forall (extra : bool) (t : Simplify.env.Downwards_env.t)
    (params : Simplify.decl.Bound_parameters.t),
    Simplify.env.Downwards_env.define_parameters extra t params
    = bind (Simplify.decl.Bound_parameters.to_list params)
        (fun l => define_fold extra t l).

(* The record of the text of a declared environment [denv]: the environment
   of the Rocq text that the readings of the state [s] give it. *)
Definition port_de_text (Xs : ocaml_state -> expr_readings)
    (s : ocaml_state) (denv : Simplify.decl.Downwards_env.t)
    : Simplify.env.Downwards_env.t :=
  de_text (Xs s) denv.

(* The two claims of text, in the form [returns_as_text]
   (SimplifyReturnsAsTextSpec.v): where a call returns [a] at [s'] from a state
   with [ok] that holds its inputs, its text returns there the reading of [a]
   at [s']. *)
Record define_text_claims (St : states) (Xs : ocaml_state -> expr_readings)
    : Prop := {
  (* Where [DE.define_parameters] returns, its text, run on the record of
     the text of [denv] at the state of the call, returns the record of the
     text of the answer at the state after. Text: env/Downwards_env.v,
     [define_parameters] and [define_variable0], which it calls; the
     original: simplify/env/downwards_env.ml 479 to 486 and 196 to 232. *)
  define_parameters_as_text :
    forall (extra : bool) (denv : Simplify.decl.Downwards_env.t)
      (params : Simplify.decl.Bound_parameters.t),
      returns_as_text St (denv, params)
        (Simplify.decl.Downwards_env.define_parameters extra denv params)
        (fun s' denv' => port_de_text Xs s' denv')
        (fun s =>
           Simplify.env.Downwards_env.define_parameters extra
             (port_de_text Xs s denv) params);
  (* Where the declared [List.fold_left] of [define_step] returns, the fold
     from the first element returns the same, with the same fuel. Read:
     stdlib/list.ml 126 to 129. *)
  define_fold_as_text :
    forall (extra : bool) (t : Simplify.env.Downwards_env.t)
      (l : list Simplify.decl.Bound_parameter.t),
      returns_as_text St (t, l) (define_fold extra t l) (fun _ r => r)
        (fun _ => define_fold_text extra t l)
}.

(* ======================================================================== *)
(* 2. The instances at the machine of the text                              *)
(* ======================================================================== *)

(* This is [gdefine_text_claims] (SimplifyJoinDefineMachineSpec.v) at the
   machine of the text. *)
Definition port_define_text_claims (St : states)
    (Xs : ocaml_state -> expr_readings) : Prop :=
  gdefine_text_claims opaque0 El_o0 opaque1 El_o1 port_machine St
    (dcode_of Simplify.decl.Bound_parameters.t)
    (dcode_of Simplify.decl.Bound_parameter.t)
    (dcode_of Simplify.decl.Downwards_env.t)
    (dcode_of Simplify.env.Downwards_env.t) (port_de_text Xs)
    Simplify.decl.Downwards_env.define_parameters
    Simplify.env.Downwards_env.define_parameters define_fold
    define_fold_text.

(* The two forms of the claims of text are equivalent. *)
Definition port_define_text_claims_iff_statement : Prop :=
  forall (St : states) (Xs : ocaml_state -> expr_readings),
    port_define_text_claims St Xs <-> define_text_claims St Xs.

(* This is [gparam_variable_claims] (SimplifyJoinDefineMachineSpec.v), the
   claim on the variable of a parameter, at the machine of the text. *)
Definition port_param_variable_claims (St : states) (J : join_readings)
    : Prop :=
  gparam_variable_claims opaque0 El_o0 opaque1 El_o1 port_machine St
    (dcode_of Simplify.decl.Bound_parameters.t)
    (dcode_of Simplify.decl.Bound_parameter.t)
    (dcode_of K.With_subkind.t) (port_param_readings J)
    Simplify.decl.Bound_parameter.var_and_uid.

(* This is [gdefine_groups] (SimplifyJoinDefineMachineSpec.v), the laws and
   contracts of the premise, at the machine of the text. The readings of a
   subkind and of a kind do not depend on the state. *)
Definition port_define_groups (St : states) (Rs : ocaml_state -> readings)
    (X : expr_readings) (Xs : ocaml_state -> expr_readings)
    (J : join_readings) {Dv Dn : Type}
    (tv : table_view Simplify.decl.Variable_.t Dv)
    (vr : Dv -> variable -> Prop)
    (tnm : table_view Simplify.decl.Name.t Dn) (nmr : Dn -> name -> Prop)
    (Vs : ocaml_state -> Simplify.decl.Variable_.t -> variable) : Prop :=
  gdefine_groups opaque0 El_o0 opaque1 El_o1 port_machine St
    (dcode_of T.Typing_env.t) (dcode_of T.t)
    (dcode_of Simplify.decl.Bound_parameters.t)
    (dcode_of Simplify.decl.Bound_parameter.t)
    (dcode_of Simplify.decl.Name.t) (dcode_of K.With_subkind.t)
    (dcode_of K.t) (dcode_of Simplify.decl.Downwards_acc.t)
    (dcode_of Simplify.decl.Simple.t)
    (dcode_of Simplify.decl.Bound_var.t)
    (dcode_of Simplify.decl.Downwards_env.t)
    (dcode_of Simplify.env.Downwards_env.t)
    (dcode_of Simplify.decl.Variable_.t)
    (dcode_of Simplify.decl.Flambda_debug_uid.t)
    (dcode_of Simplify.decl.Bound_name.t) Dv Dn
    Simplify.decl.Name_mode.t (fun st => port_readings (Rs st))
    (port_param_readings J) tv vr tnm nmr Vs (subkind_of X) kind_of
    Simplify.decl.Name_mode.normal (port_de_text Xs)
    Simplify.decl.Bound_parameters.to_list
    Simplify.decl.Bound_parameter.name
    Simplify.decl.Bound_parameter.kind K.With_subkind.kind T.bottom
    Simplify.decl.Bound_parameter.var_and_uid
    Simplify.decl.Bound_var.create Simplify.decl.Bound_var.var
    Simplify.decl.Bound_var.name_mode
    Simplify.decl.Bound_name.create_var T.Typing_env.add_definition
    Simplify.decl.Downwards_env.define_parameters
    Simplify.env.Downwards_env.define_parameters define_fold
    define_fold_text.

(* At the machine of the text: the law that a state with [ok] that holds an
   environment holds its record of the text, and [gvariables_by_view], the
   premise on the reading of a variable. *)
Definition port_de_text_held (St : states)
    (Xs : ocaml_state -> expr_readings) : Prop :=
  creading_held St (dcode_of Simplify.decl.Downwards_env.t)
    (dcode_of Simplify.env.Downwards_env.t) (port_de_text Xs).

Definition port_variables_by_view (St : states) {Dv : Type}
    (Vs : ocaml_state -> Simplify.decl.Variable_.t -> variable)
    (tv : table_view Simplify.decl.Variable_.t Dv)
    (vr : Dv -> variable -> Prop) : Prop :=
  gvariables_by_view opaque0 El_o0 opaque1 El_o1 port_machine St Vs tv vr.

(* [port_define_groups] is the conjunction of its eight parts, each named at
   the machine of the text; [port_definitions_claims] is in
   SimplifyDefinitionsStatesSpec.v. *)
Definition port_define_groups_parts_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings) (X : expr_readings)
    (Xs : ocaml_state -> expr_readings) (J : join_readings) (Dv Dn : Type)
    (tv : table_view Simplify.decl.Variable_.t Dv)
    (vr : Dv -> variable -> Prop)
    (tnm : table_view Simplify.decl.Name.t Dn) (nmr : Dn -> name -> Prop)
    (Vs : ocaml_state -> Simplify.decl.Variable_.t -> variable),
    port_define_groups St Rs X Xs J tv vr tnm nmr Vs
    <-> (port_type_env_follow St Rs
         /\ port_de_text_held St Xs
         /\ view_follows St tv
         /\ port_variables_by_view St Vs tv vr
         /\ port_definitions_claims St Rs Vs kind_of
         /\ port_parameter_claims St Rs X J tv vr tnm nmr
         /\ port_param_variable_claims St J
         /\ port_define_text_claims St Xs).

(* [gdefine_premise] at the machine of the text, of the inputs of a call and
   of its state [s]. Its start takes the typing environment of the record of
   the text by the projection [typing_env]. *)
Definition port_define_premise (St : states) (Rs : ocaml_state -> readings)
    (X : expr_readings) (Xs : ocaml_state -> expr_readings)
    (J : join_readings) {Dv Dn : Type}
    (tv : table_view Simplify.decl.Variable_.t Dv)
    (vr : Dv -> variable -> Prop)
    (tnm : table_view Simplify.decl.Name.t Dn) (nmr : Dn -> name -> Prop)
    (Vs : ocaml_state -> Simplify.decl.Variable_.t -> variable)
    (denv : Simplify.decl.Downwards_env.t)
    (params' : Simplify.decl.Bound_parameters.t) (tenv : Typing_env.t)
    (params : list variable) (kinds : list (flambda_kind * param_subkind))
    (s : ocaml_state) : Prop :=
  gdefine_premise opaque0 El_o0 opaque1 El_o1 port_machine St
    (dcode_of T.Typing_env.t) (dcode_of T.t)
    (dcode_of Simplify.decl.Bound_parameters.t)
    (dcode_of Simplify.decl.Bound_parameter.t)
    (dcode_of Simplify.decl.Name.t) (dcode_of K.With_subkind.t)
    (dcode_of K.t) (dcode_of Simplify.decl.Downwards_acc.t)
    (dcode_of Simplify.decl.Simple.t)
    (dcode_of Simplify.decl.Bound_var.t)
    (dcode_of Simplify.decl.Downwards_env.t)
    (dcode_of Simplify.env.Downwards_env.t)
    (dcode_of Simplify.decl.Variable_.t)
    (dcode_of Simplify.decl.Flambda_debug_uid.t)
    (dcode_of Simplify.decl.Bound_name.t) Dv Dn
    Simplify.decl.Name_mode.t (fun st => port_readings (Rs st))
    (port_param_readings J) tv vr tnm nmr Vs (subkind_of X) kind_of
    Simplify.decl.Name_mode.normal (port_de_text Xs)
    Simplify.env.Downwards_env.typing_env
    Simplify.decl.Bound_parameters.to_list
    Simplify.decl.Bound_parameter.name
    Simplify.decl.Bound_parameter.kind K.With_subkind.kind T.bottom
    Simplify.decl.Bound_parameter.var_and_uid
    Simplify.decl.Bound_var.create Simplify.decl.Bound_var.var
    Simplify.decl.Bound_var.name_mode
    Simplify.decl.Bound_name.create_var T.Typing_env.add_definition
    Simplify.decl.Downwards_env.define_parameters
    Simplify.env.Downwards_env.define_parameters define_fold
    define_fold_text denv params' tenv params kinds s.

(* [gdefine_params_gives] (SimplifyJoinUseEnvPremiseSpec.v), which the
   environment of a use takes as a premise, at the machine of the text. It
   is about the flag false. *)
Definition port_define_params_gives (St : states)
    (Rs : ocaml_state -> readings) (X : expr_readings)
    (Xs : ocaml_state -> expr_readings) (J : join_readings) {Dv : Type}
    (tv : table_view Simplify.decl.Variable_.t Dv)
    (vr : Dv -> variable -> Prop) : Prop :=
  gdefine_params_gives opaque0 El_o0 opaque1 El_o1 port_machine St
    (dcode_of T.Typing_env.t) (dcode_of T.t)
    (dcode_of Simplify.decl.Bound_parameters.t)
    (dcode_of Simplify.decl.Bound_parameter.t)
    (dcode_of K.With_subkind.t) (dcode_of Simplify.decl.Downwards_acc.t)
    (dcode_of Simplify.decl.Simple.t)
    (dcode_of Simplify.decl.Bound_var.t)
    (dcode_of Simplify.decl.Downwards_env.t)
    Simplify.decl.Variable_.t Dv (fun st => port_readings (Rs st))
    (port_param_readings J) tv vr (subkind_of X) (port_de_te Xs)
    Simplify.decl.Downwards_env.define_parameters.

(* ======================================================================== *)
(* 3. The statements                                                        *)
(* ======================================================================== *)

(* The main theorem is stated at the states of record, for either value of the
   flag, with [port_define_premise] as its one premise. *)
Definition define_params_machine_statement : Prop :=
  forall (starts : run_start -> Prop) (Rs : ocaml_state -> readings)
    (X : expr_readings) (Xs : ocaml_state -> expr_readings)
    (J : join_readings) (Dv Dn : Type)
    (tv : table_view Simplify.decl.Variable_.t Dv)
    (vr : Dv -> variable -> Prop)
    (tnm : table_view Simplify.decl.Name.t Dn) (nmr : Dn -> name -> Prop)
    (Vs : ocaml_state -> Simplify.decl.Variable_.t -> variable)
    (extra : bool) (denv : Simplify.decl.Downwards_env.t)
    (params' : Simplify.decl.Bound_parameters.t) (tenv : Typing_env.t)
    (params : list variable) (kinds : list (flambda_kind * param_subkind))
    (n : nat) (s : ocaml_state),
    port_define_premise (record_states starts) Rs X Xs J tv vr tnm nmr Vs
      denv params' tenv params kinds s ->
    wp (Simplify.decl.Downwards_env.define_parameters extra denv params')
      (fun denv' s' =>
         exists tenv' : Typing_env.t,
           env_reads (Rs s') (port_de_te Xs s' denv') tenv'
           /\ params_defined tenv params (map fst kinds) tenv')
      any_exn n s.

(* At the states of record, the laws and the contracts of the premise give
   [port_define_params_gives], the premise that the environment of a use
   takes. *)
Definition define_params_gives_statement : Prop :=
  forall (starts : run_start -> Prop) (Rs : ocaml_state -> readings)
    (X : expr_readings) (Xs : ocaml_state -> expr_readings)
    (J : join_readings) (Dv Dn : Type)
    (tv : table_view Simplify.decl.Variable_.t Dv)
    (vr : Dv -> variable -> Prop)
    (tnm : table_view Simplify.decl.Name.t Dn) (nmr : Dn -> name -> Prop)
    (Vs : ocaml_state -> Simplify.decl.Variable_.t -> variable),
    port_define_groups (record_states starts) Rs X Xs J tv vr tnm nmr Vs ->
    port_define_params_gives (record_states starts) Rs X Xs J tv vr.

(* ======================================================================== *)
(* 4. The two claims of text, from claims asked at every state              *)
(* ======================================================================== *)

(* [DE.define_parameters] runs as its text, on the record of the text that
   the readings of any state [sx] give. It is [text_de_define_parameters]
   (SimplifyJoinDefineContractsSpec.v) with the readings of a state. *)
Definition define_parameters_text (Xs : ocaml_state -> expr_readings)
    : Prop :=
  forall (sx : ocaml_state) (extra : bool)
    (denv : Simplify.decl.Downwards_env.t)
    (params : Simplify.decl.Bound_parameters.t),
    runs_as_text
      (Simplify.decl.Downwards_env.define_parameters extra denv params)
      (de_text (Xs sx))
      (Simplify.env.Downwards_env.define_parameters extra
         (de_text (Xs sx) denv) params).

(* The fold of the text runs as the fold from the first element. Read:
   stdlib/list.ml 126 to 129, as for [fold_left_inv]
   (SimplifyJoinDefineContractsSpec.v). *)
Definition define_fold_runs_as_text : Prop :=
  forall (extra : bool) (t : Simplify.env.Downwards_env.t)
    (l : list Simplify.decl.Bound_parameter.t),
    runs_as_text (define_fold extra t l) (fun r => r)
      (define_fold_text extra t l).

(* At the states of record, the two claims above and [expr_state_laws] give
   the two claims of text of [define_text_claims]. *)
Definition define_text_gives_statement : Prop :=
  forall (starts : run_start -> Prop) (Xs : ocaml_state -> expr_readings)
    (Us : ocaml_state -> up_readings) (Ws : ocaml_state -> rewrite_readings),
    expr_state_laws (record_states starts) Xs Us Ws ->
    define_parameters_text Xs ->
    define_fold_runs_as_text ->
    define_text_claims (record_states starts) Xs.
