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



(* THE PARAMETERS OF A
   CONTINUATION, DEFINED IN AN ENVIRONMENT, AT SIMPLIFY'S ROCQ TEXT:
   the statement of the declared [DE.define_parameters], for either
   value of its flag [extra], with its whole premise as one
   definition ([port_define_premise], the instance of
   [gdefine_premise] of SimplifyJoinDefineMachineSpec.v), and THE
   SAME IN THE FORM THAT THE ENVIRONMENT OF A USE ASKS
   ([define_params_gives_statement]: the groups give
   [gdefine_params_gives] of SimplifyJoinUseEnvPremiseSpec.v at the
   machine of the text, where the flag is false). NOTHING IS PROVED
   HERE.
   (SimplifyJoinDefineStatesProofs.v has the proofs of the two
   statements of section 3 and of the statement of section 4 and,
   in its first part, those of four small statements of
   sections 1 and 2: that the text is the fold; that the two forms
   of the claims of text are one, two statements; and that the laws
   and the claims are the eight parts named at the machine of the
   text.)

   IT IS [define_parameters_states_statement] OF THE FORM BEFORE
   THE CODES, WHICH THIS TREE HAS NOT, STATED AGAIN ON THE KIT OF
   CODES. The landed statement
   [define_parameters_statement] (SimplifyJoinDefineSpec.v), which
   asks each claim at every state, stays as it is.

   IN ONE SENTENCE: from a state of record that holds the environment
   and the parameters, at which the typing environment of the text
   of the environment reads as [tenv] and the parameters read as
   [params] and [kinds], IF THE FUNCTION RETURNS, the typing
   environment of the text of what it returns reads, AT THE STATE
   AFTER, as an environment [tenv'] of the model that has
   [params_defined] (SimplifyJoinDefineSpec.v, not changed): it
   keeps [tenv]; the names that it knows are those of [tenv] and the
   parameters; the simples that may occur in terms are those of
   [tenv] and the parameters; and a valuation that satisfies [tenv]
   strictly, with the parameters bound to values of their kinds,
   satisfies [tenv'] strictly.

   WHAT THE MOVE FROM THE KIT BEFORE THE CODES CHANGED.
   - THE PREMISE IS ONE DEFINITION, over a machine and over codes,
     and the statement takes its instance at the machine of the
     text, the codes of the declared types and the declared calls.
     Before, the statement took eight premises one by one, and
     three of the model. The three of the model are now in the
     start of the premise.
   - THE LAWS ARE FEWER. [state_laws] (many fields) is now the kit's
     [gtype_env_follow] (two; the proof uses only that the readings
     of an environment held follow the states).
     [text_held_laws] (nine fields) is now ONE law: the record of
     the text of an environment held is held.
   - THE GROUP OF A DEFINITION IS THE ONE OVER CODES OF OTHER FILES
     (SimplifyDefinitionsMachineSpec.v, with
     SimplifyDefinitionsMachineProofs.v,
     SimplifyDefinitionsStatesSpec.v and
     SimplifyDefinitionsStatesProofs.v), AND IT ASKS LESS THAN THE
     ONE BEFORE THE CODES: it has two fields where that one had
     eight. The name of a variable and the kind of a type are in
     another group, which this statement does not take. The five
     fields of the definition (a reading of the environment
     answered exists; EVERY reading has each of four properties)
     are ONE field: ONE reading has the four. The five give the
     one, and the one does not give the five. The proof uses both
     fields of the group: the walk makes the bound variable.
   - THE CLAIM OF THE FOLD IS NARROWER AND GUARDED: of the one family
     of functions that the text gives the declared [List.fold_left]
     ([define_step], one for each flag), from the states with [ok]
     that hold the record of the text and the list. It was of every
     state, every type and every function. [define_step] is that
     function of the text, written here; that the text IS the list
     of the parameters and then the declared fold of it is
     [define_text_is_fold_statement], proved by computation.
   - THE CONCLUSION IS ALSO GIVEN IN THE FORM THAT THE CALLER TAKES AS
     A PREMISE TODAY ([gdefine_params_gives]), so that the cut of
     the caller can take this unit's theorem in its place.
   NOT CHANGED: what is concluded; the readings (every reading at a
   state; the variable of a parameter through the view [tv] of the
   table of variables, at the state of the call; a kind with a
   subkind by one reading [X] of no state); the group of the
   parameters and the group of the variable of a parameter, but for
   the codes; that no "keeps" is assumed of any call.

   THE TWO CLAIMS OF TEXT, in the form of the states
   ([define_text_claims]; the instance of the form over a machine
   is [port_define_text_claims], and that the two are one is
   [port_define_text_claims_iff_statement]):
   - [DE.define_parameters], where it returns from a state that
     holds the environment and the parameters, returns as its text;
   - the declared [List.fold_left], AT THE FUNCTION OF THE TEXT,
     where it returns from a state that holds the record and the
     list, returns as the fold from the first element (the landed
     [fold_of_list]; no fold is written here).
   EACH IS ASSUMED. NO INSTANCE IS ESTABLISHED FOR THESE DECLARED
   FUNCTIONS. THE FORM OF THE TWO ([returns_as_text]) IS LOCAL TO THIS
   UNIT: SimplifyReturnsAsTextSpec.v says how it differs from the
   guarded form of the kit's draft.
   EACH FOLLOWS FROM A CLAIM OF THE KIT'S FORM, ASKED AT EVERY FUEL AND
   FROM EVERY STATE ([define_text_gives_statement]): that
   [DE.define_parameters] runs as its text, the text of the
   environment read at any state (the landed
   [text_de_define_parameters], SimplifyJoinDefineContractsSpec.v,
   with the reading of a state), with the law that the text of an
   environment held follows the states; and that the fold of the
   text runs as the fold from the first element. THE STATEMENT OF THE
   UNIT TAKES THE TWO GUARDED FORMS, not those.

   NOT SAID: that the function returns. An empty stack of the
   variables defined by scope can make it stop: on the branch that
   is neither [extra] nor a lifted variable. NOR AT WHICH KIND
   [tenv'] HAS EACH PARAMETER. Nothing is said of the other fields
   of the environment answered. Nothing of the names: the view
   [tnm] of the table of names is an argument of the group of the
   parameters only, and the proof uses no claim that reads a name.

   REACH IS NOT SHOWN. The statement is of a call from a state of
   record that holds the environment and the parameters. That
   Simplify calls the function from such a state is not proved
   here: the statement of a caller has to give it.

   This file follows no file of the compiler. It names one function
   of Simplify's Rocq text and declared calls, each by its name;
   [define_step] has the text of the function that the text gives
   the fold. *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaMapSpec FlambdaValueSpec FlambdaSemanticsSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaBindingTime FlambdaTypingEnv
  FlambdaTypingEnvSpec FlambdaMeetSpec FlambdaMeetKeepsSpec.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.env.Downwards_env.
From SimplifyPort.decl Require Bound_name Bound_parameter Bound_parameters
  Bound_var Downwards_acc Downwards_env Flambda2_types Flambda_debug_uid
  Flambda_kind List Name Name_mode Simple Variable_.
From SimplifyPortAgainstModel Require Import SimplifyContractsSpec
  SimplifyExprContractsSpec SimplifyExprUpReadingsSpec
  SimplifyExprRewriteReadingsSpec SimplifyExprStateLawsSpec.
From SimplifyPortAgainstModel Require Export SimplifyJoinDefineSpec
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

(* THE FUNCTION THAT THE TEXT OF [DE.define_parameters] GIVES THE FOLD
   (env/Downwards_env.v, in [define_parameters]): the variable and
   the debugging identifier of the parameter; the bound variable
   made of them at the normal mode; the kind of the kind with a
   subkind of the parameter; then the definition of that bound
   variable in the record of the text. *)
Definition define_step (extra : bool) (t : SimplifyPort.env.Downwards_env.t)
    (param : SimplifyPort.decl.Bound_parameter.t)
    : M SimplifyPort.env.Downwards_env.t :=
  let* '(param_var, param_duid) :=
    SimplifyPort.decl.Bound_parameter.var_and_uid param
  in
  let* var :=
    SimplifyPort.decl.Bound_var.create param_var param_duid
      SimplifyPort.decl.Name_mode.normal
  in
  let! tmp2 := SimplifyPort.decl.Bound_parameter.kind param in
  let! tmp3 := K.With_subkind.kind tmp2 in
  SimplifyPort.env.Downwards_env.define_variable0 extra t var tmp3.

(* THE FOLD OF THE TEXT: the declared [List.fold_left] of that function,
   from a record of the text, over a list of parameters. *)
Definition define_fold (extra : bool) (t : SimplifyPort.env.Downwards_env.t)
    (l : list SimplifyPort.decl.Bound_parameter.t)
    : M SimplifyPort.env.Downwards_env.t :=
  SimplifyPort.decl.List.fold_left (define_step extra) t l.

(* THE FOLD FROM THE FIRST ELEMENT: the landed fold of a list
   ([fold_of_list], SimplifyContractsSpec.v: the function on the first
   element and the start, then the fold of the rest from what it
   returns), of that function with its two arguments in the order of
   that fold. No fold is written in this unit. *)
Definition define_fold_text (extra : bool)
    (t : SimplifyPort.env.Downwards_env.t)
    (l : list SimplifyPort.decl.Bound_parameter.t)
    : M SimplifyPort.env.Downwards_env.t :=
  SimplifyContractsSpec.fold_of_list
    (fun param t' => define_step extra t' param) l t.

(* The text of [DE.define_parameters] is the list of the parameters,
   then the fold of the text over it. *)
Definition define_text_is_fold_statement : Prop :=
  forall (extra : bool) (t : SimplifyPort.env.Downwards_env.t)
    (params : SimplifyPort.decl.Bound_parameters.t),
    SimplifyPort.env.Downwards_env.define_parameters extra t params
    = bind (SimplifyPort.decl.Bound_parameters.to_list params)
        (fun l => define_fold extra t l).

(* The record of the text of an environment, read at a state. *)
Definition port_de_text (Xs : ocaml_state -> expr_readings)
    (s : ocaml_state) (denv : SimplifyPort.decl.Downwards_env.t)
    : SimplifyPort.env.Downwards_env.t :=
  de_text (Xs s) denv.

(* THE TWO CLAIMS OF TEXT, in the form of the states. *)
Record define_text_claims (St : states) (Xs : ocaml_state -> expr_readings)
    : Prop := {
  (* [DE.define_parameters], where it returns from a state that holds
     the environment and the parameters, returns as its text: the
     text on the record of the text of the environment, read at the
     state of the call, returns the record of the text of the
     environment answered, read at the state after. *)
  (* ASSUMED. Text: env/Downwards_env.v, [define_parameters] and
     [define_variable0], which it calls; the original:
     simplify/env/downwards_env.ml 479 to 486 and 196 to 232. Tested,
     of the claim [text_de_define_parameters] of every state, outside
     this tree: the compiler's function and the OCaml that Rocq
     extracts from the text answer the same environment, on 224 and
     on 132 inputs. EVERY TEST WAS OF ONE STATE AND ONE READING: none
     read the answer by a reading of the state after. MAY FAIL IF, at
     a call from such a state that returns, the reading of an
     environment is not compatible with the record of the text. *)
  define_parameters_as_text :
    forall (extra : bool) (denv : SimplifyPort.decl.Downwards_env.t)
      (params : SimplifyPort.decl.Bound_parameters.t),
      returns_as_text St (denv, params)
        (SimplifyPort.decl.Downwards_env.define_parameters extra denv params)
        (fun s' denv' => port_de_text Xs s' denv')
        (fun s =>
           SimplifyPort.env.Downwards_env.define_parameters extra
             (port_de_text Xs s denv) params);
  (* The declared [List.fold_left], AT THE FUNCTION OF THE TEXT, where
     it returns from a state that holds the record of the text and
     the list, returns as the fold from the first element, with the
     same fuel. *)
  (* ASSUMED. Read: stdlib/list.ml 126 to 129. Tested, of the claim
     [fold_left_inv] of every state, outside this tree: on 15 folds (5
     lists of up to 100 elements, 3 functions) it answers what a fold
     from the first element on answers, and calls the function on the
     elements in their order. THE WORDS OF THAT TEST DO NOT SAY THAT
     THIS FUNCTION WAS AMONG THE THREE. Not with every fuel and from
     every state. *)
  define_fold_as_text :
    forall (extra : bool) (t : SimplifyPort.env.Downwards_env.t)
      (l : list SimplifyPort.decl.Bound_parameter.t),
      returns_as_text St (t, l) (define_fold extra t l) (fun _ r => r)
        (fun _ => define_fold_text extra t l)
}.

(* ======================================================================== *)
(* 2. The instances at the machine of the text                              *)
(* ======================================================================== *)

(* The instance of the form over a machine of the two claims of
   text. *)
Definition port_define_text_claims (St : states)
    (Xs : ocaml_state -> expr_readings) : Prop :=
  gdefine_text_claims opaque0 El_o0 opaque1 El_o1 port_machine St
    (dcode_of SimplifyPort.decl.Bound_parameters.t)
    (dcode_of SimplifyPort.decl.Bound_parameter.t)
    (dcode_of SimplifyPort.decl.Downwards_env.t)
    (dcode_of SimplifyPort.env.Downwards_env.t) (port_de_text Xs)
    SimplifyPort.decl.Downwards_env.define_parameters
    SimplifyPort.env.Downwards_env.define_parameters define_fold
    define_fold_text.

(* THE INSTANCE IS THE GROUP IN THE FORM OF THE STATES. *)
Definition port_define_text_claims_iff_statement : Prop :=
  forall (St : states) (Xs : ocaml_state -> expr_readings),
    port_define_text_claims St Xs <-> define_text_claims St Xs.

(* The variable of a parameter, at the declared call. *)
Definition port_param_variable_claims (St : states) (J : join_readings)
    : Prop :=
  gparam_variable_claims opaque0 El_o0 opaque1 El_o1 port_machine St
    (dcode_of SimplifyPort.decl.Bound_parameters.t)
    (dcode_of SimplifyPort.decl.Bound_parameter.t)
    (dcode_of K.With_subkind.t) (port_param_readings J)
    SimplifyPort.decl.Bound_parameter.var_and_uid.

(* THE LAWS AND THE CLAIMS, AT THE MACHINE OF THE TEXT: the instance of
   [gdefine_groups] (SimplifyJoinDefineMachineSpec.v) at the codes of
   the declared types, the readings of each state, the readings of
   the parameters of the folder, the two views, the reading of a
   variable at a state, the record of the text of an environment,
   and the declared calls. THE READINGS OF A SUBKIND AND OF A KIND ARE
   OF NO STATE. Its eight parts by their names:
   [port_define_groups_parts_statement], below. *)
Definition port_define_groups (St : states) (Rs : ocaml_state -> readings)
    (X : expr_readings) (Xs : ocaml_state -> expr_readings)
    (J : join_readings) {Dv Dn : Type}
    (tv : table_view SimplifyPort.decl.Variable_.t Dv)
    (vr : Dv -> variable -> Prop)
    (tnm : table_view SimplifyPort.decl.Name.t Dn) (nmr : Dn -> name -> Prop)
    (Vs : ocaml_state -> SimplifyPort.decl.Variable_.t -> variable) : Prop :=
  gdefine_groups opaque0 El_o0 opaque1 El_o1 port_machine St
    (dcode_of T.Typing_env.t) (dcode_of T.t)
    (dcode_of SimplifyPort.decl.Bound_parameters.t)
    (dcode_of SimplifyPort.decl.Bound_parameter.t)
    (dcode_of SimplifyPort.decl.Name.t) (dcode_of K.With_subkind.t)
    (dcode_of K.t) (dcode_of SimplifyPort.decl.Downwards_acc.t)
    (dcode_of SimplifyPort.decl.Simple.t)
    (dcode_of SimplifyPort.decl.Bound_var.t)
    (dcode_of SimplifyPort.decl.Downwards_env.t)
    (dcode_of SimplifyPort.env.Downwards_env.t)
    (dcode_of SimplifyPort.decl.Variable_.t)
    (dcode_of SimplifyPort.decl.Flambda_debug_uid.t)
    (dcode_of SimplifyPort.decl.Bound_name.t) Dv Dn
    SimplifyPort.decl.Name_mode.t (fun st => port_readings (Rs st))
    (port_param_readings J) tv vr tnm nmr Vs (subkind_of X) kind_of
    SimplifyPort.decl.Name_mode.normal (port_de_text Xs)
    SimplifyPort.decl.Bound_parameters.to_list
    SimplifyPort.decl.Bound_parameter.name
    SimplifyPort.decl.Bound_parameter.kind K.With_subkind.kind T.bottom
    SimplifyPort.decl.Bound_parameter.var_and_uid
    SimplifyPort.decl.Bound_var.create SimplifyPort.decl.Bound_var.var
    SimplifyPort.decl.Bound_var.name_mode
    SimplifyPort.decl.Bound_name.create_var T.Typing_env.add_definition
    SimplifyPort.decl.Downwards_env.define_parameters
    SimplifyPort.env.Downwards_env.define_parameters define_fold
    define_fold_text.

(* The law of the text and the premise on the reading of a variable,
   at the machine of the text. *)
Definition port_de_text_held (St : states)
    (Xs : ocaml_state -> expr_readings) : Prop :=
  creading_held St (dcode_of SimplifyPort.decl.Downwards_env.t)
    (dcode_of SimplifyPort.env.Downwards_env.t) (port_de_text Xs).

Definition port_variables_by_view (St : states) {Dv : Type}
    (Vs : ocaml_state -> SimplifyPort.decl.Variable_.t -> variable)
    (tv : table_view SimplifyPort.decl.Variable_.t Dv)
    (vr : Dv -> variable -> Prop) : Prop :=
  gvariables_by_view opaque0 El_o0 opaque1 El_o1 port_machine St Vs tv vr.

(* THE EIGHT PARTS OF THE LAWS AND THE CLAIMS, BY THEIR NAMES AT THE
   MACHINE OF THE TEXT: the kit's law of the readings; the law of the
   text; that the view of the variables follows the states; the
   premise on the reading of a variable; the instance
   ([port_definitions_claims], SimplifyDefinitionsStatesSpec.v)
   of the claims of a definition; the instances of the claims of the
   parameters, of the variable of a parameter and of the two claims
   of text. *)
Definition port_define_groups_parts_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings) (X : expr_readings)
    (Xs : ocaml_state -> expr_readings) (J : join_readings) (Dv Dn : Type)
    (tv : table_view SimplifyPort.decl.Variable_.t Dv)
    (vr : Dv -> variable -> Prop)
    (tnm : table_view SimplifyPort.decl.Name.t Dn) (nmr : Dn -> name -> Prop)
    (Vs : ocaml_state -> SimplifyPort.decl.Variable_.t -> variable),
    port_define_groups St Rs X Xs J tv vr tnm nmr Vs
    <-> (port_type_env_follow St Rs
         /\ port_de_text_held St Xs
         /\ view_follows St tv
         /\ port_variables_by_view St Vs tv vr
         /\ port_definitions_claims St Rs Vs kind_of
         /\ port_parameter_claims St Rs X J tv vr tnm nmr
         /\ port_param_variable_claims St J
         /\ port_define_text_claims St Xs).

(* THE WHOLE PREMISE, AT THE MACHINE OF THE TEXT: the instance of
   [gdefine_premise], of the inputs of a call and of the state [s] of
   that call. Its start reads the typing environment of the record
   of the text (the projection [typing_env] of the text). *)
Definition port_define_premise (St : states) (Rs : ocaml_state -> readings)
    (X : expr_readings) (Xs : ocaml_state -> expr_readings)
    (J : join_readings) {Dv Dn : Type}
    (tv : table_view SimplifyPort.decl.Variable_.t Dv)
    (vr : Dv -> variable -> Prop)
    (tnm : table_view SimplifyPort.decl.Name.t Dn) (nmr : Dn -> name -> Prop)
    (Vs : ocaml_state -> SimplifyPort.decl.Variable_.t -> variable)
    (denv : SimplifyPort.decl.Downwards_env.t)
    (params' : SimplifyPort.decl.Bound_parameters.t) (tenv : Typing_env.t)
    (params : list variable) (kinds : list (flambda_kind * param_subkind))
    (s : ocaml_state) : Prop :=
  gdefine_premise opaque0 El_o0 opaque1 El_o1 port_machine St
    (dcode_of T.Typing_env.t) (dcode_of T.t)
    (dcode_of SimplifyPort.decl.Bound_parameters.t)
    (dcode_of SimplifyPort.decl.Bound_parameter.t)
    (dcode_of SimplifyPort.decl.Name.t) (dcode_of K.With_subkind.t)
    (dcode_of K.t) (dcode_of SimplifyPort.decl.Downwards_acc.t)
    (dcode_of SimplifyPort.decl.Simple.t)
    (dcode_of SimplifyPort.decl.Bound_var.t)
    (dcode_of SimplifyPort.decl.Downwards_env.t)
    (dcode_of SimplifyPort.env.Downwards_env.t)
    (dcode_of SimplifyPort.decl.Variable_.t)
    (dcode_of SimplifyPort.decl.Flambda_debug_uid.t)
    (dcode_of SimplifyPort.decl.Bound_name.t) Dv Dn
    SimplifyPort.decl.Name_mode.t (fun st => port_readings (Rs st))
    (port_param_readings J) tv vr tnm nmr Vs (subkind_of X) kind_of
    SimplifyPort.decl.Name_mode.normal (port_de_text Xs)
    SimplifyPort.env.Downwards_env.typing_env
    SimplifyPort.decl.Bound_parameters.to_list
    SimplifyPort.decl.Bound_parameter.name
    SimplifyPort.decl.Bound_parameter.kind K.With_subkind.kind T.bottom
    SimplifyPort.decl.Bound_parameter.var_and_uid
    SimplifyPort.decl.Bound_var.create SimplifyPort.decl.Bound_var.var
    SimplifyPort.decl.Bound_var.name_mode
    SimplifyPort.decl.Bound_name.create_var T.Typing_env.add_definition
    SimplifyPort.decl.Downwards_env.define_parameters
    SimplifyPort.env.Downwards_env.define_parameters define_fold
    define_fold_text denv params' tenv params kinds s.

(* WHAT THE ENVIRONMENT OF A USE TAKES OF THIS UNIT TODAY, AS A PREMISE:
   the instance of [gdefine_params_gives]
   (SimplifyJoinUseEnvPremiseSpec.v) at the machine of the text. It
   is of the flag false. *)
Definition port_define_params_gives (St : states)
    (Rs : ocaml_state -> readings) (X : expr_readings)
    (Xs : ocaml_state -> expr_readings) (J : join_readings) {Dv : Type}
    (tv : table_view SimplifyPort.decl.Variable_.t Dv)
    (vr : Dv -> variable -> Prop) : Prop :=
  gdefine_params_gives opaque0 El_o0 opaque1 El_o1 port_machine St
    (dcode_of T.Typing_env.t) (dcode_of T.t)
    (dcode_of SimplifyPort.decl.Bound_parameters.t)
    (dcode_of SimplifyPort.decl.Bound_parameter.t)
    (dcode_of K.With_subkind.t) (dcode_of SimplifyPort.decl.Downwards_acc.t)
    (dcode_of SimplifyPort.decl.Simple.t)
    (dcode_of SimplifyPort.decl.Bound_var.t)
    (dcode_of SimplifyPort.decl.Downwards_env.t)
    SimplifyPort.decl.Variable_.t Dv (fun st => port_readings (Rs st))
    (port_param_readings J) tv vr (subkind_of X) (port_de_te Xs)
    SimplifyPort.decl.Downwards_env.define_parameters.

(* ======================================================================== *)
(* 3. The statements                                                        *)
(* ======================================================================== *)

(* THE STATEMENT, AT THE STATES OF RECORD, WITH ITS WHOLE PREMISE AS ITS
   ONE PREMISE, for either value of the flag. *)
Definition define_params_machine_statement : Prop :=
  forall (starts : run_start -> Prop) (Rs : ocaml_state -> readings)
    (X : expr_readings) (Xs : ocaml_state -> expr_readings)
    (J : join_readings) (Dv Dn : Type)
    (tv : table_view SimplifyPort.decl.Variable_.t Dv)
    (vr : Dv -> variable -> Prop)
    (tnm : table_view SimplifyPort.decl.Name.t Dn) (nmr : Dn -> name -> Prop)
    (Vs : ocaml_state -> SimplifyPort.decl.Variable_.t -> variable)
    (extra : bool) (denv : SimplifyPort.decl.Downwards_env.t)
    (params' : SimplifyPort.decl.Bound_parameters.t) (tenv : Typing_env.t)
    (params : list variable) (kinds : list (flambda_kind * param_subkind))
    (n : nat) (s : ocaml_state),
    port_define_premise (record_states starts) Rs X Xs J tv vr tnm nmr Vs
      denv params' tenv params kinds s ->
    wp (SimplifyPort.decl.Downwards_env.define_parameters extra denv params')
      (fun denv' s' =>
         exists tenv' : Typing_env.t,
           env_reads (Rs s') (port_de_te Xs s' denv') tenv'
           /\ params_defined tenv params (map fst kinds) tenv')
      any_exn n s.

(* THE SAME IN THE FORM THAT THE ENVIRONMENT OF A USE ASKS: at the states
   of record, the laws and the claims give what that statement takes
   as a premise. *)
Definition define_params_gives_statement : Prop :=
  forall (starts : run_start -> Prop) (Rs : ocaml_state -> readings)
    (X : expr_readings) (Xs : ocaml_state -> expr_readings)
    (J : join_readings) (Dv Dn : Type)
    (tv : table_view SimplifyPort.decl.Variable_.t Dv)
    (vr : Dv -> variable -> Prop)
    (tnm : table_view SimplifyPort.decl.Name.t Dn) (nmr : Dn -> name -> Prop)
    (Vs : ocaml_state -> SimplifyPort.decl.Variable_.t -> variable),
    port_define_groups (record_states starts) Rs X Xs J tv vr tnm nmr Vs ->
    port_define_params_gives (record_states starts) Rs X Xs J tv vr.

(* ======================================================================== *)
(* 4. The two claims of text, from claims asked at every state              *)
(* ======================================================================== *)

(* [DE.define_parameters] runs as its text, the text of the environment
   read at any state [sx]. *)
(* ASSUMED, where a statement takes it. ASKED AT EVERY FUEL AND FROM
   EVERY STATE. It is the landed [text_de_define_parameters]
   (SimplifyJoinDefineContractsSpec.v) with the reading of a state;
   the evidence and the limits are those of that claim: EVERY TEST
   WAS OF ONE STATE AND ONE READING. *)
Definition define_parameters_text (Xs : ocaml_state -> expr_readings)
    : Prop :=
  forall (sx : ocaml_state) (extra : bool)
    (denv : SimplifyPort.decl.Downwards_env.t)
    (params : SimplifyPort.decl.Bound_parameters.t),
    runs_as_text
      (SimplifyPort.decl.Downwards_env.define_parameters extra denv params)
      (de_text (Xs sx))
      (SimplifyPort.env.Downwards_env.define_parameters extra
         (de_text (Xs sx) denv) params).

(* The fold of the text runs as the fold from the first element. *)
(* ASSUMED, where a statement takes it. ASKED AT EVERY FUEL AND FROM
   EVERY STATE, of the one family of functions of the text. Read:
   stdlib/list.ml 126 to 129. The evidence is that of the landed
   [fold_left_inv] (SimplifyJoinDefineContractsSpec.v), with its
   limits; THE WORDS OF ITS TEST DO NOT SAY THAT THIS FUNCTION WAS
   AMONG THE THREE. *)
Definition define_fold_runs_as_text : Prop :=
  forall (extra : bool) (t : SimplifyPort.env.Downwards_env.t)
    (l : list SimplifyPort.decl.Bound_parameter.t),
    runs_as_text (define_fold extra t l) (fun r => r)
      (define_fold_text extra t l).

(* THE TWO GIVE THE TWO GUARDED CLAIMS, at the states of record, with
   the kit's laws of the readings of expressions (of which the proof
   uses that the text of an environment held follows the states). No
   converse is stated. *)
Definition define_text_gives_statement : Prop :=
  forall (starts : run_start -> Prop) (Xs : ocaml_state -> expr_readings)
    (Us : ocaml_state -> up_readings) (Ws : ocaml_state -> rewrite_readings),
    expr_state_laws (record_states starts) Xs Us Ws ->
    define_parameters_text Xs ->
    define_fold_runs_as_text ->
    define_text_claims (record_states starts) Xs.
