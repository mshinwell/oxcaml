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


(* [DA.add_variable] binds the result variable in the accumulator. The
   statements here restate [add_variable_starts] (SimplifyBindingSpec.v) over
   the states reached from the starts of Simplify by the calls of
   [list_of_record], with readings that depend on the state. README.md
   explains the common terms; the proofs are in SimplifyBindingStatesProofs.v.

   - [add_variable_starts_carried_statement], the theorem: take a reached
     state that holds the inputs, at which [tenv] is a reading of the typing
     environment of the text of [dacc], [ty] has the reading [ty_m], and
     [bound_variable_reads_after] holds. If the call returns, the typing
     environment of the text of the accumulator returned has a reading [tenv']
     at the state after, [x_m] is in scope in terms under [tenv'], and
     [let_starts] holds; [tenv'] is still a reading at every later state.
   - [add_variable_starts_states_statement] and
     [add_variable_starts_fifteen_statement] are corollaries that conclude
     only the reading at the state after and [let_starts].
   - [add_variable_starts_machine_statement] is the theorem with the one
     premise [port_binding_premise]; the two are equivalent.
   - [text_env_carried_statement] gives the last conclusion for any
     accumulator held at a reached state, under the premises stated there.

   The theorem assumes the premises on the model of SimplifyBindingSpec.v,
   four claims of text, [name_kind_claims], [definition_joined],
   [equation_claims], [type_env_follow] and [reading_held]. The fields of
   [binding_text_claims] are unproved claims. *)

From Stdlib Require Import ZArith Bool List.
From Simplify Require Import Port_monad Kit_laws.
Require Simplify.env.Downwards_acc Simplify.env.Downwards_env.
From Simplify.decl Require Bound_name Bound_var Downwards_acc
  Downwards_env Flambda2_types Flambda_debug_uid Flambda_kind Int_ids Name
  Name_mode Variable_.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec FlambdaValueSpec FlambdaHeapSpec FlambdaSemanticsSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaTypingEnv FlambdaTypingEnvSpec
  FlambdaTypingEnvInvariantSpec FlambdaMeetSpec FlambdaMeetKeepsSpec.
From SimplifyAgainstModel Require Export SimplifyValueTextsStatesSpec
  SimplifyNameKindStatesSpec SimplifyDefinitionsStatesSpec
  SimplifyEquationClaimsPortSpec SimplifyReachedSpec SimplifyDeclCallsSpec
  SimplifyTextValuesSpec SimplifyTextCallsSpec SimplifyStateLawsSpec
  SimplifyStateLawsMachineSpec SimplifyExprStateLawsSpec
  SimplifyBindingMachineSpec.
From SimplifyAgainstModel Require SimplifyExprRewriteReadingsSpec.
Import ListNotations.

(* ======================================================================== *)
(* 1. The claims of text, the laws of the texts, the joined field           *)
(* ======================================================================== *)

(* The record holds two claims of text at a reading of expressions [X]: the
   two fields of [binding_texts] (SimplifyBindingSpec.v) in this form. The
   theorems also assume the two claims of [value_text_claims]. *)
Record binding_text_claims (X : expr_readings) : Prop := {
  (* At every fuel and state, a run of [DA.add_variable], followed by
     [da_text], ends as its Rocq text does. The evidence is that of
     [text_da_add_variable]; the text is env/Downwards_acc.v 328 to 331. *)
  bind_text_da_add_variable :
    forall (dacc : Simplify.decl.Downwards_acc.t)
      (x : Simplify.decl.Bound_var.t)
      (ty : Simplify.decl.Flambda2_types.t),
      runs_as_text (Simplify.decl.Downwards_acc.add_variable dacc x ty)
        (da_text X)
        (Simplify.env.Downwards_acc.add_variable (da_text X dacc) x ty);
  (* [DE.add_variable] runs as its Rocq text in the same way, through
     [de_text]. The evidence is that of [text_de_add_variable]; the text is
     env/Downwards_env.v 917 to 931, with 439 to 487. *)
  bind_text_de_add_variable :
    forall (denv : Simplify.decl.Downwards_env.t)
      (x : Simplify.decl.Bound_var.t)
      (ty : Simplify.decl.Flambda2_types.t),
      runs_as_text (Simplify.decl.Downwards_env.add_variable denv x ty)
        (de_text X)
        (Simplify.env.Downwards_env.add_variable (de_text X denv) x ty)
}.

(* This is [gbinding_text_claims] (SimplifyBindingMachineSpec.v) at
   [port_machine] and the reading of expressions of each state. *)
Definition port_binding_text_claims (Xs : ocaml_state -> expr_readings)
    : Prop :=
  gbinding_text_claims port_machine (fun s => da_text (Xs s))
    (fun s => de_text (Xs s)) Simplify.decl.Downwards_acc.add_variable
    Simplify.env.Downwards_acc.add_variable
    Simplify.decl.Downwards_env.add_variable
    Simplify.env.Downwards_env.add_variable.

(* It holds exactly when [binding_text_claims] holds at every state. *)
Definition port_binding_text_claims_iff_statement : Prop :=
  forall Xs : ocaml_state -> expr_readings,
    port_binding_text_claims Xs
    <-> forall s : ocaml_state, binding_text_claims (Xs s).

(* [binding_texts] gives the two claims. *)
Definition texts_give_binding_text_claims_statement : Prop :=
  forall X : expr_readings, binding_texts X -> binding_text_claims X.

(* [text_held_laws] gives the two laws [reading_held]: at a state with [ok]
   that holds an accumulator or an environment, its text is held. *)
Definition text_held_laws_give_two_statement : Prop :=
  forall (St : states) (Xs : ocaml_state -> expr_readings)
    (Ws : ocaml_state -> SimplifyExprRewriteReadingsSpec.rewrite_readings),
    text_held_laws St Xs Ws ->
    reading_held St (fun s => da_text (Xs s))
    /\ reading_held St (fun s => de_text (Xs s)).

(* This is [gdefinition_joined] (SimplifyDefinitionsMachineSpec.v) at
   [port_machine] and the declared calls, the form over a machine of
   [definition_joined] (SimplifyDefinitionsStatesSpec.v). *)
Definition port_definition_joined (St : states)
    (Rs : ocaml_state -> readings)
    (Vs : ocaml_state -> Simplify.decl.Variable_.t -> variable)
    (kind_of : K.t -> flambda_kind) : Prop :=
  gdefinition_joined opaque0 El_o0 opaque1 El_o1 port_machine St
    (dcode_of T.Typing_env.t) (dcode_of Simplify.decl.Bound_var.t)
    (dcode_of Simplify.decl.Bound_name.t) (dcode_of K.t)
    (fun s => port_readings (Rs s)) Vs kind_of
    Simplify.decl.Name_mode.normal Simplify.decl.Bound_var.var
    Simplify.decl.Bound_var.name_mode
    Simplify.decl.Bound_name.create_var T.Typing_env.add_definition
    definition_holds.

(* It holds exactly when [definition_joined] holds at [definition_holds]. *)
Definition port_definition_joined_iff_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings)
    (Vs : ocaml_state -> Simplify.decl.Variable_.t -> variable)
    (kind_of : K.t -> flambda_kind),
    port_definition_joined St Rs Vs kind_of
    <-> definition_joined St Rs Vs kind_of definition_holds.

(* [definitions_claims] gives [definition_joined]. *)
Definition definitions_give_joined_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings)
    (Vs : ocaml_state -> Simplify.decl.Variable_.t -> variable)
    (kind_of : K.t -> flambda_kind),
    definitions_claims St Rs Vs kind_of ->
    definition_joined St Rs Vs kind_of definition_holds.

(* ======================================================================== *)
(* 2. The statement                                                         *)
(* ======================================================================== *)

(* At a reached state [s] that holds [dacc], if [tenv] is a reading of the
   typing environment of the text of [dacc] ([accumulator_typing_env]), it
   is a reading at every later state [s1], with the text taken at [s1]. *)
Definition text_env_carried_statement : Prop :=
  forall (starts : run_start -> Prop) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings),
    type_env_follow (record_states starts) Rs ->
    reading_held (record_states starts) (fun s => da_text (Xs s)) ->
    reading_held (record_states starts) (fun s => de_text (Xs s)) ->
    (forall s : ocaml_state, value_text_claims (Xs s)) ->
    forall (dacc : Simplify.decl.Downwards_acc.t) (tenv : Typing_env.t)
      (s s1 : ocaml_state),
      ok (record_states starts) s ->
      held (record_states starts) s dacc ->
      stays (record_states starts) s s1 ->
      env_reads (Rs s) (accumulator_typing_env (Xs s) dacc) tenv ->
      env_reads (Rs s1) (accumulator_typing_env (Xs s1) dacc) tenv.

(* [d] is the defining expression of the [Let] that binds the variable, and
   [ty] the type that Simplify gives it; the kind of the [Let] is that of
   [ty_m]. [tnm] is a view of the table of names, and [nmr] the reading of
   its descriptions. *)
Definition add_variable_starts_carried_statement : Prop :=
  forall (starts : run_start -> Prop) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Dn : Type) (tnm : table_view Simplify.decl.Name.t Dn)
    (nmr : Dn -> name -> Prop)
    (Vs : ocaml_state -> Simplify.decl.Variable_.t -> variable)
    (kind_of : K.t -> flambda_kind),
    type_env_follow (record_states starts) Rs ->
    reading_held (record_states starts) (fun s => da_text (Xs s)) ->
    reading_held (record_states starts) (fun s => de_text (Xs s)) ->
    (forall s : ocaml_state, value_text_claims (Xs s)) ->
    (forall s : ocaml_state, binding_text_claims (Xs s)) ->
    name_kind_claims (record_states starts) Rs tnm nmr Vs kind_of ->
    definition_joined (record_states starts) Rs Vs kind_of definition_holds ->
    equation_claims (record_states starts) Rs tnm nmr ->
    forall (good good' : Typing_env.t -> static_env -> env -> Prop)
      (dacc : Simplify.decl.Downwards_acc.t)
      (x : Simplify.decl.Bound_var.t) (ty : T.t)
      (tenv : Typing_env.t) (x_m : variable) (ty_m : flambda_type)
      (d : named),
      typing_env_well_formed tenv = true ->
      Typing_env.mem None tenv (Name_var x_m) = false ->
      typing_env_fits tenv ->
      type_fits tenv ty_m ->
      (forall y : variable,
         In y (free_variables ty_m) -> in_scope_in_terms tenv y) ->
      runs_typed tenv d ty_m ->
      good_valid good ->
      type_tags_hold good tenv x_m d ty_m ->
      good_kept_by_binding good good' tenv x_m (FlambdaTypeGrammar.kind ty_m)
        d ->
      if_returns_okp (record_states starts)
        (fun s =>
           env_reads (Rs s) (accumulator_typing_env (Xs s) dacc) tenv
           /\ type_reads (Rs s) ty ty_m
           /\ bound_variable_reads_after (record_states starts) Vs s x x_m)
        (dacc, x, ty)
        (Simplify.decl.Downwards_acc.add_variable dacc x ty)
        (fun _ dacc' s' =>
           exists tenv' : Typing_env.t,
             env_reads (Rs s') (accumulator_typing_env (Xs s') dacc') tenv'
             /\ in_scope_in_terms tenv' x_m
             /\ (forall s1 : ocaml_state,
                   stays (record_states starts) s' s1 ->
                   env_reads (Rs s1) (accumulator_typing_env (Xs s1) dacc')
                     tenv')
             /\ let_starts good good' tenv x_m (FlambdaTypeGrammar.kind ty_m)
                  d tenv').

(* This is the corollary of the theorem that concludes only the reading at
   the state after and [let_starts]. *)
Definition add_variable_starts_states_statement : Prop :=
  forall (starts : run_start -> Prop) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Dn : Type) (tnm : table_view Simplify.decl.Name.t Dn)
    (nmr : Dn -> name -> Prop)
    (Vs : ocaml_state -> Simplify.decl.Variable_.t -> variable)
    (kind_of : K.t -> flambda_kind),
    type_env_follow (record_states starts) Rs ->
    reading_held (record_states starts) (fun s => da_text (Xs s)) ->
    reading_held (record_states starts) (fun s => de_text (Xs s)) ->
    (forall s : ocaml_state, value_text_claims (Xs s)) ->
    (forall s : ocaml_state, binding_text_claims (Xs s)) ->
    name_kind_claims (record_states starts) Rs tnm nmr Vs kind_of ->
    definition_joined (record_states starts) Rs Vs kind_of definition_holds ->
    equation_claims (record_states starts) Rs tnm nmr ->
    forall (good good' : Typing_env.t -> static_env -> env -> Prop)
      (dacc : Simplify.decl.Downwards_acc.t)
      (x : Simplify.decl.Bound_var.t) (ty : T.t)
      (tenv : Typing_env.t) (x_m : variable) (ty_m : flambda_type)
      (d : named),
      typing_env_well_formed tenv = true ->
      Typing_env.mem None tenv (Name_var x_m) = false ->
      typing_env_fits tenv ->
      type_fits tenv ty_m ->
      (forall y : variable,
         In y (free_variables ty_m) -> in_scope_in_terms tenv y) ->
      runs_typed tenv d ty_m ->
      good_valid good ->
      type_tags_hold good tenv x_m d ty_m ->
      good_kept_by_binding good good' tenv x_m (FlambdaTypeGrammar.kind ty_m)
        d ->
      if_returns_okp (record_states starts)
        (fun s =>
           env_reads (Rs s) (accumulator_typing_env (Xs s) dacc) tenv
           /\ type_reads (Rs s) ty ty_m
           /\ bound_variable_reads_after (record_states starts) Vs s x x_m)
        (dacc, x, ty)
        (Simplify.decl.Downwards_acc.add_variable dacc x ty)
        (fun _ dacc' s' =>
           exists tenv' : Typing_env.t,
             env_reads (Rs s') (accumulator_typing_env (Xs s') dacc') tenv'
             /\ let_starts good good' tenv x_m (FlambdaTypeGrammar.kind ty_m)
                  d tenv').

(* ======================================================================== *)
(* 3. The statement over a machine                                          *)
(* ======================================================================== *)

(* This is the whole premise of the theorem over a machine
   ([gbinding_premise], SimplifyBindingMachineSpec.v), at [port_machine], the
   declared calls and the two Rocq texts, at the state [s] of the call. *)
Definition port_binding_premise (St : states)
    (Rs : ocaml_state -> readings) (Xs : ocaml_state -> expr_readings)
    {Dn : Type} (tnm : table_view Simplify.decl.Name.t Dn)
    (nmr : Dn -> name -> Prop)
    (Vs : ocaml_state -> Simplify.decl.Variable_.t -> variable)
    (kind_of : K.t -> flambda_kind)
    (good good' : Typing_env.t -> static_env -> env -> Prop)
    (dacc : Simplify.decl.Downwards_acc.t)
    (x : Simplify.decl.Bound_var.t) (ty : T.t) (tenv : Typing_env.t)
    (x_m : variable) (ty_m : flambda_type) (d : named) (s : ocaml_state)
    : Prop :=
  gbinding_premise opaque0 El_o0 opaque1 El_o1 port_machine St
    (dcode_of Simplify.decl.Downwards_acc.t) (dcode_of T.Typing_env.t)
    (dcode_of T.t) (dcode_of Simple.t)
    (dcode_of Simplify.decl.Bound_var.t) (dcode_of K.t)
    (dcode_of Simplify.decl.Name.t)
    (dcode_of Simplify.decl.Variable_.t)
    (dcode_of Simplify.decl.Bound_name.t)
    (dcode_of Simplify.decl.Downwards_env.t)
    (dcode_of Simplify.env.Downwards_acc.t)
    (dcode_of Simplify.env.Downwards_env.t) Dn
    Simplify.decl.Name_mode.t (fun st => port_readings (Rs st)) tnm nmr
    Vs kind_of Simplify.decl.Name_mode.normal
    (fun st => da_text (Xs st)) (fun st => de_text (Xs st))
    Simplify.env.Downwards_acc.denv
    (fun st denv => denv_typing_env (Xs st) denv)
    Simplify.decl.Downwards_acc.denv
    Simplify.decl.Downwards_env.typing_env
    Simplify.decl.Downwards_acc.add_variable
    Simplify.env.Downwards_acc.add_variable
    Simplify.decl.Downwards_env.add_variable
    Simplify.env.Downwards_env.add_variable Simplify.decl.Name.var
    T.kind Simplify.decl.Bound_var.var
    Simplify.decl.Bound_var.name_mode
    Simplify.decl.Bound_name.create_var T.Typing_env.add_definition
    T.Typing_env.add_equation good good' dacc x ty tenv x_m ty_m d s.

(* This is the theorem stated at each fuel [n] and state [s] of the call,
   with the one premise [port_binding_premise]. *)
Definition add_variable_starts_machine_statement : Prop :=
  forall (starts : run_start -> Prop) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Dn : Type) (tnm : table_view Simplify.decl.Name.t Dn)
    (nmr : Dn -> name -> Prop)
    (Vs : ocaml_state -> Simplify.decl.Variable_.t -> variable)
    (kind_of : K.t -> flambda_kind)
    (good good' : Typing_env.t -> static_env -> env -> Prop)
    (dacc : Simplify.decl.Downwards_acc.t)
    (x : Simplify.decl.Bound_var.t) (ty : T.t) (tenv : Typing_env.t)
    (x_m : variable) (ty_m : flambda_type) (d : named) (n : nat)
    (s : ocaml_state),
    port_binding_premise (record_states starts) Rs Xs tnm nmr Vs kind_of good
      good' dacc x ty tenv x_m ty_m d s ->
    wp (Simplify.decl.Downwards_acc.add_variable dacc x ty)
      (fun dacc' s' =>
         exists tenv' : Typing_env.t,
           env_reads (Rs s') (accumulator_typing_env (Xs s') dacc') tenv'
           /\ in_scope_in_terms tenv' x_m
           /\ (forall s1 : ocaml_state,
                 stays (record_states starts) s' s1 ->
                 env_reads (Rs s1) (accumulator_typing_env (Xs s1) dacc')
                   tenv')
           /\ let_starts good good' tenv x_m (FlambdaTypeGrammar.kind ty_m) d
                tenv')
      any_exn n s.

(* This statement and the theorem are equivalent. *)
Definition binding_machine_statement_iff_statement : Prop :=
  add_variable_starts_machine_statement
  <-> add_variable_starts_carried_statement.

(* ======================================================================== *)
(* 4. The statement of a caller that has the wider premises                 *)
(* ======================================================================== *)

(* [state_laws], the fifteen laws over the states, gives the two laws
   [type_env_follow]. *)
Definition state_laws_give_type_env_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings)
    (tc : table_view Simple.t Simplify.decl.Int_ids.Const.Descr.t)
    (cr : Simplify.decl.Int_ids.Const.Descr.t -> FlambdaIdentifiers.const ->
          Prop)
    (N : Type) (tn : table_view Simple.t N)
    (nr : N -> FlambdaIdentifiers.variable -> Prop)
    (alias_of : K.t -> Simple.t -> M T.t),
    state_laws St Rs tc cr tn nr alias_of -> type_env_follow St Rs.

(* This is the corollary of [add_variable_starts_states_statement] for a
   caller that has [state_laws] and [definitions_claims] in place of
   [type_env_follow] and [definition_joined]. *)
Definition add_variable_starts_fifteen_statement : Prop :=
  forall (starts : run_start -> Prop) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Dn : Type) (tnm : table_view Simplify.decl.Name.t Dn)
    (nmr : Dn -> name -> Prop)
    (Vs : ocaml_state -> Simplify.decl.Variable_.t -> variable)
    (kind_of : K.t -> flambda_kind)
    (tc : table_view Simple.t Simplify.decl.Int_ids.Const.Descr.t)
    (cr : Simplify.decl.Int_ids.Const.Descr.t -> FlambdaIdentifiers.const ->
          Prop)
    (N : Type) (tn : table_view Simple.t N)
    (nr : N -> FlambdaIdentifiers.variable -> Prop),
    state_laws (record_states starts) Rs tc cr tn nr T.alias_type_of ->
    reading_held (record_states starts) (fun s => da_text (Xs s)) ->
    reading_held (record_states starts) (fun s => de_text (Xs s)) ->
    (forall s : ocaml_state, value_text_claims (Xs s)) ->
    (forall s : ocaml_state, binding_text_claims (Xs s)) ->
    name_kind_claims (record_states starts) Rs tnm nmr Vs kind_of ->
    definitions_claims (record_states starts) Rs Vs kind_of ->
    equation_claims (record_states starts) Rs tnm nmr ->
    forall (good good' : Typing_env.t -> static_env -> env -> Prop)
      (dacc : Simplify.decl.Downwards_acc.t)
      (x : Simplify.decl.Bound_var.t) (ty : T.t)
      (tenv : Typing_env.t) (x_m : variable) (ty_m : flambda_type)
      (d : named),
      typing_env_well_formed tenv = true ->
      Typing_env.mem None tenv (Name_var x_m) = false ->
      typing_env_fits tenv ->
      type_fits tenv ty_m ->
      (forall y : variable,
         In y (free_variables ty_m) -> in_scope_in_terms tenv y) ->
      runs_typed tenv d ty_m ->
      good_valid good ->
      type_tags_hold good tenv x_m d ty_m ->
      good_kept_by_binding good good' tenv x_m (FlambdaTypeGrammar.kind ty_m)
        d ->
      if_returns_okp (record_states starts)
        (fun s =>
           env_reads (Rs s) (accumulator_typing_env (Xs s) dacc) tenv
           /\ type_reads (Rs s) ty ty_m
           /\ bound_variable_reads_after (record_states starts) Vs s x x_m)
        (dacc, x, ty)
        (Simplify.decl.Downwards_acc.add_variable dacc x ty)
        (fun _ dacc' s' =>
           exists tenv' : Typing_env.t,
             env_reads (Rs s') (accumulator_typing_env (Xs s') dacc') tenv'
             /\ let_starts good good' tenv x_m (FlambdaTypeGrammar.kind ty_m)
                  d tenv').

(* ======================================================================== *)
(* 5. Five premises of the binding that name no state                       *)
(* ======================================================================== *)

(* These are five premises on the model, for a theorem that concludes
   [result_binds] at the state after: those of [binds_premises]
   (SimplifyResultBindsSpec.v) other than the reading of the bound variable
   and [binding_keeps]. *)
Definition binds_premises_states
    (good good' : Typing_env.t -> static_env -> env -> Prop)
    (tenv : Typing_env.t) (x_m : variable) (d : named)
    (kind_m : flambda_kind) : Prop :=
  Typing_env.mem None tenv (Name_var x_m) = false
  /\ typing_env_well_formed tenv = true
  /\ typing_env_fits tenv
  /\ good_valid good
  /\ good_kept_by_binding good good' tenv x_m kind_m d.
