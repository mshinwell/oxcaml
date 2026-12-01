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


(* THE BINDING OF THE VARIABLE OF A RESULT, IN THE FORM OF THE STATES:
   the statement of [add_variable_starts] of SimplifyBindingSpec.v
   STATED AGAIN, AT THE STATES OF RECORD; the first theorem stays as it
   is. And five conditions of no state on the binding, in one form
   ([binds_premises_states]): not the whole of what the theorem asks
   of the model's values, which is nine.

   THE STATEMENTS OF THIS FILE.
   - [add_variable_starts_carried_statement]: THE THEOREM. Of the
     environment that the accumulator returned reads as, it says three
     things: the [Let] starts ([let_starts]); THE VARIABLE IS IN SCOPE
     IN TERMS under it; and THE TYPING ENVIRONMENT OF THE TEXT OF THE
     ACCUMULATOR RETURNED READS AS IT AT EVERY STATE THAT COMES AFTER
     the state after the call, the text read at that later state.
   - [add_variable_starts_states_statement]: the same premises, and of
     the conclusion the reading at the state after and [let_starts]
     alone. A COROLLARY of the theorem: it concludes less.
   - [add_variable_starts_fifteen_statement]: the statement of a
     caller that has the fifteen laws and the group of the
     definitions whole. A COROLLARY of the corollary.
   - [text_env_carried_statement]: the reading of the typing
     environment of the text of ANY accumulator held is carried to a
     later state. The theorem uses it for the accumulator returned.

   THE TWO THINGS THAT THE THEOREM SAYS BESIDE [let_starts].
   - IN SCOPE. The claim of the equation says that the simples that
     may occur in terms under the environment that it answers are
     those of the environment given; the claim of the definition, that
     they are those of the model's definition of the variable at the
     normal mode; and under that one the variable is in scope (a
     theorem of the model). No premise is added.
   - CARRIED TO THE LATER STATES ([text_env_carried_statement]). TWO
     STEPS. (1) THE TYPING ENVIRONMENT OF THE TEXT OF AN ACCUMULATOR
     READS THE SAME WHICHEVER STATE THE TEXT IS READ AT. WHAT THIS
     RESTS ON: each of the two claims of text of a value, at the
     reading of expressions of ONE state, IS ASKED AT EVERY FUEL AND
     EVERY STATE: it says what a declared call returns from any state.
     So the readings of expressions of two states, which both have
     the claims, name the value that one and the same run returns. A
     claim asked, for the reading of a state, at that state only
     would not give this. (2) The typing environment of the text read
     at the earlier state is held there (the two laws that the text
     of a value held is held) and its reading follows the states
     ([type_env_follow]). NO LAW THAT THE READINGS OF EXPRESSIONS
     FOLLOW THE STATES IS TAKEN.
     WHAT IS NOT IN IT: that an accumulator met later IS the
     accumulator returned. A caller that takes the accumulator out of
     a result owes that it is this one. And nothing is said of a
     state of another history.

   WHAT IS THE SAME. The function, [DA.add_variable]; what it gives
   the [Let] ([let_starts], FlambdaModelExitsSpec.v); the premises
   that are of the model alone (the environment is well formed and
   fits, the type fits, [runs_typed], [good_valid], [type_tags_hold],
   [good_kept_by_binding]), which are the definitions of
   SimplifyBindingSpec.v used as they are. The head of that file says
   what the statement does not say; all of it holds here.

   WHAT CHANGES.
   - THE STATES. The statement is of the states of record
     ([record_states starts], SimplifyTextCallsSpec.v): from every
     state reached from the starts of Simplify by the list of record
     that holds the accumulator, the bound variable and the type, and
     at which the accumulator and the type read, if [DA.add_variable]
     returns, the conclusion holds of the accumulator returned, READ
     AT THE STATE AFTER.
   - THE READINGS are those of each state ([Rs]; of a variable [Vs];
     of expressions [Xs]). A NAME IS READ THROUGH A VIEW OF ITS TABLE
     ([tnm] and [nmr]). The type is read at the state of the call.
   - NO PREMISE NAMES THE LANDED READING OF AN ACCUMULATOR. The
     landed predicate [accumulator_reads] is two declared calls asked
     at every state and fuel. The start condition and the conclusion
     do not take it, and no other premise names it (see THE LAWS
     below: the law of the fifteen that speaks through it is not
     taken). What ties an accumulator to those two calls is the two
     claims of text of a value, which say outright what the two calls
     return. In the place of [accumulator_reads]: THE TYPING
     ENVIRONMENT OF THE TEXT OF THE ACCUMULATOR
     ([accumulator_typing_env], SimplifyBindingSpec.v) reads as an
     environment of the model ([env_reads]). Of the accumulator
     given: its text is read at the state of the call, and the typing
     environment of that text reads at that state. Of the accumulator
     returned: its text is read at the state after, and the typing
     environment of that text reads at the state after. Under the two
     claims of text of a value the two predicates give each other
     ([accumulator_gives_text_env], [text_env_gives_accumulator],
     SimplifyValueTextsStatesSpec.v).
   - THE GROUPS OF CLAIMS ABOUT CALLS, each in the form of the states:
     the name of a variable and the kind of a type
     ([name_kind_claims], SimplifyNameKindStatesSpec.v); THE
     DEFINITION, ITS JOINED FIELD ALONE ([definition_joined],
     SimplifyDefinitionsStatesSpec.v): there is ONE reading, at the
     state after, of the environment that the definition answers,
     with the four properties. The group [definitions_claims] of
     that file has two fields; the other one (a bound variable made
     reads as its variable) is not used by the proof and is NOT
     TAKEN; the group gives the field ([definitions_give_joined]).
     The adding of an equation ([equation_claims],
     SimplifyEquationClaimsPortSpec.v), one field in the same form.
     In the place of the landed [definitions] and [environments]. The
     function makes no meet of its own and asks no unknown type of a
     subkind.
   - THE CLAIMS OF TEXT: FOUR, each in its landed form, at the
     reading of expressions of every state. TWO ARE THE CLAIMS OF TEXT
     OF A VALUE ([value_text_claims], SimplifyValueTextsStatesSpec.v:
     the environment of an accumulator, the typing environment of an
     environment), stated there once for every unit that takes them.
     TWO ARE THE UNIT'S OWN ([binding_text_claims], below:
     [DA.add_variable] and [DE.add_variable] run as their texts), the
     two of the landed group [binding_texts]. THE FOUR ARE TAKEN IN
     THE PLACE OF THE LANDED GROUPS [texts] AND [binding_texts] WHOLE.
   - THE LAWS: TWO LAWS OVER THE STATES, AND NOT THE FIFTEEN: the
     reading of a type and of an environment follows the states
     ([type_env_follow], SimplifyStatesSpec.v), the two that the
     proof uses, to carry a reading of an environment and of a type
     to a later state. THE GROUP [state_laws] IS NOT TAKEN; it gives
     the two ([state_laws_give_type_env]). So the statement has no
     view of the simples, no reading of numbers, no alias, AND NOT
     THE LAW [accumulator_follows], which compares
     [accumulator_reads] at two states and so speaks through two
     declared calls at every fuel and from every state. The
     statement of a caller that has the fifteen and the group of the
     definitions whole is a corollary
     ([add_variable_starts_fifteen]). And THE TEXT
     OF A VALUE HELD IS HELD, of two texts ([reading_held],
     SimplifyExprStateLawsSpec.v): the text of an accumulator and the
     text of an environment. ASSUMED, the two. They are two of the
     nine fields of the group [text_held_laws] of that file, which
     gives them ([text_held_laws_give_two]); the statement takes
     none of the seven others and no reading of rewrites.
     WHY THE TWO: the text of [DE.add_variable]
     (env/Downwards_env.v 439 to 487 and 917 to 931) gives four
     fields of the record of the environment of the accumulator to a
     declared call (the replay history, the lifted variables, the
     variables defined by scope, the variables defined at toplevel);
     no call answers them, and a call of the list keeps the states
     only from a state that holds its inputs. With the two records
     held, their fields are held by their projections, which are in
     the list.
   - NO CLAIM SAYS THAT A CALL KEEPS THE STATES: each declared call
     that the text of the function makes is shown in the list of
     record. [DA.add_variable] itself is a call of the list, so it
     keeps the states of record and this statement needs no companion.
   - THE BOUND VARIABLE reads FROM THE STATES OF RECORD THAT COME
     AFTER THE STATE OF THE CALL ([bound_variable_reads_after], at
     that state): it is part of what is asked of the state of the
     call, and nothing is asked of a state of another history.
   - THE PREMISE [binding_keeps] IS NOT TAKEN. The first theorem
     takes it (what the equation answers keeps the environment that
     the definition answered) and its proof does not use what it
     gives: that the inputs of the equation fit comes from the
     keeping that the definition claims, and what the equation keeps
     is no part of the conclusion. So this statement asks less than
     the first one would in this form, and [binds_premises_states]
     has no premise on the types that a function may give.
   - NO LAW THAT THE READINGS OF EXPRESSIONS FOLLOW THE STATES IS
     TAKEN. The walk reads the text of the accumulator given at the
     state of the call only. The text of the accumulator returned is
     read at the state after, and at each later state, by the two
     claims of text of a value at that state, through the two
     declared calls that they name.

   THE STATEMENT OVER A MACHINE
   ([add_variable_starts_machine_statement]): the theorem with ONE
   PREMISE, the instance at the machine of the text
   ([port_binding_premise]) of the one conjunction over a machine
   [gbinding_premise] (SimplifyBindingMachineSpec.v). No premise of
   it is in a form over [M]. THE TWO STATEMENTS ARE ONE
   ([binding_machine_statement_iff_statement]). That conjunction
   holds, of a toy machine that has a maker, at a start
   (SimplifyBindingJointExample.v). THE CONJUNCTION IS THAT OF THE
   STATEMENT THAT CONCLUDES LESS: the theorem adds no premise.

   WHAT IS ASKED AT EVERY STATE, NOT FROM THE STATES OF RECORD: THE
   FOUR CLAIMS OF TEXT. They are FOUR DIRECT EQUALITIES OF RUNS WITH
   NO GUARD: each says, of every fuel and every state, HOW THE RUN OF
   A DECLARED CALL ENDS. The two of a value say that the call returns
   a projection of the text of its argument and leaves the state as
   it was. The unit's own two say that a declared function runs as
   its text: the same end, be it a return, a raise or a run out of
   fuel; they do not say that the function returns. NO OTHER
   PREMISE OF THIS STATEMENT ASKS A CALL FROM EVERY STATE. The two
   laws are of a value held at a state and of a state that comes
   after it; the two laws of the texts are of a value held at a
   state with [ok]; the claims about calls are asked from the states
   with [ok] that hold their inputs (the second call of the
   definition, from those after the end of the first); and no
   premise names [accumulator_reads]. HOW THAT WAS CHECKED is in the
   record of the cut (a search of what the statement names). The two
   laws of [state_laws] on its views, which are of every entry of a
   table with no guard of what is held, are not taken either.

   REACH: reach not shown. No count of the premises of this statement
   on a run of the compiler exists.

   The proof is in SimplifyBindingStatesProofs.v. This file follows no
   file of the compiler: the lines that it names as read are named,
   and none is taken. *)

From Stdlib Require Import ZArith Bool List.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.env.Downwards_acc SimplifyPort.env.Downwards_env.
From SimplifyPort.decl Require Bound_name Bound_var Downwards_acc
  Downwards_env Flambda2_types Flambda_debug_uid Flambda_kind Int_ids Name
  Name_mode Variable_.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaMapSpec FlambdaValueSpec FlambdaHeapSpec FlambdaSemanticsSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaTypingEnv FlambdaTypingEnvSpec
  FlambdaTypingEnvInvariantSpec FlambdaMeetSpec FlambdaMeetKeepsSpec.
From SimplifyPortAgainstModel Require Export SimplifyValueTextsStatesSpec
  SimplifyNameKindStatesSpec SimplifyDefinitionsStatesSpec
  SimplifyEquationClaimsPortSpec SimplifyReachedSpec SimplifyDeclCallsSpec
  SimplifyTextValuesSpec SimplifyTextCallsSpec SimplifyStateLawsSpec
  SimplifyStateLawsMachineSpec SimplifyExprStateLawsSpec
  SimplifyBindingMachineSpec.
From SimplifyPortAgainstModel Require SimplifyExprRewriteReadingsSpec.
Import ListNotations.

(* ======================================================================== *)
(* 1. The claims of text, the laws of the texts, the joined field           *)
(* ======================================================================== *)

(* THE UNIT'S OWN TWO CLAIMS OF TEXT, at a reading of expressions: the
   two of the landed group [binding_texts] (SimplifyBindingSpec.v),
   each in its landed form. THE CLAIMS ARE ASSUMED, NOT PROVED. The
   two claims of text of a value that the proof uses too are the
   group [value_text_claims] (SimplifyValueTextsStatesSpec.v). *)
Record binding_text_claims (X : expr_readings) : Prop := {
  (* [DA.add_variable] runs as its text. *)
  (* ASSUMED. The evidence of [text_da_add_variable] of the group
     [binding_texts]: the text is env/Downwards_acc.v 328 to 331; what
     was compared is said there. *)
  bind_text_da_add_variable :
    forall (dacc : SimplifyPort.decl.Downwards_acc.t)
      (x : SimplifyPort.decl.Bound_var.t)
      (ty : SimplifyPort.decl.Flambda2_types.t),
      runs_as_text (SimplifyPort.decl.Downwards_acc.add_variable dacc x ty)
        (da_text X)
        (SimplifyPort.env.Downwards_acc.add_variable (da_text X dacc) x ty);
  (* [DE.add_variable] runs as its text. *)
  (* ASSUMED. The evidence of [text_de_add_variable] of the group
     [binding_texts]: the text is env/Downwards_env.v 917 to 931, with
     439 to 487; what was compared is said there. *)
  bind_text_de_add_variable :
    forall (denv : SimplifyPort.decl.Downwards_env.t)
      (x : SimplifyPort.decl.Bound_var.t)
      (ty : SimplifyPort.decl.Flambda2_types.t),
      runs_as_text (SimplifyPort.decl.Downwards_env.add_variable denv x ty)
        (de_text X)
        (SimplifyPort.env.Downwards_env.add_variable (de_text X denv) x ty)
}.

(* THE INSTANCE OF THE TWO CLAIMS OVER A MACHINE
   ([gbinding_text_claims], SimplifyBindingMachineSpec.v): at the
   machine of the text, the declared calls and the two functions of
   the text, with the reading of expressions of each state. *)
Definition port_binding_text_claims (Xs : ocaml_state -> expr_readings)
    : Prop :=
  gbinding_text_claims port_machine (fun s => da_text (Xs s))
    (fun s => de_text (Xs s)) SimplifyPort.decl.Downwards_acc.add_variable
    SimplifyPort.env.Downwards_acc.add_variable
    SimplifyPort.decl.Downwards_env.add_variable
    SimplifyPort.env.Downwards_env.add_variable.

(* The instance is the group at the reading of every state. *)
Definition port_binding_text_claims_iff_statement : Prop :=
  forall Xs : ocaml_state -> expr_readings,
    port_binding_text_claims Xs
    <-> forall s : ocaml_state, binding_text_claims (Xs s).

(* The landed group of text gives the two claims. *)
Definition texts_give_binding_text_claims_statement : Prop :=
  forall X : expr_readings, binding_texts X -> binding_text_claims X.

(* The group of the laws of the texts gives the two laws that the
   statement takes. *)
Definition text_held_laws_give_two_statement : Prop :=
  forall (St : states) (Xs : ocaml_state -> expr_readings)
    (Ws : ocaml_state -> SimplifyExprRewriteReadingsSpec.rewrite_readings),
    text_held_laws St Xs Ws ->
    reading_held St (fun s => da_text (Xs s))
    /\ reading_held St (fun s => de_text (Xs s)).

(* THE JOINED FIELD OF THE DEFINITION, ALONE. The statement takes
   [definition_joined] (SimplifyDefinitionsStatesSpec.v) and not the
   group [definitions_claims] of that file, whose other field the
   proof does not use. ITS INSTANCE OVER A MACHINE
   ([gdefinition_joined], SimplifyDefinitionsMachineSpec.v): at the
   machine of the text, the codes of the declared types, the readings
   of each state, the declared normal mode and the declared calls. *)
Definition port_definition_joined (St : states)
    (Rs : ocaml_state -> readings)
    (Vs : ocaml_state -> SimplifyPort.decl.Variable_.t -> variable)
    (kind_of : K.t -> flambda_kind) : Prop :=
  gdefinition_joined opaque0 El_o0 opaque1 El_o1 port_machine St
    (dcode_of T.Typing_env.t) (dcode_of SimplifyPort.decl.Bound_var.t)
    (dcode_of SimplifyPort.decl.Bound_name.t) (dcode_of K.t)
    (fun s => port_readings (Rs s)) Vs kind_of
    SimplifyPort.decl.Name_mode.normal SimplifyPort.decl.Bound_var.var
    SimplifyPort.decl.Bound_var.name_mode
    SimplifyPort.decl.Bound_name.create_var T.Typing_env.add_definition
    definition_holds.

(* The instance is the field in the form of the states. *)
Definition port_definition_joined_iff_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings)
    (Vs : ocaml_state -> SimplifyPort.decl.Variable_.t -> variable)
    (kind_of : K.t -> flambda_kind),
    port_definition_joined St Rs Vs kind_of
    <-> definition_joined St Rs Vs kind_of definition_holds.

(* THE GROUP GIVES THE FIELD: a caller that has the group of the
   definitions whole has what the statement takes. *)
Definition definitions_give_joined_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings)
    (Vs : ocaml_state -> SimplifyPort.decl.Variable_.t -> variable)
    (kind_of : K.t -> flambda_kind),
    definitions_claims St Rs Vs kind_of ->
    definition_joined St Rs Vs kind_of definition_holds.

(* ======================================================================== *)
(* 2. The statement                                                         *)
(* ======================================================================== *)

(* THE READING OF THE TYPING ENVIRONMENT OF THE TEXT OF AN ACCUMULATOR
   HELD IS CARRIED TO A LATER STATE: where, at a state of record that
   holds the accumulator, the typing environment of its text read
   there reads as [tenv], at every state that comes after it the
   typing environment of its text READ AT THAT LATER STATE reads as
   [tenv]. Under the two laws of the reading of a type and of an
   environment, the two laws that the text of a value held is held,
   and the two claims of text of a value at the reading of
   expressions of every state. *)
Definition text_env_carried_statement : Prop :=
  forall (starts : run_start -> Prop) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings),
    type_env_follow (record_states starts) Rs ->
    reading_held (record_states starts) (fun s => da_text (Xs s)) ->
    reading_held (record_states starts) (fun s => de_text (Xs s)) ->
    (forall s : ocaml_state, value_text_claims (Xs s)) ->
    forall (dacc : SimplifyPort.decl.Downwards_acc.t) (tenv : Typing_env.t)
      (s s1 : ocaml_state),
      ok (record_states starts) s ->
      held (record_states starts) s dacc ->
      stays (record_states starts) s s1 ->
      env_reads (Rs s) (accumulator_typing_env (Xs s) dacc) tenv ->
      env_reads (Rs s1) (accumulator_typing_env (Xs s1) dacc) tenv.

(* THE THEOREM. [d] is the defining expression of the [Let] that binds
   the variable; [ty] is the type that Simplify gives the variable,
   which reads as [ty_m] at the state of the call; the kind of the
   [Let] is the kind of that type. Of the environment [tenv'] that
   the accumulator returned reads as at the state after: the variable
   is in scope in terms under it; the accumulator returned reads as
   it at every state that comes after; the [Let] starts. *)
Definition add_variable_starts_carried_statement : Prop :=
  forall (starts : run_start -> Prop) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Dn : Type) (tnm : table_view SimplifyPort.decl.Name.t Dn)
    (nmr : Dn -> name -> Prop)
    (Vs : ocaml_state -> SimplifyPort.decl.Variable_.t -> variable)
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
      (dacc : SimplifyPort.decl.Downwards_acc.t)
      (x : SimplifyPort.decl.Bound_var.t) (ty : T.t)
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
        (SimplifyPort.decl.Downwards_acc.add_variable dacc x ty)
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

(* THE STATEMENT THAT CONCLUDES LESS: the same premises; of the
   environment, the reading at the state after and [let_starts] alone.
   A COROLLARY OF THE THEOREM. *)
Definition add_variable_starts_states_statement : Prop :=
  forall (starts : run_start -> Prop) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Dn : Type) (tnm : table_view SimplifyPort.decl.Name.t Dn)
    (nmr : Dn -> name -> Prop)
    (Vs : ocaml_state -> SimplifyPort.decl.Variable_.t -> variable)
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
      (dacc : SimplifyPort.decl.Downwards_acc.t)
      (x : SimplifyPort.decl.Bound_var.t) (ty : T.t)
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
        (SimplifyPort.decl.Downwards_acc.add_variable dacc x ty)
        (fun _ dacc' s' =>
           exists tenv' : Typing_env.t,
             env_reads (Rs s') (accumulator_typing_env (Xs s') dacc') tenv'
             /\ let_starts good good' tenv x_m (FlambdaTypeGrammar.kind ty_m)
                  d tenv').

(* ======================================================================== *)
(* 3. The statement over a machine                                          *)
(* ======================================================================== *)

(* THE WHOLE PREMISE OF THE THEOREM AT THE MACHINE OF THE TEXT: the
   instance of the one conjunction over a machine ([gbinding_premise],
   SimplifyBindingMachineSpec.v) at the codes of the declared types
   and of the two records of the text, the readings of each state, the
   declared normal mode, the declared calls and the two functions of
   the text. *)
Definition port_binding_premise (St : states)
    (Rs : ocaml_state -> readings) (Xs : ocaml_state -> expr_readings)
    {Dn : Type} (tnm : table_view SimplifyPort.decl.Name.t Dn)
    (nmr : Dn -> name -> Prop)
    (Vs : ocaml_state -> SimplifyPort.decl.Variable_.t -> variable)
    (kind_of : K.t -> flambda_kind)
    (good good' : Typing_env.t -> static_env -> env -> Prop)
    (dacc : SimplifyPort.decl.Downwards_acc.t)
    (x : SimplifyPort.decl.Bound_var.t) (ty : T.t) (tenv : Typing_env.t)
    (x_m : variable) (ty_m : flambda_type) (d : named) (s : ocaml_state)
    : Prop :=
  gbinding_premise opaque0 El_o0 opaque1 El_o1 port_machine St
    (dcode_of SimplifyPort.decl.Downwards_acc.t) (dcode_of T.Typing_env.t)
    (dcode_of T.t) (dcode_of Simple.t)
    (dcode_of SimplifyPort.decl.Bound_var.t) (dcode_of K.t)
    (dcode_of SimplifyPort.decl.Name.t)
    (dcode_of SimplifyPort.decl.Variable_.t)
    (dcode_of SimplifyPort.decl.Bound_name.t)
    (dcode_of SimplifyPort.decl.Downwards_env.t)
    (dcode_of SimplifyPort.env.Downwards_acc.t)
    (dcode_of SimplifyPort.env.Downwards_env.t) Dn
    SimplifyPort.decl.Name_mode.t (fun st => port_readings (Rs st)) tnm nmr
    Vs kind_of SimplifyPort.decl.Name_mode.normal
    (fun st => da_text (Xs st)) (fun st => de_text (Xs st))
    SimplifyPort.env.Downwards_acc.denv
    (fun st denv => denv_typing_env (Xs st) denv)
    SimplifyPort.decl.Downwards_acc.denv
    SimplifyPort.decl.Downwards_env.typing_env
    SimplifyPort.decl.Downwards_acc.add_variable
    SimplifyPort.env.Downwards_acc.add_variable
    SimplifyPort.decl.Downwards_env.add_variable
    SimplifyPort.env.Downwards_env.add_variable SimplifyPort.decl.Name.var
    T.kind SimplifyPort.decl.Bound_var.var
    SimplifyPort.decl.Bound_var.name_mode
    SimplifyPort.decl.Bound_name.create_var T.Typing_env.add_definition
    T.Typing_env.add_equation good good' dacc x ty tenv x_m ty_m d s.

(* THE STATEMENT WITH THAT CONJUNCTION AS ITS ONE PREMISE: no premise
   of it is in a form over [M]. *)
Definition add_variable_starts_machine_statement : Prop :=
  forall (starts : run_start -> Prop) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Dn : Type) (tnm : table_view SimplifyPort.decl.Name.t Dn)
    (nmr : Dn -> name -> Prop)
    (Vs : ocaml_state -> SimplifyPort.decl.Variable_.t -> variable)
    (kind_of : K.t -> flambda_kind)
    (good good' : Typing_env.t -> static_env -> env -> Prop)
    (dacc : SimplifyPort.decl.Downwards_acc.t)
    (x : SimplifyPort.decl.Bound_var.t) (ty : T.t) (tenv : Typing_env.t)
    (x_m : variable) (ty_m : flambda_type) (d : named) (n : nat)
    (s : ocaml_state),
    port_binding_premise (record_states starts) Rs Xs tnm nmr Vs kind_of good
      good' dacc x ty tenv x_m ty_m d s ->
    wp (SimplifyPort.decl.Downwards_acc.add_variable dacc x ty)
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

(* The statement over a machine and the theorem are one. *)
Definition binding_machine_statement_iff_statement : Prop :=
  add_variable_starts_machine_statement
  <-> add_variable_starts_carried_statement.

(* ======================================================================== *)
(* 4. The statement of a caller that has the wider premises                 *)
(* ======================================================================== *)

(* THE FIFTEEN LAWS GIVE THE TWO: a caller that has the group of the
   laws over the states has what the statement takes. *)
Definition state_laws_give_type_env_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings)
    (tc : table_view Simple.t SimplifyPort.decl.Int_ids.Const.Descr.t)
    (cr : SimplifyPort.decl.Int_ids.Const.Descr.t -> FlambdaModel.const ->
          Prop)
    (N : Type) (tn : table_view Simple.t N)
    (nr : N -> FlambdaModel.variable -> Prop)
    (alias_of : K.t -> Simple.t -> M T.t),
    state_laws St Rs tc cr tn nr alias_of -> type_env_follow St Rs.

(* THE STATEMENT WITH THE FIFTEEN LAWS AND THE GROUP OF THE DEFINITIONS
   WHOLE, in the place of the two laws and of the joined field: the
   statement of the cut before this one. A COROLLARY of
   [add_variable_starts_states], by the two statements that the wider
   premises give the ones taken. *)
Definition add_variable_starts_fifteen_statement : Prop :=
  forall (starts : run_start -> Prop) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Dn : Type) (tnm : table_view SimplifyPort.decl.Name.t Dn)
    (nmr : Dn -> name -> Prop)
    (Vs : ocaml_state -> SimplifyPort.decl.Variable_.t -> variable)
    (kind_of : K.t -> flambda_kind)
    (tc : table_view Simple.t SimplifyPort.decl.Int_ids.Const.Descr.t)
    (cr : SimplifyPort.decl.Int_ids.Const.Descr.t -> FlambdaModel.const ->
          Prop)
    (N : Type) (tn : table_view Simple.t N)
    (nr : N -> FlambdaModel.variable -> Prop),
    state_laws (record_states starts) Rs tc cr tn nr T.alias_type_of ->
    reading_held (record_states starts) (fun s => da_text (Xs s)) ->
    reading_held (record_states starts) (fun s => de_text (Xs s)) ->
    (forall s : ocaml_state, value_text_claims (Xs s)) ->
    (forall s : ocaml_state, binding_text_claims (Xs s)) ->
    name_kind_claims (record_states starts) Rs tnm nmr Vs kind_of ->
    definitions_claims (record_states starts) Rs Vs kind_of ->
    equation_claims (record_states starts) Rs tnm nmr ->
    forall (good good' : Typing_env.t -> static_env -> env -> Prop)
      (dacc : SimplifyPort.decl.Downwards_acc.t)
      (x : SimplifyPort.decl.Bound_var.t) (ty : T.t)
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
        (SimplifyPort.decl.Downwards_acc.add_variable dacc x ty)
        (fun _ dacc' s' =>
           exists tenv' : Typing_env.t,
             env_reads (Rs s') (accumulator_typing_env (Xs s') dacc') tenv'
             /\ let_starts good good' tenv x_m (FlambdaTypeGrammar.kind ty_m)
                  d tenv').

(* ======================================================================== *)
(* 5. Five conditions of no state on the binding, in one form               *)
(* ======================================================================== *)

(* FIVE CONDITIONS OF NO STATE, for a theorem that concludes
   [result_binds] at the state after: [binds_premises]
   (SimplifyResultBindsSpec.v) WITHOUT THE BOUND VARIABLE, which is
   read from the states after the state of the call and is asked of
   that state ([bound_variable_reads_after]), and without
   [binding_keeps]. THEY ARE NOT THE WHOLE OF WHAT
   [add_variable_starts_states] ASKS OF THE MODEL'S VALUES: it asks
   nine (these five, and that the type fits, that its free variables
   are in scope, [runs_typed] and [type_tags_hold]), and it asks its
   claims and its start condition beside. No theorem of a result
   that takes this package is stated here. *)
Definition binds_premises_states
    (good good' : Typing_env.t -> static_env -> env -> Prop)
    (tenv : Typing_env.t) (x_m : variable) (d : named)
    (kind_m : flambda_kind) : Prop :=
  Typing_env.mem None tenv (Name_var x_m) = false
  /\ typing_env_well_formed tenv = true
  /\ typing_env_fits tenv
  /\ good_valid good
  /\ good_kept_by_binding good good' tenv x_m kind_m d.
