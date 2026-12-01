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

(* CR mshinwell: the field [bound_type_tagged_zero_ok] asks two calls,
   the number 0 at a width and then the type of one tagged immediate, in
   the order in which the compiler's text of the unit result makes them.
   It is a predicate of these proofs, and not a transcription of that
   text as a function (PROVENANCE.md has the row). This file has the MIT
   header of an original file: are more credits owed? *)

(* A STORE TO A FIELD OF A BLOCK
   WITH ITS RESULT BOUND ([simplify_block_set] of Simplify,
   Simplify_binary_primitive.v) AT THE MACHINE OF SIMPLIFY'S ROCQ TEXT:
   THE STATEMENT, AND ITS WHOLE PREMISE. NOTHING IS PROVED HERE. The
   statement ([block_set_bound_statement]), its corollary and the
   statement over a machine are proved in
   SimplifyBlockSetBoundStatesProofs.v; the bridges, which carry a
   claim from one way of writing it to another, or from a wider claim
   to a narrower one, in SimplifyBlockSetBoundStatesPremiseProofs.v.

   IT STATES AGAIN, in the form of the codes and of the states of
   record, the landed [simplify_block_set_binds_statement]
   (SimplifyBlockSetSpec.v 183).

   THE STATEMENT, IN ONE SENTENCE: at the states of record, under the
   groups, for every reading [B] of the access to a block and every
   two properties [good] and [good'] of the valuations, from a state
   with [ok] that holds the accumulator, the term and the variable
   and at which the inputs read, IF THE FUNCTION RETURNS a result [r]
   at a state [s'], then [r] gives the [Let] what its rules take,
   READ AT [s'] ([result_binds_as_text]), and [r] does not ask for
   reification. THE CONCLUSION OF THE LANDED STATEMENT, read at [s'],
   FOLLOWS ([block_set_binds_scoped_statement], a corollary).

   WHAT [result_binds_as_text] SAYS OF A RESULT, at the state [s']: it
   is not rewritten; if it is Invalid, the store has no value; if it
   has a term, the term reads AT [s'] as some defining expression
   that the store runs as, and there is ONE environment [tenv'] such
   that the typing environment of the text of the accumulator of
   the result reads as [tenv'] at [s'], the variable is in scope in
   terms under [tenv'], that accumulator reads as [tenv'] at every
   state of record that comes after [s'], and the [Let] starts
   ([let_starts]). IT IS THE FORM OF ANOTHER WRITER'S UNIT
   ([result_binds_text], SimplifyPhysBoundStatesSpec.v, not among
   the files of this unit), WITH THE READING OF THE TERM GIVEN, as the
   landed [result_binds_as] is the landed [result_binds] with the
   reading of the term given. THE TERM IS READ BY
   [block_result_term_reads]: a load or a store that reads.

   AGAINST THE LANDED STATEMENT: THE FIVE GROUPS AND WHAT IS IN THEIR
   PLACE. The landed statement takes [texts] (10 fields),
   [binding_texts] (2), [definitions] (8), [environments] (14) and
   [block_access] (7): 41 fields, each asked at every fuel and from
   every state. HERE:
    - of [block_access]: THREE CLAIMS ([block_set_bound_claims]), in
      the form of the states: the declared [SPR.create_unit] returns
      as its text (the landed field [text_create_unit]); the type
      of the one tagged immediate 0 (the landed
      [type_this_tagged_zero]); the record of a term (the landed
      [named_of_term]). ITS FOUR OTHER FIELDS ARE NOT TAKEN (they are
      of the load);
    - of [texts], [binding_texts], [definitions], [environments]:
      WHAT THE BINDING TAKES, as the unit of the binding has it
      (SimplifyBindingStatesSpec.v, [add_variable_starts_carried]):
      the two claims of text of a value and the two of the adding
      of a variable, at the reading of expressions of every state;
      the name of a variable and the kind of a type; the
      definition; the equation;
    - AND THE LAWS, which the landed statement has not: the five
      laws that the readings follow the states, and the two that
      the text of a value held is held.
   The landed group [block_access] at one reading gives the three
   claims at that reading taken at every state
   ([block_access_gives_claims_statement]).

   AGAINST THE LANDED PREMISES ON THE INPUTS. The landed
   [block_set_inputs_read] reads the accumulator by the landed
   reading (two declared calls, from every state); HERE THE TYPING
   ENVIRONMENT OF THE TEXT OF THE ACCUMULATOR reads as the
   environment, at the state of the call
   ([block_set_inputs_read_text]; it gives the landed one:
   [block_set_inputs_read_of_text_statement]). Of the seven parts
   of the landed [binds_premises]: five are of no state and are
   asked as they are ([binds_premises_states]); the reading of the
   bound variable is asked FROM THE STATES AFTER THE STATE OF THE CALL
   ([bound_variable_reads_after]); [binding_keeps] IS NOT ASKED (the
   claims of the binding are in its place).

   WHAT IS ASKED AT EVERY STATE. Each of the three claims is asked
   from EVERY state of record with [ok] that holds the inputs of its
   call. The claims of the binding on the name, the kind, the
   definition and the equation are in the form of the states too,
   each with the guards that its file displays. THE FOUR CLAIMS OF
   TEXT OF THE BINDING (two of a value, two of the adding of a
   variable) HAVE NO SUCH GUARD: each is in its landed form, asked at
   every fuel and from every state, and it is asked at the reading
   of expressions of every state. Each law has its displayed guards
   of [ok], [held] and [stays]. Only the start
   ([block_set_bound_start]) is of the state of the call.

   THE LANDED DISPATCHER OF THE BINARY PRIMITIVES DOES NOT TAKE THE
   LANDED STATEMENT: it leaves a store to a block NOT COVERED
   (SimplifyBinaryPrimitiveBindsSpec.v 191 to 195). No census of the
   uses of the landed statement in the other landed files is made
   here. In this unit the statement composes downward: with the
   binding.

   NOT SAID: that the function returns; anything of an exception;
   which environment of the model the accumulator of the result
   reads as; that the environment after fits; that the term of the
   result reads at a later state as at [s']; a companion statement
   that the state after is of the record and holds the result. NO
   EXAMPLE: nothing here shows the premise of a run.

   REACH: reach not shown. NOTHING HERE IS PROVED OF THE COMPILER: the
   laws and the groups are premises, and each claim of a group is
   assumed.

   This file follows no file of the compiler: it names the functions
   of the Rocq text of Simplify, and writes out none of them. *)

From Stdlib Require Import ZArith Bool List.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Simplify_binary_primitive
  SimplifyPort.Simplify_primitive_result.
Require SimplifyPort.env.Downwards_acc SimplifyPort.env.Downwards_env.
From SimplifyPort.decl Require Bound_name Bound_var Debuginfo Downwards_acc
  Downwards_env Flambda Flambda2_types Flambda_kind Flambda_primitive
  Int_ids Name Name_mode Or_invalid Simple Simplified_named
  Simplify_primitive_result Target_ocaml_int Target_system Variable_.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaMapSpec FlambdaValueSpec FlambdaHeapSpec FlambdaSemanticsSpec.
From OxCamlFlambda2 Require FlambdaPrimitiveModel.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaTypingEnv FlambdaTypingEnvSpec
  FlambdaTypingEnvInvariantSpec FlambdaMeetSpec FlambdaMeetKeepsSpec.
From SimplifyPortAgainstModel Require Export SimplifyResultBindsSpec
  SimplifyBlockSetSpec SimplifyReturnsAsTextSpec
  SimplifyDefinitionsStatesSpec SimplifyBindingStatesSpec
  SimplifyBlockSetBoundMachineSpec.
Import ListNotations.

Local Open Scope Z_scope.

(* ======================================================================== *)
(* 1. What the result gives the [Let], read through the text                *)
(* ======================================================================== *)

(* THE LANDED [result_binds_as] (SimplifyBlockAccessContractsSpec.v), AT
   A STATE: [reads] is the reading of the term of a result, given a
   reading; [d] is the defining expression of the [Let], [x_m] its
   variable and [kind] its kind; [tenv] is the environment where the
   [Let] is. The result is read at the state [s']. A result that is
   rewritten is rejected. Of a result that is not Invalid, in the
   place of the landed reading of its accumulator: THE TYPING
   ENVIRONMENT OF THE TEXT OF ITS ACCUMULATOR, read at [s'], reads as
   [tenv']; the variable is in scope in terms under [tenv']; and at
   every state [s1] of the record that comes after [s'], the typing
   environment of the text of that accumulator, READ AT [s1], reads as
   [tenv']. NOT SAID: that the term of the result reads at a later
   state as it reads at [s']. *)
Definition result_binds_as_text
    (reads :
       readings -> SimplifyPort.decl.Simplified_named.simplified_named ->
       named -> Prop)
    (good good' : Typing_env.t -> static_env -> env -> Prop) (St : states)
    (Rs : ocaml_state -> readings) (Xs : ocaml_state -> expr_readings)
    (x_m : variable) (kind : flambda_kind) (tenv : Typing_env.t) (d : named)
    (r : SPR.t) (s' : ocaml_state) : Prop :=
  match r with
  | SimplifyPort.decl.Simplified_named.Rewritten _ => False
  | SimplifyPort.decl.Simplified_named.Simplified simplified =>
    match SPR.simplified_named simplified with
    | SimplifyPort.decl.Or_invalid.Invalid => never_runs tenv d
    | SimplifyPort.decl.Or_invalid.Ok sn =>
      exists (d' : named) (tenv' : Typing_env.t),
        reads (Rs s') (SimplifyPort.decl.Simplified_named.named sn) d'
        /\ runs_as tenv d d'
        /\ env_reads (Rs s')
             (accumulator_typing_env (Xs s') (SPR.dacc simplified)) tenv'
        /\ in_scope_in_terms tenv' x_m
        /\ (forall s1 : ocaml_state,
              stays St s' s1 ->
              env_reads (Rs s1)
                (accumulator_typing_env (Xs s1) (SPR.dacc simplified)) tenv')
        /\ let_starts good good' tenv x_m kind d tenv'
    end
  end.

(* It gives the landed [result_binds_as] at the reading of the state,
   under the two claims of text of a value at the reading of
   expressions of the state. *)
Definition result_binds_as_text_gives_landed_statement : Prop :=
  forall
    (reads :
       readings -> SimplifyPort.decl.Simplified_named.simplified_named ->
       named -> Prop)
    (good good' : Typing_env.t -> static_env -> env -> Prop) (St : states)
    (Rs : ocaml_state -> readings) (Xs : ocaml_state -> expr_readings)
    (x_m : variable) (kind : flambda_kind) (tenv : Typing_env.t) (d : named)
    (r : SPR.t) (s' : ocaml_state),
    value_text_claims (Xs s') ->
    result_binds_as_text reads good good' St Rs Xs x_m kind tenv d r s' ->
    result_binds_as (reads (Rs s')) good good' (Rs s') x_m kind tenv d r.

(* ======================================================================== *)
(* 2. The three claims on the calls of the walk                             *)
(* ======================================================================== *)

(* The record of a term has the term given
   ([is_the_term], SimplifyContractsSpec.v). *)
Definition port_is_term (term : Named.t)
    (sn : SimplifyPort.decl.Simplified_named.t) : Prop :=
  is_the_term term (SimplifyPort.decl.Simplified_named.named sn).

(* THE CALLS OF THE WALK, IN THE FORM OF THE STATES. THE CLAIMS ARE
   ASSUMED, NOT PROVED. Each is a field of the landed group
   [block_access] (SimplifyBlockAccessContractsSpec.v), where its
   evidence is said; that evidence was gathered for a reading of no
   state, and of one state of the compiler. Each is asked from the
   states with [ok] that hold the input of its call. *)
Record block_set_bound_claims (St : states) (Rs : ocaml_state -> readings)
    : Prop := {
  (* THE DECLARED [SPR.create_unit] RETURNS AS ITS TEXT. From a state
     with [ok] that holds the accumulator, the variable and the term:
     where the declared function returns a result at a state, the
     text of the function
     (SimplifyPort.Simplify_primitive_result.create_unit) returns,
     from the same state, WITH THE SAME FUEL, at that state, that
     result as the text has it ([result_text]). ONE WAY, OF A RETURN
     ONLY: nothing of an exception or of a run out of fuel; no
     converse; it does not say that the function returns. *)
  (* ASSUMED. IT GIVES MATCHING ENDPOINTS OF A RUN OF THE TEXT; IT DOES NOT
     IDENTIFY WHAT THE DECLARED CALL DOES BETWEEN ITS TWO STATES. The
     landed field [text_create_unit] says that, with every fuel and
     from every state, the declared function followed by the
     reading of what it returns ENDS AS the text ends; its tests
     compared what is returned, and NOT THE STATE AFTER (its words).
     MAY FAIL IF the reading of the declared type as the text's
     record is not the compiler's value field for field, or if the
     text no longer follows the original. *)
  bound_create_unit_as_text :
    forall (dacc : DA.t) (x : Bound_var.t) (term : Named.t),
      returns_as_text St (dacc, x, term) (SPR.create_unit dacc x term)
        (fun _ r => result_text r)
        (fun _ =>
           SimplifyPort.Simplify_primitive_result.create_unit dacc x term);
  (* THE TYPE OF THE ONE TAGGED IMMEDIATE 0. Two calls: the number 0 at
     a width, and the type of one tagged immediate. From a state of
     record that holds the width, if the first returns: from the
     states of record after the state where it ended that hold the
     number, if the second returns, the type reads, AT THE STATE
     AFTER THE SECOND, as the model's type of the one tagged immediate
     0. *)
  (* ASSUMED. It is the landed field [type_this_tagged_zero]. MAY FAIL
     IF the readings at a state do not read the type of one number
     through what that state has of the number. *)
  bound_type_tagged_zero_ok :
    forall mw : SimplifyPort.decl.Target_system.Machine_width.t,
      if_returns_ok St mw (SimplifyPort.decl.Target_ocaml_int.zero mw)
        (fun _ i s' =>
           later_ok St s' i (T.this_tagged_immediate i)
             (fun _ ty s'' =>
                type_reads (Rs s'') ty (this_tagged_immediate 0)));
  (* [Simplified_named.create] of a term that is a simple or a
     primitive, IF IT RETURNS, returns a record whose term is that
     simple, or that primitive with its debugging information. *)
  (* ASSUMED. It is the landed field [named_of_term]. *)
  bound_named_of_term_ok :
    forall (mw : SimplifyPort.decl.Target_system.Machine_width.t)
      (term : Named.t),
      if_returns_ok St (mw, term)
        (SimplifyPort.decl.Simplified_named.create mw term)
        (fun _ sn _ => port_is_term term sn)
}.

(* THE INSTANCE OF THE GROUP OVER A MACHINE: the machine of the text,
   the codes of the declared types, the declared structure and the
   declared calls. *)
Definition port_block_set_bound_claims (St : states)
    (Rs : ocaml_state -> readings) : Prop :=
  gblock_set_claims opaque0 El_o0 opaque1 El_o1 port_machine St
    (dcode_of DA.t) (dcode_of T.Typing_env.t) (dcode_of T.t)
    (dcode_of Simple.t) (dcode_of Bound_var.t)
    (dcode_of SimplifyPort.decl.Target_system.Machine_width.t)
    (dcode_of SimplifyPort.decl.Target_ocaml_int.t) (dcode_of Named.t)
    (dcode_of SimplifyPort.decl.Simplified_named.t) SPR.t
    SimplifyPort.Simplify_primitive_result.t
    (fun st => port_readings (Rs st)) result_text port_is_term
    SPR.create_unit SimplifyPort.Simplify_primitive_result.create_unit
    SimplifyPort.decl.Target_ocaml_int.zero T.this_tagged_immediate
    SimplifyPort.decl.Simplified_named.create.

(* The instance is the group in the form of the states. *)
Definition port_block_set_bound_claims_iff_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings),
    port_block_set_bound_claims St Rs <-> block_set_bound_claims St Rs.

(* The landed group at one reading gives the three claims at that
   reading taken at every state, at every record of states. *)
Definition block_access_gives_claims_statement : Prop :=
  forall R : readings,
    block_access R ->
    forall St : states, block_set_bound_claims St (fun _ => R).

(* ======================================================================== *)
(* 3. The premise, and the start                                            *)
(* ======================================================================== *)

(* THE TERM IS A STORE ON TWO SIMPLES, AND WHERE THEY READ AS [block_m] AND
   [new_m] IT READS AS [d]: the landed [block_set_reads]
   (SimplifyBlockAccessContractsSpec.v) without the readings of the
   two simples. *)
Definition port_store_reads (B : block_readings) (term : Named.t)
    (block new : Simple.t) (block_m new_m : simple) (d : named) : Prop :=
  exists (kind : P.Block_access_kind.t) (init : P.Init_or_assign.t)
    (field : SimplifyPort.decl.Target_ocaml_int.t) (dbg0 : Debuginfo.t)
    (kind_m : FlambdaPrimitiveModel.block_access_kind)
    (init_m : FlambdaPrimitiveModel.init_or_assign),
    term
    = SimplifyPort.decl.Flambda.Prim
        (P.Binary (P.Block_set kind init field) block new) dbg0
    /\ access_kind_of_compiler B kind = Some kind_m
    /\ init_of B init = Some init_m
    /\ d = block_set kind_m init_m (int_of B field) block_m new_m.

(* THE INPUTS READ, with the accumulator read through its text: the
   landed [block_set_inputs_read] (SimplifyBlockSetSpec.v) with, in
   the place of [accumulator_reads], the typing environment of the
   text of the accumulator read as the environment. *)
Definition block_set_inputs_read_text (R : readings) (X : expr_readings)
    (B : block_readings) (dacc : DA.t) (term : Named.t)
    (tenv : Typing_env.t) (d : named) : Prop :=
  env_reads R (accumulator_typing_env X dacc) tenv
  /\ (exists (block new : Simple.t) (block_m new_m : simple),
        port_store_reads B term block new block_m new_m d
        /\ simple_reads R block block_m
        /\ simple_reads R new new_m).

(* It gives the landed reading of the inputs, under the two claims
   of text of a value. *)
Definition block_set_inputs_read_of_text_statement : Prop :=
  forall (R : readings) (X : expr_readings) (B : block_readings)
    (dacc : DA.t) (term : Named.t) (tenv : Typing_env.t) (d : named),
    value_text_claims X ->
    block_set_inputs_read_text R X B dacc term tenv d ->
    block_set_inputs_read R B dacc term tenv d.

(* THE PREMISE OF THE STATEMENT, AS ONE DEFINITION: the groups, over a
   record of states and the readings of each state.
    - the five laws that the readings follow the states; the two
      laws that the text of a value held is held (of an accumulator,
      of an environment);
    - the claims of text of the binding: of a value, of the adding
      of a variable, each at the reading of expressions of every
      state;
    - the three claims on the calls of the walk;
    - the claims of the binding: the name of a variable and the kind
      of a type; the definition; the equation.
   [tnm], [nmr] are the view of the names; [Vs] is the reading of a
   variable at a state; [kind_of] the reading of a kind. *)
Definition block_set_bound_premise (St : states)
    (Rs : ocaml_state -> readings) (Xs : ocaml_state -> expr_readings)
    {Dn : Type} (tnm : table_view SimplifyPort.decl.Name.t Dn)
    (nmr : Dn -> name -> Prop)
    (Vs : ocaml_state -> SimplifyPort.decl.Variable_.t -> variable)
    (kind_of : K.t -> flambda_kind) : Prop :=
  readings_follow St Rs
  /\ reading_held St (fun s => da_text (Xs s))
  /\ reading_held St (fun s => de_text (Xs s))
  /\ (forall s : ocaml_state, value_text_claims (Xs s))
  /\ (forall s : ocaml_state, binding_text_claims (Xs s))
  /\ block_set_bound_claims St Rs
  /\ name_kind_claims St Rs tnm nmr Vs kind_of
  /\ definition_joined St Rs Vs kind_of definition_holds
  /\ equation_claims St Rs tnm nmr.

(* WHAT THE STATEMENT ASKS OF THE STATE FROM WHICH THE FUNCTION RUNS: the
   inputs read there, with the accumulator read through its text; and
   THE BOUND VARIABLE READS, from the states after it: the variable of
   the result reads as [x_m], at the normal mode. *)
Definition block_set_bound_start (St : states)
    (Rs : ocaml_state -> readings) (Xs : ocaml_state -> expr_readings)
    (Vs : ocaml_state -> SimplifyPort.decl.Variable_.t -> variable)
    (B : block_readings) (dacc : DA.t) (term : Named.t) (x : Bound_var.t)
    (tenv : Typing_env.t) (d : named) (x_m : variable) (s : ocaml_state)
    : Prop :=
  block_set_inputs_read_text (Rs s) (Xs s) B dacc term tenv d
  /\ bound_variable_reads_after St Vs s x x_m.

(* ======================================================================== *)
(* 4. The statements                                                        *)
(* ======================================================================== *)

(* THE STATEMENT. [term] is the term that Simplify is given, which
   reads as the model's store [d]; [x] is the variable of the result;
   [tenv] is the environment of the [Let], [x_m] its variable; its
   kind is that of the values. The other arguments are those that
   the function does not look at. The state from which the function
   runs holds the accumulator, the term and the variable. Proved:
   [block_set_bound], SimplifyBlockSetBoundStatesProofs.v. *)
Definition block_set_bound_statement : Prop :=
  forall (starts : run_start -> Prop) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings) (B : block_readings)
    (Dn : Type) (tnm : table_view SimplifyPort.decl.Name.t Dn)
    (nmr : Dn -> name -> Prop)
    (Vs : ocaml_state -> SimplifyPort.decl.Variable_.t -> variable)
    (kind_of : K.t -> flambda_kind),
    block_set_bound_premise (record_states starts) Rs Xs tnm nmr Vs kind_of ->
    forall (good good' : Typing_env.t -> static_env -> env -> Prop)
      (access_kind : P.Block_access_kind.t) (init : P.Init_or_assign.t)
      (field : SimplifyPort.decl.Target_ocaml_int.t) (dacc : DA.t)
      (term : Named.t) (dbg : Debuginfo.t) (arg1 : Simple.t)
      (arg1_ty : T.t) (arg2 : Simple.t) (arg2_ty : T.t) (x : Bound_var.t)
      (tenv : Typing_env.t) (d : named) (x_m : variable),
      binds_premises_states good good' tenv x_m d Value ->
      if_returns_okp (record_states starts)
        (block_set_bound_start (record_states starts) Rs Xs Vs B dacc term x
           tenv d x_m)
        (dacc, term, x)
        (SimplifyPort.Simplify_binary_primitive.simplify_block_set access_kind
           init field dacc term dbg arg1 arg1_ty arg2 arg2_ty x)
        (fun _ r s' =>
           result_binds_as_text (fun R => block_result_term_reads R B) good
             good' (record_states starts) Rs Xs x_m Value tenv d r s'
           /\ does_not_reify r).

(* THE STATEMENT WITH THE LANDED [result_binds_as]: the same premises;
   the accumulator of the result is read by the landed reading, at
   the state after. A COROLLARY OF THE STATEMENT ABOVE: it concludes
   less. Proved: [block_set_binds_scoped]. *)
Definition block_set_binds_scoped_statement : Prop :=
  forall (starts : run_start -> Prop) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings) (B : block_readings)
    (Dn : Type) (tnm : table_view SimplifyPort.decl.Name.t Dn)
    (nmr : Dn -> name -> Prop)
    (Vs : ocaml_state -> SimplifyPort.decl.Variable_.t -> variable)
    (kind_of : K.t -> flambda_kind),
    block_set_bound_premise (record_states starts) Rs Xs tnm nmr Vs kind_of ->
    forall (good good' : Typing_env.t -> static_env -> env -> Prop)
      (access_kind : P.Block_access_kind.t) (init : P.Init_or_assign.t)
      (field : SimplifyPort.decl.Target_ocaml_int.t) (dacc : DA.t)
      (term : Named.t) (dbg : Debuginfo.t) (arg1 : Simple.t)
      (arg1_ty : T.t) (arg2 : Simple.t) (arg2_ty : T.t) (x : Bound_var.t)
      (tenv : Typing_env.t) (d : named) (x_m : variable),
      binds_premises_states good good' tenv x_m d Value ->
      if_returns_okp (record_states starts)
        (block_set_bound_start (record_states starts) Rs Xs Vs B dacc term x
           tenv d x_m)
        (dacc, term, x)
        (SimplifyPort.Simplify_binary_primitive.simplify_block_set access_kind
           init field dacc term dbg arg1 arg1_ty arg2 arg2_ty x)
        (fun _ r s' =>
           result_binds_as (block_result_term_reads (Rs s') B) good good'
             (Rs s') x_m Value tenv d r
           /\ does_not_reify r).

(* ======================================================================== *)
(* 5. The statement over a machine                                          *)
(* ======================================================================== *)

(* THE WHOLE PREMISE OF THE STATEMENT AT THE MACHINE OF THE TEXT: the
   instance of the one conjunction over a machine
   ([gblock_set_bound_premise], SimplifyBlockSetBoundMachineSpec.v)
   at the codes of the declared types and of the two records of the
   text, the readings of each state, the texts of an accumulator and
   of an environment read at each state, the declared normal mode,
   the declared structure, the declared calls, the text of
   [SPR.create_unit] and the two functions of the text that add a
   variable. *)
Definition port_block_set_bound_premise (St : states)
    (Rs : ocaml_state -> readings) (Xs : ocaml_state -> expr_readings)
    (B : block_readings)
    {Dn : Type} (tnm : table_view SimplifyPort.decl.Name.t Dn)
    (nmr : Dn -> name -> Prop)
    (Vs : ocaml_state -> SimplifyPort.decl.Variable_.t -> variable)
    (kind_of : K.t -> flambda_kind)
    (good good' : Typing_env.t -> static_env -> env -> Prop) (dacc : DA.t)
    (term : Named.t) (x : Bound_var.t) (tenv : Typing_env.t)
    (x_m : variable) (d : named) (s : ocaml_state) : Prop :=
  gblock_set_bound_premise opaque0 El_o0 opaque1 El_o1 port_machine St
    (dcode_of DA.t) (dcode_of T.Typing_env.t) (dcode_of T.t)
    (dcode_of Simple.t) (dcode_of Bound_var.t) (dcode_of K.t)
    (dcode_of SimplifyPort.decl.Target_system.Machine_width.t)
    (dcode_of SimplifyPort.decl.Target_ocaml_int.t) (dcode_of Named.t)
    (dcode_of SimplifyPort.decl.Simplified_named.t)
    (dcode_of SimplifyPort.decl.Name.t)
    (dcode_of SimplifyPort.decl.Variable_.t)
    (dcode_of SimplifyPort.decl.Bound_name.t)
    (dcode_of SimplifyPort.decl.Downwards_env.t)
    (dcode_of SimplifyPort.env.Downwards_acc.t)
    (dcode_of SimplifyPort.env.Downwards_env.t)
    Dn SPR.t SimplifyPort.Simplify_primitive_result.t
    SimplifyPort.decl.Name_mode.t (fun st => port_readings (Rs st))
    tnm nmr Vs kind_of
    SimplifyPort.decl.Name_mode.normal (fun st => da_text (Xs st))
    (fun st => de_text (Xs st)) SimplifyPort.env.Downwards_acc.denv
    (fun st denv => denv_typing_env (Xs st) denv) result_text port_is_term
    (port_store_reads B) SimplifyPort.decl.Downwards_acc.denv
    SimplifyPort.decl.Downwards_env.typing_env
    SimplifyPort.decl.Downwards_acc.add_variable
    SimplifyPort.env.Downwards_acc.add_variable
    SimplifyPort.decl.Downwards_env.add_variable
    SimplifyPort.env.Downwards_env.add_variable SPR.create_unit
    SimplifyPort.Simplify_primitive_result.create_unit
    SimplifyPort.decl.Target_ocaml_int.zero T.this_tagged_immediate
    SimplifyPort.decl.Simplified_named.create SimplifyPort.decl.Name.var
    T.kind SimplifyPort.decl.Bound_var.var
    SimplifyPort.decl.Bound_var.name_mode
    SimplifyPort.decl.Bound_name.create_var T.Typing_env.add_definition
    T.Typing_env.add_equation good good' dacc term x tenv x_m d s.

(* THE STATEMENT WITH THAT CONJUNCTION AS ITS ONE PREMISE: no premise
   of it is in a form over [M]. Proved: [block_set_bound_machine]. *)
Definition block_set_bound_machine_statement : Prop :=
  forall (starts : run_start -> Prop) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings) (B : block_readings)
    (Dn : Type) (tnm : table_view SimplifyPort.decl.Name.t Dn)
    (nmr : Dn -> name -> Prop)
    (Vs : ocaml_state -> SimplifyPort.decl.Variable_.t -> variable)
    (kind_of : K.t -> flambda_kind)
    (good good' : Typing_env.t -> static_env -> env -> Prop)
    (access_kind : P.Block_access_kind.t) (init : P.Init_or_assign.t)
    (field : SimplifyPort.decl.Target_ocaml_int.t) (dacc : DA.t)
    (term : Named.t) (dbg : Debuginfo.t) (arg1 : Simple.t) (arg1_ty : T.t)
    (arg2 : Simple.t) (arg2_ty : T.t) (x : Bound_var.t)
    (tenv : Typing_env.t) (d : named) (x_m : variable) (n : nat)
    (s : ocaml_state),
    port_block_set_bound_premise (record_states starts) Rs Xs B tnm nmr Vs
      kind_of good good' dacc term x tenv x_m d s ->
    wp
      (SimplifyPort.Simplify_binary_primitive.simplify_block_set access_kind
         init field dacc term dbg arg1 arg1_ty arg2 arg2_ty x)
      (fun r s' =>
         result_binds_as_text (fun R => block_result_term_reads R B) good
           good' (record_states starts) Rs Xs x_m Value tenv d r s'
         /\ does_not_reify r)
      any_exn n s.

(* ======================================================================== *)
(* 6. The bridges                                                           *)
(* ======================================================================== *)

(* The statement over a machine and the statement are one. *)
Definition block_set_bound_machine_statement_iff_statement : Prop :=
  block_set_bound_machine_statement <-> block_set_bound_statement.
