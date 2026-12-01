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

(* A LOAD MARKED MUTABLE WITH ITS
   RESULT BOUND ([simplify_mutable_block_load] of Simplify,
   Simplify_unary_primitive.v) AT THE MACHINE OF SIMPLIFY'S ROCQ TEXT:
   THE STATEMENT, AND ITS WHOLE PREMISE. NOTHING IS PROVED HERE. The
   statement ([mutable_load_bound_statement]), its corollary and the
   statement over a machine are proved in
   SimplifyMutableLoadBoundStatesProofs.v; four bridges, which carry
   a claim from one way of writing it to another, or from a wider
   claim to a narrower one, in
   SimplifyMutableLoadBoundStatesPremiseProofs.v.

   IT STATES AGAIN, in the form of the codes and of the states of
   record, the landed [simplify_mutable_load_binds_statement]
   (SimplifyMutableBlockLoadSpec.v 201).

   THE STATEMENT, IN ONE SENTENCE: at the states of record, under the
   groups, for every reading [B] of the access to a block and every
   two properties [good] and [good'] of the valuations, from a state
   with [ok] that holds the accumulator, the term, the argument and
   the variable and at which the inputs read, IF THE FUNCTION RETURNS a
   result [r] at a state [s'], then [r] gives the [Let] what its
   rules take, READ AT [s'] ([result_binds_as_text],
   SimplifyBlockSetBoundStatesSpec.v), and [r] does not ask for
   reification. THE CONCLUSION OF THE LANDED STATEMENT, read at [s'],
   FOLLOWS ([mutable_load_binds_scoped_statement], a corollary).

   THE CONCLUSION IS THAT OF THE UNIT BEFORE (the store to a field of a
   block), THE SAME DEFINITION: a result is not rewritten; if it is
   Invalid, the load has no value; if it has a term, the term reads
   AT [s'] as some defining expression that the load runs as, and
   there is ONE environment [tenv'] such that the typing environment
   of the text of the accumulator of the result reads as [tenv'] at
   [s'], the variable is in scope in terms under [tenv'], that
   accumulator reads as [tenv'] at every state of record that comes
   after [s'], and the [Let] starts ([let_starts]). THE TERM IS READ
   BY [block_result_term_reads]: a load or a store that reads. THE
   CONCLUSION DOES NOT SAY WHICH OF THE TWO KINDS OF RESULT IS RETURNED,
   nor which term a result with a term has.

   AGAINST THE LANDED STATEMENT: THE SIX GROUPS AND WHAT IS IN THEIR
   PLACE. The landed statement takes [makers] (14 fields), [texts]
   (10), [binding_texts] (2), [definitions] (8), [environments] (14)
   and [block_access] (7): six groups of no state, 55 fields, of
   which some are claims about calls, asked at every fuel and from
   every state, and some are facts of no call (in [makers]). HERE:
    - of [makers]: ONE CLAIM, that what the declared
      [SPR.create_invalid] returns is Invalid (the landed
      [make_invalid]);
    - of [block_access]: FIVE CLAIMS: whether a simple is a constant
      (the landed [constant_is_constant]); the kind of the result of
      a load (the landed [result_kind_of_load]); the unknown type of
      a kind (the landed [type_unknown]); the declared
      [SPR.create_unknown] returns as its text (the landed
      [text_create_unknown]); the record of a term (the landed
      [named_of_term]). The six are one group
      ([mutable_load_bound_claims]), in the form of the states. ITS
      TWO OTHER FIELDS ARE NOT TAKEN (they are of the store);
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
   The landed groups [makers] and [block_access] at one reading give
   the six claims at that reading taken at every state, at the
   landed reading of a kind ([landed_give_load_claims_statement]).

   ONE READING OF A KIND. The landed claim on the kind of the result
   says that the kind IS [K.Value]: it takes no reading of a kind.
   The landed claim on the unknown type takes the fixed function
   [kind_of_compiler]. (The landed claims of the binding take a
   reading [kind_of] that the landed statement quantifies.)
   HERE the two claims and the claims of the binding take ONE reading
   of a kind, [kind_of], a variable of the statement: the kind of
   the result READS AS the kind of the values, and the unknown type
   of a kind reads as the model's unknown type of what the kind reads
   as.

   AGAINST THE LANDED PREMISES ON THE INPUTS. The landed
   [block_load_inputs_read] reads the accumulator by the landed
   reading (two declared calls, from every state) and names the
   model's access kind, the mark and the field. HERE THE TYPING
   ENVIRONMENT OF THE TEXT OF THE ACCUMULATOR reads as the
   environment, at the state of the call, and the statement names
   the model's load [d] that the term reads as
   ([block_load_inputs_read_text]; it gives the landed one, for some
   access kind, mark and field of which [d] is the load:
   [block_load_inputs_read_of_text_statement]). THE MARK OF THE LOAD
   IS NOT ASKED TO BE [Mutable], as in the landed statement. Of the
   seven parts of the landed [binds_premises]: five are of no state
   and are asked as they are ([binds_premises_states]); the reading
   of the bound variable is asked FROM THE STATES AFTER THE STATE OF
   THE CALL ([bound_variable_reads_after]); [binding_keeps] IS NOT
   ASKED (the claims of the binding are in its place).

   WHAT THE STATE OF THE CALL HOLDS: the accumulator, the term, the
   argument and the variable. NOT THE PRIMITIVE GIVEN, which the
   function hands to [P.result_kind']: it is a part of the term, and
   the proof shows that it is held where the term is (by the entries
   of the list of record, as the two simples of the store in the
   unit before). No premise is added for it.

   WHAT IS ASKED AT EVERY STATE. Each of the six claims is asked from
   EVERY state of record with [ok] that holds the inputs of its call.
   The claims of the binding on the name, the kind, the definition
   and the equation are in the form of the states too, each with the
   guards that its file displays. THE FOUR CLAIMS OF TEXT OF THE
   BINDING (two of a value, two of the adding of a variable) HAVE NO
   SUCH GUARD: each is in its landed form, asked at every fuel and
   from every state, and it is asked at the reading of expressions
   of every state. Each law has its displayed guards of [ok], [held]
   and [stays]. Only the start ([mutable_load_bound_start]) is of the
   state of the call.

   NOT SAID: that the function returns; anything of an exception;
   which environment of the model the accumulator of the result
   reads as; that the environment after fits; that the term of the
   result reads at a later state as at [s']; a companion statement
   that the state after is of the record and holds the result; which
   landed theorems take the landed statement (no census of them is
   made here). NO EXAMPLE: nothing here shows the premise of a run.

   REACH: reach not shown. NOTHING HERE IS PROVED OF THE COMPILER: the
   laws and the groups are premises, and each claim of a group is
   assumed.

   This file follows no file of the compiler: it names the functions
   of the Rocq text of Simplify, and writes out none of them. *)

From Stdlib Require Import ZArith Bool List.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Simplify_unary_primitive
  SimplifyPort.Simplify_primitive_result.
Require SimplifyPort.env.Downwards_acc SimplifyPort.env.Downwards_env.
From SimplifyPort.decl Require Bound_name Bound_var Debuginfo Downwards_acc
  Downwards_env Flambda Flambda2_types Flambda_kind Flambda_primitive
  Int_ids Mutability Name Name_mode Or_invalid Simple Simplified_named
  Simplify_primitive_result Target_ocaml_int Target_system Variable_.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaMapSpec FlambdaValueSpec FlambdaHeapSpec FlambdaSemanticsSpec.
From OxCamlFlambda2 Require FlambdaPrimitiveModel.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaTypingEnv FlambdaTypingEnvSpec
  FlambdaTypingEnvInvariantSpec FlambdaMeetSpec FlambdaMeetKeepsSpec.
From SimplifyPortAgainstModel Require Export SimplifyResultBindsSpec
  SimplifyMutableBlockLoadSpec SimplifyReturnsAsTextSpec
  SimplifyDefinitionsStatesSpec SimplifyBindingStatesSpec
  SimplifyBlockSetBoundStatesSpec SimplifyMutableLoadBoundMachineSpec.
Import ListNotations.

Local Open Scope Z_scope.

(* ======================================================================== *)
(* 1. The six claims on the calls of the walk                               *)
(* ======================================================================== *)

(* A primitive is a load with an access kind of values. *)
Definition port_load_of_values (p : P.t) : Prop :=
  match p with
  | P.Unary (P.Block_load (P.Block_access_kind.Values _ _ _) _ _) _ => True
  | _ => False
  end.

(* THE CALLS OF THE WALK, IN THE FORM OF THE STATES. THE CLAIMS ARE
   ASSUMED, NOT PROVED. The second is a field of the landed group
   [makers] (SimplifyContractsSpec.v) and the five others are fields
   of the landed group [block_access]
   (SimplifyBlockAccessContractsSpec.v), where the evidence of each
   is said; that evidence was gathered for a reading of no state, and
   of one state of the compiler. Each is asked from the states with
   [ok] that hold the input of its call. [kind_of] is the reading of
   a kind. *)
Record mutable_load_bound_claims (St : states)
    (Rs : ocaml_state -> readings) (kind_of : K.t -> flambda_kind)
    : Prop := {
  (* WHETHER A SIMPLE IS A CONSTANT. IF THE SIMPLE HAS A READING AT THE
     STATE OF THE CALL, the answer yes of [Simple.is_const] forces that
     reading to be a constant. THE ANSWER YES ALONE GIVES NO READING: of
     a simple with no reading at that state the claim says nothing
     (the statement asks the reading of the argument at its start).
     Of the answer no the claim says nothing. *)
  (* ASSUMED. It is the landed field [constant_is_constant]. *)
  load_constant_is_constant_ok :
    forall v : Simple.t,
      if_returns_ok St v (Simple.is_const v)
        (fun s b _ =>
           forall v_m : simple,
             simple_reads (Rs s) v v_m ->
             b = true -> exists c : const, v_m = Const c);
  (* What the declared [SPR.create_invalid] returns is Invalid. *)
  (* ASSUMED. It is the landed field [make_invalid] of [makers]. *)
  load_create_invalid_ok :
    forall dacc : DA.t,
      if_returns_ok St dacc (SPR.create_invalid dacc)
        (fun _ r _ => is_invalid_result r);
  (* THE KIND OF THE RESULT OF A LOAD with an access kind of values
     reads as the kind of the values. *)
  (* ASSUMED. The landed field [result_kind_of_load] says that the
     kind IS [K.Value]; at a reading of a kind that reads [K.Value]
     as the kind of the values it gives this. *)
  load_result_kind_ok :
    forall p : P.t,
      port_load_of_values p ->
      if_returns_ok St p (P.result_kind' p) (fun _ k _ => kind_of k = Value);
  (* THE UNKNOWN TYPE OF A KIND reads, AT THE STATE AFTER, as the model's
     unknown type of what the kind reads as. *)
  (* ASSUMED. The landed field [type_unknown] is of the fixed reading
     [kind_of_compiler]. *)
  load_type_unknown_ok :
    forall k : K.t,
      if_returns_ok St k (T.unknown k)
        (fun _ ty s' =>
           type_reads (Rs s') ty (FlambdaTypeGrammar.unknown (kind_of k)));
  (* THE DECLARED [SPR.create_unknown] RETURNS AS ITS TEXT. From a state
     with [ok] that holds the accumulator, the variable, the kind and
     the term: where the declared function returns a result at a
     state, the text of the function
     (SimplifyPort.Simplify_primitive_result.create_unknown) returns,
     from the same state, WITH THE SAME FUEL, at that state, that
     result as the text has it ([result_text]). ONE WAY, OF A RETURN
     ONLY: nothing of an exception or of a run out of fuel; no
     converse; it does not say that the function returns. *)
  (* ASSUMED. IT GIVES MATCHING ENDPOINTS OF A RUN OF THE TEXT; IT DOES NOT
     IDENTIFY WHAT THE DECLARED CALL DOES BETWEEN ITS TWO STATES. The
     landed field [text_create_unknown] says that, with every fuel
     and from every state, the declared function followed by the
     reading of what it returns ENDS AS the text ends; its tests
     compared what is returned, and NOT THE STATE AFTER (its words).
     MAY FAIL IF the reading of the declared type as the text's
     record is not the compiler's value field for field, or if the
     text no longer follows the original. *)
  load_create_unknown_as_text :
    forall (dacc : DA.t) (x : Bound_var.t) (k : K.t) (term : Named.t),
      returns_as_text St (dacc, x, k, term) (SPR.create_unknown dacc x k term)
        (fun _ r => result_text r)
        (fun _ =>
           SimplifyPort.Simplify_primitive_result.create_unknown dacc x k
             term);
  (* [Simplified_named.create] of a term that is a simple or a
     primitive, IF IT RETURNS, returns a record whose term is that
     simple, or that primitive with its debugging information
     ([port_is_term], SimplifyBlockSetBoundStatesSpec.v: the landed
     [is_the_term], which says nothing of a term of another
     form). *)
  (* ASSUMED. It is the landed field [named_of_term]. *)
  load_named_of_term_ok :
    forall (mw : SimplifyPort.decl.Target_system.Machine_width.t)
      (term : Named.t),
      if_returns_ok St (mw, term)
        (SimplifyPort.decl.Simplified_named.create mw term)
        (fun _ sn _ => port_is_term term sn)
}.

(* THE INSTANCE OF THE GROUP OVER A MACHINE: the machine of the text,
   the codes of the declared types, the declared structure and the
   declared calls. *)
Definition port_mutable_load_bound_claims (St : states)
    (Rs : ocaml_state -> readings) (kind_of : K.t -> flambda_kind) : Prop :=
  gmutable_load_claims opaque0 El_o0 opaque1 El_o1 port_machine St
    (dcode_of DA.t) (dcode_of T.Typing_env.t) (dcode_of T.t)
    (dcode_of Simple.t) (dcode_of Bound_var.t) (dcode_of K.t)
    (dcode_of SimplifyPort.decl.Target_system.Machine_width.t)
    (dcode_of P.t) (dcode_of Named.t)
    (dcode_of SimplifyPort.decl.Simplified_named.t) SPR.t
    SimplifyPort.Simplify_primitive_result.t
    (fun st => port_readings (Rs st)) kind_of result_text is_invalid_result
    port_is_term port_load_of_values Simple.is_const SPR.create_invalid
    P.result_kind' T.unknown SPR.create_unknown
    SimplifyPort.Simplify_primitive_result.create_unknown
    SimplifyPort.decl.Simplified_named.create.

(* The instance is the group in the form of the states. *)
Definition port_mutable_load_bound_claims_iff_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings)
    (kind_of : K.t -> flambda_kind),
    port_mutable_load_bound_claims St Rs kind_of
    <-> mutable_load_bound_claims St Rs kind_of.

(* The two landed groups at one reading give the six claims at that
   reading taken at every state, at every record of states, at the
   landed reading of a kind. *)
Definition landed_give_load_claims_statement : Prop :=
  forall R : readings,
    makers R -> block_access R ->
    forall St : states,
      mutable_load_bound_claims St (fun _ => R) kind_of_compiler.

(* ======================================================================== *)
(* 2. The premise, and the start                                            *)
(* ======================================================================== *)

(* THE TERM IS A LOAD, BY THE PRIMITIVE GIVEN, OF THE SIMPLE [a], AND WHERE
   [a] READS AS [arg_m] IT READS AS [d]: the landed
   [block_load_inputs_read] (SimplifyMutableBlockLoadSpec.v) without
   the readings of the accumulator, of the argument and of [a], with
   the model's load named. *)
Definition port_load_reads (B : block_readings) (term : Named.t)
    (prim : P.t) (a : Simple.t) (arg_m : simple) (d : named) : Prop :=
  exists (kind : P.Block_access_kind.t)
    (mut : SimplifyPort.decl.Mutability.t)
    (field : SimplifyPort.decl.Target_ocaml_int.t) (dbg0 : Debuginfo.t)
    (kind_m : FlambdaPrimitiveModel.block_access_kind),
    prim = P.Unary (P.Block_load kind mut field) a
    /\ term = SimplifyPort.decl.Flambda.Prim prim dbg0
    /\ access_kind_of_compiler B kind = Some kind_m
    /\ d
       = block_load kind_m (mutability_of_compiler mut) (int_of B field)
           arg_m.

(* THE INPUTS READ, with the accumulator read through its text: the
   typing environment of the text of the accumulator reads as the
   environment; the argument reads as [arg_m]; the term is a load,
   by the primitive given, of a simple that reads as [arg_m], and it
   reads as [d]. *)
Definition block_load_inputs_read_text (R : readings) (X : expr_readings)
    (B : block_readings) (dacc : DA.t) (term : Named.t) (prim : P.t)
    (arg : Simple.t) (tenv : Typing_env.t) (arg_m : simple) (d : named)
    : Prop :=
  env_reads R (accumulator_typing_env X dacc) tenv
  /\ simple_reads R arg arg_m
  /\ (exists a : Simple.t,
        port_load_reads B term prim a arg_m d /\ simple_reads R a arg_m).

(* It gives the landed reading of the inputs, for some access kind,
   mark and field of which [d] is the load, under the two claims of
   text of a value. *)
Definition block_load_inputs_read_of_text_statement : Prop :=
  forall (R : readings) (X : expr_readings) (B : block_readings)
    (dacc : DA.t) (term : Named.t) (prim : P.t) (arg : Simple.t)
    (tenv : Typing_env.t) (arg_m : simple) (d : named),
    value_text_claims X ->
    block_load_inputs_read_text R X B dacc term prim arg tenv arg_m d ->
    exists (kind_m : FlambdaPrimitiveModel.block_access_kind)
      (mut : SimplifyPort.decl.Mutability.t) (field_m : Z),
      block_load_inputs_read R B dacc term prim arg tenv kind_m mut field_m
        arg_m
      /\ d = block_load kind_m (mutability_of_compiler mut) field_m arg_m.

(* THE PREMISE OF THE STATEMENT, AS ONE DEFINITION: the groups, over a
   record of states and the readings of each state.
    - the five laws that the readings follow the states; the two
      laws that the text of a value held is held (of an accumulator,
      of an environment);
    - the claims of text of the binding: of a value, of the adding
      of a variable, each at the reading of expressions of every
      state;
    - the six claims on the calls of the walk;
    - the claims of the binding: the name of a variable and the kind
      of a type; the definition; the equation.
   [tnm], [nmr] are the view of the names; [Vs] is the reading of a
   variable at a state; [kind_of] the reading of a kind. *)
Definition mutable_load_bound_premise (St : states)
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
  /\ mutable_load_bound_claims St Rs kind_of
  /\ name_kind_claims St Rs tnm nmr Vs kind_of
  /\ definition_joined St Rs Vs kind_of definition_holds
  /\ equation_claims St Rs tnm nmr.

(* WHAT THE STATEMENT ASKS OF THE STATE FROM WHICH THE FUNCTION RUNS: the
   inputs read there, with the accumulator read through its text; and
   THE BOUND VARIABLE READS, from the states after it: the variable of
   the result reads as [x_m], at the normal mode. *)
Definition mutable_load_bound_start (St : states)
    (Rs : ocaml_state -> readings) (Xs : ocaml_state -> expr_readings)
    (Vs : ocaml_state -> SimplifyPort.decl.Variable_.t -> variable)
    (B : block_readings) (dacc : DA.t) (term : Named.t) (prim : P.t)
    (arg : Simple.t) (x : Bound_var.t) (tenv : Typing_env.t) (d : named)
    (arg_m : simple) (x_m : variable) (s : ocaml_state) : Prop :=
  block_load_inputs_read_text (Rs s) (Xs s) B dacc term prim arg tenv arg_m d
  /\ bound_variable_reads_after St Vs s x x_m.

(* ======================================================================== *)
(* 3. The statements                                                        *)
(* ======================================================================== *)

(* THE STATEMENT. [term] is the term that Simplify is given and
   [original_prim] its primitive; [arg] is the argument, which reads
   as [arg_m]; the term reads as the model's load [d]; [x] is the
   variable of the result; [tenv] is the environment of the [Let],
   [x_m] its variable; its kind is that of the values. The other
   arguments are those that the function does not look at. The state
   from which the function runs holds the accumulator, the term, the
   argument and the variable. Proved: [mutable_load_bound],
   SimplifyMutableLoadBoundStatesProofs.v. *)
Definition mutable_load_bound_statement : Prop :=
  forall (starts : run_start -> Prop) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings) (B : block_readings)
    (Dn : Type) (tnm : table_view SimplifyPort.decl.Name.t Dn)
    (nmr : Dn -> name -> Prop)
    (Vs : ocaml_state -> SimplifyPort.decl.Variable_.t -> variable)
    (kind_of : K.t -> flambda_kind),
    mutable_load_bound_premise (record_states starts) Rs Xs tnm nmr Vs
      kind_of ->
    forall (good good' : Typing_env.t -> static_env -> env -> Prop)
      (access_kind : P.Block_access_kind.t)
      (field : SimplifyPort.decl.Target_ocaml_int.t) (original_prim : P.t)
      (dacc : DA.t) (term : Named.t) (dbg : Debuginfo.t) (arg : Simple.t)
      (arg_ty : T.t) (x : Bound_var.t) (tenv : Typing_env.t) (d : named)
      (arg_m : simple) (x_m : variable),
      binds_premises_states good good' tenv x_m d Value ->
      if_returns_okp (record_states starts)
        (mutable_load_bound_start (record_states starts) Rs Xs Vs B dacc term
           original_prim arg x tenv d arg_m x_m)
        (dacc, term, arg, x)
        (SimplifyPort.Simplify_unary_primitive.simplify_mutable_block_load
           access_kind field original_prim dacc term dbg arg arg_ty x)
        (fun _ r s' =>
           result_binds_as_text (fun R => block_result_term_reads R B) good
             good' (record_states starts) Rs Xs x_m Value tenv d r s'
           /\ does_not_reify r).

(* THE STATEMENT WITH THE LANDED [result_binds_as]: the same premises;
   the accumulator of the result is read by the landed reading, at
   the state after. A COROLLARY OF THE STATEMENT ABOVE: it concludes
   less. Proved: [mutable_load_binds_scoped]. *)
Definition mutable_load_binds_scoped_statement : Prop :=
  forall (starts : run_start -> Prop) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings) (B : block_readings)
    (Dn : Type) (tnm : table_view SimplifyPort.decl.Name.t Dn)
    (nmr : Dn -> name -> Prop)
    (Vs : ocaml_state -> SimplifyPort.decl.Variable_.t -> variable)
    (kind_of : K.t -> flambda_kind),
    mutable_load_bound_premise (record_states starts) Rs Xs tnm nmr Vs
      kind_of ->
    forall (good good' : Typing_env.t -> static_env -> env -> Prop)
      (access_kind : P.Block_access_kind.t)
      (field : SimplifyPort.decl.Target_ocaml_int.t) (original_prim : P.t)
      (dacc : DA.t) (term : Named.t) (dbg : Debuginfo.t) (arg : Simple.t)
      (arg_ty : T.t) (x : Bound_var.t) (tenv : Typing_env.t) (d : named)
      (arg_m : simple) (x_m : variable),
      binds_premises_states good good' tenv x_m d Value ->
      if_returns_okp (record_states starts)
        (mutable_load_bound_start (record_states starts) Rs Xs Vs B dacc term
           original_prim arg x tenv d arg_m x_m)
        (dacc, term, arg, x)
        (SimplifyPort.Simplify_unary_primitive.simplify_mutable_block_load
           access_kind field original_prim dacc term dbg arg arg_ty x)
        (fun _ r s' =>
           result_binds_as (block_result_term_reads (Rs s') B) good good'
             (Rs s') x_m Value tenv d r
           /\ does_not_reify r).

(* ======================================================================== *)
(* 4. The statement over a machine                                          *)
(* ======================================================================== *)

(* THE WHOLE PREMISE OF THE STATEMENT AT THE MACHINE OF THE TEXT: the
   instance of the one conjunction over a machine
   ([gmutable_load_bound_premise],
   SimplifyMutableLoadBoundMachineSpec.v) at the codes of the
   declared types and of the two records of the text, the readings
   of each state, the texts of an accumulator and of an environment
   read at each state, the declared normal mode, the declared
   structure, the declared calls, the text of [SPR.create_unknown]
   and the two functions of the text that add a variable. *)
Definition port_mutable_load_bound_premise (St : states)
    (Rs : ocaml_state -> readings) (Xs : ocaml_state -> expr_readings)
    (B : block_readings)
    {Dn : Type} (tnm : table_view SimplifyPort.decl.Name.t Dn)
    (nmr : Dn -> name -> Prop)
    (Vs : ocaml_state -> SimplifyPort.decl.Variable_.t -> variable)
    (kind_of : K.t -> flambda_kind)
    (good good' : Typing_env.t -> static_env -> env -> Prop) (dacc : DA.t)
    (term : Named.t) (prim : P.t) (arg : Simple.t) (x : Bound_var.t)
    (tenv : Typing_env.t) (x_m : variable) (arg_m : simple) (d : named)
    (s : ocaml_state) : Prop :=
  gmutable_load_bound_premise opaque0 El_o0 opaque1 El_o1 port_machine St
    (dcode_of DA.t) (dcode_of T.Typing_env.t) (dcode_of T.t)
    (dcode_of Simple.t) (dcode_of Bound_var.t) (dcode_of K.t)
    (dcode_of SimplifyPort.decl.Target_system.Machine_width.t)
    (dcode_of P.t) (dcode_of Named.t)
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
    (fun st denv => denv_typing_env (Xs st) denv) result_text
    is_invalid_result port_is_term port_load_of_values (port_load_reads B)
    SimplifyPort.decl.Downwards_acc.denv
    SimplifyPort.decl.Downwards_env.typing_env
    SimplifyPort.decl.Downwards_acc.add_variable
    SimplifyPort.env.Downwards_acc.add_variable
    SimplifyPort.decl.Downwards_env.add_variable
    SimplifyPort.env.Downwards_env.add_variable Simple.is_const
    SPR.create_invalid P.result_kind' T.unknown SPR.create_unknown
    SimplifyPort.Simplify_primitive_result.create_unknown
    SimplifyPort.decl.Simplified_named.create SimplifyPort.decl.Name.var
    T.kind SimplifyPort.decl.Bound_var.var
    SimplifyPort.decl.Bound_var.name_mode
    SimplifyPort.decl.Bound_name.create_var T.Typing_env.add_definition
    T.Typing_env.add_equation good good' dacc term prim arg x tenv x_m arg_m
    d s.

(* THE STATEMENT WITH THAT CONJUNCTION AS ITS ONE PREMISE: no premise
   of it is in a form over [M]. Proved: [mutable_load_bound_machine]. *)
Definition mutable_load_bound_machine_statement : Prop :=
  forall (starts : run_start -> Prop) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings) (B : block_readings)
    (Dn : Type) (tnm : table_view SimplifyPort.decl.Name.t Dn)
    (nmr : Dn -> name -> Prop)
    (Vs : ocaml_state -> SimplifyPort.decl.Variable_.t -> variable)
    (kind_of : K.t -> flambda_kind)
    (good good' : Typing_env.t -> static_env -> env -> Prop)
    (access_kind : P.Block_access_kind.t)
    (field : SimplifyPort.decl.Target_ocaml_int.t) (original_prim : P.t)
    (dacc : DA.t) (term : Named.t) (dbg : Debuginfo.t) (arg : Simple.t)
    (arg_ty : T.t) (x : Bound_var.t) (tenv : Typing_env.t) (d : named)
    (arg_m : simple) (x_m : variable) (n : nat) (s : ocaml_state),
    port_mutable_load_bound_premise (record_states starts) Rs Xs B tnm nmr Vs
      kind_of good good' dacc term original_prim arg x tenv x_m arg_m d s ->
    wp
      (SimplifyPort.Simplify_unary_primitive.simplify_mutable_block_load
         access_kind field original_prim dacc term dbg arg arg_ty x)
      (fun r s' =>
         result_binds_as_text (fun R => block_result_term_reads R B) good
           good' (record_states starts) Rs Xs x_m Value tenv d r s'
         /\ does_not_reify r)
      any_exn n s.

(* ======================================================================== *)
(* 5. The bridge of the two statements                                      *)
(* ======================================================================== *)

(* The statement over a machine and the statement are one. *)
Definition mutable_load_bound_machine_statement_iff_statement : Prop :=
  mutable_load_bound_machine_statement <-> mutable_load_bound_statement.
