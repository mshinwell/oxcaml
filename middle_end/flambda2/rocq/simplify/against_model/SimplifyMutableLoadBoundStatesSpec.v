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

(* The theorem here is about [simplify_mutable_block_load]
   (Simplify_unary_primitive.v), which simplifies a load from a field of a
   block whose result a [Let] binds. It restates
   [simplify_mutable_load_binds_statement] (SimplifyMutableBlockLoadSpec.v,
   line 201) over a record of states [St] ([states], SimplifyStatesSpec.v),
   with readings [Rs s] and [Xs s] that depend on the state [s]. README.md
   explains the terms reading, contract, model and Rocq text of Simplify. The
   proofs are in SimplifyMutableLoadBoundStatesProofs.v.

   [mutable_load_bound_statement] starts from a state reached from the starts
   of Simplify ([record_states], SimplifyTextCallsSpec.v) that holds the
   accumulator, the term, the argument and the variable, and at which
   [mutable_load_bound_start] holds. It assumes [mutable_load_bound_premise]
   and [binds_premises_states]. If the function returns a result [r] at a
   state [s'], then [result_binds_as_text] (SimplifyBlockSetBoundStatesSpec.v)
   and [does_not_reify] hold of [r]. The corollary
   [mutable_load_binds_scoped_statement] concludes [result_binds_as] with the
   readings of [s']. [mutable_load_bound_machine_statement], with the one
   premise [port_mutable_load_bound_premise], is equivalent to the theorem.

   In place of [binding_keeps] and of the groups [makers], [block_access],
   [texts], [binding_texts], [definitions] and [environments], the theorem
   assumes the six unproved claims of [mutable_load_bound_claims], and the
   claims on binding a variable and the laws of states in
   [mutable_load_bound_premise], all at one reading of kinds [kind_of]. *)

From Stdlib Require Import ZArith Bool List.
From Simplify Require Import Port_monad Kit_laws.
Require Simplify.Simplify_unary_primitive
  Simplify.Simplify_primitive_result.
Require Simplify.env.Downwards_acc Simplify.env.Downwards_env.
From Simplify.decl Require Bound_name Bound_var Debuginfo Downwards_acc
  Downwards_env Flambda Flambda2_types Flambda_kind Flambda_primitive
  Int_ids Mutability Name Name_mode Or_invalid Simple Simplified_named
  Simplify_primitive_result Target_ocaml_int Target_system Variable_.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaMapSpec FlambdaValueSpec FlambdaHeapSpec FlambdaSemanticsSpec.
From OxCamlFlambda2 Require FlambdaPrimitiveModel.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaTypingEnv FlambdaTypingEnvSpec
  FlambdaTypingEnvInvariantSpec FlambdaMeetSpec FlambdaMeetKeepsSpec.
From SimplifyAgainstModel Require Export SimplifyResultBindsSpec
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

(* These claims correspond to fields of [makers] (SimplifyContractsSpec.v)
   and of [block_access] (SimplifyBlockAccessContractsSpec.v), where their
   evidence is given. Each claim applies from every state that satisfies
   [ok St] and holds the inputs of its call. [kind_of] is the reading of a
   kind. *)
Record mutable_load_bound_claims (St : states)
    (Rs : ocaml_state -> readings) (kind_of : K.t -> flambda_kind)
    : Prop := {
  (* If [Simple.is_const v] answers true and [v] has a reading [v_m] at the
     state of the call, [v_m] is a constant. This restates
     [constant_is_constant]. *)
  load_constant_is_constant_ok :
    forall v : Simple.t,
      if_returns_ok St v (Simple.is_const v)
        (fun s b _ =>
           forall v_m : simple,
             simple_reads (Rs s) v v_m ->
             b = true -> exists c : const, v_m = Const c);
  (* What [SPR.create_invalid] returns is Invalid. This restates
     [make_invalid] of [makers]. *)
  load_create_invalid_ok :
    forall dacc : DA.t,
      if_returns_ok St dacc (SPR.create_invalid dacc)
        (fun _ r _ => is_invalid_result r);
  (* If [P.result_kind'] returns a kind for a load with an access kind of
     values, its reading is [Value]. Under [result_kind_of_load], any such
     answer is [K.Value]. *)
  load_result_kind_ok :
    forall p : P.t,
      port_load_of_values p ->
      if_returns_ok St p (P.result_kind' p) (fun _ k _ => kind_of k = Value);
  (* If [T.unknown k] returns a type, then at the state after, that type has
     as a reading the model's unknown type of the kind [kind_of k]. This
     restates [type_unknown], which is stated at the reading of kinds
     [kind_of_compiler]. *)
  load_type_unknown_ok :
    forall k : K.t,
      if_returns_ok St k (T.unknown k)
        (fun _ ty s' =>
           type_reads (Rs s') ty (FlambdaTypeGrammar.unknown (kind_of k)));
  (* If the declared [SPR.create_unknown] returns [r] at [s'], its Rocq text
     returns [result_text r] at [s'] from the same starting state and with
     the same fuel. This is the form over states of [text_create_unknown]. *)
  load_create_unknown_as_text :
    forall (dacc : DA.t) (x : Bound_var.t) (k : K.t) (term : Named.t),
      returns_as_text St (dacc, x, k, term) (SPR.create_unknown dacc x k term)
        (fun _ r => result_text r)
        (fun _ =>
           Simplify.Simplify_primitive_result.create_unknown dacc x k
             term);
  (* If [Simplified_named.create] of a term that is a simple or a primitive
     returns, its record has as its term that simple, or that primitive with
     its debugging information ([port_is_term],
     SimplifyBlockSetBoundStatesSpec.v). This restates [named_of_term]. *)
  load_named_of_term_ok :
    forall (mw : Simplify.decl.Target_system.Machine_width.t)
      (term : Named.t),
      if_returns_ok St (mw, term)
        (Simplify.decl.Simplified_named.create mw term)
        (fun _ sn _ => port_is_term term sn)
}.

(* This is the instance of [gmutable_load_claims]
   (SimplifyMutableLoadBoundMachineSpec.v) at the machine of the Rocq text
   ([port_machine]), its declared types, the readings of each state and the
   calls that the claims name. *)
Definition port_mutable_load_bound_claims (St : states)
    (Rs : ocaml_state -> readings) (kind_of : K.t -> flambda_kind) : Prop :=
  gmutable_load_claims opaque0 El_o0 opaque1 El_o1 port_machine St
    (dcode_of DA.t) (dcode_of T.Typing_env.t) (dcode_of T.t)
    (dcode_of Simple.t) (dcode_of Bound_var.t) (dcode_of K.t)
    (dcode_of Simplify.decl.Target_system.Machine_width.t)
    (dcode_of P.t) (dcode_of Named.t)
    (dcode_of Simplify.decl.Simplified_named.t) SPR.t
    Simplify.Simplify_primitive_result.t
    (fun st => port_readings (Rs st)) kind_of result_text is_invalid_result
    port_is_term port_load_of_values Simple.is_const SPR.create_invalid
    P.result_kind' T.unknown SPR.create_unknown
    Simplify.Simplify_primitive_result.create_unknown
    Simplify.decl.Simplified_named.create.

(* The instance and [mutable_load_bound_claims] are equivalent. *)
Definition port_mutable_load_bound_claims_iff_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings)
    (kind_of : K.t -> flambda_kind),
    port_mutable_load_bound_claims St Rs kind_of
    <-> mutable_load_bound_claims St Rs kind_of.

(* [makers] and [block_access] at a reading [R] give
   [mutable_load_bound_claims] with [R] at every state, for every record of
   states, at the reading of kinds [kind_of_compiler]. *)
(* CR-someday mshinwell: [landed_give_load_claims_statement] has no
   counterpart in this file for other readings of kinds. *)
Definition landed_give_load_claims_statement : Prop :=
  forall R : readings,
    makers R -> block_access R ->
    forall St : states,
      mutable_load_bound_claims St (fun _ => R) kind_of_compiler.

(* ======================================================================== *)
(* 2. The premise, and the start                                            *)
(* ======================================================================== *)

(* [term] is the primitive [prim], a load from the simple [a], and [d] is the
   model's load from [arg_m] with the readings of its access kind, mark and
   field. This is [block_load_inputs_read] (SimplifyMutableBlockLoadSpec.v)
   without the readings of the accumulator, the argument and [a]. *)
Definition port_load_reads (B : block_readings) (term : Named.t)
    (prim : P.t) (a : Simple.t) (arg_m : simple) (d : named) : Prop :=
  exists (kind : P.Block_access_kind.t)
    (mut : Simplify.decl.Mutability.t)
    (field : Simplify.decl.Target_ocaml_int.t) (dbg0 : Debuginfo.t)
    (kind_m : FlambdaPrimitiveModel.block_access_kind),
    prim = P.Unary (P.Block_load kind mut field) a
    /\ term = Simplify.decl.Flambda.Prim prim dbg0
    (* CR-someday mshinwell: This conjunct leaves out loads whose access kind
       is [Naked_floats] or [Mixed], which have no reading
       ([access_kind_of_compiler], SimplifyBlockAccessContractsSpec.v). *)
    /\ access_kind_of_compiler B kind = Some kind_m
    /\ d
       = block_load kind_m (mutability_of_compiler mut) (int_of B field)
           arg_m.

(* [block_load_inputs_read] with, in place of [accumulator_reads], the
   premise that [tenv] is a reading of the typing environment of the text of
   [dacc], and with the model's load [d] named ([port_load_reads]). *)
Definition block_load_inputs_read_text (R : readings) (X : expr_readings)
    (B : block_readings) (dacc : DA.t) (term : Named.t) (prim : P.t)
    (arg : Simple.t) (tenv : Typing_env.t) (arg_m : simple) (d : named)
    : Prop :=
  env_reads R (accumulator_typing_env X dacc) tenv
  /\ simple_reads R arg arg_m
  /\ (exists a : Simple.t,
        port_load_reads B term prim a arg_m d /\ simple_reads R a arg_m).

(* Under [value_text_claims], [block_load_inputs_read_text] gives
   [block_load_inputs_read] for some access kind, mark and field of which [d]
   is the load. *)
Definition block_load_inputs_read_of_text_statement : Prop :=
  forall (R : readings) (X : expr_readings) (B : block_readings)
    (dacc : DA.t) (term : Named.t) (prim : P.t) (arg : Simple.t)
    (tenv : Typing_env.t) (arg_m : simple) (d : named),
    value_text_claims X ->
    block_load_inputs_read_text R X B dacc term prim arg tenv arg_m d ->
    exists (kind_m : FlambdaPrimitiveModel.block_access_kind)
      (mut : Simplify.decl.Mutability.t) (field_m : Z),
      block_load_inputs_read R B dacc term prim arg tenv kind_m mut field_m
        arg_m
      /\ d = block_load kind_m (mutability_of_compiler mut) field_m arg_m.

(* The premise of the theorem, over a record of states [St]. [tnm] and [nmr]
   are the view of the table of names and the reading of its descriptions,
   [Vs s] gives the reading of a variable at the state [s], and [kind_of] the
   reading of a kind. *)
Definition mutable_load_bound_premise (St : states)
    (Rs : ocaml_state -> readings) (Xs : ocaml_state -> expr_readings)
    {Dn : Type} (tnm : table_view Simplify.decl.Name.t Dn)
    (nmr : Dn -> name -> Prop)
    (Vs : ocaml_state -> Simplify.decl.Variable_.t -> variable)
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

(* The inputs have their readings at the starting state [s]
   ([block_load_inputs_read_text]). From each later state that satisfies
   [ok St] and holds [x], a return of [Bound_var.var x] has the reading [x_m]
   at its return state, and a return of [Bound_var.name_mode x] is the normal
   name mode. *)
Definition mutable_load_bound_start (St : states)
    (Rs : ocaml_state -> readings) (Xs : ocaml_state -> expr_readings)
    (Vs : ocaml_state -> Simplify.decl.Variable_.t -> variable)
    (B : block_readings) (dacc : DA.t) (term : Named.t) (prim : P.t)
    (arg : Simple.t) (x : Bound_var.t) (tenv : Typing_env.t) (d : named)
    (arg_m : simple) (x_m : variable) (s : ocaml_state) : Prop :=
  block_load_inputs_read_text (Rs s) (Xs s) B dacc term prim arg tenv arg_m d
  /\ bound_variable_reads_after St Vs s x x_m.

(* ======================================================================== *)
(* 3. The statements                                                        *)
(* ======================================================================== *)

(* [term] is the term given to Simplify and [original_prim] its primitive;
   [arg] is the argument, with the reading [arg_m], and [d] is the model's
   load that [term] has as reading. [x] is the result variable; [tenv] is the
   typing environment of the [Let], [x_m] its variable and [Value] its kind.
   The function does not look at [access_kind], [field], [dbg] and [arg_ty].
   The theorem [mutable_load_bound] proves it. *)
(* CR-someday mshinwell: [mutable_load_bound_statement] lacks a companion
   here showing that a returning load reaches a state of record that holds
   its result. *)
Definition mutable_load_bound_statement : Prop :=
  forall (starts : run_start -> Prop) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings) (B : block_readings)
    (Dn : Type) (tnm : table_view Simplify.decl.Name.t Dn)
    (nmr : Dn -> name -> Prop)
    (Vs : ocaml_state -> Simplify.decl.Variable_.t -> variable)
    (kind_of : K.t -> flambda_kind),
    mutable_load_bound_premise (record_states starts) Rs Xs tnm nmr Vs
      kind_of ->
    forall (good good' : Typing_env.t -> static_env -> env -> Prop)
      (access_kind : P.Block_access_kind.t)
      (field : Simplify.decl.Target_ocaml_int.t) (original_prim : P.t)
      (dacc : DA.t) (term : Named.t) (dbg : Debuginfo.t) (arg : Simple.t)
      (arg_ty : T.t) (x : Bound_var.t) (tenv : Typing_env.t) (d : named)
      (arg_m : simple) (x_m : variable),
      binds_premises_states good good' tenv x_m d Value ->
      if_returns_okp (record_states starts)
        (mutable_load_bound_start (record_states starts) Rs Xs Vs B dacc term
           original_prim arg x tenv d arg_m x_m)
        (dacc, term, arg, x)
        (Simplify.Simplify_unary_primitive.simplify_mutable_block_load
           access_kind field original_prim dacc term dbg arg arg_ty x)
        (fun _ r s' =>
           result_binds_as_text (fun R => block_result_term_reads R B) good
             good' (record_states starts) Rs Xs x_m Value tenv d r s'
           /\ does_not_reify r).

(* A corollary of the theorem above: under the same premises, it concludes
   [result_binds_as] with the readings of the state after. The theorem
   [mutable_load_binds_scoped] proves it. *)
Definition mutable_load_binds_scoped_statement : Prop :=
  forall (starts : run_start -> Prop) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings) (B : block_readings)
    (Dn : Type) (tnm : table_view Simplify.decl.Name.t Dn)
    (nmr : Dn -> name -> Prop)
    (Vs : ocaml_state -> Simplify.decl.Variable_.t -> variable)
    (kind_of : K.t -> flambda_kind),
    mutable_load_bound_premise (record_states starts) Rs Xs tnm nmr Vs
      kind_of ->
    forall (good good' : Typing_env.t -> static_env -> env -> Prop)
      (access_kind : P.Block_access_kind.t)
      (field : Simplify.decl.Target_ocaml_int.t) (original_prim : P.t)
      (dacc : DA.t) (term : Named.t) (dbg : Debuginfo.t) (arg : Simple.t)
      (arg_ty : T.t) (x : Bound_var.t) (tenv : Typing_env.t) (d : named)
      (arg_m : simple) (x_m : variable),
      binds_premises_states good good' tenv x_m d Value ->
      if_returns_okp (record_states starts)
        (mutable_load_bound_start (record_states starts) Rs Xs Vs B dacc term
           original_prim arg x tenv d arg_m x_m)
        (dacc, term, arg, x)
        (Simplify.Simplify_unary_primitive.simplify_mutable_block_load
           access_kind field original_prim dacc term dbg arg arg_ty x)
        (fun _ r s' =>
           result_binds_as (block_result_term_reads (Rs s') B) good good'
             (Rs s') x_m Value tenv d r
           /\ does_not_reify r).

(* ======================================================================== *)
(* 4. The statement over a machine                                          *)
(* ======================================================================== *)

(* The whole premise of the theorem at the machine of the Rocq text: the
   instance of [gmutable_load_bound_premise]
   (SimplifyMutableLoadBoundMachineSpec.v) at the declared types, the
   readings and texts of each state, and the declared calls and the functions
   of the Rocq text that it names. *)
Definition port_mutable_load_bound_premise (St : states)
    (Rs : ocaml_state -> readings) (Xs : ocaml_state -> expr_readings)
    (B : block_readings)
    {Dn : Type} (tnm : table_view Simplify.decl.Name.t Dn)
    (nmr : Dn -> name -> Prop)
    (Vs : ocaml_state -> Simplify.decl.Variable_.t -> variable)
    (kind_of : K.t -> flambda_kind)
    (good good' : Typing_env.t -> static_env -> env -> Prop) (dacc : DA.t)
    (term : Named.t) (prim : P.t) (arg : Simple.t) (x : Bound_var.t)
    (tenv : Typing_env.t) (x_m : variable) (arg_m : simple) (d : named)
    (s : ocaml_state) : Prop :=
  gmutable_load_bound_premise opaque0 El_o0 opaque1 El_o1 port_machine St
    (dcode_of DA.t) (dcode_of T.Typing_env.t) (dcode_of T.t)
    (dcode_of Simple.t) (dcode_of Bound_var.t) (dcode_of K.t)
    (dcode_of Simplify.decl.Target_system.Machine_width.t)
    (dcode_of P.t) (dcode_of Named.t)
    (dcode_of Simplify.decl.Simplified_named.t)
    (dcode_of Simplify.decl.Name.t)
    (dcode_of Simplify.decl.Variable_.t)
    (dcode_of Simplify.decl.Bound_name.t)
    (dcode_of Simplify.decl.Downwards_env.t)
    (dcode_of Simplify.env.Downwards_acc.t)
    (dcode_of Simplify.env.Downwards_env.t)
    Dn SPR.t Simplify.Simplify_primitive_result.t
    Simplify.decl.Name_mode.t (fun st => port_readings (Rs st))
    tnm nmr Vs kind_of
    Simplify.decl.Name_mode.normal (fun st => da_text (Xs st))
    (fun st => de_text (Xs st)) Simplify.env.Downwards_acc.denv
    (fun st denv => denv_typing_env (Xs st) denv) result_text
    is_invalid_result port_is_term port_load_of_values (port_load_reads B)
    Simplify.decl.Downwards_acc.denv
    Simplify.decl.Downwards_env.typing_env
    Simplify.decl.Downwards_acc.add_variable
    Simplify.env.Downwards_acc.add_variable
    Simplify.decl.Downwards_env.add_variable
    Simplify.env.Downwards_env.add_variable Simple.is_const
    SPR.create_invalid P.result_kind' T.unknown SPR.create_unknown
    Simplify.Simplify_primitive_result.create_unknown
    Simplify.decl.Simplified_named.create Simplify.decl.Name.var
    T.kind Simplify.decl.Bound_var.var
    Simplify.decl.Bound_var.name_mode
    Simplify.decl.Bound_name.create_var T.Typing_env.add_definition
    T.Typing_env.add_equation good good' dacc term prim arg x tenv x_m arg_m
    d s.

(* The theorem with the one premise [port_mutable_load_bound_premise]. The
   theorem [mutable_load_bound_machine] proves it. *)
Definition mutable_load_bound_machine_statement : Prop :=
  forall (starts : run_start -> Prop) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings) (B : block_readings)
    (Dn : Type) (tnm : table_view Simplify.decl.Name.t Dn)
    (nmr : Dn -> name -> Prop)
    (Vs : ocaml_state -> Simplify.decl.Variable_.t -> variable)
    (kind_of : K.t -> flambda_kind)
    (good good' : Typing_env.t -> static_env -> env -> Prop)
    (access_kind : P.Block_access_kind.t)
    (field : Simplify.decl.Target_ocaml_int.t) (original_prim : P.t)
    (dacc : DA.t) (term : Named.t) (dbg : Debuginfo.t) (arg : Simple.t)
    (arg_ty : T.t) (x : Bound_var.t) (tenv : Typing_env.t) (d : named)
    (arg_m : simple) (x_m : variable) (n : nat) (s : ocaml_state),
    port_mutable_load_bound_premise (record_states starts) Rs Xs B tnm nmr Vs
      kind_of good good' dacc term original_prim arg x tenv x_m arg_m d s ->
    wp
      (Simplify.Simplify_unary_primitive.simplify_mutable_block_load
         access_kind field original_prim dacc term dbg arg arg_ty x)
      (fun r s' =>
         result_binds_as_text (fun R => block_result_term_reads R B) good
           good' (record_states starts) Rs Xs x_m Value tenv d r s'
         /\ does_not_reify r)
      any_exn n s.

(* ======================================================================== *)
(* 5. The bridge of the two statements                                      *)
(* ======================================================================== *)

(* The theorem over a machine and [mutable_load_bound_statement] are
   equivalent. *)
Definition mutable_load_bound_machine_statement_iff_statement : Prop :=
  mutable_load_bound_machine_statement <-> mutable_load_bound_statement.
