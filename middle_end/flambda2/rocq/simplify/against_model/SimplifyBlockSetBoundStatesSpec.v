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

(* The theorem here is about [simplify_block_set] (Simplify_binary_primitive.v),
   which simplifies a store to a field of a block whose result a [Let] binds.
   It restates [simplify_block_set_binds_statement] (SimplifyBlockSetSpec.v,
   line 183) over a record of states [St] ([states], SimplifyStatesSpec.v):
   which states of the machine of the Rocq text qualify, what they hold and
   which follows which. The readings [Rs s] and [Xs s] depend on the state
   [s], and at [s] the text of a declared accumulator is the Rocq record that
   [Xs s] gives it. README.md explains the terms reading, contract, model and
   Rocq text of Simplify. The proofs are in SimplifyBlockSetBoundStatesProofs.v.

   [block_set_bound_statement] starts from a state reached from the starts of
   Simplify ([record_states], SimplifyTextCallsSpec.v) that holds the
   accumulator, the term and the variable, and at which [block_set_bound_start]
   holds. It assumes [block_set_bound_premise] and [binds_premises_states]. If
   the function returns a result [r] at a state [s'], then
   [result_binds_as_text] and [does_not_reify] hold of [r]. The corollary
   [block_set_binds_scoped_statement] concludes [result_binds_as] with the
   readings of [s']. [block_set_bound_machine_statement] is the theorem with
   the one premise [port_block_set_bound_premise]; the two are equivalent.

   In place of [block_access], [binding_keeps] and the groups [texts],
   [binding_texts], [definitions] and [environments], the theorem assumes the
   three unproved claims of [block_set_bound_claims] and the claims on binding
   a variable that [block_set_bound_premise] lists. This file follows no file
   of the compiler. *)

From Stdlib Require Import ZArith Bool List.
From Simplify Require Import Port_monad Kit_laws.
Require Simplify.Simplify_binary_primitive
  Simplify.Simplify_primitive_result.
Require Simplify.env.Downwards_acc Simplify.env.Downwards_env.
From Simplify.decl Require Bound_name Bound_var Debuginfo Downwards_acc
  Downwards_env Flambda Flambda2_types Flambda_kind Flambda_primitive
  Int_ids Name Name_mode Or_invalid Simple Simplified_named
  Simplify_primitive_result Target_ocaml_int Target_system Variable_.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaMapSpec FlambdaValueSpec FlambdaHeapSpec FlambdaSemanticsSpec.
From OxCamlFlambda2 Require FlambdaPrimitiveModel.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaTypingEnv FlambdaTypingEnvSpec
  FlambdaTypingEnvInvariantSpec FlambdaMeetSpec FlambdaMeetKeepsSpec.
From SimplifyAgainstModel Require Export SimplifyResultBindsSpec
  SimplifyBlockSetSpec SimplifyReturnsAsTextSpec
  SimplifyDefinitionsStatesSpec SimplifyBindingStatesSpec
  SimplifyBlockSetBoundMachineSpec.
Import ListNotations.

Local Open Scope Z_scope.

(* ======================================================================== *)
(* 1. What the result gives the [Let], at a state                           *)
(* ======================================================================== *)

(* This is [result_binds_as] (SimplifyBlockAccessContractsSpec.v) with the
   readings of the state [s'], where [reads] gives the reading of the result's
   term. For an [Ok] result, in place of [accumulator_reads], the typing
   environment of the text of the result's accumulator has a reading [tenv']
   at [s'] and at every later state ([stays]), and [x_m] is in scope in terms
   under [tenv']. *)
(* CR-someday mshinwell: [result_binds_as_text] carries the reading [tenv']
   to later states, but not the reading [d'] of the result's term. It does
   not state [typing_env_fits] of [tenv']. *)
Definition result_binds_as_text
    (reads :
       readings -> Simplify.decl.Simplified_named.simplified_named ->
       named -> Prop)
    (good good' : Typing_env.t -> static_env -> env -> Prop) (St : states)
    (Rs : ocaml_state -> readings) (Xs : ocaml_state -> expr_readings)
    (x_m : variable) (kind : flambda_kind) (tenv : Typing_env.t) (d : named)
    (r : SPR.t) (s' : ocaml_state) : Prop :=
  match r with
  | Simplify.decl.Simplified_named.Rewritten _ => False
  | Simplify.decl.Simplified_named.Simplified simplified =>
    match SPR.simplified_named simplified with
    | Simplify.decl.Or_invalid.Invalid => never_runs tenv d
    | Simplify.decl.Or_invalid.Ok sn =>
      exists (d' : named) (tenv' : Typing_env.t),
        reads (Rs s') (Simplify.decl.Simplified_named.named sn) d'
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

(* Under [value_text_claims] at [Xs s'], [result_binds_as_text] gives
   [result_binds_as] with the readings [Rs s']. *)
Definition result_binds_as_text_gives_landed_statement : Prop :=
  forall
    (reads :
       readings -> Simplify.decl.Simplified_named.simplified_named ->
       named -> Prop)
    (good good' : Typing_env.t -> static_env -> env -> Prop) (St : states)
    (Rs : ocaml_state -> readings) (Xs : ocaml_state -> expr_readings)
    (x_m : variable) (kind : flambda_kind) (tenv : Typing_env.t) (d : named)
    (r : SPR.t) (s' : ocaml_state),
    value_text_claims (Xs s') ->
    result_binds_as_text reads good good' St Rs Xs x_m kind tenv d r s' ->
    result_binds_as (reads (Rs s')) good good' (Rs s') x_m kind tenv d r.

(* ======================================================================== *)
(* 2. Three claims on the calls of [SPR.create_unit]                        *)
(* ======================================================================== *)

(* If [term] is a simple or a primitive, the term of [sn] is that same term
   ([is_the_term], SimplifyContractsSpec.v). *)
Definition port_is_term (term : Named.t)
    (sn : Simplify.decl.Simplified_named.t) : Prop :=
  is_the_term term (Simplify.decl.Simplified_named.named sn).

(* These claims correspond to fields of [block_access]
   (SimplifyBlockAccessContractsSpec.v), where their evidence is given. Each
   call starts at a state that satisfies [ok St] and holds its inputs. *)
Record block_set_bound_claims (St : states) (Rs : ocaml_state -> readings)
    : Prop := {
  (* If the declared [SPR.create_unit] returns [r] at [s'], its Rocq text
     returns [result_text r] at [s'] from the same starting state and with the
     same fuel. This is the form over states of [text_create_unit]. *)
  bound_create_unit_as_text :
    forall (dacc : DA.t) (x : Bound_var.t) (term : Named.t),
      returns_as_text St (dacc, x, term) (SPR.create_unit dacc x term)
        (fun _ r => result_text r)
        (fun _ =>
           Simplify.Simplify_primitive_result.create_unit dacc x term);
  (* If [Target_ocaml_int.zero mw] returns a number [i] at a state [s'], then
     from every later state that holds [i], if [T.this_tagged_immediate i]
     returns a type, that type has the reading [this_tagged_immediate 0] at
     the state after. This restates [type_this_tagged_zero]. *)
  bound_type_tagged_zero_ok :
    forall mw : Simplify.decl.Target_system.Machine_width.t,
      if_returns_ok St mw (Simplify.decl.Target_ocaml_int.zero mw)
        (fun _ i s' =>
           later_ok St s' i (T.this_tagged_immediate i)
             (fun _ ty s'' =>
                type_reads (Rs s'') ty (this_tagged_immediate 0)));
  (* If [Simplified_named.create] of a term that is a simple or a primitive
     returns, its record has as its term that simple, or that primitive with
     its debugging information. This restates [named_of_term]. *)
  bound_named_of_term_ok :
    forall (mw : Simplify.decl.Target_system.Machine_width.t)
      (term : Named.t),
      if_returns_ok St (mw, term)
        (Simplify.decl.Simplified_named.create mw term)
        (fun _ sn _ => port_is_term term sn)
}.

(* This is the instance of [gblock_set_claims]
   (SimplifyBlockSetBoundMachineSpec.v) at the machine of the Rocq text
   ([port_machine]), its declared types, the readings of each state and the
   calls that the claims name. *)
Definition port_block_set_bound_claims (St : states)
    (Rs : ocaml_state -> readings) : Prop :=
  gblock_set_claims opaque0 El_o0 opaque1 El_o1 port_machine St
    (dcode_of DA.t) (dcode_of T.Typing_env.t) (dcode_of T.t)
    (dcode_of Simple.t) (dcode_of Bound_var.t)
    (dcode_of Simplify.decl.Target_system.Machine_width.t)
    (dcode_of Simplify.decl.Target_ocaml_int.t) (dcode_of Named.t)
    (dcode_of Simplify.decl.Simplified_named.t) SPR.t
    Simplify.Simplify_primitive_result.t
    (fun st => port_readings (Rs st)) result_text port_is_term
    SPR.create_unit Simplify.Simplify_primitive_result.create_unit
    Simplify.decl.Target_ocaml_int.zero T.this_tagged_immediate
    Simplify.decl.Simplified_named.create.

(* The instance and [block_set_bound_claims] are equivalent. *)
Definition port_block_set_bound_claims_iff_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings),
    port_block_set_bound_claims St Rs <-> block_set_bound_claims St Rs.

(* [block_access] at a reading [R] gives [block_set_bound_claims] with [R] at
   every state, for every record of states. *)
Definition block_access_gives_claims_statement : Prop :=
  forall R : readings,
    block_access R ->
    forall St : states, block_set_bound_claims St (fun _ => R).

(* ======================================================================== *)
(* 3. The premise and the start                                             *)
(* ======================================================================== *)

(* [term] is a store on the simples [block] and [new], and has the reading
   [d] where they have the readings [block_m] and [new_m]: [block_set_reads]
   (SimplifyBlockAccessContractsSpec.v) without the readings of the two
   simples. *)
Definition port_store_reads (B : block_readings) (term : Named.t)
    (block new : Simple.t) (block_m new_m : simple) (d : named) : Prop :=
  exists (kind : P.Block_access_kind.t) (init : P.Init_or_assign.t)
    (field : Simplify.decl.Target_ocaml_int.t) (dbg0 : Debuginfo.t)
    (kind_m : FlambdaPrimitiveModel.block_access_kind)
    (init_m : FlambdaPrimitiveModel.init_or_assign),
    term
    = Simplify.decl.Flambda.Prim
        (P.Binary (P.Block_set kind init field) block new) dbg0
    /\ access_kind_of_compiler B kind = Some kind_m
    /\ init_of B init = Some init_m
    /\ d = block_set kind_m init_m (int_of B field) block_m new_m.

(* [block_set_inputs_read] (SimplifyBlockSetSpec.v) with, in place of
   [accumulator_reads], the premise that [tenv] is a reading of the typing
   environment of the text of [dacc]. *)
Definition block_set_inputs_read_text (R : readings) (X : expr_readings)
    (B : block_readings) (dacc : DA.t) (term : Named.t)
    (tenv : Typing_env.t) (d : named) : Prop :=
  env_reads R (accumulator_typing_env X dacc) tenv
  /\ (exists (block new : Simple.t) (block_m new_m : simple),
        port_store_reads B term block new block_m new_m d
        /\ simple_reads R block block_m
        /\ simple_reads R new new_m).

(* Under [value_text_claims], [block_set_inputs_read_text] gives
   [block_set_inputs_read]. *)
Definition block_set_inputs_read_of_text_statement : Prop :=
  forall (R : readings) (X : expr_readings) (B : block_readings)
    (dacc : DA.t) (term : Named.t) (tenv : Typing_env.t) (d : named),
    value_text_claims X ->
    block_set_inputs_read_text R X B dacc term tenv d ->
    block_set_inputs_read R B dacc term tenv d.

(* The premise of the theorem, over a record of states [St]. [tnm] and [nmr]
   are the view of the table of names and the reading of its descriptions,
   [Vs s] gives the reading of a variable at the state [s], and [kind_of] the
   reading of a kind. *)
Definition block_set_bound_premise (St : states)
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
  /\ block_set_bound_claims St Rs
  /\ name_kind_claims St Rs tnm nmr Vs kind_of
  /\ definition_joined St Rs Vs kind_of definition_holds
  /\ equation_claims St Rs tnm nmr.

(* The inputs have their readings at the starting state [s]. From each later
   state that satisfies [ok St] and holds [x], a return of [Bound_var.var x]
   has the reading [x_m] at its return state, and a return of
   [Bound_var.name_mode x] is the normal name mode. *)
Definition block_set_bound_start (St : states)
    (Rs : ocaml_state -> readings) (Xs : ocaml_state -> expr_readings)
    (Vs : ocaml_state -> Simplify.decl.Variable_.t -> variable)
    (B : block_readings) (dacc : DA.t) (term : Named.t) (x : Bound_var.t)
    (tenv : Typing_env.t) (d : named) (x_m : variable) (s : ocaml_state)
    : Prop :=
  block_set_inputs_read_text (Rs s) (Xs s) B dacc term tenv d
  /\ bound_variable_reads_after St Vs s x x_m.

(* ======================================================================== *)
(* 4. The theorem and its corollary                                         *)
(* ======================================================================== *)

(* [term] is the term given to Simplify, a store with the reading [d]; [x] is
   the result variable; [tenv] is the typing environment of the [Let], [x_m]
   its variable and [Value] its kind. The function uses only [dacc], [x] and
   [term]. The theorem [block_set_bound] proves it. *)
(* CR-someday mshinwell: [block_set_bound_statement] has no companion that
   shows that the state after belongs to the record of states and holds the
   result. *)
Definition block_set_bound_statement : Prop :=
  forall (starts : run_start -> Prop) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings) (B : block_readings)
    (Dn : Type) (tnm : table_view Simplify.decl.Name.t Dn)
    (nmr : Dn -> name -> Prop)
    (Vs : ocaml_state -> Simplify.decl.Variable_.t -> variable)
    (kind_of : K.t -> flambda_kind),
    block_set_bound_premise (record_states starts) Rs Xs tnm nmr Vs kind_of ->
    forall (good good' : Typing_env.t -> static_env -> env -> Prop)
      (access_kind : P.Block_access_kind.t) (init : P.Init_or_assign.t)
      (field : Simplify.decl.Target_ocaml_int.t) (dacc : DA.t)
      (term : Named.t) (dbg : Debuginfo.t) (arg1 : Simple.t)
      (arg1_ty : T.t) (arg2 : Simple.t) (arg2_ty : T.t) (x : Bound_var.t)
      (tenv : Typing_env.t) (d : named) (x_m : variable),
      binds_premises_states good good' tenv x_m d Value ->
      if_returns_okp (record_states starts)
        (block_set_bound_start (record_states starts) Rs Xs Vs B dacc term x
           tenv d x_m)
        (dacc, term, x)
        (Simplify.Simplify_binary_primitive.simplify_block_set access_kind
           init field dacc term dbg arg1 arg1_ty arg2 arg2_ty x)
        (fun _ r s' =>
           result_binds_as_text (fun R => block_result_term_reads R B) good
             good' (record_states starts) Rs Xs x_m Value tenv d r s'
           /\ does_not_reify r).

(* A corollary of the theorem above: under the same premises, it concludes
   [result_binds_as] with the readings of the state after. The theorem
   [block_set_binds_scoped] proves it. *)
Definition block_set_binds_scoped_statement : Prop :=
  forall (starts : run_start -> Prop) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings) (B : block_readings)
    (Dn : Type) (tnm : table_view Simplify.decl.Name.t Dn)
    (nmr : Dn -> name -> Prop)
    (Vs : ocaml_state -> Simplify.decl.Variable_.t -> variable)
    (kind_of : K.t -> flambda_kind),
    block_set_bound_premise (record_states starts) Rs Xs tnm nmr Vs kind_of ->
    forall (good good' : Typing_env.t -> static_env -> env -> Prop)
      (access_kind : P.Block_access_kind.t) (init : P.Init_or_assign.t)
      (field : Simplify.decl.Target_ocaml_int.t) (dacc : DA.t)
      (term : Named.t) (dbg : Debuginfo.t) (arg1 : Simple.t)
      (arg1_ty : T.t) (arg2 : Simple.t) (arg2_ty : T.t) (x : Bound_var.t)
      (tenv : Typing_env.t) (d : named) (x_m : variable),
      binds_premises_states good good' tenv x_m d Value ->
      if_returns_okp (record_states starts)
        (block_set_bound_start (record_states starts) Rs Xs Vs B dacc term x
           tenv d x_m)
        (dacc, term, x)
        (Simplify.Simplify_binary_primitive.simplify_block_set access_kind
           init field dacc term dbg arg1 arg1_ty arg2 arg2_ty x)
        (fun _ r s' =>
           result_binds_as (block_result_term_reads (Rs s') B) good good'
             (Rs s') x_m Value tenv d r
           /\ does_not_reify r).

(* ======================================================================== *)
(* 5. The theorem over a machine                                            *)
(* ======================================================================== *)

(* The whole premise of the theorem at the machine of the Rocq text: the
   instance of [gblock_set_bound_premise] (SimplifyBlockSetBoundMachineSpec.v)
   at the declared types, the readings and texts of each state, and the
   declared calls and the functions of the Rocq text that it names. *)
Definition port_block_set_bound_premise (St : states)
    (Rs : ocaml_state -> readings) (Xs : ocaml_state -> expr_readings)
    (B : block_readings)
    {Dn : Type} (tnm : table_view Simplify.decl.Name.t Dn)
    (nmr : Dn -> name -> Prop)
    (Vs : ocaml_state -> Simplify.decl.Variable_.t -> variable)
    (kind_of : K.t -> flambda_kind)
    (good good' : Typing_env.t -> static_env -> env -> Prop) (dacc : DA.t)
    (term : Named.t) (x : Bound_var.t) (tenv : Typing_env.t)
    (x_m : variable) (d : named) (s : ocaml_state) : Prop :=
  gblock_set_bound_premise opaque0 El_o0 opaque1 El_o1 port_machine St
    (dcode_of DA.t) (dcode_of T.Typing_env.t) (dcode_of T.t)
    (dcode_of Simple.t) (dcode_of Bound_var.t) (dcode_of K.t)
    (dcode_of Simplify.decl.Target_system.Machine_width.t)
    (dcode_of Simplify.decl.Target_ocaml_int.t) (dcode_of Named.t)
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
    (fun st denv => denv_typing_env (Xs st) denv) result_text port_is_term
    (port_store_reads B) Simplify.decl.Downwards_acc.denv
    Simplify.decl.Downwards_env.typing_env
    Simplify.decl.Downwards_acc.add_variable
    Simplify.env.Downwards_acc.add_variable
    Simplify.decl.Downwards_env.add_variable
    Simplify.env.Downwards_env.add_variable SPR.create_unit
    Simplify.Simplify_primitive_result.create_unit
    Simplify.decl.Target_ocaml_int.zero T.this_tagged_immediate
    Simplify.decl.Simplified_named.create Simplify.decl.Name.var
    T.kind Simplify.decl.Bound_var.var
    Simplify.decl.Bound_var.name_mode
    Simplify.decl.Bound_name.create_var T.Typing_env.add_definition
    T.Typing_env.add_equation good good' dacc term x tenv x_m d s.

(* The theorem with the one premise [port_block_set_bound_premise]. The
   theorem [block_set_bound_machine] proves it. *)
Definition block_set_bound_machine_statement : Prop :=
  forall (starts : run_start -> Prop) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings) (B : block_readings)
    (Dn : Type) (tnm : table_view Simplify.decl.Name.t Dn)
    (nmr : Dn -> name -> Prop)
    (Vs : ocaml_state -> Simplify.decl.Variable_.t -> variable)
    (kind_of : K.t -> flambda_kind)
    (good good' : Typing_env.t -> static_env -> env -> Prop)
    (access_kind : P.Block_access_kind.t) (init : P.Init_or_assign.t)
    (field : Simplify.decl.Target_ocaml_int.t) (dacc : DA.t)
    (term : Named.t) (dbg : Debuginfo.t) (arg1 : Simple.t) (arg1_ty : T.t)
    (arg2 : Simple.t) (arg2_ty : T.t) (x : Bound_var.t)
    (tenv : Typing_env.t) (d : named) (x_m : variable) (n : nat)
    (s : ocaml_state),
    port_block_set_bound_premise (record_states starts) Rs Xs B tnm nmr Vs
      kind_of good good' dacc term x tenv x_m d s ->
    wp
      (Simplify.Simplify_binary_primitive.simplify_block_set access_kind
         init field dacc term dbg arg1 arg1_ty arg2 arg2_ty x)
      (fun r s' =>
         result_binds_as_text (fun R => block_result_term_reads R B) good
           good' (record_states starts) Rs Xs x_m Value tenv d r s'
         /\ does_not_reify r)
      any_exn n s.

(* ======================================================================== *)
(* 6. The two forms are equivalent                                          *)
(* ======================================================================== *)

(* The theorem over a machine and the theorem are equivalent. *)
Definition block_set_bound_machine_statement_iff_statement : Prop :=
  block_set_bound_machine_statement <-> block_set_bound_statement.
