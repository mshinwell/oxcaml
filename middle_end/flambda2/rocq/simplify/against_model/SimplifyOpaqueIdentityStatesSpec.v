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

(* The statements here are about [simplify_opaque_identity]
   (Simplify_unary_primitive.v, lines 1193 to 1196), in the form of the
   states, and are proved in SimplifyOpaqueIdentityStatesProofs.v. README.md
   explains the terms reading, contract, model, Rocq text of Simplify, the
   form of the states and over a machine. The function is one call of the
   declared [SPR.create_unknown] on the accumulator, the result variable,
   the kind and the term; it does not look at the argument or its type.

   [opaque_identity_binds_states_statement] is the form of the states of
   [opaque_identity_binds_statement] (SimplifyUnaryBindsSpec.v): if the
   function returns [r], [result_binds_states] and [does_not_reify] hold of
   [r] at the readings of the state after, for the model's opaque identity
   on a simple. [opaque_identity_correct_states_statement] is the form of
   the states of [opaque_identity_correct_statement]
   (SimplifyUnaryKindsSpec.v): if the function returns [r], [r] has a
   reading as a decision that is right for that term ([result_correct]).
   Section 5 states both over a machine; section 6 states the bridges
   between the two forms and from groups of contracts of the tree.

   The records of section 1 are unproved contracts. The statement of the
   [Let] assumes [opaque_binds_claims], the laws and contracts shared with
   [add_variable_starts_states_statement] (SimplifyBindingStatesSpec.v),
   [opaque_model_premises] and the start [opaque_binds_start]. The other
   statement assumes [opaque_correct_claims], that the term is a primitive,
   and the start [opaque_correct_start]. *)

From Stdlib Require Import ZArith Bool List.
From Simplify Require Import Port_monad Kit_laws.
Require Simplify.Simplify_unary_primitive.
From Simplify.decl Require Debuginfo.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaSemanticsSpec.
From OxCamlFlambda2 Require FlambdaPrimitiveModel.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar FlambdaTypingEnv.
From SimplifyAgainstModel Require Export
  SimplifyUnaryArithBindsFullStatesSpec SimplifyOpaqueIdentityMachineSpec.
From SimplifyAgainstModel Require SimplifyUnaryBindsSpec
  SimplifyUnaryKindsSpec SimplifyUnaryPrimitivesSpec SimplifyResultBindsSpec
  SimplifyUnaryContractsSpec.
Import ListNotations.

(* ======================================================================== *)
(* 1. The claims                                                            *)
(* ======================================================================== *)

(* The three contracts of the statement of the [Let]. Each speaks of calls
   from states with [ok] that hold the inputs ([if_returns_ok]), and is the
   form of the states of a field of [need_meet_binds_claims]
   (SimplifyUnaryArithBindsFullStatesSpec.v): [nb_type_unknown],
   [nb_create_unknown_adds] and [nb_flag]. *)
Record opaque_binds_claims (St : states) (Rs : ocaml_state -> readings)
    : Prop := {
  (* If [T.unknown] of a kind returns a type, the type has, at the state
     after, the reading of the model's unknown type of that kind. *)
  ob_type_unknown :
    forall k : K.t,
      if_returns_ok St k (T.unknown k)
        (fun _ ty s' =>
           type_reads (Rs s') ty
             (FlambdaTypeGrammar.unknown (kind_of_compiler k)));
  (* If a property [Q] holds wherever [port_unknown_then_add] returns
     ([T.unknown] of the kind, then [DA.add_variable] of the variable at
     that type), then wherever [SPR.create_unknown] returns, some
     accumulator satisfies [port_result_is] with the result and the term
     given, and [Q] holds of the state of the call, that accumulator and
     the state after. *)
  ob_create_unknown_adds :
    forall (dacc : DA.t) (x : Bound_var.t) (k : K.t) (term : Named.t)
      (Q : ocaml_state -> DA.t -> ocaml_state -> Prop),
      if_returns_ok St (dacc, x, k, term) (port_unknown_then_add dacc x k) Q ->
      if_returns_ok St (dacc, x, k, term) (SPR.create_unknown dacc x k term)
        (fun s r s' =>
           exists dacc' : DA.t, port_result_is r term dacc' /\ Q s dacc' s');
  (* If [SPR.create_unknown] returns a [Simplified] result, its flag is
     false ([result_flag_is]). *)
  ob_flag :
    forall (dacc : DA.t) (x : Bound_var.t) (k : K.t) (term : Named.t),
      if_returns_ok St (dacc, x, k, term) (SPR.create_unknown dacc x k term)
        (fun _ r _ => result_flag_is r false)
}.

(* The contract of the statement of the right decision: the form of
   [uac_unknown] of [unary_arith_claims]
   (SimplifyUnaryArithPremisesStatesSpec.v). If [SPR.create_unknown] returns
   from a state with [ok] that holds [dacc], [x] and [term], where [tenv],
   not bottom, is a reading of the typing environment of the text of
   [dacc] and the reading gives [x] no type, some accumulator satisfies
   [port_result_is] with the result and the term given; at the state
   after, it gives [x] a type whose reading is the model's unknown type of
   the kind. The kind holds no identifier, so the state need not hold it. *)
Record opaque_correct_claims (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings) : Prop := {
  or_unknown :
    forall (dacc : DA.t) (tenv : Typing_env.t) (x : Bound_var.t) (k : K.t)
      (term : Named.t),
      if_returns_ok St (dacc, x, term) (SPR.create_unknown dacc x k term)
        (fun s r s' =>
           env_reads (Rs s) (accumulator_typing_env (Xs s) dacc) tenv ->
           Typing_env.is_bottom tenv = false ->
           type_of_variable (Rs s) dacc x = None ->
           exists (dacc' : DA.t) (ty : T.t),
             port_result_is r term dacc'
             /\ type_of_variable (Rs s') dacc' x = Some ty
             /\ type_reads (Rs s') ty
                  (FlambdaTypeGrammar.unknown (kind_of_compiler k)))
}.

(* ======================================================================== *)
(* 2. The term, and the two starts                                          *)
(* ======================================================================== *)

(* The term is a primitive. *)
Definition named_is_prim (term : Named.t) : Prop :=
  exists (prim : P.t) (dbg : Simplify.decl.Debuginfo.t),
    term = Simplify.decl.Flambda.Prim prim dbg.

(* The start of the statement of the [Let], at the state [s] of the call:
   at every later state with [ok] that holds [dacc], [tenv] is a reading of
   the typing environment of its text; at every later state with [ok] that
   holds [term], [term_reads_as] gives [term] the reading [d]; and where
   [Bound_var.var] and [Bound_var.name_mode] of [x], called from a later
   state with [ok] that holds [x], return, they give a variable with the
   reading [x_m] and the normal name mode ([bound_variable_reads_after]).
   It is [need_meet_binds_start] without the premises on the prover. *)
Definition opaque_binds_start (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Vs : ocaml_state -> Simplify.decl.Variable_.t -> variable)
    (dacc : DA.t) (term : Named.t) (x : Bound_var.t) (tenv : Typing_env.t)
    (x_m : variable) (d : named) (s : ocaml_state) : Prop :=
  (forall s' : ocaml_state,
     ok St s' -> stays St s s' -> held St s' dacc ->
     env_reads (Rs s') (accumulator_typing_env (Xs s') dacc) tenv)
  /\ (forall s' : ocaml_state,
        ok St s' -> stays St s s' -> held St s' term ->
        term_reads_as (Rs s') term d)
  /\ bound_variable_reads_after St Vs s x x_m.

(* The start of the statement of the right decision, at the state [s] of
   the call only: [tenv] is a reading of the typing environment of the text
   of [dacc], [tenv] is not bottom, and the reading gives [x] no type in
   [dacc]. *)
Definition opaque_correct_start (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings) (dacc : DA.t) (x : Bound_var.t)
    (tenv : Typing_env.t) (s : ocaml_state) : Prop :=
  env_reads (Rs s) (accumulator_typing_env (Xs s) dacc) tenv
  (* CR-someday mshinwell: This start leaves out the runs where [tenv] is
     bottom, and those where the reading already gives [x] a type in
     [dacc]. *)
  /\ Typing_env.is_bottom tenv = false
  /\ type_of_variable (Rs s) dacc x = None.

(* ======================================================================== *)
(* 3. The statement of the [Let]                                             *)
(* ======================================================================== *)

(* [term] is the term given to Simplify and [x] the result variable;
   [tenv] is the typing environment of the [Let], [x_m] its variable and
   [d] its defining expression, the model's opaque identity at the kind
   [kind_of_compiler kind] on [arg_m]. The state of the call holds [dacc],
   [kind], [term] and [x]. The proof is [opaque_identity_binds_states]. *)
(* CR-someday mshinwell: [opaque_identity_binds_states_statement] has no
   companion here showing that the return state is reached, holds the result
   and follows the initial state. No example here satisfies the premises
   together. *)
Definition opaque_identity_binds_states_statement : Prop :=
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
    opaque_binds_claims (record_states starts) Rs ->
    forall (good good' : Typing_env.t -> static_env -> env -> Prop)
      (x_m : variable) (dacc : DA.t) (kind : K.t) (term : Named.t)
      (arg : Simple.t) (arg_ty : T.t) (x : Bound_var.t)
      (tenv : Typing_env.t) (arg_m : simple),
      let u := FlambdaPrimitiveModel.Opaque_identity (kind_of_compiler kind)
      in
      let d := SimplifyUnaryKindsSpec.unary_term u arg_m in
      opaque_model_premises good good' tenv x_m
        (SimplifyUnaryBindsSpec.unary_kind u) d ->
      if_returns_okp (record_states starts)
        (opaque_binds_start (record_states starts) Rs Xs Vs dacc term x tenv
           x_m d)
        (dacc, kind, term, x)
        (U.simplify_opaque_identity dacc kind term arg arg_ty x)
        (fun _ (r : SPR.t) s' =>
           result_binds_states good good' (Rs s') (Xs s') x_m
             (SimplifyUnaryBindsSpec.unary_kind u) tenv d r
           /\ SimplifyResultBindsSpec.does_not_reify r).

(* The same statement with the conclusion [result_binds], where the
   accumulator of the result has its reading by [accumulator_reads] at the
   state after. It follows from the statement above by
   [result_binds_states_gives_landed_statement]. The proof is
   [opaque_identity_binds_landed]. *)
Definition opaque_identity_binds_landed_statement : Prop :=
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
    opaque_binds_claims (record_states starts) Rs ->
    forall (good good' : Typing_env.t -> static_env -> env -> Prop)
      (x_m : variable) (dacc : DA.t) (kind : K.t) (term : Named.t)
      (arg : Simple.t) (arg_ty : T.t) (x : Bound_var.t)
      (tenv : Typing_env.t) (arg_m : simple),
      let u := FlambdaPrimitiveModel.Opaque_identity (kind_of_compiler kind)
      in
      let d := SimplifyUnaryKindsSpec.unary_term u arg_m in
      opaque_model_premises good good' tenv x_m
        (SimplifyUnaryBindsSpec.unary_kind u) d ->
      if_returns_okp (record_states starts)
        (opaque_binds_start (record_states starts) Rs Xs Vs dacc term x tenv
           x_m d)
        (dacc, kind, term, x)
        (U.simplify_opaque_identity dacc kind term arg arg_ty x)
        (fun _ (r : SPR.t) s' =>
           SimplifyResultBindsSpec.result_binds good good' (Rs s') x_m
             (SimplifyUnaryBindsSpec.unary_kind u) tenv d r
           /\ SimplifyResultBindsSpec.does_not_reify r).

(* ======================================================================== *)
(* 4. The statement of the right decision                                    *)
(* ======================================================================== *)

(* The state of the call holds [dacc], [term] and [x]. No premise relates
   [arg_m] to the argument or [d] to the term. The proof is
   [opaque_identity_correct_states]. *)
Definition opaque_identity_correct_states_statement : Prop :=
  forall (starts : run_start -> Prop) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings),
    opaque_correct_claims (record_states starts) Rs Xs ->
    forall (dacc : DA.t) (kind : K.t) (term : Named.t) (arg : Simple.t)
      (arg_ty : T.t) (x : Bound_var.t) (tenv : Typing_env.t)
      (arg_m : simple),
      let d :=
        SimplifyUnaryKindsSpec.unary_term
          (FlambdaPrimitiveModel.Opaque_identity (kind_of_compiler kind))
          arg_m
      in
      (* CR-someday mshinwell: This premise leaves out the calls where the
         term given is not a primitive. *)
      named_is_prim term ->
      if_returns_okp (record_states starts)
        (opaque_correct_start Rs Xs dacc x tenv)
        (dacc, term, x)
        (U.simplify_opaque_identity dacc kind term arg arg_ty x)
        (fun _ (r : SPR.t) s' =>
           SimplifyUnaryPrimitivesSpec.result_correct (Rs s') term x tenv d r).

(* ======================================================================== *)
(* 5. The statements over a machine                                         *)
(* ======================================================================== *)

(* [opaque_binds_claims] over a machine, at the machine of the text. *)
Definition port_opaque_binds_claims (St : states)
    (Rs : ocaml_state -> readings) : Prop :=
  gopaque_binds_claims opaque0 El_o0 opaque1 El_o1 port_machine St
    (dcode_of DA.t) (dcode_of T.Typing_env.t) (dcode_of T.t)
    (dcode_of Simple.t) (dcode_of Bound_var.t) (dcode_of K.t)
    (dcode_of Named.t) SPR.t (fun s => port_readings (Rs s))
    kind_of_compiler port_result_is result_flag_is T.unknown
    port_unknown_then_add SPR.create_unknown.

(* [opaque_correct_claims] over a machine, at the machine of the text. *)
Definition port_opaque_correct_claims (St : states)
    (Rs : ocaml_state -> readings) (Xs : ocaml_state -> expr_readings)
    : Prop :=
  gopaque_correct_claims opaque0 El_o0 opaque1 El_o1 port_machine St
    (dcode_of DA.t) (dcode_of T.Typing_env.t) (dcode_of T.t)
    (dcode_of Simple.t) (dcode_of Bound_var.t) (dcode_of K.t)
    (dcode_of Simplify.decl.Downwards_env.t)
    (dcode_of Simplify.env.Downwards_acc.t) (dcode_of Named.t) SPR.t
    (fun s => port_readings (Rs s)) (fun st => da_text (Xs st))
    Simplify.env.Downwards_acc.denv
    (fun st denv => denv_typing_env (Xs st) denv) kind_of_compiler
    port_result_is SPR.create_unknown.

(* The whole premise of the statement of the [Let] at the machine of the
   text: [gopaque_identity_binds_premise] at the codes of the declared
   types, the readings of each state, the declared calls and the functions
   of the text that add a variable. *)
Definition port_opaque_identity_binds_premise (St : states)
    (Rs : ocaml_state -> readings) (Xs : ocaml_state -> expr_readings)
    {Dn : Type} (tnm : table_view Simplify.decl.Name.t Dn)
    (nmr : Dn -> name -> Prop)
    (Vs : ocaml_state -> Simplify.decl.Variable_.t -> variable)
    (kind_of : K.t -> flambda_kind)
    (good good' : Typing_env.t -> static_env -> env -> Prop) (dacc : DA.t)
    (kind : K.t) (term : Named.t) (x : Bound_var.t) (tenv : Typing_env.t)
    (x_m : variable) (d : named) (s : ocaml_state) : Prop :=
  gopaque_identity_binds_premise opaque0 El_o0 opaque1 El_o1 port_machine St
    (dcode_of DA.t) (dcode_of T.Typing_env.t) (dcode_of T.t)
    (dcode_of Simple.t) (dcode_of Bound_var.t) (dcode_of K.t)
    (dcode_of Simplify.decl.Name.t)
    (dcode_of Simplify.decl.Variable_.t)
    (dcode_of Simplify.decl.Bound_name.t)
    (dcode_of Simplify.decl.Downwards_env.t)
    (dcode_of Simplify.env.Downwards_acc.t)
    (dcode_of Simplify.env.Downwards_env.t) (dcode_of Named.t) Dn
    Simplify.decl.Name_mode.t SPR.t (fun st => port_readings (Rs st))
    tnm nmr Vs kind_of Simplify.decl.Name_mode.normal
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
    T.Typing_env.add_equation kind_of_compiler port_result_is result_flag_is
    (fun st t dm => term_reads_as (Rs st) t dm) T.unknown
    port_unknown_then_add SPR.create_unknown good good' dacc kind term x tenv
    x_m d s.

(* The whole premise of the statement of the right decision at the
   machine of the text: [gopaque_identity_correct_premise]. *)
Definition port_opaque_identity_correct_premise (St : states)
    (Rs : ocaml_state -> readings) (Xs : ocaml_state -> expr_readings)
    (dacc : DA.t) (term : Named.t) (x : Bound_var.t) (tenv : Typing_env.t)
    (s : ocaml_state) : Prop :=
  gopaque_identity_correct_premise opaque0 El_o0 opaque1 El_o1 port_machine St
    (dcode_of DA.t) (dcode_of T.Typing_env.t) (dcode_of T.t)
    (dcode_of Simple.t) (dcode_of Bound_var.t) (dcode_of K.t)
    (dcode_of Simplify.decl.Downwards_env.t)
    (dcode_of Simplify.env.Downwards_acc.t) (dcode_of Named.t) SPR.t
    (fun st => port_readings (Rs st)) (fun st => da_text (Xs st))
    Simplify.env.Downwards_acc.denv
    (fun st denv => denv_typing_env (Xs st) denv) kind_of_compiler
    port_result_is named_is_prim SPR.create_unknown dacc term x tenv s.

(* The statement of the [Let] with that premise alone, in which nothing is
   written over [M]. The proof is
   [opaque_identity_binds_machine]. *)
Definition opaque_identity_binds_machine_statement : Prop :=
  forall (starts : run_start -> Prop) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Dn : Type) (tnm : table_view Simplify.decl.Name.t Dn)
    (nmr : Dn -> name -> Prop)
    (Vs : ocaml_state -> Simplify.decl.Variable_.t -> variable)
    (kind_of : K.t -> flambda_kind)
    (good good' : Typing_env.t -> static_env -> env -> Prop)
    (x_m : variable) (dacc : DA.t) (kind : K.t) (term : Named.t)
    (arg : Simple.t) (arg_ty : T.t) (x : Bound_var.t) (tenv : Typing_env.t)
    (arg_m : simple) (n : nat) (s : ocaml_state),
    let u := FlambdaPrimitiveModel.Opaque_identity (kind_of_compiler kind) in
    let d := SimplifyUnaryKindsSpec.unary_term u arg_m in
    port_opaque_identity_binds_premise (record_states starts) Rs Xs tnm nmr
      Vs kind_of good good' dacc kind term x tenv x_m d s ->
    wp (U.simplify_opaque_identity dacc kind term arg arg_ty x)
      (fun r s' =>
         result_binds_states good good' (Rs s') (Xs s') x_m
           (SimplifyUnaryBindsSpec.unary_kind u) tenv d r
         /\ SimplifyResultBindsSpec.does_not_reify r)
      any_exn n s.

(* The statement of the right decision with its whole premise alone. The
   proof is [opaque_identity_correct_machine]. *)
Definition opaque_identity_correct_machine_statement : Prop :=
  forall (starts : run_start -> Prop) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings) (dacc : DA.t) (kind : K.t)
    (term : Named.t) (arg : Simple.t) (arg_ty : T.t) (x : Bound_var.t)
    (tenv : Typing_env.t) (arg_m : simple) (n : nat) (s : ocaml_state),
    let d :=
      SimplifyUnaryKindsSpec.unary_term
        (FlambdaPrimitiveModel.Opaque_identity (kind_of_compiler kind)) arg_m
    in
    port_opaque_identity_correct_premise (record_states starts) Rs Xs dacc term
      x tenv s ->
    wp (U.simplify_opaque_identity dacc kind term arg arg_ty x)
      (fun r s' =>
         SimplifyUnaryPrimitivesSpec.result_correct (Rs s') term x tenv d r)
      any_exn n s.

(* ======================================================================== *)
(* 6. The bridges                                                           *)
(* ======================================================================== *)

(* The contracts over a machine, at the machine of the text, are those of
   section 1. *)
Definition port_opaque_binds_claims_iff_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings),
    port_opaque_binds_claims St Rs <-> opaque_binds_claims St Rs.

Definition port_opaque_correct_claims_iff_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings),
    port_opaque_correct_claims St Rs Xs <-> opaque_correct_claims St Rs Xs.

(* Groups of contracts of the unary arithmetic imply those of section 1. *)
Definition need_meet_binds_claims_give_opaque_binds_claims_statement
    : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings),
    need_meet_binds_claims St Rs -> opaque_binds_claims St Rs.

Definition unary_groups_give_opaque_binds_claims_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings),
    unary_binders_ok St Rs -> result_flags_claims St ->
    opaque_binds_claims St Rs.

Definition unary_arith_claims_give_opaque_correct_claims_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings),
    unary_arith_claims St Rs Xs -> opaque_correct_claims St Rs Xs.

Definition unary_makers_give_opaque_correct_claims_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings),
    (forall s : ocaml_state, value_text_claims (Xs s)) ->
    unary_makers_ok St Rs -> opaque_correct_claims St Rs Xs.

(* The field [make_unknown] of [unary_makers]
   (SimplifyUnaryContractsSpec.v) gives [opaque_correct_claims], at one
   reading taken at every state and for every record of states, under
   [value_text_claims]. The statement takes [unary_makers] whole; its proof
   uses no other field. *)
Definition landed_give_opaque_correct_claims_statement : Prop :=
  forall (R : readings) (X : expr_readings),
    SimplifyUnaryContractsSpec.unary_makers R -> value_text_claims X ->
    forall St : states, opaque_correct_claims St (fun _ => R) (fun _ => X).

(* The kind of the model's opaque identity at a kind is that kind. *)
Definition opaque_identity_kind_statement : Prop :=
  forall k : flambda_kind,
    SimplifyUnaryBindsSpec.unary_kind
      (FlambdaPrimitiveModel.Opaque_identity k)
    = k.

(* [opaque_model_premises] gives [binding_model_premises] at the unknown
   type of the kind, for the model's opaque identity on any simple; the
   converse holds for every defining expression. *)
Definition opaque_model_premises_give_nine_statement : Prop :=
  forall (good good' : Typing_env.t -> static_env -> env -> Prop)
    (tenv : Typing_env.t) (x_m : variable) (k : flambda_kind)
    (arg_m : simple),
    let d :=
      SimplifyUnaryKindsSpec.unary_term
        (FlambdaPrimitiveModel.Opaque_identity k) arg_m
    in
    opaque_model_premises good good' tenv x_m k d ->
    binding_model_premises good good' tenv x_m (FlambdaTypeGrammar.unknown k)
      d.

Definition nine_give_opaque_model_premises_statement : Prop :=
  forall (good good' : Typing_env.t -> static_env -> env -> Prop)
    (tenv : Typing_env.t) (x_m : variable) (k : flambda_kind) (d : named),
    binding_model_premises good good' tenv x_m (FlambdaTypeGrammar.unknown k)
      d ->
    opaque_model_premises good good' tenv x_m k d.

(* At one reading, [kinds_term_reads] gives [term_reads_as] and that the
   term is a primitive. *)
Definition kinds_term_reads_gives_term_reads_as_statement : Prop :=
  forall (R : readings) (term : Named.t) (d : named),
    kinds_term_reads R term d -> term_reads_as R term d.

Definition kinds_term_reads_gives_named_is_prim_statement : Prop :=
  forall (R : readings) (term : Named.t) (d : named),
    kinds_term_reads R term d -> named_is_prim term.

(* At one reading and under [value_text_claims], [kinds_inputs_read] gives
   the first two parts of [opaque_binds_start]. It does not give the third,
   [bound_variable_reads_after], which is about calls. *)
Definition kinds_inputs_read_give_binds_start_readings_statement : Prop :=
  forall (R : readings) (X : expr_readings) (dacc : DA.t) (term : Named.t)
    (arg : Simple.t) (tenv : Typing_env.t) (d : named) (arg_m : simple)
    (s : ocaml_state),
    value_text_claims X ->
    kinds_inputs_read R dacc term arg tenv d arg_m ->
    env_reads R (accumulator_typing_env X dacc) tenv
    /\ term_reads_as R term d.

(* At one reading taken at every state and under [value_text_claims],
   [kinds_premises] gives [opaque_correct_start] and [named_is_prim]. *)
Definition kinds_premises_give_correct_start_statement : Prop :=
  forall (R : readings) (X : expr_readings) (dacc : DA.t) (term : Named.t)
    (arg : Simple.t) (x : Bound_var.t) (tenv : Typing_env.t) (d : named)
    (arg_m : simple) (s : ocaml_state),
    value_text_claims X ->
    SimplifyUnaryKindsSpec.kinds_premises R dacc term arg x tenv d arg_m ->
    opaque_correct_start (fun _ => R) (fun _ => X) dacc x tenv s
    /\ named_is_prim term.

(* At one reading and under [value_text_claims], [result_binds_states]
   gives [result_binds]. *)
Definition result_binds_states_gives_landed_statement : Prop :=
  forall (good good' : Typing_env.t -> static_env -> env -> Prop)
    (R : readings) (X : expr_readings) (x_m : variable)
    (kind : flambda_kind) (tenv : Typing_env.t) (d : named) (r : SPR.t),
    value_text_claims X ->
    result_binds_states good good' R X x_m kind tenv d r ->
    SimplifyResultBindsSpec.result_binds good good' R x_m kind tenv d r.

(* Each statement over a machine is equivalent to its form of the
   states. *)
Definition opaque_identity_binds_machine_iff_statement : Prop :=
  opaque_identity_binds_machine_statement
  <-> opaque_identity_binds_states_statement.

Definition opaque_identity_correct_machine_iff_statement : Prop :=
  opaque_identity_correct_machine_statement
  <-> opaque_identity_correct_states_statement.
