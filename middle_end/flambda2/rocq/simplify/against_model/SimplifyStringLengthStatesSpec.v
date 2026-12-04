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

(* The four theorems here are about [simplify_string_length]
   (Simplify_unary_primitive.v lines 431 to 461), which simplifies the
   primitive [String_length]. They are the forms of the states, at the states
   of record, of [string_length_unknown_statement] and
   [string_length_correct_statement] of SimplifyUnaryKindsSpec.v, and of
   [string_length_binds_statement] and [string_length_cases_statement] of
   SimplifyUnaryBindsSpec.v. The proofs are in
   SimplifyStringLengthStatesProofs.v, and the lemmas on the list of record
   that they use are in SimplifyStringLengthListedLemmas.v. README.md explains
   the terms reading, contract, the form of the states and the states of
   record.

   Each conclusion is that of the theorem in the tree, at the readings of the
   state after the call, with [d] the model's term of [String_length] on
   [arg_m]. In [result_binds_states] the accumulator's typing environment is
   taken through its text.

   The premises are like those of the theorems about [Unary_int_arith.simplify]
   (SimplifyUnaryArithSplitStatesSpec.v and
   SimplifyUnaryArithBindsFullStatesSpec.v). The prover is the declared
   [T.meet_strings], whose calls, like the other calls of the branch of
   [Known_result], are in the list of record, so no theorem takes
   [prover_keeps] or [known_keeps]. The kind of the result is the constant
   [K.naked_immediate], and each theorem assumes [naked_immediate_kind]. *)

From Stdlib Require Import ZArith Bool List.
From Simplify Require Import Port_monad Kit_laws.
Require Simplify.Simplify_unary_primitive.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaSemanticsSpec.
From OxCamlFlambda2 Require FlambdaPrimitiveModel.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar FlambdaTypingEnv.
From SimplifyAgainstModel Require Export
  SimplifyUnaryArithSplitStatesSpec.
From SimplifyAgainstModel Require SimplifyUnaryBindsSpec
  SimplifyUnaryKindsSpec SimplifyUnaryPrimitivesSpec.
Import ListNotations.

(* [K.naked_immediate] is the kind of the naked immediates: the field
   [kind_naked_immediate] of [unary_makers] (SimplifyUnaryContractsSpec.v),
   which depends on no state. Read: kinds/flambda_kind.ml 70. *)
Definition naked_immediate_kind : Prop :=
  K.naked_immediate = K.Naked_number K.Naked_number_kind.Naked_immediate.

(* The model's primitive [String_length]. *)
Definition string_u : FlambdaPrimitiveModel.unary_primitive :=
  FlambdaPrimitiveModel.String_length.

(* The form of the states of [string_length_unknown_statement]. In its start
   [unary_arith_start], a call of [T.meet_strings] on an environment that
   [DA.typing_env] returns and on [arg_ty], from a later state with [ok] that
   holds both, answers [Need_meet] if it returns. *)
Definition string_length_unknown_states_statement : Prop :=
  forall (starts : run_start -> Prop) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings),
    unary_arith_laws (record_states starts) Rs ->
    unary_arith_claims (record_states starts) Rs Xs ->
    naked_immediate_kind ->
    forall (dacc : DA.t) (term : Named.t) (arg : Simple.t) (arg_ty : T.t)
      (x : Bound_var.t) (tenv : Typing_env.t) (arg_m : simple),
      let d := SimplifyUnaryKindsSpec.unary_term string_u arg_m in
      term_is_prim term ->
      if_returns_okp (record_states starts)
        (unary_arith_start (record_states starts) Rs Xs T.meet_strings dacc
           arg_ty x tenv)
        (dacc, term, arg_ty, x)
        (U.simplify_string_length dacc term arg arg_ty x)
        (fun _ (r : SPR.t) s' =>
           SimplifyUnaryPrimitivesSpec.result_correct (Rs s') term x tenv d r).

(* The form of the states of [string_length_correct_statement], from a start
   that satisfies [split_start]. *)
Definition string_length_correct_states_statement : Prop :=
  forall (starts : run_start -> Prop) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings),
    unary_arith_laws (record_states starts) Rs ->
    unary_arith_claims (record_states starts) Rs Xs ->
    invalid_maker (record_states starts) ->
    result_maker (record_states starts) ->
    naked_immediate_kind ->
    forall (dacc : DA.t) (term : Named.t) (arg : Simple.t) (arg_ty : T.t)
      (x : Bound_var.t) (tenv : Typing_env.t) (arg_m : simple),
      let d := SimplifyUnaryKindsSpec.unary_term string_u arg_m in
      term_is_prim term ->
      if_returns_okp (record_states starts)
        (split_start (record_states starts) Rs Xs dacc x tenv)
        (dacc, term, arg_ty, x)
        (U.simplify_string_length dacc term arg arg_ty x)
        (fun _ (r : SPR.t) s' => correct_answer (Rs s') term x tenv d r).

(* The form of the states of [string_length_binds_statement]. Its start
   [need_meet_binds_start] has the premise on the answer of [T.meet_strings]
   of the unknown theorem above. *)
Definition string_length_binds_states_statement : Prop :=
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
    need_meet_binds_claims (record_states starts) Rs ->
    naked_immediate_kind ->
    forall (dacc : DA.t) (term : Named.t) (arg : Simple.t) (arg_ty : T.t)
      (x : Bound_var.t)
      (good good' : Typing_env.t -> static_env -> env -> Prop)
      (tenv : Typing_env.t) (x_m : variable) (arg_m : simple),
      let d := SimplifyUnaryKindsSpec.unary_term string_u arg_m in
      binding_model_premises good good' tenv x_m
        (FlambdaTypeGrammar.unknown
           (SimplifyUnaryBindsSpec.unary_kind string_u)) d ->
      if_returns_okp (record_states starts)
        (need_meet_binds_start (record_states starts) Rs Xs Vs T.meet_strings
           dacc term arg_ty x tenv x_m d)
        (dacc, term, arg_ty, x)
        (U.simplify_string_length dacc term arg arg_ty x)
        (fun _ (r : SPR.t) s' =>
           result_binds_states good good' (Rs s') (Xs s') x_m
             (SimplifyUnaryBindsSpec.unary_kind string_u) tenv d r
           /\ SimplifyResultBindsSpec.does_not_reify r).

(* The form of the states of [string_length_cases_statement]. Its start
   [cases_start] asks nothing of the answer of [T.meet_strings]. *)
Definition string_length_cases_states_statement : Prop :=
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
    need_meet_binds_claims (record_states starts) Rs ->
    invalid_maker (record_states starts) ->
    result_maker (record_states starts) ->
    naked_immediate_kind ->
    forall (dacc : DA.t) (term : Named.t) (arg : Simple.t) (arg_ty : T.t)
      (x : Bound_var.t)
      (good good' : Typing_env.t -> static_env -> env -> Prop)
      (tenv : Typing_env.t) (x_m : variable) (arg_m : simple),
      let d := SimplifyUnaryKindsSpec.unary_term string_u arg_m in
      term_is_prim term ->
      binding_model_premises good good' tenv x_m
        (FlambdaTypeGrammar.unknown
           (SimplifyUnaryBindsSpec.unary_kind string_u)) d ->
      if_returns_okp (record_states starts)
        (cases_start (record_states starts) Rs Xs Vs dacc term x tenv x_m d)
        (dacc, term, arg_ty, x)
        (U.simplify_string_length dacc term arg arg_ty x)
        (fun _ (r : SPR.t) s' =>
           cases_answer good good' (Rs s') (Xs s') x_m
             (SimplifyUnaryBindsSpec.unary_kind string_u) tenv term d r).
