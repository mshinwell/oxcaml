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

(* [String_length] (Simplify_unary_primitive.v 431 to 461), IN THE FORM
   OF THE STATES: the four rows in the tree of the function
   [simplify_string_length], at the defining expression in the tree
   ([unary_term String_length arg_m]) and the kind in the tree of its result
   ([unary_kind String_length]). The proofs are in
   SimplifyStringLengthStatesProofs.v; the facts of the list of record
   that they use in SimplifyStringLengthListedLemmas.v.

   WHICH LANDED STATEMENTS (the numbers are those of a list of
   statements about Simplify which this tree has not; a number with no
   name beside it names nothing in this tree):
   - 100 [string_length_binds] (SimplifyUnaryBindsSpec.v 517)
     -> [string_length_binds_states_statement];
   - 120 [string_length_cases] (SimplifyUnaryBindsSpec.v 1222)
     -> [string_length_cases_states_statement];
   - 140 [string_length_correct] (SimplifyUnaryKindsSpec.v 465)
     -> [string_length_correct_states_statement];
   - 157 [string_length_unknown] (SimplifyUnaryKindsSpec.v 935)
     -> [string_length_unknown_states_statement].
   Each conclusion has every part of the one in the tree, read at the state
   after; for 100 and 120, [result_binds] with the accumulator read
   through its text ([result_binds_states]), as rows 92 to 99.

   For 92 to 99 no statement in the tree is given here;
   SimplifyOpaqueIdentityStatesProofs.v names beside them the theorem
   [unary_arith_binds_states]
   (SimplifyUnaryArithBindsFullStatesProofs.v).

   THE PREMISES, as those of the same row kind of Int_arith (rows 92 to
   99 for 100; SimplifyUnaryArithSplitStatesSpec.v for 120, 140, 157),
   NARROWED: no group in the tree whole;
   LEFT OUT of [unary_makers], [add_variable_no_singleton_answer],
   certified not to hold and not needed (the only type added and read
   is the unknown type of the naked immediates). WHAT DIFFERS from
   Int_arith:
   - the prover is the declared [T.meet_strings], a call of the list:
     NO [prover_keeps] and NO [known_keeps] premise; every call of the
     branch of [Known_result] is a call of the list (its string fold, a
     call site of [Unary_sites]);
   - no [to_kind]: the kind is the declared constant [K.naked_immediate];
     ONE MORE PREMISE, THE FIELD [kind_naked_immediate] of
     [unary_makers] (SimplifyUnaryContractsSpec.v 344:
     [K.naked_immediate = K.Naked_number K.Naked_number_kind.
     Naked_immediate], an equality of no state, ASSUMED there: read
     kinds/flambda_kind.ml 70), which the proofs in the tree use the same way;
   - the branch of [Known_result] has a second Invalid: where the set of
     strings is empty, [SPR.create_invalid] (the arm [invalid_not_shown],
     by [invalid_maker]).
   The nests of 100 and 157 are those of the ones in the tree (need_meet_answered
   of [T.meet_strings] under [DA.typing_env]), asked from the states
   after the call as in rows 92 to 99 and in
   [unary_arith_unknown_states_statement]
   (SimplifyUnaryArithBindsStatesSpec.v).

   NOT HERE: the forms over a machine of the starts and their
   equivalences; a joint Example.

   This file follows no file of the compiler. *)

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

(* The field in the tree of the kind of the naked immediates. *)
Definition naked_immediate_kind : Prop :=
  K.naked_immediate = K.Naked_number K.Naked_number_kind.Naked_immediate.

(* The model's primitive, its kind, the defining expression in the tree. *)
Definition string_u : FlambdaPrimitiveModel.unary_primitive :=
  FlambdaPrimitiveModel.String_length.

(* Row 157: [string_length_unknown]. *)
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

(* Row 140: [string_length_correct]. *)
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

(* Row 100: [string_length_binds]. *)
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

(* Row 120: [string_length_cases]. *)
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
