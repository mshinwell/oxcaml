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

(* The theorems here are about [simplify_tag_immediate] and
   [simplify_box_number] (Simplify_unary_primitive.v 321 and 295). Each makes
   the type of the result variable from the type of the argument, binds the
   variable with [DA.add_variable] and makes the result with [SPR.create];
   neither looks at the argument itself. The theorems restate
   [simplify_tag_immediate_binds] and [simplify_box_number_binds]
   (SimplifyUnaryBindsProofs.v) over the states reached from the starts of
   Simplify, with readings that depend on the state. README.md explains the
   terms reading, contract, model and Rocq text of Simplify; the proofs are
   in SimplifyBoxTagBindsStatesProofs.v.

   Each theorem starts from a reached state that holds [dacc], [term],
   [arg_ty], [x] and, for [Box_number], [alloc_mode], and that satisfies
   [typed_binds_start]. If the function returns a result [r],
   [result_binds_states] (SimplifyUnaryArithBindsFullStatesSpec.v) holds of
   [r] at the readings of the state after: this is [result_binds] with the
   typing environment of the accumulator taken through its Rocq text.

   The theorems assume the eight premises of [add_variable_starts_carried]
   (SimplifyBindingStatesSpec.v) on the states and the Rocq texts, from
   [type_env_follow] to [equation_claims], for [DA.add_variable]; and
   [tag_binds_claims] or [box_binds_claims], whose fields are unproved claims
   on the type makers and [SPR.create]. They also assume [argument_typed] of
   [arg_m] and [ty_m], that [ty_m] has the kind of the primitive's argument,
   and the five premises on the model of [binds_premises_states]. *)

From Stdlib Require Import ZArith Bool List.
From Simplify Require Import Port_monad Kit_laws.
Require Simplify.Simplify_unary_primitive.
From Simplify.decl Require Alloc_mode Debuginfo.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaSemanticsSpec.
From OxCamlFlambda2 Require FlambdaPrimitiveModel.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar FlambdaTypingEnv.
From SimplifyAgainstModel Require Export SimplifyBoxTagCorrectStatesSpec.
From SimplifyAgainstModel Require SimplifyUnaryBindsSpec
  SimplifyUnaryKindsSpec FlambdaModelPrimitiveRunsSpec.
Import ListNotations.

(* ======================================================================== *)
(* 1. The claims                                                            *)
(* ======================================================================== *)

(* The record holds the claims on [T.tag_immediate] and [SPR.create], the
   calls of [simplify_tag_immediate] other than [DA.add_variable]. Each is
   about a call from a state [s] with [ok St s] that holds its inputs. *)
Record tag_binds_claims (St : states) (Rs : ocaml_state -> readings)
    : Prop := {
  (* If the type given has the reading [ty_m] at the state of the call, the
     type returned has the reading [tag_immediate ty_m] at the state after.
     This is [tag_immediate_ok] (SimplifyUnaryGroupsStatesSpec.v). *)
  tb_tag_immediate :
    forall (ty : T.t) (ty_m : flambda_type),
      if_returns_ok St ty (T.tag_immediate ty)
        (fun s ty' s' =>
           type_reads (Rs s) ty ty_m ->
           type_reads (Rs s') ty' (FlambdaTypeGrammar.tag_immediate ty_m));
  (* If [SPR.create] returns a result, it is made of the term and the
     accumulator given ([result_made_of]). This is [make_result_ok] of
     [makers_claims] (SimplifyMakersStatesSpec.v). *)
  tb_make_result :
    forall (term : Named.t) (try_reify : bool) (dacc : DA.t),
      if_returns_ok St (term, try_reify, dacc)
        (SPR.create term try_reify dacc)
        (fun _ r _ => result_made_of r term dacc)
}.

(* The record holds the claims on the nine makers of the types of boxed
   numbers and on [SPR.create]. Each is about a call from a state [s] with
   [ok St s] that holds its inputs. *)
Record box_binds_claims (St : states) (Rs : ocaml_state -> readings)
    : Prop := {
  (* If the type given has the reading [ty_m] at the state of the call, the
     type returned has the reading [box_number k ty_m mode_m] at the state
     after, for the maker's kind [k] and some mode [mode_m] ([box_reads_ok]). *)
  bb_box_float32 :
    box_reads_ok St Rs T.box_float32 FlambdaKindModel.Boxable_naked_float32;
  bb_box_float :
    box_reads_ok St Rs T.box_float FlambdaKindModel.Boxable_naked_float;
  bb_box_int32 :
    box_reads_ok St Rs T.box_int32 FlambdaKindModel.Boxable_naked_int32;
  bb_box_int64 :
    box_reads_ok St Rs T.box_int64 FlambdaKindModel.Boxable_naked_int64;
  bb_box_nativeint :
    box_reads_ok St Rs T.box_nativeint
      FlambdaKindModel.Boxable_naked_nativeint;
  bb_box_vec128 :
    box_reads_ok St Rs T.box_vec128 FlambdaKindModel.Boxable_naked_vec128;
  bb_box_vec256 :
    box_reads_ok St Rs T.box_vec256 FlambdaKindModel.Boxable_naked_vec256;
  bb_box_vec512 :
    box_reads_ok St Rs T.box_vec512 FlambdaKindModel.Boxable_naked_vec512;
  bb_box_mask :
    box_reads_ok St Rs T.box_mask FlambdaKindModel.Boxable_naked_mask;
  (* This is the claim of [tb_make_result]. *)
  bb_make_result :
    forall (term : Named.t) (try_reify : bool) (dacc : DA.t),
      if_returns_ok St (term, try_reify, dacc)
        (SPR.create term try_reify dacc)
        (fun _ r _ => result_made_of r term dacc)
}.

(* ======================================================================== *)
(* 2. The start                                                             *)
(* ======================================================================== *)

(* The start at the state [s] of the call: [reinterp_cases_start]
   (SimplifyReinterpTaggedInt64StatesSpec.v), and [ty_m] is a reading of
   [arg_ty] at [s]. *)
Definition typed_binds_start (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Vs : ocaml_state -> Simplify.decl.Variable_.t -> variable)
    (dacc : DA.t) (term : Named.t) (arg_ty : T.t) (x : Bound_var.t)
    (tenv : Typing_env.t) (x_m : variable) (d : named) (ty_m : flambda_type)
    (s : ocaml_state) : Prop :=
  reinterp_cases_start St Rs Xs Vs dacc term x tenv x_m d s
  /\ type_reads (Rs s) arg_ty ty_m.

(* ======================================================================== *)
(* 3. The two statements                                                    *)
(* ======================================================================== *)

(* This restates [simplify_tag_immediate_binds]. At the state of the call
   [ty_m] is a reading of [arg_ty], and the theorem assumes
   [argument_typed tenv arg_m ty_m]. *)
Definition simplify_tag_immediate_binds_states_statement : Prop :=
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
    tag_binds_claims (record_states starts) Rs ->
    forall (good good' : Typing_env.t -> static_env -> env -> Prop)
      (dacc : DA.t) (term : Named.t) (arg : Simple.t) (arg_ty : T.t)
      (x : Bound_var.t) (tenv : Typing_env.t) (x_m : variable)
      (arg_m : simple) (ty_m : flambda_type),
      let u := FlambdaPrimitiveModel.Tag_immediate in
      let d := SimplifyUnaryKindsSpec.unary_term u arg_m in
      FlambdaModelPrimitiveRunsSpec.argument_typed tenv arg_m ty_m ->
      FlambdaTypeGrammar.kind ty_m
      = FlambdaKindModel.Naked_number FlambdaKindModel.Kind_naked_immediate ->
      binds_premises_states good good' tenv x_m d
        (SimplifyUnaryBindsSpec.unary_kind u) ->
      if_returns_okp (record_states starts)
        (typed_binds_start (record_states starts) Rs Xs Vs dacc term arg_ty x
           tenv x_m d ty_m)
        (dacc, term, arg_ty, x)
        (tag_immediate_simplify dacc term arg arg_ty x)
        (fun _ (r : SPR.t) s' =>
           result_binds_states good good' (Rs s') (Xs s') x_m
             (SimplifyUnaryBindsSpec.unary_kind u) tenv d r).

(* This restates [simplify_box_number_binds], for the number kind [kind] and
   the allocation mode [alloc_mode]. *)
Definition simplify_box_number_binds_states_statement : Prop :=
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
    box_binds_claims (record_states starts) Rs ->
    forall (good good' : Typing_env.t -> static_env -> env -> Prop)
      (kind : K.Boxable_number.t)
      (alloc_mode : Simplify.decl.Alloc_mode.For_allocations.t)
      (dacc : DA.t) (term : Named.t) (arg : Simple.t) (arg_ty : T.t)
      (x : Bound_var.t) (tenv : Typing_env.t) (x_m : variable)
      (arg_m : simple) (ty_m : flambda_type),
      let u :=
        FlambdaPrimitiveModel.Box_number (boxable_of_compiler kind) in
      let d := SimplifyUnaryKindsSpec.unary_term u arg_m in
      FlambdaModelPrimitiveRunsSpec.argument_typed tenv arg_m ty_m ->
      FlambdaTypeGrammar.kind ty_m
      = unboxed_kind (boxable_of_compiler kind) ->
      binds_premises_states good good' tenv x_m d
        (SimplifyUnaryBindsSpec.unary_kind u) ->
      if_returns_okp (record_states starts)
        (typed_binds_start (record_states starts) Rs Xs Vs dacc term arg_ty x
           tenv x_m d ty_m)
        (alloc_mode, dacc, term, arg_ty, x)
        (box_number_simplify kind alloc_mode dacc term arg arg_ty x)
        (fun _ (r : SPR.t) s' =>
           result_binds_states good good' (Rs s') (Xs s') x_m
             (SimplifyUnaryBindsSpec.unary_kind u) tenv d r).

(* ======================================================================== *)
(* 4. Bridges (statements)                                                  *)
(* ======================================================================== *)

(* [unary_term] of the two primitives is [tag_immediate_term] and
   [box_number_term] (SimplifyBoxTagCorrectStatesSpec.v). *)
Definition box_tag_binds_terms_statement : Prop :=
  (forall arg_m : simple,
     SimplifyUnaryKindsSpec.unary_term FlambdaPrimitiveModel.Tag_immediate
       arg_m
     = tag_immediate_term arg_m)
  /\ (forall (kind : K.Boxable_number.t) (arg_m : simple),
        SimplifyUnaryKindsSpec.unary_term
          (FlambdaPrimitiveModel.Box_number (boxable_of_compiler kind)) arg_m
        = box_number_term kind arg_m).

(* The kind of both [Let]s, [unary_kind] of the primitive, is [Value]. *)
Definition box_tag_binds_kinds_statement : Prop :=
  SimplifyUnaryBindsSpec.unary_kind FlambdaPrimitiveModel.Tag_immediate
  = FlambdaKindModel.Value
  /\ (forall k : FlambdaKindModel.boxable_number,
        SimplifyUnaryBindsSpec.unary_kind
          (FlambdaPrimitiveModel.Box_number k)
        = FlambdaKindModel.Value).

(* [unary_makers_ok] and [makers_claims] give [tag_binds_claims]. *)
Definition groups_give_tag_binds_claims_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings),
    unary_makers_ok St Rs -> makers_claims St Rs Xs ->
    tag_binds_claims St Rs.

(* [unary_makers_ok] and [makers_claims] give [box_binds_claims]. *)
Definition groups_give_box_binds_claims_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings),
    unary_makers_ok St Rs -> makers_claims St Rs Xs ->
    box_binds_claims St Rs.

(* [tag_correct_claims] and [box_correct_claims] give the two records here:
   they hold the same claims on the makers and on [SPR.create], and claims on
   [DA.add_variable] besides (SimplifyBoxTagCorrectStatesSpec.v). *)
Definition correct_claims_give_binds_claims_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings),
    (tag_correct_claims St Rs Xs -> tag_binds_claims St Rs)
    /\ (box_correct_claims St Rs Xs -> box_binds_claims St Rs).
