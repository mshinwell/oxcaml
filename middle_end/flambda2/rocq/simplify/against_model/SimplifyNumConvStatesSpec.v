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

(* The statements here are about [Make_simplify_int_conv] of
   Simplify_unary_primitive.v (its function simplify, lines 587 to 730) at
   the seven of its nine instances (lines 738 to 891) whose source is an
   integer kind: the tagged immediates, the naked immediates, int8, int16,
   int32, int64 and nativeint. Each simplifies the conversion [Num_conv]
   from its own kind to a kind [dst]. The statements are in the form of the
   states, at the states of record; README.md explains these terms and the
   terms reading, contract, nest of premises on calls and Rocq text of
   Simplify. The proofs are in SimplifyNumConvStatesProofs.v.

   Each instance has four statements: the form of the states of
   [int_conv_tagged_binds_statement], [int_conv_tagged_cases_statement]
   (SimplifyUnaryBindsSpec.v), [int_conv_tagged_correct_statement] and
   [int_conv_tagged_unknown_statement] (SimplifyUnaryKindsSpec.v), or of
   their counterparts for the other six instances. Each conclusion is that
   of the statement in the tree, at the readings of the state after the
   call; in [result_binds_states] the accumulator's typing environment is
   taken through its text.

   The start conditions come from the statements about
   [Unary_int_arith.simplify] (SimplifyUnaryArithSplitStatesSpec.v). The
   binds and unknown statements assume [kinds_differ_after]: if the kind
   test returns at a state that the premise covers, it answers false. The
   correct and cases statements assume [simple_maker], an unproved claim,
   for the case where the kind test answers true. *)

From Stdlib Require Import ZArith Bool List.
From Simplify Require Import Port_monad Kit_laws.
Require Simplify.Simplify_unary_primitive.
From Simplify.decl Require Flambda.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaSemanticsSpec.
From OxCamlFlambda2 Require FlambdaPrimitiveModel.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar FlambdaTypingEnv.
From SimplifyAgainstModel Require Export
  SimplifyStringLengthStatesSpec.
From SimplifyAgainstModel Require SimplifyUnaryBindsSpec
  SimplifyUnaryKindsSpec SimplifyUnaryPrimitivesSpec.
Import ListNotations.

(* ======================================================================== *)
(* 1. The premises and the conclusions                                      *)
(* ======================================================================== *)

(* CR-someday mshinwell: The unknown and binds statements, which assume
   this, leave out starts from which the kind test can return true at a
   later state with [ok] that holds both kinds. *)
(* An anchored form of [kinds_differ] (SimplifyUnaryKindsSpec.v): from
   every state with [ok] after [s0] that holds [src] and [dst], if
   [K.Standard_int_or_float.equal src dst] returns, it answers false. *)
Definition kinds_differ_after (St : states)
    (src dst : K.Standard_int_or_float.t) (s0 : ocaml_state) : Prop :=
  later_ok St s0 (src, dst) (K.Standard_int_or_float.equal src dst)
    (fun _ same _ => same = false).

(* A contract on [Named.create_simple]. *)
Record simple_maker (St : states) : Prop := {
  (* From a state with [ok] that holds [v], if [Named.create_simple v]
     returns, it answers the term of the simple [v]. This is the claim
     [make_simple_ok] of SimplifyMakersStatesSpec.v; read:
     terms/flambda.ml 1398. *)
  sm_make_simple :
    forall v : Simple.t,
      if_returns_ok St v (Named.create_simple v)
        (fun _ named _ => named = Simplify.decl.Flambda.Simple v)
}.

(* The model's conversion from [src_m] to [dst_m]. *)
Definition conv_u (src_m dst_m : standard_int)
    : FlambdaPrimitiveModel.unary_primitive :=
  FlambdaPrimitiveModel.Num_conv src_m dst_m.

(* The conclusion of [conv_correct_states] for a result [r]. *)
Definition conv_correct_answer (R : readings) (term : Named.t)
    (arg : Simple.t) (x : Bound_var.t) (tenv : Typing_env.t) (d : named)
    (r : SPR.t) : Prop :=
  SimplifyUnaryPrimitivesSpec.result_correct R term x tenv d r
  (* CR-someday mshinwell: [result_correct] is not shown by the arms where the
     result is the argument, keeps the primitive or is Invalid
     ([argument_not_shown] and the next two, SimplifyUnaryKindsSpec.v). *)
  \/ SimplifyUnaryKindsSpec.argument_not_shown arg r
  \/ SimplifyUnaryKindsSpec.computed_type_not_read term r
  \/ SimplifyUnaryKindsSpec.invalid_not_shown r.

(* The conclusion of [conv_cases_states] for a result [r]. *)
Definition conv_cases_answer
    (good good' : Typing_env.t -> static_env -> env -> Prop) (R : readings)
    (X : expr_readings) (x_m : variable) (kind : flambda_kind)
    (tenv : Typing_env.t) (term : Named.t) (arg : Simple.t) (d : named)
    (r : SPR.t) : Prop :=
  (result_binds_states good good' R X x_m kind tenv d r
   /\ SimplifyResultBindsSpec.does_not_reify r)
  (* CR-someday mshinwell: [result_binds_states] is not shown by the arms where
     the result is the argument, keeps the primitive or is Invalid
     ([argument_not_shown] and the next two, SimplifyUnaryKindsSpec.v). *)
  \/ SimplifyUnaryKindsSpec.argument_not_shown arg r
  \/ SimplifyUnaryKindsSpec.computed_type_not_read term r
  \/ SimplifyUnaryKindsSpec.invalid_not_shown r.

(* ======================================================================== *)
(* 2. The statements of one module                                          *)
(* ======================================================================== *)

(* Each definition here takes one instance: [skind] and [src_m], the kinds
   of its integers in the compiler and in the model, the code [cs] of its
   sets, its prover and its function [simplify]. *)

(* The unknown statement: from a start that satisfies [unary_arith_start],
   where the prover, if it returns, answers [Need_meet], and
   [kinds_differ_after], the result satisfies [result_correct]. *)
Definition conv_unknown_states (cs : dcode)
    (skind : K.Standard_int_or_float.t) (src_m : standard_int)
    (prover : T.Typing_env.t -> T.t -> M (T.meet_shortcut (dEl cs)))
    (simplify :
       K.Standard_int_or_float.t -> DA.t -> Named.t -> Simple.t -> T.t ->
       Bound_var.t -> M SPR.t) : Prop :=
  forall (starts : run_start -> Prop) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings),
    unary_arith_laws (record_states starts) Rs ->
    unary_arith_claims (record_states starts) Rs Xs ->
    forall (dst : K.Standard_int_or_float.t) (dst_m : standard_int)
      (dacc : DA.t) (term : Named.t) (arg : Simple.t) (arg_ty : T.t)
      (x : Bound_var.t) (tenv : Typing_env.t) (arg_m : simple),
      (* CR-someday mshinwell: This premise, which all four statements take,
         leaves out conversions whose destination is a floating-point
         kind. *)
      standard_int_of_int_or_float dst = Some dst_m ->
      let d := SimplifyUnaryKindsSpec.unary_term (conv_u src_m dst_m) arg_m in
      term_is_prim term ->
      if_returns_okp (record_states starts)
        (fun s =>
           unary_arith_start (record_states starts) Rs Xs prover dacc arg_ty
             x tenv s
           /\ kinds_differ_after (record_states starts) skind dst s)
        (dacc, term, arg_ty, x, dst)
        (simplify dst dacc term arg arg_ty x)
        (fun _ (r : SPR.t) s' =>
           SimplifyUnaryPrimitivesSpec.result_correct (Rs s') term x tenv d r).

(* The correct statement: from a start that satisfies [split_start], the
   result satisfies [conv_correct_answer]. *)
Definition conv_correct_states (cs : dcode)
    (skind : K.Standard_int_or_float.t) (src_m : standard_int)
    (prover : T.Typing_env.t -> T.t -> M (T.meet_shortcut (dEl cs)))
    (simplify :
       K.Standard_int_or_float.t -> DA.t -> Named.t -> Simple.t -> T.t ->
       Bound_var.t -> M SPR.t) : Prop :=
  forall (starts : run_start -> Prop) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings),
    unary_arith_laws (record_states starts) Rs ->
    unary_arith_claims (record_states starts) Rs Xs ->
    invalid_maker (record_states starts) ->
    result_maker (record_states starts) ->
    simple_maker (record_states starts) ->
    forall (dst : K.Standard_int_or_float.t) (dst_m : standard_int)
      (dacc : DA.t) (term : Named.t) (arg : Simple.t) (arg_ty : T.t)
      (x : Bound_var.t) (tenv : Typing_env.t) (arg_m : simple),
      standard_int_of_int_or_float dst = Some dst_m ->
      let d := SimplifyUnaryKindsSpec.unary_term (conv_u src_m dst_m) arg_m in
      term_is_prim term ->
      if_returns_okp (record_states starts)
        (split_start (record_states starts) Rs Xs dacc x tenv)
        (dacc, term, arg, arg_ty, x, dst)
        (simplify dst dacc term arg arg_ty x)
        (fun _ (r : SPR.t) s' =>
           conv_correct_answer (Rs s') term arg x tenv d r).

(* The binds statement: under [binding_model_premises], from a start that
   satisfies [need_meet_binds_start] and [kinds_differ_after], the result
   satisfies [result_binds_states] and [does_not_reify]. *)
Definition conv_binds_states (cs : dcode)
    (skind : K.Standard_int_or_float.t) (src_m : standard_int)
    (prover : T.Typing_env.t -> T.t -> M (T.meet_shortcut (dEl cs)))
    (simplify :
       K.Standard_int_or_float.t -> DA.t -> Named.t -> Simple.t -> T.t ->
       Bound_var.t -> M SPR.t) : Prop :=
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
    forall (dst : K.Standard_int_or_float.t) (dst_m : standard_int)
      (dacc : DA.t) (term : Named.t) (arg : Simple.t) (arg_ty : T.t)
      (x : Bound_var.t)
      (good good' : Typing_env.t -> static_env -> env -> Prop)
      (tenv : Typing_env.t) (x_m : variable) (arg_m : simple),
      standard_int_of_int_or_float dst = Some dst_m ->
      let u := conv_u src_m dst_m in
      let d := SimplifyUnaryKindsSpec.unary_term u arg_m in
      binding_model_premises good good' tenv x_m
        (FlambdaTypeGrammar.unknown (SimplifyUnaryBindsSpec.unary_kind u)) d ->
      if_returns_okp (record_states starts)
        (fun s =>
           need_meet_binds_start (record_states starts) Rs Xs Vs prover dacc
             term arg_ty x tenv x_m d s
           /\ kinds_differ_after (record_states starts) skind dst s)
        (dacc, term, arg_ty, x, dst)
        (simplify dst dacc term arg arg_ty x)
        (fun _ (r : SPR.t) s' =>
           result_binds_states good good' (Rs s') (Xs s') x_m
             (SimplifyUnaryBindsSpec.unary_kind u) tenv d r
           /\ SimplifyResultBindsSpec.does_not_reify r).

(* The cases statement: under [binding_model_premises], from a start that
   satisfies [cases_start], the result satisfies [conv_cases_answer]. *)
Definition conv_cases_states (cs : dcode)
    (skind : K.Standard_int_or_float.t) (src_m : standard_int)
    (prover : T.Typing_env.t -> T.t -> M (T.meet_shortcut (dEl cs)))
    (simplify :
       K.Standard_int_or_float.t -> DA.t -> Named.t -> Simple.t -> T.t ->
       Bound_var.t -> M SPR.t) : Prop :=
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
    simple_maker (record_states starts) ->
    forall (dst : K.Standard_int_or_float.t) (dst_m : standard_int)
      (dacc : DA.t) (term : Named.t) (arg : Simple.t) (arg_ty : T.t)
      (x : Bound_var.t)
      (good good' : Typing_env.t -> static_env -> env -> Prop)
      (tenv : Typing_env.t) (x_m : variable) (arg_m : simple),
      standard_int_of_int_or_float dst = Some dst_m ->
      let u := conv_u src_m dst_m in
      let d := SimplifyUnaryKindsSpec.unary_term u arg_m in
      term_is_prim term ->
      binding_model_premises good good' tenv x_m
        (FlambdaTypeGrammar.unknown (SimplifyUnaryBindsSpec.unary_kind u)) d ->
      if_returns_okp (record_states starts)
        (cases_start (record_states starts) Rs Xs Vs dacc term x tenv x_m d)
        (dacc, term, arg, arg_ty, x, dst)
        (simplify dst dacc term arg arg_ty x)
        (fun _ (r : SPR.t) s' =>
           conv_cases_answer good good' (Rs s') (Xs s') x_m
             (SimplifyUnaryBindsSpec.unary_kind u) tenv term arg d r).

(* ======================================================================== *)
(* 3. The 28 statements                                                     *)
(* ======================================================================== *)

Definition int_conv_tagged_binds_states_statement : Prop :=
  conv_binds_states (dcode_of NAI.For_tagged_immediates.Num.Set_.t)
    NAI.For_tagged_immediates.standard_int_or_float_kind
      Standard_tagged_immediate
    NAI.For_tagged_immediates.unboxed_prover
      U.Simplify_int_conv_tagged_immediate.simplify.

Definition int_conv_naked_imm_binds_states_statement : Prop :=
  conv_binds_states (dcode_of NAI.For_naked_immediates.Num.Set_.t)
    NAI.For_naked_immediates.standard_int_or_float_kind Standard_naked_immediate
    NAI.For_naked_immediates.unboxed_prover
      U.Simplify_int_conv_naked_immediate.simplify.

Definition int_conv_int8_binds_states_statement : Prop :=
  conv_binds_states (dcode_of NAI.For_int8s.Num.Set_.t)
    NAI.For_int8s.standard_int_or_float_kind Standard_naked_int8
    NAI.For_int8s.unboxed_prover U.Simplify_int_conv_naked_int8.simplify.

Definition int_conv_int16_binds_states_statement : Prop :=
  conv_binds_states (dcode_of NAI.For_int16s.Num.Set_.t)
    NAI.For_int16s.standard_int_or_float_kind Standard_naked_int16
    NAI.For_int16s.unboxed_prover U.Simplify_int_conv_naked_int16.simplify.

Definition int_conv_int32_binds_states_statement : Prop :=
  conv_binds_states (dcode_of NAI.For_int32s.Num.Set_.t)
    NAI.For_int32s.standard_int_or_float_kind Standard_naked_int32
    NAI.For_int32s.unboxed_prover U.Simplify_int_conv_naked_int32.simplify.

Definition int_conv_int64_binds_states_statement : Prop :=
  conv_binds_states (dcode_of NAI.For_int64s.Num.Set_.t)
    NAI.For_int64s.standard_int_or_float_kind Standard_naked_int64
    NAI.For_int64s.unboxed_prover U.Simplify_int_conv_naked_int64.simplify.

Definition int_conv_nativeint_binds_states_statement : Prop :=
  conv_binds_states (dcode_of NAI.For_nativeints.Num.Set_.t)
    NAI.For_nativeints.standard_int_or_float_kind Standard_naked_nativeint
    NAI.For_nativeints.unboxed_prover
      U.Simplify_int_conv_naked_nativeint.simplify.

Definition int_conv_tagged_cases_states_statement : Prop :=
  conv_cases_states (dcode_of NAI.For_tagged_immediates.Num.Set_.t)
    NAI.For_tagged_immediates.standard_int_or_float_kind
      Standard_tagged_immediate
    NAI.For_tagged_immediates.unboxed_prover
      U.Simplify_int_conv_tagged_immediate.simplify.

Definition int_conv_naked_imm_cases_states_statement : Prop :=
  conv_cases_states (dcode_of NAI.For_naked_immediates.Num.Set_.t)
    NAI.For_naked_immediates.standard_int_or_float_kind Standard_naked_immediate
    NAI.For_naked_immediates.unboxed_prover
      U.Simplify_int_conv_naked_immediate.simplify.

Definition int_conv_int8_cases_states_statement : Prop :=
  conv_cases_states (dcode_of NAI.For_int8s.Num.Set_.t)
    NAI.For_int8s.standard_int_or_float_kind Standard_naked_int8
    NAI.For_int8s.unboxed_prover U.Simplify_int_conv_naked_int8.simplify.

Definition int_conv_int16_cases_states_statement : Prop :=
  conv_cases_states (dcode_of NAI.For_int16s.Num.Set_.t)
    NAI.For_int16s.standard_int_or_float_kind Standard_naked_int16
    NAI.For_int16s.unboxed_prover U.Simplify_int_conv_naked_int16.simplify.

Definition int_conv_int32_cases_states_statement : Prop :=
  conv_cases_states (dcode_of NAI.For_int32s.Num.Set_.t)
    NAI.For_int32s.standard_int_or_float_kind Standard_naked_int32
    NAI.For_int32s.unboxed_prover U.Simplify_int_conv_naked_int32.simplify.

Definition int_conv_int64_cases_states_statement : Prop :=
  conv_cases_states (dcode_of NAI.For_int64s.Num.Set_.t)
    NAI.For_int64s.standard_int_or_float_kind Standard_naked_int64
    NAI.For_int64s.unboxed_prover U.Simplify_int_conv_naked_int64.simplify.

Definition int_conv_nativeint_cases_states_statement : Prop :=
  conv_cases_states (dcode_of NAI.For_nativeints.Num.Set_.t)
    NAI.For_nativeints.standard_int_or_float_kind Standard_naked_nativeint
    NAI.For_nativeints.unboxed_prover
      U.Simplify_int_conv_naked_nativeint.simplify.

Definition int_conv_tagged_correct_states_statement : Prop :=
  conv_correct_states (dcode_of NAI.For_tagged_immediates.Num.Set_.t)
    NAI.For_tagged_immediates.standard_int_or_float_kind
      Standard_tagged_immediate
    NAI.For_tagged_immediates.unboxed_prover
      U.Simplify_int_conv_tagged_immediate.simplify.

Definition int_conv_naked_imm_correct_states_statement : Prop :=
  conv_correct_states (dcode_of NAI.For_naked_immediates.Num.Set_.t)
    NAI.For_naked_immediates.standard_int_or_float_kind Standard_naked_immediate
    NAI.For_naked_immediates.unboxed_prover
      U.Simplify_int_conv_naked_immediate.simplify.

Definition int_conv_int8_correct_states_statement : Prop :=
  conv_correct_states (dcode_of NAI.For_int8s.Num.Set_.t)
    NAI.For_int8s.standard_int_or_float_kind Standard_naked_int8
    NAI.For_int8s.unboxed_prover U.Simplify_int_conv_naked_int8.simplify.

Definition int_conv_int16_correct_states_statement : Prop :=
  conv_correct_states (dcode_of NAI.For_int16s.Num.Set_.t)
    NAI.For_int16s.standard_int_or_float_kind Standard_naked_int16
    NAI.For_int16s.unboxed_prover U.Simplify_int_conv_naked_int16.simplify.

Definition int_conv_int32_correct_states_statement : Prop :=
  conv_correct_states (dcode_of NAI.For_int32s.Num.Set_.t)
    NAI.For_int32s.standard_int_or_float_kind Standard_naked_int32
    NAI.For_int32s.unboxed_prover U.Simplify_int_conv_naked_int32.simplify.

Definition int_conv_int64_correct_states_statement : Prop :=
  conv_correct_states (dcode_of NAI.For_int64s.Num.Set_.t)
    NAI.For_int64s.standard_int_or_float_kind Standard_naked_int64
    NAI.For_int64s.unboxed_prover U.Simplify_int_conv_naked_int64.simplify.

Definition int_conv_nativeint_correct_states_statement : Prop :=
  conv_correct_states (dcode_of NAI.For_nativeints.Num.Set_.t)
    NAI.For_nativeints.standard_int_or_float_kind Standard_naked_nativeint
    NAI.For_nativeints.unboxed_prover
      U.Simplify_int_conv_naked_nativeint.simplify.

Definition int_conv_tagged_unknown_states_statement : Prop :=
  conv_unknown_states (dcode_of NAI.For_tagged_immediates.Num.Set_.t)
    NAI.For_tagged_immediates.standard_int_or_float_kind
      Standard_tagged_immediate
    NAI.For_tagged_immediates.unboxed_prover
      U.Simplify_int_conv_tagged_immediate.simplify.

Definition int_conv_naked_imm_unknown_states_statement : Prop :=
  conv_unknown_states (dcode_of NAI.For_naked_immediates.Num.Set_.t)
    NAI.For_naked_immediates.standard_int_or_float_kind Standard_naked_immediate
    NAI.For_naked_immediates.unboxed_prover
      U.Simplify_int_conv_naked_immediate.simplify.

Definition int_conv_int8_unknown_states_statement : Prop :=
  conv_unknown_states (dcode_of NAI.For_int8s.Num.Set_.t)
    NAI.For_int8s.standard_int_or_float_kind Standard_naked_int8
    NAI.For_int8s.unboxed_prover U.Simplify_int_conv_naked_int8.simplify.

Definition int_conv_int16_unknown_states_statement : Prop :=
  conv_unknown_states (dcode_of NAI.For_int16s.Num.Set_.t)
    NAI.For_int16s.standard_int_or_float_kind Standard_naked_int16
    NAI.For_int16s.unboxed_prover U.Simplify_int_conv_naked_int16.simplify.

Definition int_conv_int32_unknown_states_statement : Prop :=
  conv_unknown_states (dcode_of NAI.For_int32s.Num.Set_.t)
    NAI.For_int32s.standard_int_or_float_kind Standard_naked_int32
    NAI.For_int32s.unboxed_prover U.Simplify_int_conv_naked_int32.simplify.

Definition int_conv_int64_unknown_states_statement : Prop :=
  conv_unknown_states (dcode_of NAI.For_int64s.Num.Set_.t)
    NAI.For_int64s.standard_int_or_float_kind Standard_naked_int64
    NAI.For_int64s.unboxed_prover U.Simplify_int_conv_naked_int64.simplify.

Definition int_conv_nativeint_unknown_states_statement : Prop :=
  conv_unknown_states (dcode_of NAI.For_nativeints.Num.Set_.t)
    NAI.For_nativeints.standard_int_or_float_kind Standard_naked_nativeint
    NAI.For_nativeints.unboxed_prover
      U.Simplify_int_conv_naked_nativeint.simplify.
