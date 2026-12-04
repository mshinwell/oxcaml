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

(* THE EIGHT STATEMENTS IN THE TREE OF THE Need_meet BRANCH AT THEIR FIXED
   MODEL KINDS, stated again in the form of the states: the bridges from
   the statement of the function and its seven DECLARED-MODULE-KIND
   instances (SimplifyUnaryArithBindsFullStatesSpec.v, sections 2 and 5)
   to the conclusions of SimplifyUnaryBindsSpec.v
   ([unary_int_arith_binds_statement] and its seven instances).

   WHY A BRIDGE. The declared-kind instances conclude at
   [kind_of_int_or_float NAI.For_*.standard_int_or_float_kind]. THE TEXT
   DECLARES THE KIND OF EACH MODULE AS A PARAMETER
   (decl/Number_adjuncts.v: [Parameter standard_int_or_float_kind]), so
   that kind is not by definition the model's kind of the module. The
   statements in the tree conclude at the FIXED model kind
   ([unary_kind u], [u] the model's unary arithmetic at
   [Standard_tagged_immediate], [Standard_naked_immediate], ... ,
   [Standard_naked_nativeint]).

   EACH BRIDGE TAKES ONE MORE PREMISE, THE ONE IN THE TREE THAT IDENTIFIES
   THE KIND, in the form the statement in the tree or its proof takes it:
   - of the function ([unary_arith_binds_fixed_statement]): the
     premise [standard_int_of_int_or_float kind = Some kind_m] of
     [unary_int_arith_binds_statement];
   - of the tagged immediates: the field [kind_is_tagged]
     (SimplifyContractsSpec.v, of [makers]), the equality
     [For_tagged_immediates.standard_int_or_float_kind =
      Tagged_immediate];
   - of the six other modules: the fields [kind_naked_immediates],
     [kind_int8s], [kind_int16s], [kind_int32s], [kind_int64s],
     [kind_nativeints] (SimplifyUnaryKindsContractsSpec.v, of
     [kind_contracts]), each the equality of the module's kind with its
     constructor.
   Each is an EQUALITY OF NO STATE, so the form of the states reads it as
   it is. The proofs in the tree take the same fields
   (SimplifyUnaryBindsProofs.v 478 to 567).
   AND [d] IS THE DEFINING EXPRESSION IN THE TREE, [unary_term u arg_m], as in
   the statements in the tree.

   WHAT DIFFERS FROM THE ONES IN THE TREE, as for the declared-kind statements: the
   premises in the form of the states and narrowed (no group in the tree
   whole); [kinds_inputs_read] not taken; the nest asked from the states
   after the call; the accumulator read through its text in
   [result_binds_states]. The conclusion has every part of the one in
   the tree: [result_binds] (text reading) AND [does_not_reify], at the fixed
   kind.

   This file follows no file of the compiler. *)

From Stdlib Require Import ZArith Bool List.
From Simplify Require Import Port_monad Kit_laws.
Require Simplify.Simplify_unary_primitive.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaSemanticsSpec.
From OxCamlFlambda2 Require FlambdaPrimitiveModel.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar FlambdaTypingEnv.
From SimplifyAgainstModel Require Export
  SimplifyUnaryArithBindsFullStatesSpec.
From SimplifyAgainstModel Require SimplifyUnaryBindsSpec
  SimplifyUnaryKindsSpec.
Import ListNotations.

(* The model's unary arithmetic of an integer kind, at an operation of the
   compiler; its kind; the defining expression in the tree. *)
Definition arith_u (kind_m : standard_int) (op : P.unary_int_arith_op)
    : FlambdaPrimitiveModel.unary_primitive :=
  FlambdaPrimitiveModel.Unary_int_arith kind_m
    (unary_int_arith_op_of_compiler op).

(* ======================================================================== *)
(* 1. The function                                                          *)
(* ======================================================================== *)

Definition unary_arith_binds_fixed_statement : Prop :=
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
    forall (cn cs : dcode) (is_empty : dEl cs -> M bool)
      (map : (dEl cn -> M (dEl cn)) -> dEl cs -> M (dEl cs))
      (swap_byte_endianness not_ : dEl cn -> M (dEl cn))
      (kind : K.Standard_int_or_float.t)
      (prover : T.Typing_env.t -> T.t -> M (T.meet_shortcut (dEl cs)))
      (these : dEl cs -> M T.t) (kind_m : standard_int)
      (op : P.unary_int_arith_op) (dacc : DA.t) (term : Named.t)
      (arg : Simple.t) (arg_ty : T.t) (x : Bound_var.t)
      (good good' : Typing_env.t -> static_env -> env -> Prop)
      (tenv : Typing_env.t) (x_m : variable) (arg_m : simple),
      (* the premise in the tree that identifies the kind *)
      standard_int_of_int_or_float kind = Some kind_m ->
      let u := arith_u kind_m op in
      let d := SimplifyUnaryKindsSpec.unary_term u arg_m in
      prover_keeps (record_states starts) cs prover ->
      binding_model_premises good good' tenv x_m
        (FlambdaTypeGrammar.unknown (SimplifyUnaryBindsSpec.unary_kind u)) d ->
      if_returns_okp (record_states starts)
        (need_meet_binds_start (record_states starts) Rs Xs Vs prover dacc
           term arg_ty x tenv x_m d)
        (dacc, term, arg_ty, x, kind)
        (U.Unary_int_arith.simplify is_empty map swap_byte_endianness not_
           kind prover these op dacc term arg arg_ty x)
        (fun _ (r : SPR.t) s' =>
           result_binds_states good good' (Rs s') (Xs s') x_m
             (SimplifyUnaryBindsSpec.unary_kind u) tenv d r
           /\ SimplifyResultBindsSpec.does_not_reify r).

(* ======================================================================== *)
(* 2. The seven instances                                                   *)
(* ======================================================================== *)

(* THE STATEMENT OF ONE MODULE AT ITS FIXED MODEL KIND [kind_m]: that of
   [need_meet_binds_instance_states] with the kind of the model fixed and
   [d] the defining expression in the tree. *)
Definition need_meet_binds_fixed_states (cs : dcode)
    (kind_m : standard_int)
    (prover : T.Typing_env.t -> T.t -> M (T.meet_shortcut (dEl cs)))
    (simplify :
       P.unary_int_arith_op -> DA.t -> Named.t -> Simple.t -> T.t ->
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
    forall (op : P.unary_int_arith_op) (dacc : DA.t) (term : Named.t)
      (arg : Simple.t) (arg_ty : T.t) (x : Bound_var.t)
      (good good' : Typing_env.t -> static_env -> env -> Prop)
      (tenv : Typing_env.t) (x_m : variable) (arg_m : simple),
      let u := arith_u kind_m op in
      let d := SimplifyUnaryKindsSpec.unary_term u arg_m in
      binding_model_premises good good' tenv x_m
        (FlambdaTypeGrammar.unknown (SimplifyUnaryBindsSpec.unary_kind u)) d ->
      if_returns_okp (record_states starts)
        (need_meet_binds_start (record_states starts) Rs Xs Vs prover dacc
           term arg_ty x tenv x_m d)
        (dacc, term, arg_ty, x)
        (simplify op dacc term arg arg_ty x)
        (fun _ (r : SPR.t) s' =>
           result_binds_states good good' (Rs s') (Xs s') x_m
             (SimplifyUnaryBindsSpec.unary_kind u) tenv d r
           /\ SimplifyResultBindsSpec.does_not_reify r).

(* Each: the field in the tree that identifies the module's kind (ONE MORE
   PREMISE), then the statement at the fixed kind. *)
Definition int_arith_tagged_binds_fixed_statement : Prop :=
  NAI.For_tagged_immediates.standard_int_or_float_kind
  = K.Standard_int_or_float.Tagged_immediate ->
  need_meet_binds_fixed_states
    (dcode_of NAI.For_tagged_immediates.Num.Set_.t)
    Standard_tagged_immediate NAI.For_tagged_immediates.unboxed_prover
    U.Unary_int_arith_tagged_immediate.simplify.

Definition int_arith_naked_imm_binds_fixed_statement : Prop :=
  NAI.For_naked_immediates.standard_int_or_float_kind
  = K.Standard_int_or_float.Naked_immediate ->
  need_meet_binds_fixed_states
    (dcode_of NAI.For_naked_immediates.Num.Set_.t)
    Standard_naked_immediate NAI.For_naked_immediates.unboxed_prover
    U.Unary_int_arith_naked_immediate.simplify.

Definition int_arith_int8_binds_fixed_statement : Prop :=
  NAI.For_int8s.standard_int_or_float_kind
  = K.Standard_int_or_float.Naked_int8 ->
  need_meet_binds_fixed_states (dcode_of NAI.For_int8s.Num.Set_.t)
    Standard_naked_int8 NAI.For_int8s.unboxed_prover
    U.Unary_int_arith_naked_int8.simplify.

Definition int_arith_int16_binds_fixed_statement : Prop :=
  NAI.For_int16s.standard_int_or_float_kind
  = K.Standard_int_or_float.Naked_int16 ->
  need_meet_binds_fixed_states (dcode_of NAI.For_int16s.Num.Set_.t)
    Standard_naked_int16 NAI.For_int16s.unboxed_prover
    U.Unary_int_arith_naked_int16.simplify.

Definition int_arith_int32_binds_fixed_statement : Prop :=
  NAI.For_int32s.standard_int_or_float_kind
  = K.Standard_int_or_float.Naked_int32 ->
  need_meet_binds_fixed_states (dcode_of NAI.For_int32s.Num.Set_.t)
    Standard_naked_int32 NAI.For_int32s.unboxed_prover
    U.Unary_int_arith_naked_int32.simplify.

Definition int_arith_int64_binds_fixed_statement : Prop :=
  NAI.For_int64s.standard_int_or_float_kind
  = K.Standard_int_or_float.Naked_int64 ->
  need_meet_binds_fixed_states (dcode_of NAI.For_int64s.Num.Set_.t)
    Standard_naked_int64 NAI.For_int64s.unboxed_prover
    U.Unary_int_arith_naked_int64.simplify.

Definition int_arith_nativeint_binds_fixed_statement : Prop :=
  NAI.For_nativeints.standard_int_or_float_kind
  = K.Standard_int_or_float.Naked_nativeint ->
  need_meet_binds_fixed_states (dcode_of NAI.For_nativeints.Num.Set_.t)
    Standard_naked_nativeint NAI.For_nativeints.unboxed_prover
    U.Unary_int_arith_naked_nativeint.simplify.
