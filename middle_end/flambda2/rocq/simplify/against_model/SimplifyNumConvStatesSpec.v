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

(* [Num_conv] FROM EACH OF THE SEVEN INTEGER KINDS TO AN INTEGER KIND
   (the functor's function [Make_simplify_int_conv.simplify],
   Simplify_unary_primitive.v 587 to 730, and its instances 738 to 891),
   IN THE FORM OF THE STATES: the 28 rows in the tree, at the defining
   expression in the tree ([unary_term (Num_conv src_m dst_m) arg_m]) and the
   kind in the tree of its result. The proofs are in SimplifyNumConvStatesProofs.v;
   the facts of the list of record that they use in
   SimplifyNumConvListedLemmas.v.

   WHICH LANDED STATEMENTS (the numbers are those of a list of
   statements about Simplify which this tree has not; a number with no
   name beside it names nothing in this tree), each module in the order
   tagged, naked_imm, int8, int16, int32, int64, nativeint:
   - 101 to 107 [int_conv_*_binds] (SimplifyUnaryBindsSpec.v 542 to 776)
     -> [int_conv_*_binds_states_statement];
   - 121 to 127 [int_conv_*_cases] (SimplifyUnaryBindsSpec.v 1247 to
     1445) -> [int_conv_*_cases_states_statement];
   - 141 to 147 [int_conv_*_correct] (SimplifyUnaryKindsSpec.v 486 to 648)
     -> [int_conv_*_correct_states_statement];
   - 158 to 164 [int_conv_*_unknown] (SimplifyUnaryKindsSpec.v 950 to
     1136) -> [int_conv_*_unknown_states_statement].
   As in the tree: the kind of the source is that of the module, fixed in the
   model's term ([src_m]); the destination [dst] is any integer kind,
   with the premise [standard_int_of_int_or_float dst = Some
   dst_m]. Each conclusion has every part of the one in the tree, read at the
   state after; for the binds and the cases, [result_binds] with the
   accumulator read through its text ([result_binds_states]).

   For 92 to 99 no statement in the tree is given here;
   SimplifyOpaqueIdentityStatesProofs.v names beside them the theorem
   [unary_arith_binds_states]
   (SimplifyUnaryArithBindsFullStatesProofs.v).

   THE PREMISES, as those of the same row kind of Int_arith (rows 92 to
   99 and SimplifyUnaryArithSplitStatesSpec.v), NARROWED: no
   group in the tree whole; LEFT OUT of
   [unary_makers], [add_variable_no_singleton_answer], certified not to
   hold and not needed (the only type added and read is the unknown type
   of the destination's kind). WHAT DIFFERS from Int_arith:
   - THE TEST OF THE KINDS. The binds in the tree and unknown take
     [kinds_differ] (the declared [K.Standard_int_or_float.equal] of the
     module's kind and [dst] answers false wherever it returns); here
     [kinds_differ_after] (below), asked from the states after the call,
     as the nest is. The cases in the tree and right take none: where the
     kinds are one, the result is the argument ([argument_not_shown]).
   - ONE MORE CLAIM, for that arm only (right, cases): [simple_maker]
     (below), the field [make_simple_ok] of SimplifyMakersStatesSpec.v
     ([Named.create_simple] returns the term of the simple), ASSUMED
     there: read terms/flambda.ml 1398. With [result_maker] it gives
     [argument_not_shown]; nothing else uses it.
   - The prover and every call of the branch of [Known_result] are calls
     of the list at each module: NO [prover_keeps], NO keeping premise.
   - The statements in the tree take no field of the module's kind; nor do
     these (the kind of the source enters only the test of the kinds).
   NOT HERE: the forms over a machine of the starts and their
   equivalences; a joint Example.

   This file follows no file of the compiler. *)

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
(* 1. The new premises and the conclusions                                  *)
(* ======================================================================== *)

(* THE TEST OF THE KINDS ANSWERS THAT THEY DIFFER, from the states after
   [s0] (the [kinds_differ] in the form of a nest). *)
Definition kinds_differ_after (St : states)
    (src dst : K.Standard_int_or_float.t) (s0 : ocaml_state) : Prop :=
  later_ok St s0 (src, dst) (K.Standard_int_or_float.equal src dst)
    (fun _ same _ => same = false).

(* [Named.create_simple]: the term of the simple. *)
Record simple_maker (St : states) : Prop := {
  (* ASSUMED. The evidence of [make_simple_ok]. *)
  sm_make_simple :
    forall v : Simple.t,
      if_returns_ok St v (Named.create_simple v)
        (fun _ named _ => named = Simplify.decl.Flambda.Simple v)
}.

(* The model's conversion and the defining expression in the tree. *)
Definition conv_u (src_m dst_m : standard_int)
    : FlambdaPrimitiveModel.unary_primitive :=
  FlambdaPrimitiveModel.Num_conv src_m dst_m.

Definition conv_correct_answer (R : readings) (term : Named.t)
    (arg : Simple.t) (x : Bound_var.t) (tenv : Typing_env.t) (d : named)
    (r : SPR.t) : Prop :=
  SimplifyUnaryPrimitivesSpec.result_correct R term x tenv d r
  \/ SimplifyUnaryKindsSpec.argument_not_shown arg r
  \/ SimplifyUnaryKindsSpec.computed_type_not_read term r
  \/ SimplifyUnaryKindsSpec.invalid_not_shown r.

Definition conv_cases_answer
    (good good' : Typing_env.t -> static_env -> env -> Prop) (R : readings)
    (X : expr_readings) (x_m : variable) (kind : flambda_kind)
    (tenv : Typing_env.t) (term : Named.t) (arg : Simple.t) (d : named)
    (r : SPR.t) : Prop :=
  (result_binds_states good good' R X x_m kind tenv d r
   /\ SimplifyResultBindsSpec.does_not_reify r)
  \/ SimplifyUnaryKindsSpec.argument_not_shown arg r
  \/ SimplifyUnaryKindsSpec.computed_type_not_read term r
  \/ SimplifyUnaryKindsSpec.invalid_not_shown r.

(* ======================================================================== *)
(* 2. The statements of one module                                          *)
(* ======================================================================== *)

(* Of the module whose kind is [skind], the model's kind of its integers
   [src_m], its prover and its instance [simplify]. *)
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
(* 3. The 28 rows                                                           *)
(* ======================================================================== *)

(* Row 101: [int_conv_tagged_binds]. *)
Definition int_conv_tagged_binds_states_statement : Prop :=
  conv_binds_states (dcode_of NAI.For_tagged_immediates.Num.Set_.t)
    NAI.For_tagged_immediates.standard_int_or_float_kind
      Standard_tagged_immediate
    NAI.For_tagged_immediates.unboxed_prover
      U.Simplify_int_conv_tagged_immediate.simplify.

(* Row 102: [int_conv_naked_imm_binds]. *)
Definition int_conv_naked_imm_binds_states_statement : Prop :=
  conv_binds_states (dcode_of NAI.For_naked_immediates.Num.Set_.t)
    NAI.For_naked_immediates.standard_int_or_float_kind Standard_naked_immediate
    NAI.For_naked_immediates.unboxed_prover
      U.Simplify_int_conv_naked_immediate.simplify.

(* Row 103: [int_conv_int8_binds]. *)
Definition int_conv_int8_binds_states_statement : Prop :=
  conv_binds_states (dcode_of NAI.For_int8s.Num.Set_.t)
    NAI.For_int8s.standard_int_or_float_kind Standard_naked_int8
    NAI.For_int8s.unboxed_prover U.Simplify_int_conv_naked_int8.simplify.

(* Row 104: [int_conv_int16_binds]. *)
Definition int_conv_int16_binds_states_statement : Prop :=
  conv_binds_states (dcode_of NAI.For_int16s.Num.Set_.t)
    NAI.For_int16s.standard_int_or_float_kind Standard_naked_int16
    NAI.For_int16s.unboxed_prover U.Simplify_int_conv_naked_int16.simplify.

(* Row 105: [int_conv_int32_binds]. *)
Definition int_conv_int32_binds_states_statement : Prop :=
  conv_binds_states (dcode_of NAI.For_int32s.Num.Set_.t)
    NAI.For_int32s.standard_int_or_float_kind Standard_naked_int32
    NAI.For_int32s.unboxed_prover U.Simplify_int_conv_naked_int32.simplify.

(* Row 106: [int_conv_int64_binds]. *)
Definition int_conv_int64_binds_states_statement : Prop :=
  conv_binds_states (dcode_of NAI.For_int64s.Num.Set_.t)
    NAI.For_int64s.standard_int_or_float_kind Standard_naked_int64
    NAI.For_int64s.unboxed_prover U.Simplify_int_conv_naked_int64.simplify.

(* Row 107: [int_conv_nativeint_binds]. *)
Definition int_conv_nativeint_binds_states_statement : Prop :=
  conv_binds_states (dcode_of NAI.For_nativeints.Num.Set_.t)
    NAI.For_nativeints.standard_int_or_float_kind Standard_naked_nativeint
    NAI.For_nativeints.unboxed_prover
      U.Simplify_int_conv_naked_nativeint.simplify.

(* Row 121: [int_conv_tagged_cases]. *)
Definition int_conv_tagged_cases_states_statement : Prop :=
  conv_cases_states (dcode_of NAI.For_tagged_immediates.Num.Set_.t)
    NAI.For_tagged_immediates.standard_int_or_float_kind
      Standard_tagged_immediate
    NAI.For_tagged_immediates.unboxed_prover
      U.Simplify_int_conv_tagged_immediate.simplify.

(* Row 122: [int_conv_naked_imm_cases]. *)
Definition int_conv_naked_imm_cases_states_statement : Prop :=
  conv_cases_states (dcode_of NAI.For_naked_immediates.Num.Set_.t)
    NAI.For_naked_immediates.standard_int_or_float_kind Standard_naked_immediate
    NAI.For_naked_immediates.unboxed_prover
      U.Simplify_int_conv_naked_immediate.simplify.

(* Row 123: [int_conv_int8_cases]. *)
Definition int_conv_int8_cases_states_statement : Prop :=
  conv_cases_states (dcode_of NAI.For_int8s.Num.Set_.t)
    NAI.For_int8s.standard_int_or_float_kind Standard_naked_int8
    NAI.For_int8s.unboxed_prover U.Simplify_int_conv_naked_int8.simplify.

(* Row 124: [int_conv_int16_cases]. *)
Definition int_conv_int16_cases_states_statement : Prop :=
  conv_cases_states (dcode_of NAI.For_int16s.Num.Set_.t)
    NAI.For_int16s.standard_int_or_float_kind Standard_naked_int16
    NAI.For_int16s.unboxed_prover U.Simplify_int_conv_naked_int16.simplify.

(* Row 125: [int_conv_int32_cases]. *)
Definition int_conv_int32_cases_states_statement : Prop :=
  conv_cases_states (dcode_of NAI.For_int32s.Num.Set_.t)
    NAI.For_int32s.standard_int_or_float_kind Standard_naked_int32
    NAI.For_int32s.unboxed_prover U.Simplify_int_conv_naked_int32.simplify.

(* Row 126: [int_conv_int64_cases]. *)
Definition int_conv_int64_cases_states_statement : Prop :=
  conv_cases_states (dcode_of NAI.For_int64s.Num.Set_.t)
    NAI.For_int64s.standard_int_or_float_kind Standard_naked_int64
    NAI.For_int64s.unboxed_prover U.Simplify_int_conv_naked_int64.simplify.

(* Row 127: [int_conv_nativeint_cases]. *)
Definition int_conv_nativeint_cases_states_statement : Prop :=
  conv_cases_states (dcode_of NAI.For_nativeints.Num.Set_.t)
    NAI.For_nativeints.standard_int_or_float_kind Standard_naked_nativeint
    NAI.For_nativeints.unboxed_prover
      U.Simplify_int_conv_naked_nativeint.simplify.

(* Row 141: [int_conv_tagged_correct]. *)
Definition int_conv_tagged_correct_states_statement : Prop :=
  conv_correct_states (dcode_of NAI.For_tagged_immediates.Num.Set_.t)
    NAI.For_tagged_immediates.standard_int_or_float_kind
      Standard_tagged_immediate
    NAI.For_tagged_immediates.unboxed_prover
      U.Simplify_int_conv_tagged_immediate.simplify.

(* Row 142: [int_conv_naked_imm_correct]. *)
Definition int_conv_naked_imm_correct_states_statement : Prop :=
  conv_correct_states (dcode_of NAI.For_naked_immediates.Num.Set_.t)
    NAI.For_naked_immediates.standard_int_or_float_kind Standard_naked_immediate
    NAI.For_naked_immediates.unboxed_prover
      U.Simplify_int_conv_naked_immediate.simplify.

(* Row 143: [int_conv_int8_correct]. *)
Definition int_conv_int8_correct_states_statement : Prop :=
  conv_correct_states (dcode_of NAI.For_int8s.Num.Set_.t)
    NAI.For_int8s.standard_int_or_float_kind Standard_naked_int8
    NAI.For_int8s.unboxed_prover U.Simplify_int_conv_naked_int8.simplify.

(* Row 144: [int_conv_int16_correct]. *)
Definition int_conv_int16_correct_states_statement : Prop :=
  conv_correct_states (dcode_of NAI.For_int16s.Num.Set_.t)
    NAI.For_int16s.standard_int_or_float_kind Standard_naked_int16
    NAI.For_int16s.unboxed_prover U.Simplify_int_conv_naked_int16.simplify.

(* Row 145: [int_conv_int32_correct]. *)
Definition int_conv_int32_correct_states_statement : Prop :=
  conv_correct_states (dcode_of NAI.For_int32s.Num.Set_.t)
    NAI.For_int32s.standard_int_or_float_kind Standard_naked_int32
    NAI.For_int32s.unboxed_prover U.Simplify_int_conv_naked_int32.simplify.

(* Row 146: [int_conv_int64_correct]. *)
Definition int_conv_int64_correct_states_statement : Prop :=
  conv_correct_states (dcode_of NAI.For_int64s.Num.Set_.t)
    NAI.For_int64s.standard_int_or_float_kind Standard_naked_int64
    NAI.For_int64s.unboxed_prover U.Simplify_int_conv_naked_int64.simplify.

(* Row 147: [int_conv_nativeint_correct]. *)
Definition int_conv_nativeint_correct_states_statement : Prop :=
  conv_correct_states (dcode_of NAI.For_nativeints.Num.Set_.t)
    NAI.For_nativeints.standard_int_or_float_kind Standard_naked_nativeint
    NAI.For_nativeints.unboxed_prover
      U.Simplify_int_conv_naked_nativeint.simplify.

(* Row 158: [int_conv_tagged_unknown]. *)
Definition int_conv_tagged_unknown_states_statement : Prop :=
  conv_unknown_states (dcode_of NAI.For_tagged_immediates.Num.Set_.t)
    NAI.For_tagged_immediates.standard_int_or_float_kind
      Standard_tagged_immediate
    NAI.For_tagged_immediates.unboxed_prover
      U.Simplify_int_conv_tagged_immediate.simplify.

(* Row 159: [int_conv_naked_imm_unknown]. *)
Definition int_conv_naked_imm_unknown_states_statement : Prop :=
  conv_unknown_states (dcode_of NAI.For_naked_immediates.Num.Set_.t)
    NAI.For_naked_immediates.standard_int_or_float_kind Standard_naked_immediate
    NAI.For_naked_immediates.unboxed_prover
      U.Simplify_int_conv_naked_immediate.simplify.

(* Row 160: [int_conv_int8_unknown]. *)
Definition int_conv_int8_unknown_states_statement : Prop :=
  conv_unknown_states (dcode_of NAI.For_int8s.Num.Set_.t)
    NAI.For_int8s.standard_int_or_float_kind Standard_naked_int8
    NAI.For_int8s.unboxed_prover U.Simplify_int_conv_naked_int8.simplify.

(* Row 161: [int_conv_int16_unknown]. *)
Definition int_conv_int16_unknown_states_statement : Prop :=
  conv_unknown_states (dcode_of NAI.For_int16s.Num.Set_.t)
    NAI.For_int16s.standard_int_or_float_kind Standard_naked_int16
    NAI.For_int16s.unboxed_prover U.Simplify_int_conv_naked_int16.simplify.

(* Row 162: [int_conv_int32_unknown]. *)
Definition int_conv_int32_unknown_states_statement : Prop :=
  conv_unknown_states (dcode_of NAI.For_int32s.Num.Set_.t)
    NAI.For_int32s.standard_int_or_float_kind Standard_naked_int32
    NAI.For_int32s.unboxed_prover U.Simplify_int_conv_naked_int32.simplify.

(* Row 163: [int_conv_int64_unknown]. *)
Definition int_conv_int64_unknown_states_statement : Prop :=
  conv_unknown_states (dcode_of NAI.For_int64s.Num.Set_.t)
    NAI.For_int64s.standard_int_or_float_kind Standard_naked_int64
    NAI.For_int64s.unboxed_prover U.Simplify_int_conv_naked_int64.simplify.

(* Row 164: [int_conv_nativeint_unknown]. *)
Definition int_conv_nativeint_unknown_states_statement : Prop :=
  conv_unknown_states (dcode_of NAI.For_nativeints.Num.Set_.t)
    NAI.For_nativeints.standard_int_or_float_kind Standard_naked_nativeint
    NAI.For_nativeints.unboxed_prover
      U.Simplify_int_conv_naked_nativeint.simplify.
