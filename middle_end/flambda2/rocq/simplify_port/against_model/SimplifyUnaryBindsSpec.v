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

(* UNARY PRIMITIVES READ AS WHAT THE [Let] NEEDS: one statement of each
   function of SimplifyUnaryKindsSpec.v that has a statement without
   disjunction ([Opaque_identity], and the seventeen [..._unknown]: the
   shared function of the unary [Int_arith] and its seven instances,
   [String_length], the seven [Num_conv] between integer kinds, the
   reinterpretation of a tagged integer as a naked [int64]); and of
   three functions of SimplifyUnaryPrimitivesSpec.v:
   [simplify_tag_immediate], [simplify_box_number] and
   [simplify_is_int] without [variant_only]. Each has the premises of
   its twin there, with the changes below, and concludes
   [result_binds] (SimplifyResultBindsSpec.v) in the place of
   [result_correct], and [does_not_reify] where the flag of the result is
   false (all but [Tag_immediate] and [Box_number]: the text sets their
   flag true, and their statements say nothing of the flag).

   REACH OF [simplify_is_int_binds] and [simplify_is_int_cases]: SAYS
   NOTHING OF THE COMPILER UNDER ANY READING SATISFYING THE STATED
   COVERAGE AND CONDITIONS: each of them assumes
   [add_variable_no_singleton_answer] of [unary_makers] (coverage and
   conditions: the whole tagged type whose inner naked-immediate alias
   holds tagged 0, and the public accumulator read as the empty
   nonbottom model environment, with the chosen variable given no type);
   [prove_is_int_proved] of [unary_provers] (coverage and conditions:
   the alias of the null constant and the empty environment);
   [equation_terms] of [environments] (coverage and conditions: the
   input environment, which fits, with its one variable in its own
   cache, the name and the type of the equation, and a faithful reading
   of the modes of the environment answered), which fail separately or
   cannot hold together, as specified in their respective entries
   (README.md, the section CLAIMS THAT DO NOT HOLD OF THE COMPILER). A
   reading outside an entry's coverage and conditions is not classified
   by that entry; another entry may still apply.

   REACH OF [simplify_get_tag_cases]: SAYS NOTHING OF THE COMPILER UNDER
   ANY READING SATISFYING THE STATED COVERAGE AND CONDITIONS: it assumes
   [prove_is_int_proved] of [unary_provers] (coverage and conditions:
   the alias of the null constant and the empty environment), which
   fails as specified in its entry (README.md, the section CLAIMS THAT
   DO NOT HOLD OF THE COMPILER). A reading outside an entry's coverage
   and conditions is not classified by that entry; another entry may
   still apply.

   REACH OF THE OTHER STATEMENTS OF THIS FILE: SAYS NOTHING OF THE
   COMPILER UNDER ANY READING SATISFYING THE STATED COVERAGE AND
   CONDITIONS: each of them assumes [add_variable_no_singleton_answer]
   of [unary_makers] (coverage and conditions: the whole tagged type
   whose inner naked-immediate alias holds tagged 0, and the public
   accumulator read as the empty nonbottom model environment, with the
   chosen variable given no type); [equation_terms] of [environments]
   (coverage and conditions: the input environment, which fits, with its
   one variable in its own cache, the name and the type of the equation,
   and a faithful reading of the modes of the environment answered),
   which fail separately or cannot hold together, as specified in their
   respective entries (README.md, the section CLAIMS THAT DO NOT HOLD OF
   THE COMPILER). A reading outside an entry's coverage and conditions
   is not classified by that entry; another entry may still apply.

   ON RUNS: reach not shown. On runs of Simplify on the tree's test
   units (a count outside this tree, at the default flags: 975 units
   simplified), the following counts are of
   checked calls on which the cited checker reports no failure among its
   selected checks: of [simplify_tag_immediate_binds], 1256 of the 1272
   calls that were checked (of 1712; 1256 and 1272 as a later count
   outside this tree gives them, with the bound 33000 on the checker's work
   in a unit); of [simplify_box_number_binds], all 168; of
   [simplify_is_int_binds], 153 of the 159 calls of [Is_int], with or
   without [variant_only] (the count does not split them); of
   [simplify_get_tag_cases], all 36; of the statements [..._binds] where
   the prover answers [Need_meet], 6 of the 22 calls of the unary
   [Int_arith] (every kind together), 28 of the 45 of [String_length], 146
   of the 369 that were checked (of 421; 369 as a later count outside
   this tree gives it, with the bound 33000 on the checker's work in a unit)
   of [Num_conv] from an integer kind (every pair together) and 1 of the 2
   of the reinterpretation. Where they fail, the prover does not answer
   [Need_meet], the two kinds of a [Num_conv] are one, or the environment
   does not read as one of the model's (on 16 calls of [Tag_immediate], 6
   of [Is_int], 4 of [Num_conv] and 1 of
   [String_length]); only on the calls whose environment does not read
   are [typing_env_fits] and the other premises on the environment not
   decided, and elsewhere [typing_env_fits] is decided of the environment
   read. In every count: [binding_keeps] is decided only in part; the test
   of the argument is the one of [argument_type], the premise of the twin,
   not of [argument_typed]; [need_meet_answered], which is asked from any
   state, is decided at the state of the run only; and the claims of the
   groups of contracts, [good_valid] and [good_kept_by_binding] are not
   counted, nor, of [Tag_immediate] and [Box_number], that the type of the
   argument is of the kind of the number. No other statement here is
   counted: [opaque_identity_binds], the seven instances of [Int_arith]
   each on its own, and the statements [..._cases] but the one of
   [Get_tag].

   WHAT IS SAID. If the inputs read as the model's, the premises below
   hold, and the function returns, then: the result is Invalid and [d]
   never runs, or it has SOME term that reads as a term that runs as
   [d], and its accumulator reads as SOME environment under which a run
   starts after a run of [d] from a good start, in range, to a value of
   the kind of the model's primitive ([unary_kind]). THE
   ENVIRONMENT IS NOT NAMED and the type of the variable is not read
   back: SimplifyBindingSpec.v says why.

   THE CHANGES OF THE PREMISES.
   - The premises that the environment is not bottom and that the
     accumulator has no type for the variable are not asked: in their
     place, the premises of [add_variable_starts] (SimplifyBindingSpec.v)
     that no claim gives, in [binds_premises]
     (SimplifyResultBindsSpec.v): the variable reads as
     [x_m] at the normal mode and the environment has not [x_m]; the
     environment is well formed and fits; the equation of [DA.add_variable]
     keeps the environment, for every type that reads as one of the types
     of the model that the function may give the variable ([binding_keeps]:
     a premise on declared calls, nested, from any state, not a trace of
     one run); [good_valid good]; and [good'] is kept by what an equation
     gives ([good_kept_by_binding]). The other premises of
     [add_variable_starts] are proved of each type that the function
     gives: it fits the environment, its variables are in scope in
     terms, it has no name under a [Get_tag] relation, and every value
     of the primitive has it.
   - Of the three of SimplifyUnaryPrimitivesSpec.v: [argument_typed]
     in the place of [argument_type] (FlambdaModelPrimitiveRunsSpec.v:
     Simplify simplifies the argument first, so the argument may be the
     canonical element of the [Simple] that had the type); and, for
     [Tag_immediate] and [Box_number], that the type of the argument is
     of the kind of the number (the type given fits only then).
   - The groups are those of the twin, with [kind_contracts] where the
     twin has it not, [unary_binders] (SimplifyUnaryBindsContractsSpec.v),
     [result_flags] (SimplifyResultBindsSpec.v) and the four groups that
     [add_variable_starts] takes ([unary_binds_groups]).
   The premise on the call of the prover ([need_meet_answered]) and,
   for [Num_conv], [kinds_differ] are those of the twin: premises on
   declared calls from any state, not facts seen in one run. Neither
   says that the call returns.

   AT THE END, THE TWINS OF THE STATEMENTS WITH A DISJUNCTION
   ([..._cases]): every answer of the prover, with no premise on it;
   the first part is the conclusion above, and the NOT COVERED parts
   of the twin stay as they are, shown in the conclusion (where the
   prover knows the numbers or the strings, or answers Invalid;
   [Num_conv] from a kind to itself; [Is_int] with [variant_only]): of
   those parts NOTHING IS SAID of the [Let].

   [simplify_get_tag] has one statement of that form; the proof shows
   its Invalid branch by [get_tag_of_immediate_runs] (a lemma of the
   model in this folder: FlambdaModelUnaryPrimitiveRunsSpec.v).

   NOT HERE: the dispatcher.

   The limits of every theorem over the contracts are in the head of
   SimplifyContractsSpec.v. The proofs are in SimplifyUnaryBindsProofs.v.

   This file follows no file of the compiler: it names the functions of
   the Rocq text of Simplify, and writes out none of them. *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaValueSpec FlambdaSemanticsSpec.
From OxCamlFlambda2 Require FlambdaPrimitiveModel FlambdaPrimitiveSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar FlambdaTypingEnv
  FlambdaTypingEnvInvariantSpec FlambdaMeetSpec.
From OxCamlFlambda2Types Require FlambdaProversSpec.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Simplify_unary_primitive.
From SimplifyPort.decl Require Alloc_mode Bound_var Downwards_acc
  Downwards_env Flambda Flambda2_types Flambda_kind Flambda_primitive Name
  Number_adjuncts Simple Simplify_primitive_result.
From SimplifyPortAgainstModel Require Export SimplifyResultBindsSpec
  SimplifyUnaryKindsSpec SimplifyUnaryBindsContractsSpec.
Import ListNotations.

(* A property of the valuation of a start, as [good] and [good'] of
   SimplifyBindingSpec.v. *)
Definition start_property : Type :=
  Typing_env.t -> FlambdaValueSpec.static_env -> FlambdaStateSpec.env
  -> Prop.

(* The kind of the result of the model's unary primitive [u]. *)
Definition unary_kind (u : FlambdaPrimitiveModel.unary_primitive)
    : flambda_kind :=
  FlambdaPrimitiveLawsSpec.prim_result_kind (FlambdaPrimitiveModel.Unary u).

(* The one type [ty_m]. *)
Definition only (ty_m : flambda_type) : flambda_type -> Prop :=
  fun ty_m' => ty_m' = ty_m.

(* The groups of contracts of every statement here but Get_tag's. *)
Definition unary_binds_groups (R : readings) (X : expr_readings)
    (name_of : SimplifyPort.decl.Name.t -> option FlambdaTypeGrammar.name)
    (var_of : SimplifyPort.decl.Variable_.t -> FlambdaModel.variable)
    (kind_of : K.t -> flambda_kind)
    (subkind_of : K.With_subkind.t -> option (flambda_kind * param_subkind))
    : Prop :=
  makers R /\ unary_makers R /\ kind_contracts R /\ unary_binders R
  /\ result_flags
  /\ texts X /\ binding_texts X /\ definitions R name_of var_of kind_of
  /\ environments R name_of subkind_of.

Definition opaque_identity_binds_statement : Prop :=
  forall (R : readings) (X : expr_readings)
    (name_of : SimplifyPort.decl.Name.t -> option FlambdaTypeGrammar.name)
    (var_of : SimplifyPort.decl.Variable_.t -> FlambdaModel.variable)
    (kind_of : K.t -> flambda_kind)
    (subkind_of : K.With_subkind.t -> option (flambda_kind * param_subkind)),
    unary_binds_groups R X name_of var_of kind_of subkind_of ->
    forall (good good' : start_property) (x_m : FlambdaModel.variable)
      (dacc : DA.t) (kind : K.t) (term : Named.t) (arg : Simple.t)
      (arg_ty : T.t) (x : Bound_var.t)
      (tenv : FlambdaTypingEnv.Typing_env.t)
      (arg_m : FlambdaModel.simple),
      let u :=
        (FlambdaPrimitiveModel.Opaque_identity (kind_of_compiler kind))
      in
      let d := unary_term u arg_m in
      kinds_inputs_read R dacc term arg tenv d arg_m ->
      binds_premises R X var_of good good' dacc x tenv x_m d (unary_kind u)
        (only (unknown (unary_kind u))) ->
      if_returns
        (SimplifyPort.Simplify_unary_primitive.simplify_opaque_identity dacc
           kind term arg arg_ty x)
        (fun r : SPR.t =>
           result_binds good good' R x_m (unary_kind u) tenv d r
           /\ does_not_reify r).

Definition unary_int_arith_binds_statement : Prop :=
  forall (R : readings) (X : expr_readings)
    (name_of : SimplifyPort.decl.Name.t -> option FlambdaTypeGrammar.name)
    (var_of : SimplifyPort.decl.Variable_.t -> FlambdaModel.variable)
    (kind_of : K.t -> flambda_kind)
    (subkind_of : K.With_subkind.t -> option (flambda_kind * param_subkind)),
    unary_binds_groups R X name_of var_of kind_of subkind_of ->
    forall (good good' : start_property) (x_m : FlambdaModel.variable)
      (Num_t Num_Set_t : Type) (is_empty : Num_Set_t -> M bool)
      (map : (Num_t -> M Num_t) -> Num_Set_t -> M Num_Set_t)
      (swap_byte_endianness not_ : Num_t -> M Num_t)
      (kind : K.Standard_int_or_float.t)
      (prover : T.Typing_env.t -> T.t -> M (T.meet_shortcut Num_Set_t))
      (these : Num_Set_t -> M T.t) (kind_m : FlambdaKindModel.standard_int)
      (op : P.unary_int_arith_op) (dacc : DA.t) (term : Named.t)
      (arg : Simple.t) (arg_ty : T.t) (x : Bound_var.t)
      (tenv : FlambdaTypingEnv.Typing_env.t)
      (arg_m : FlambdaModel.simple),
      standard_int_of_int_or_float kind = Some kind_m ->
      let u :=
        (FlambdaPrimitiveModel.Unary_int_arith kind_m
           (unary_int_arith_op_of_compiler op))
      in
      let d := unary_term u arg_m in
      kinds_inputs_read R dacc term arg tenv d arg_m ->
      binds_premises R X var_of good good' dacc x tenv x_m d (unary_kind u)
        (only (unknown (unary_kind u))) ->
      if_returns (DA.typing_env dacc)
        (fun te => need_meet_answered (prover te arg_ty)) ->
      if_returns
        (SimplifyPort.Simplify_unary_primitive.Unary_int_arith.simplify
           is_empty map swap_byte_endianness not_ kind prover these op dacc
           term arg arg_ty x)
        (fun r : SPR.t =>
           result_binds good good' R x_m (unary_kind u) tenv d r
           /\ does_not_reify r).

Definition int_arith_tagged_binds_statement : Prop :=
  forall (R : readings) (X : expr_readings)
    (name_of : SimplifyPort.decl.Name.t -> option FlambdaTypeGrammar.name)
    (var_of : SimplifyPort.decl.Variable_.t -> FlambdaModel.variable)
    (kind_of : K.t -> flambda_kind)
    (subkind_of : K.With_subkind.t -> option (flambda_kind * param_subkind)),
    unary_binds_groups R X name_of var_of kind_of subkind_of ->
    forall (good good' : start_property) (x_m : FlambdaModel.variable)
      (op : P.unary_int_arith_op) (dacc : DA.t) (term : Named.t)
      (arg : Simple.t) (arg_ty : T.t) (x : Bound_var.t)
      (tenv : FlambdaTypingEnv.Typing_env.t)
      (arg_m : FlambdaModel.simple),
      let u :=
        (FlambdaPrimitiveModel.Unary_int_arith
           FlambdaKindModel.Standard_tagged_immediate
           (unary_int_arith_op_of_compiler op))
      in
      let d := unary_term u arg_m in
      kinds_inputs_read R dacc term arg tenv d arg_m ->
      binds_premises R X var_of good good' dacc x tenv x_m d (unary_kind u)
        (only (unknown (unary_kind u))) ->
      if_returns (DA.typing_env dacc)
        (fun te =>
           need_meet_answered
             (SimplifyPort.decl.Number_adjuncts.For_tagged_immediates
                .unboxed_prover te arg_ty)) ->
      if_returns
        (SimplifyPort.Simplify_unary_primitive
           .Unary_int_arith_tagged_immediate.simplify op dacc term arg arg_ty x)
        (fun r : SPR.t =>
           result_binds good good' R x_m (unary_kind u) tenv d r
           /\ does_not_reify r).

Definition int_arith_naked_imm_binds_statement : Prop :=
  forall (R : readings) (X : expr_readings)
    (name_of : SimplifyPort.decl.Name.t -> option FlambdaTypeGrammar.name)
    (var_of : SimplifyPort.decl.Variable_.t -> FlambdaModel.variable)
    (kind_of : K.t -> flambda_kind)
    (subkind_of : K.With_subkind.t -> option (flambda_kind * param_subkind)),
    unary_binds_groups R X name_of var_of kind_of subkind_of ->
    forall (good good' : start_property) (x_m : FlambdaModel.variable)
      (op : P.unary_int_arith_op) (dacc : DA.t) (term : Named.t)
      (arg : Simple.t) (arg_ty : T.t) (x : Bound_var.t)
      (tenv : FlambdaTypingEnv.Typing_env.t)
      (arg_m : FlambdaModel.simple),
      let u :=
        (FlambdaPrimitiveModel.Unary_int_arith
           FlambdaKindModel.Standard_naked_immediate
           (unary_int_arith_op_of_compiler op))
      in
      let d := unary_term u arg_m in
      kinds_inputs_read R dacc term arg tenv d arg_m ->
      binds_premises R X var_of good good' dacc x tenv x_m d (unary_kind u)
        (only (unknown (unary_kind u))) ->
      if_returns (DA.typing_env dacc)
        (fun te =>
           need_meet_answered
             (SimplifyPort.decl.Number_adjuncts.For_naked_immediates
                .unboxed_prover te arg_ty)) ->
      if_returns
        (SimplifyPort.Simplify_unary_primitive
           .Unary_int_arith_naked_immediate.simplify op dacc term arg arg_ty x)
        (fun r : SPR.t =>
           result_binds good good' R x_m (unary_kind u) tenv d r
           /\ does_not_reify r).

Definition int_arith_int8_binds_statement : Prop :=
  forall (R : readings) (X : expr_readings)
    (name_of : SimplifyPort.decl.Name.t -> option FlambdaTypeGrammar.name)
    (var_of : SimplifyPort.decl.Variable_.t -> FlambdaModel.variable)
    (kind_of : K.t -> flambda_kind)
    (subkind_of : K.With_subkind.t -> option (flambda_kind * param_subkind)),
    unary_binds_groups R X name_of var_of kind_of subkind_of ->
    forall (good good' : start_property) (x_m : FlambdaModel.variable)
      (op : P.unary_int_arith_op) (dacc : DA.t) (term : Named.t)
      (arg : Simple.t) (arg_ty : T.t) (x : Bound_var.t)
      (tenv : FlambdaTypingEnv.Typing_env.t)
      (arg_m : FlambdaModel.simple),
      let u :=
        (FlambdaPrimitiveModel.Unary_int_arith
           FlambdaKindModel.Standard_naked_int8
           (unary_int_arith_op_of_compiler op))
      in
      let d := unary_term u arg_m in
      kinds_inputs_read R dacc term arg tenv d arg_m ->
      binds_premises R X var_of good good' dacc x tenv x_m d (unary_kind u)
        (only (unknown (unary_kind u))) ->
      if_returns (DA.typing_env dacc)
        (fun te =>
           need_meet_answered
             (SimplifyPort.decl.Number_adjuncts.For_int8s
                .unboxed_prover te arg_ty)) ->
      if_returns
        (SimplifyPort.Simplify_unary_primitive
           .Unary_int_arith_naked_int8.simplify op dacc term arg arg_ty x)
        (fun r : SPR.t =>
           result_binds good good' R x_m (unary_kind u) tenv d r
           /\ does_not_reify r).

Definition int_arith_int16_binds_statement : Prop :=
  forall (R : readings) (X : expr_readings)
    (name_of : SimplifyPort.decl.Name.t -> option FlambdaTypeGrammar.name)
    (var_of : SimplifyPort.decl.Variable_.t -> FlambdaModel.variable)
    (kind_of : K.t -> flambda_kind)
    (subkind_of : K.With_subkind.t -> option (flambda_kind * param_subkind)),
    unary_binds_groups R X name_of var_of kind_of subkind_of ->
    forall (good good' : start_property) (x_m : FlambdaModel.variable)
      (op : P.unary_int_arith_op) (dacc : DA.t) (term : Named.t)
      (arg : Simple.t) (arg_ty : T.t) (x : Bound_var.t)
      (tenv : FlambdaTypingEnv.Typing_env.t)
      (arg_m : FlambdaModel.simple),
      let u :=
        (FlambdaPrimitiveModel.Unary_int_arith
           FlambdaKindModel.Standard_naked_int16
           (unary_int_arith_op_of_compiler op))
      in
      let d := unary_term u arg_m in
      kinds_inputs_read R dacc term arg tenv d arg_m ->
      binds_premises R X var_of good good' dacc x tenv x_m d (unary_kind u)
        (only (unknown (unary_kind u))) ->
      if_returns (DA.typing_env dacc)
        (fun te =>
           need_meet_answered
             (SimplifyPort.decl.Number_adjuncts.For_int16s
                .unboxed_prover te arg_ty)) ->
      if_returns
        (SimplifyPort.Simplify_unary_primitive
           .Unary_int_arith_naked_int16.simplify op dacc term arg arg_ty x)
        (fun r : SPR.t =>
           result_binds good good' R x_m (unary_kind u) tenv d r
           /\ does_not_reify r).

Definition int_arith_int32_binds_statement : Prop :=
  forall (R : readings) (X : expr_readings)
    (name_of : SimplifyPort.decl.Name.t -> option FlambdaTypeGrammar.name)
    (var_of : SimplifyPort.decl.Variable_.t -> FlambdaModel.variable)
    (kind_of : K.t -> flambda_kind)
    (subkind_of : K.With_subkind.t -> option (flambda_kind * param_subkind)),
    unary_binds_groups R X name_of var_of kind_of subkind_of ->
    forall (good good' : start_property) (x_m : FlambdaModel.variable)
      (op : P.unary_int_arith_op) (dacc : DA.t) (term : Named.t)
      (arg : Simple.t) (arg_ty : T.t) (x : Bound_var.t)
      (tenv : FlambdaTypingEnv.Typing_env.t)
      (arg_m : FlambdaModel.simple),
      let u :=
        (FlambdaPrimitiveModel.Unary_int_arith
           FlambdaKindModel.Standard_naked_int32
           (unary_int_arith_op_of_compiler op))
      in
      let d := unary_term u arg_m in
      kinds_inputs_read R dacc term arg tenv d arg_m ->
      binds_premises R X var_of good good' dacc x tenv x_m d (unary_kind u)
        (only (unknown (unary_kind u))) ->
      if_returns (DA.typing_env dacc)
        (fun te =>
           need_meet_answered
             (SimplifyPort.decl.Number_adjuncts.For_int32s
                .unboxed_prover te arg_ty)) ->
      if_returns
        (SimplifyPort.Simplify_unary_primitive
           .Unary_int_arith_naked_int32.simplify op dacc term arg arg_ty x)
        (fun r : SPR.t =>
           result_binds good good' R x_m (unary_kind u) tenv d r
           /\ does_not_reify r).

Definition int_arith_int64_binds_statement : Prop :=
  forall (R : readings) (X : expr_readings)
    (name_of : SimplifyPort.decl.Name.t -> option FlambdaTypeGrammar.name)
    (var_of : SimplifyPort.decl.Variable_.t -> FlambdaModel.variable)
    (kind_of : K.t -> flambda_kind)
    (subkind_of : K.With_subkind.t -> option (flambda_kind * param_subkind)),
    unary_binds_groups R X name_of var_of kind_of subkind_of ->
    forall (good good' : start_property) (x_m : FlambdaModel.variable)
      (op : P.unary_int_arith_op) (dacc : DA.t) (term : Named.t)
      (arg : Simple.t) (arg_ty : T.t) (x : Bound_var.t)
      (tenv : FlambdaTypingEnv.Typing_env.t)
      (arg_m : FlambdaModel.simple),
      let u :=
        (FlambdaPrimitiveModel.Unary_int_arith
           FlambdaKindModel.Standard_naked_int64
           (unary_int_arith_op_of_compiler op))
      in
      let d := unary_term u arg_m in
      kinds_inputs_read R dacc term arg tenv d arg_m ->
      binds_premises R X var_of good good' dacc x tenv x_m d (unary_kind u)
        (only (unknown (unary_kind u))) ->
      if_returns (DA.typing_env dacc)
        (fun te =>
           need_meet_answered
             (SimplifyPort.decl.Number_adjuncts.For_int64s
                .unboxed_prover te arg_ty)) ->
      if_returns
        (SimplifyPort.Simplify_unary_primitive
           .Unary_int_arith_naked_int64.simplify op dacc term arg arg_ty x)
        (fun r : SPR.t =>
           result_binds good good' R x_m (unary_kind u) tenv d r
           /\ does_not_reify r).

Definition int_arith_nativeint_binds_statement : Prop :=
  forall (R : readings) (X : expr_readings)
    (name_of : SimplifyPort.decl.Name.t -> option FlambdaTypeGrammar.name)
    (var_of : SimplifyPort.decl.Variable_.t -> FlambdaModel.variable)
    (kind_of : K.t -> flambda_kind)
    (subkind_of : K.With_subkind.t -> option (flambda_kind * param_subkind)),
    unary_binds_groups R X name_of var_of kind_of subkind_of ->
    forall (good good' : start_property) (x_m : FlambdaModel.variable)
      (op : P.unary_int_arith_op) (dacc : DA.t) (term : Named.t)
      (arg : Simple.t) (arg_ty : T.t) (x : Bound_var.t)
      (tenv : FlambdaTypingEnv.Typing_env.t)
      (arg_m : FlambdaModel.simple),
      let u :=
        (FlambdaPrimitiveModel.Unary_int_arith
           FlambdaKindModel.Standard_naked_nativeint
           (unary_int_arith_op_of_compiler op))
      in
      let d := unary_term u arg_m in
      kinds_inputs_read R dacc term arg tenv d arg_m ->
      binds_premises R X var_of good good' dacc x tenv x_m d (unary_kind u)
        (only (unknown (unary_kind u))) ->
      if_returns (DA.typing_env dacc)
        (fun te =>
           need_meet_answered
             (SimplifyPort.decl.Number_adjuncts.For_nativeints
                .unboxed_prover te arg_ty)) ->
      if_returns
        (SimplifyPort.Simplify_unary_primitive
           .Unary_int_arith_naked_nativeint.simplify op dacc term arg arg_ty x)
        (fun r : SPR.t =>
           result_binds good good' R x_m (unary_kind u) tenv d r
           /\ does_not_reify r).

Definition string_length_binds_statement : Prop :=
  forall (R : readings) (X : expr_readings)
    (name_of : SimplifyPort.decl.Name.t -> option FlambdaTypeGrammar.name)
    (var_of : SimplifyPort.decl.Variable_.t -> FlambdaModel.variable)
    (kind_of : K.t -> flambda_kind)
    (subkind_of : K.With_subkind.t -> option (flambda_kind * param_subkind)),
    unary_binds_groups R X name_of var_of kind_of subkind_of ->
    forall (good good' : start_property) (x_m : FlambdaModel.variable)
      (dacc : DA.t) (term : Named.t) (arg : Simple.t) (arg_ty : T.t)
      (x : Bound_var.t) (tenv : FlambdaTypingEnv.Typing_env.t)
      (arg_m : FlambdaModel.simple),
      let u := FlambdaPrimitiveModel.String_length in
      let d := unary_term u arg_m in
      kinds_inputs_read R dacc term arg tenv d arg_m ->
      binds_premises R X var_of good good' dacc x tenv x_m d (unary_kind u)
        (only (unknown (unary_kind u))) ->
      if_returns (DA.typing_env dacc)
        (fun te => need_meet_answered (T.meet_strings te arg_ty)) ->
      if_returns
        (SimplifyPort.Simplify_unary_primitive.simplify_string_length dacc
           term arg arg_ty x)
        (fun r : SPR.t =>
           result_binds good good' R x_m (unary_kind u) tenv d r
           /\ does_not_reify r).

Definition int_conv_tagged_binds_statement : Prop :=
  forall (R : readings) (X : expr_readings)
    (name_of : SimplifyPort.decl.Name.t -> option FlambdaTypeGrammar.name)
    (var_of : SimplifyPort.decl.Variable_.t -> FlambdaModel.variable)
    (kind_of : K.t -> flambda_kind)
    (subkind_of : K.With_subkind.t -> option (flambda_kind * param_subkind)),
    unary_binds_groups R X name_of var_of kind_of subkind_of ->
    forall (good good' : start_property) (x_m : FlambdaModel.variable)
      (dst : K.Standard_int_or_float.t)
      (dst_m : FlambdaKindModel.standard_int) (dacc : DA.t)
      (term : Named.t) (arg : Simple.t) (arg_ty : T.t) (x : Bound_var.t)
      (tenv : FlambdaTypingEnv.Typing_env.t)
      (arg_m : FlambdaModel.simple),
      standard_int_of_int_or_float dst = Some dst_m ->
      let u :=
        (FlambdaPrimitiveModel.Num_conv
           FlambdaKindModel.Standard_tagged_immediate dst_m)
      in
      let d := unary_term u arg_m in
      kinds_inputs_read R dacc term arg tenv d arg_m ->
      binds_premises R X var_of good good' dacc x tenv x_m d (unary_kind u)
        (only (unknown (unary_kind u))) ->
      kinds_differ
        (SimplifyPort.decl.Number_adjuncts.For_tagged_immediates
           .standard_int_or_float_kind)
        dst ->
      if_returns (DA.typing_env dacc)
        (fun te =>
           need_meet_answered
             (SimplifyPort.decl.Number_adjuncts.For_tagged_immediates
                .unboxed_prover te arg_ty)) ->
      if_returns
        (SimplifyPort.Simplify_unary_primitive
           .Simplify_int_conv_tagged_immediate.simplify dst dacc term arg
           arg_ty x)
        (fun r : SPR.t =>
           result_binds good good' R x_m (unary_kind u) tenv d r
           /\ does_not_reify r).

Definition int_conv_naked_imm_binds_statement : Prop :=
  forall (R : readings) (X : expr_readings)
    (name_of : SimplifyPort.decl.Name.t -> option FlambdaTypeGrammar.name)
    (var_of : SimplifyPort.decl.Variable_.t -> FlambdaModel.variable)
    (kind_of : K.t -> flambda_kind)
    (subkind_of : K.With_subkind.t -> option (flambda_kind * param_subkind)),
    unary_binds_groups R X name_of var_of kind_of subkind_of ->
    forall (good good' : start_property) (x_m : FlambdaModel.variable)
      (dst : K.Standard_int_or_float.t)
      (dst_m : FlambdaKindModel.standard_int) (dacc : DA.t)
      (term : Named.t) (arg : Simple.t) (arg_ty : T.t) (x : Bound_var.t)
      (tenv : FlambdaTypingEnv.Typing_env.t)
      (arg_m : FlambdaModel.simple),
      standard_int_of_int_or_float dst = Some dst_m ->
      let u :=
        (FlambdaPrimitiveModel.Num_conv
           FlambdaKindModel.Standard_naked_immediate dst_m)
      in
      let d := unary_term u arg_m in
      kinds_inputs_read R dacc term arg tenv d arg_m ->
      binds_premises R X var_of good good' dacc x tenv x_m d (unary_kind u)
        (only (unknown (unary_kind u))) ->
      kinds_differ
        (SimplifyPort.decl.Number_adjuncts.For_naked_immediates
           .standard_int_or_float_kind)
        dst ->
      if_returns (DA.typing_env dacc)
        (fun te =>
           need_meet_answered
             (SimplifyPort.decl.Number_adjuncts.For_naked_immediates
                .unboxed_prover te arg_ty)) ->
      if_returns
        (SimplifyPort.Simplify_unary_primitive
           .Simplify_int_conv_naked_immediate.simplify dst dacc term arg
           arg_ty x)
        (fun r : SPR.t =>
           result_binds good good' R x_m (unary_kind u) tenv d r
           /\ does_not_reify r).

Definition int_conv_int8_binds_statement : Prop :=
  forall (R : readings) (X : expr_readings)
    (name_of : SimplifyPort.decl.Name.t -> option FlambdaTypeGrammar.name)
    (var_of : SimplifyPort.decl.Variable_.t -> FlambdaModel.variable)
    (kind_of : K.t -> flambda_kind)
    (subkind_of : K.With_subkind.t -> option (flambda_kind * param_subkind)),
    unary_binds_groups R X name_of var_of kind_of subkind_of ->
    forall (good good' : start_property) (x_m : FlambdaModel.variable)
      (dst : K.Standard_int_or_float.t)
      (dst_m : FlambdaKindModel.standard_int) (dacc : DA.t)
      (term : Named.t) (arg : Simple.t) (arg_ty : T.t) (x : Bound_var.t)
      (tenv : FlambdaTypingEnv.Typing_env.t)
      (arg_m : FlambdaModel.simple),
      standard_int_of_int_or_float dst = Some dst_m ->
      let u :=
        (FlambdaPrimitiveModel.Num_conv
           FlambdaKindModel.Standard_naked_int8 dst_m)
      in
      let d := unary_term u arg_m in
      kinds_inputs_read R dacc term arg tenv d arg_m ->
      binds_premises R X var_of good good' dacc x tenv x_m d (unary_kind u)
        (only (unknown (unary_kind u))) ->
      kinds_differ
        (SimplifyPort.decl.Number_adjuncts.For_int8s
           .standard_int_or_float_kind)
        dst ->
      if_returns (DA.typing_env dacc)
        (fun te =>
           need_meet_answered
             (SimplifyPort.decl.Number_adjuncts.For_int8s
                .unboxed_prover te arg_ty)) ->
      if_returns
        (SimplifyPort.Simplify_unary_primitive
           .Simplify_int_conv_naked_int8.simplify dst dacc term arg
           arg_ty x)
        (fun r : SPR.t =>
           result_binds good good' R x_m (unary_kind u) tenv d r
           /\ does_not_reify r).

Definition int_conv_int16_binds_statement : Prop :=
  forall (R : readings) (X : expr_readings)
    (name_of : SimplifyPort.decl.Name.t -> option FlambdaTypeGrammar.name)
    (var_of : SimplifyPort.decl.Variable_.t -> FlambdaModel.variable)
    (kind_of : K.t -> flambda_kind)
    (subkind_of : K.With_subkind.t -> option (flambda_kind * param_subkind)),
    unary_binds_groups R X name_of var_of kind_of subkind_of ->
    forall (good good' : start_property) (x_m : FlambdaModel.variable)
      (dst : K.Standard_int_or_float.t)
      (dst_m : FlambdaKindModel.standard_int) (dacc : DA.t)
      (term : Named.t) (arg : Simple.t) (arg_ty : T.t) (x : Bound_var.t)
      (tenv : FlambdaTypingEnv.Typing_env.t)
      (arg_m : FlambdaModel.simple),
      standard_int_of_int_or_float dst = Some dst_m ->
      let u :=
        (FlambdaPrimitiveModel.Num_conv
           FlambdaKindModel.Standard_naked_int16 dst_m)
      in
      let d := unary_term u arg_m in
      kinds_inputs_read R dacc term arg tenv d arg_m ->
      binds_premises R X var_of good good' dacc x tenv x_m d (unary_kind u)
        (only (unknown (unary_kind u))) ->
      kinds_differ
        (SimplifyPort.decl.Number_adjuncts.For_int16s
           .standard_int_or_float_kind)
        dst ->
      if_returns (DA.typing_env dacc)
        (fun te =>
           need_meet_answered
             (SimplifyPort.decl.Number_adjuncts.For_int16s
                .unboxed_prover te arg_ty)) ->
      if_returns
        (SimplifyPort.Simplify_unary_primitive
           .Simplify_int_conv_naked_int16.simplify dst dacc term arg
           arg_ty x)
        (fun r : SPR.t =>
           result_binds good good' R x_m (unary_kind u) tenv d r
           /\ does_not_reify r).

Definition int_conv_int32_binds_statement : Prop :=
  forall (R : readings) (X : expr_readings)
    (name_of : SimplifyPort.decl.Name.t -> option FlambdaTypeGrammar.name)
    (var_of : SimplifyPort.decl.Variable_.t -> FlambdaModel.variable)
    (kind_of : K.t -> flambda_kind)
    (subkind_of : K.With_subkind.t -> option (flambda_kind * param_subkind)),
    unary_binds_groups R X name_of var_of kind_of subkind_of ->
    forall (good good' : start_property) (x_m : FlambdaModel.variable)
      (dst : K.Standard_int_or_float.t)
      (dst_m : FlambdaKindModel.standard_int) (dacc : DA.t)
      (term : Named.t) (arg : Simple.t) (arg_ty : T.t) (x : Bound_var.t)
      (tenv : FlambdaTypingEnv.Typing_env.t)
      (arg_m : FlambdaModel.simple),
      standard_int_of_int_or_float dst = Some dst_m ->
      let u :=
        (FlambdaPrimitiveModel.Num_conv
           FlambdaKindModel.Standard_naked_int32 dst_m)
      in
      let d := unary_term u arg_m in
      kinds_inputs_read R dacc term arg tenv d arg_m ->
      binds_premises R X var_of good good' dacc x tenv x_m d (unary_kind u)
        (only (unknown (unary_kind u))) ->
      kinds_differ
        (SimplifyPort.decl.Number_adjuncts.For_int32s
           .standard_int_or_float_kind)
        dst ->
      if_returns (DA.typing_env dacc)
        (fun te =>
           need_meet_answered
             (SimplifyPort.decl.Number_adjuncts.For_int32s
                .unboxed_prover te arg_ty)) ->
      if_returns
        (SimplifyPort.Simplify_unary_primitive
           .Simplify_int_conv_naked_int32.simplify dst dacc term arg
           arg_ty x)
        (fun r : SPR.t =>
           result_binds good good' R x_m (unary_kind u) tenv d r
           /\ does_not_reify r).

Definition int_conv_int64_binds_statement : Prop :=
  forall (R : readings) (X : expr_readings)
    (name_of : SimplifyPort.decl.Name.t -> option FlambdaTypeGrammar.name)
    (var_of : SimplifyPort.decl.Variable_.t -> FlambdaModel.variable)
    (kind_of : K.t -> flambda_kind)
    (subkind_of : K.With_subkind.t -> option (flambda_kind * param_subkind)),
    unary_binds_groups R X name_of var_of kind_of subkind_of ->
    forall (good good' : start_property) (x_m : FlambdaModel.variable)
      (dst : K.Standard_int_or_float.t)
      (dst_m : FlambdaKindModel.standard_int) (dacc : DA.t)
      (term : Named.t) (arg : Simple.t) (arg_ty : T.t) (x : Bound_var.t)
      (tenv : FlambdaTypingEnv.Typing_env.t)
      (arg_m : FlambdaModel.simple),
      standard_int_of_int_or_float dst = Some dst_m ->
      let u :=
        (FlambdaPrimitiveModel.Num_conv
           FlambdaKindModel.Standard_naked_int64 dst_m)
      in
      let d := unary_term u arg_m in
      kinds_inputs_read R dacc term arg tenv d arg_m ->
      binds_premises R X var_of good good' dacc x tenv x_m d (unary_kind u)
        (only (unknown (unary_kind u))) ->
      kinds_differ
        (SimplifyPort.decl.Number_adjuncts.For_int64s
           .standard_int_or_float_kind)
        dst ->
      if_returns (DA.typing_env dacc)
        (fun te =>
           need_meet_answered
             (SimplifyPort.decl.Number_adjuncts.For_int64s
                .unboxed_prover te arg_ty)) ->
      if_returns
        (SimplifyPort.Simplify_unary_primitive
           .Simplify_int_conv_naked_int64.simplify dst dacc term arg
           arg_ty x)
        (fun r : SPR.t =>
           result_binds good good' R x_m (unary_kind u) tenv d r
           /\ does_not_reify r).

Definition int_conv_nativeint_binds_statement : Prop :=
  forall (R : readings) (X : expr_readings)
    (name_of : SimplifyPort.decl.Name.t -> option FlambdaTypeGrammar.name)
    (var_of : SimplifyPort.decl.Variable_.t -> FlambdaModel.variable)
    (kind_of : K.t -> flambda_kind)
    (subkind_of : K.With_subkind.t -> option (flambda_kind * param_subkind)),
    unary_binds_groups R X name_of var_of kind_of subkind_of ->
    forall (good good' : start_property) (x_m : FlambdaModel.variable)
      (dst : K.Standard_int_or_float.t)
      (dst_m : FlambdaKindModel.standard_int) (dacc : DA.t)
      (term : Named.t) (arg : Simple.t) (arg_ty : T.t) (x : Bound_var.t)
      (tenv : FlambdaTypingEnv.Typing_env.t)
      (arg_m : FlambdaModel.simple),
      standard_int_of_int_or_float dst = Some dst_m ->
      let u :=
        (FlambdaPrimitiveModel.Num_conv
           FlambdaKindModel.Standard_naked_nativeint dst_m)
      in
      let d := unary_term u arg_m in
      kinds_inputs_read R dacc term arg tenv d arg_m ->
      binds_premises R X var_of good good' dacc x tenv x_m d (unary_kind u)
        (only (unknown (unary_kind u))) ->
      kinds_differ
        (SimplifyPort.decl.Number_adjuncts.For_nativeints
           .standard_int_or_float_kind)
        dst ->
      if_returns (DA.typing_env dacc)
        (fun te =>
           need_meet_answered
             (SimplifyPort.decl.Number_adjuncts.For_nativeints
                .unboxed_prover te arg_ty)) ->
      if_returns
        (SimplifyPort.Simplify_unary_primitive
           .Simplify_int_conv_naked_nativeint.simplify dst dacc term arg
           arg_ty x)
        (fun r : SPR.t =>
           result_binds good good' R x_m (unary_kind u) tenv d r
           /\ does_not_reify r).

Definition reinterp_tagged_int64_binds_statement : Prop :=
  forall (R : readings) (X : expr_readings)
    (name_of : SimplifyPort.decl.Name.t -> option FlambdaTypeGrammar.name)
    (var_of : SimplifyPort.decl.Variable_.t -> FlambdaModel.variable)
    (kind_of : K.t -> flambda_kind)
    (subkind_of : K.With_subkind.t -> option (flambda_kind * param_subkind)),
    unary_binds_groups R X name_of var_of kind_of subkind_of ->
    forall (good good' : start_property) (x_m : FlambdaModel.variable)
      (dacc : DA.t) (term : Named.t) (arg : Simple.t) (arg_ty : T.t)
      (x : Bound_var.t) (tenv : FlambdaTypingEnv.Typing_env.t)
      (arg_m : FlambdaModel.simple),
      let u :=
        (FlambdaPrimitiveModel.Reinterpret_64_bit_word
           FlambdaPrimitiveModel.Tagged_int63_as_unboxed_int64)
      in
      let d := unary_term u arg_m in
      kinds_inputs_read R dacc term arg tenv d arg_m ->
      binds_premises R X var_of good good' dacc x tenv x_m d (unary_kind u)
        (only (unknown (unary_kind u))) ->
      if_returns (DA.denv dacc)
        (fun denv =>
           if_returns (DE.typing_env denv)
             (fun te =>
                need_meet_answered
                  (T.meet_equals_tagged_immediates te arg_ty))) ->
      if_returns
        (SimplifyPort.Simplify_unary_primitive
           .Simplify_reinterpret_tagged_int63_as_unboxed_int64.simplify dacc
           term arg arg_ty x)
        (fun r : SPR.t =>
           result_binds good good' R x_m (unary_kind u) tenv d r
           /\ does_not_reify r).

(* ======================================================================== *)
(* Three primitives of SimplifyUnaryPrimitivesSpec.v                        *)
(* ======================================================================== *)

(* THE TYPE OF THE ARGUMENT. Where the twin has [argument_type] these
   have [argument_typed] (FlambdaModelPrimitiveRunsSpec.v): the type
   that Simplify has for the argument where it simplifies the
   primitive, which may be the type of a [Simple] of which the argument
   is the canonical element. A premise on the kind of that type is
   shown: the type that Simplify gives the variable fits the
   environment only at that kind. *)

(* [Tag_immediate]: the variable gets the type of the tagged immediates
   whose number has the type of the argument. The flag is true: the
   statement concludes [result_binds] only. *)
Definition simplify_tag_immediate_binds_statement : Prop :=
  forall (R : readings) (X : expr_readings)
    (name_of : SimplifyPort.decl.Name.t -> option FlambdaTypeGrammar.name)
    (var_of : SimplifyPort.decl.Variable_.t -> FlambdaModel.variable)
    (kind_of : K.t -> flambda_kind)
    (subkind_of : K.With_subkind.t -> option (flambda_kind * param_subkind)),
    unary_binds_groups R X name_of var_of kind_of subkind_of ->
    forall (good good' : start_property) (x_m : FlambdaModel.variable)
      (dacc : DA.t) (term : Named.t) (arg : Simple.t) (arg_ty : T.t)
      (x : Bound_var.t) (tenv : FlambdaTypingEnv.Typing_env.t)
      (arg_m : FlambdaModel.simple) (ty_m : flambda_type),
      let u := FlambdaPrimitiveModel.Tag_immediate in
      let d := unary_term u arg_m in
      unary_inputs_read R dacc term arg arg_ty tenv d arg_m ty_m ->
      argument_typed tenv arg_m ty_m ->
      FlambdaTypeGrammar.kind ty_m = Naked_number Kind_naked_immediate ->
      binds_premises R X var_of good good' dacc x tenv x_m d (unary_kind u)
        (only (tag_immediate ty_m)) ->
      if_returns
        (SimplifyPort.Simplify_unary_primitive.simplify_tag_immediate dacc
           term arg arg_ty x)
        (fun r : SPR.t =>
           result_binds good good' R x_m (unary_kind u) tenv d r).

(* The types of the boxed numbers of the kind [k] whose contents have
   the type [ty_m], at any allocation mode. *)
Definition boxed_types (k : boxable_number) (ty_m : flambda_type)
    : flambda_type -> Prop :=
  fun ty_m' =>
    exists alloc_mode_m : FlambdaTypeGrammar.Alloc_mode.t,
      ty_m' = box_number k ty_m alloc_mode_m.

(* [Box_number] of the kind [kind], with any allocation mode. The flag
   is true: the statement concludes [result_binds] only. *)
Definition simplify_box_number_binds_statement : Prop :=
  forall (R : readings) (X : expr_readings)
    (name_of : SimplifyPort.decl.Name.t -> option FlambdaTypeGrammar.name)
    (var_of : SimplifyPort.decl.Variable_.t -> FlambdaModel.variable)
    (kind_of : K.t -> flambda_kind)
    (subkind_of : K.With_subkind.t -> option (flambda_kind * param_subkind)),
    unary_binds_groups R X name_of var_of kind_of subkind_of ->
    forall (good good' : start_property) (x_m : FlambdaModel.variable)
      (kind : K.Boxable_number.t)
      (alloc_mode : SimplifyPort.decl.Alloc_mode.For_allocations.t)
      (dacc : DA.t) (term : Named.t) (arg : Simple.t) (arg_ty : T.t)
      (x : Bound_var.t) (tenv : FlambdaTypingEnv.Typing_env.t)
      (arg_m : FlambdaModel.simple) (ty_m : flambda_type),
      let u := FlambdaPrimitiveModel.Box_number (boxable_of_compiler kind) in
      let d := unary_term u arg_m in
      unary_inputs_read R dacc term arg arg_ty tenv d arg_m ty_m ->
      argument_typed tenv arg_m ty_m ->
      FlambdaTypeGrammar.kind ty_m
      = unboxed_kind (boxable_of_compiler kind) ->
      binds_premises R X var_of good good' dacc x tenv x_m d (unary_kind u)
        (boxed_types (boxable_of_compiler kind) ty_m) ->
      if_returns
        (SimplifyPort.Simplify_unary_primitive.simplify_box_number kind
           alloc_mode dacc term arg arg_ty x)
        (fun r : SPR.t =>
           result_binds good good' R x_m (unary_kind u) tenv d r).

(* The types that [Is_int] without [variant_only] may give the
   variable: the unknown type of the naked immediates, or the alias
   type of 0 or of 1. *)
Definition is_int_types : flambda_type -> Prop :=
  fun ty_m' =>
    ty_m' = unknown (Naked_number Kind_naked_immediate)
    \/ ty_m' = this_naked_immediate 0%Z
    \/ ty_m' = this_naked_immediate 1%Z.

(* [Is_int] WITHOUT [variant_only], whatever the prover answers. With
   it, the case is relational and NOT COVERED, shown only in the
   conclusion of [simplify_is_int_cases]. The flag is false. *)
Definition simplify_is_int_binds_statement : Prop :=
  forall (R : readings) (X : expr_readings)
    (name_of : SimplifyPort.decl.Name.t -> option FlambdaTypeGrammar.name)
    (var_of : SimplifyPort.decl.Variable_.t -> FlambdaModel.variable)
    (kind_of : K.t -> flambda_kind)
    (subkind_of : K.With_subkind.t -> option (flambda_kind * param_subkind)),
    unary_binds_groups R X name_of var_of kind_of subkind_of ->
    accumulator R -> unary_provers R ->
    forall (good good' : start_property) (x_m : FlambdaModel.variable)
      (dacc : DA.t) (term : Named.t) (arg : Simple.t) (arg_ty : T.t)
      (x : Bound_var.t) (tenv : FlambdaTypingEnv.Typing_env.t)
      (arg_m : FlambdaModel.simple) (ty_m : flambda_type),
      let u := FlambdaPrimitiveModel.Is_int false in
      let d := unary_term u arg_m in
      unary_inputs_read R dacc term arg arg_ty tenv d arg_m ty_m ->
      argument_typed tenv arg_m ty_m ->
      FlambdaProversSpec.well_formed_input tenv ty_m ->
      binds_premises R X var_of good good' dacc x tenv x_m d (unary_kind u)
        is_int_types ->
      if_returns
        (SimplifyPort.Simplify_unary_primitive.simplify_is_int false dacc
           term arg arg_ty x)
        (fun r : SPR.t =>
           result_binds good good' R x_m (unary_kind u) tenv d r
           /\ does_not_reify r).

(* ======================================================================== *)
(* Every answer of the prover                                               *)
(* ======================================================================== *)

(* THE STATEMENTS WITH A DISJUNCTION: of each function of
   SimplifyUnaryKindsSpec.v that has one, with no premise on the
   prover, the twin of its statement [..._correct]: the first part is
   [result_binds] and [does_not_reify]; the NOT COVERED parts are
   those of the twin, unchanged ([computed_type_not_read],
   [invalid_not_shown], [argument_not_shown]): of them NOTHING IS SAID
   of the [Let]. These do not say when the first part holds: the
   statements [..._binds] above do. *)

Definition unary_int_arith_cases_statement : Prop :=
  forall (R : readings) (X : expr_readings)
    (name_of : SimplifyPort.decl.Name.t -> option FlambdaTypeGrammar.name)
    (var_of : SimplifyPort.decl.Variable_.t -> FlambdaModel.variable)
    (kind_of : K.t -> flambda_kind)
    (subkind_of : K.With_subkind.t -> option (flambda_kind * param_subkind)),
    unary_binds_groups R X name_of var_of kind_of subkind_of ->
    forall (good good' : start_property) (x_m : FlambdaModel.variable)
      (Num_t Num_Set_t : Type) (is_empty : Num_Set_t -> M bool)
      (map : (Num_t -> M Num_t) -> Num_Set_t -> M Num_Set_t)
      (swap_byte_endianness not_ : Num_t -> M Num_t)
      (kind : K.Standard_int_or_float.t)
      (prover : T.Typing_env.t -> T.t -> M (T.meet_shortcut Num_Set_t))
      (these : Num_Set_t -> M T.t) (kind_m : FlambdaKindModel.standard_int)
      (op : P.unary_int_arith_op) (dacc : DA.t) (term : Named.t)
      (arg : Simple.t) (arg_ty : T.t) (x : Bound_var.t)
      (tenv : FlambdaTypingEnv.Typing_env.t)
      (arg_m : FlambdaModel.simple),
      standard_int_of_int_or_float kind = Some kind_m ->
      let u :=
        (FlambdaPrimitiveModel.Unary_int_arith kind_m
           (unary_int_arith_op_of_compiler op))
      in
      let d := unary_term u arg_m in
      kinds_inputs_read R dacc term arg tenv d arg_m ->
      binds_premises R X var_of good good' dacc x tenv x_m d (unary_kind u)
        (only (unknown (unary_kind u))) ->
      if_returns
        (SimplifyPort.Simplify_unary_primitive.Unary_int_arith.simplify
           is_empty map swap_byte_endianness not_ kind prover these op dacc
           term arg arg_ty x)
        (fun r : SPR.t =>
           (result_binds good good' R x_m (unary_kind u) tenv d r
            /\ does_not_reify r)
           \/ computed_type_not_read term r
           \/ invalid_not_shown r).

Definition int_arith_tagged_cases_statement : Prop :=
  forall (R : readings) (X : expr_readings)
    (name_of : SimplifyPort.decl.Name.t -> option FlambdaTypeGrammar.name)
    (var_of : SimplifyPort.decl.Variable_.t -> FlambdaModel.variable)
    (kind_of : K.t -> flambda_kind)
    (subkind_of : K.With_subkind.t -> option (flambda_kind * param_subkind)),
    unary_binds_groups R X name_of var_of kind_of subkind_of ->
    forall (good good' : start_property) (x_m : FlambdaModel.variable)
      (op : P.unary_int_arith_op) (dacc : DA.t) (term : Named.t)
      (arg : Simple.t) (arg_ty : T.t) (x : Bound_var.t)
      (tenv : FlambdaTypingEnv.Typing_env.t)
      (arg_m : FlambdaModel.simple),
      let u :=
        (FlambdaPrimitiveModel.Unary_int_arith
           FlambdaKindModel.Standard_tagged_immediate
           (unary_int_arith_op_of_compiler op))
      in
      let d := unary_term u arg_m in
      kinds_inputs_read R dacc term arg tenv d arg_m ->
      binds_premises R X var_of good good' dacc x tenv x_m d (unary_kind u)
        (only (unknown (unary_kind u))) ->
      if_returns
        (SimplifyPort.Simplify_unary_primitive
           .Unary_int_arith_tagged_immediate.simplify op dacc term arg arg_ty x)
        (fun r : SPR.t =>
           (result_binds good good' R x_m (unary_kind u) tenv d r
            /\ does_not_reify r)
           \/ computed_type_not_read term r
           \/ invalid_not_shown r).

Definition int_arith_naked_imm_cases_statement : Prop :=
  forall (R : readings) (X : expr_readings)
    (name_of : SimplifyPort.decl.Name.t -> option FlambdaTypeGrammar.name)
    (var_of : SimplifyPort.decl.Variable_.t -> FlambdaModel.variable)
    (kind_of : K.t -> flambda_kind)
    (subkind_of : K.With_subkind.t -> option (flambda_kind * param_subkind)),
    unary_binds_groups R X name_of var_of kind_of subkind_of ->
    forall (good good' : start_property) (x_m : FlambdaModel.variable)
      (op : P.unary_int_arith_op) (dacc : DA.t) (term : Named.t)
      (arg : Simple.t) (arg_ty : T.t) (x : Bound_var.t)
      (tenv : FlambdaTypingEnv.Typing_env.t)
      (arg_m : FlambdaModel.simple),
      let u :=
        (FlambdaPrimitiveModel.Unary_int_arith
           FlambdaKindModel.Standard_naked_immediate
           (unary_int_arith_op_of_compiler op))
      in
      let d := unary_term u arg_m in
      kinds_inputs_read R dacc term arg tenv d arg_m ->
      binds_premises R X var_of good good' dacc x tenv x_m d (unary_kind u)
        (only (unknown (unary_kind u))) ->
      if_returns
        (SimplifyPort.Simplify_unary_primitive
           .Unary_int_arith_naked_immediate.simplify op dacc term arg arg_ty x)
        (fun r : SPR.t =>
           (result_binds good good' R x_m (unary_kind u) tenv d r
            /\ does_not_reify r)
           \/ computed_type_not_read term r
           \/ invalid_not_shown r).

Definition int_arith_int8_cases_statement : Prop :=
  forall (R : readings) (X : expr_readings)
    (name_of : SimplifyPort.decl.Name.t -> option FlambdaTypeGrammar.name)
    (var_of : SimplifyPort.decl.Variable_.t -> FlambdaModel.variable)
    (kind_of : K.t -> flambda_kind)
    (subkind_of : K.With_subkind.t -> option (flambda_kind * param_subkind)),
    unary_binds_groups R X name_of var_of kind_of subkind_of ->
    forall (good good' : start_property) (x_m : FlambdaModel.variable)
      (op : P.unary_int_arith_op) (dacc : DA.t) (term : Named.t)
      (arg : Simple.t) (arg_ty : T.t) (x : Bound_var.t)
      (tenv : FlambdaTypingEnv.Typing_env.t)
      (arg_m : FlambdaModel.simple),
      let u :=
        (FlambdaPrimitiveModel.Unary_int_arith
           FlambdaKindModel.Standard_naked_int8
           (unary_int_arith_op_of_compiler op))
      in
      let d := unary_term u arg_m in
      kinds_inputs_read R dacc term arg tenv d arg_m ->
      binds_premises R X var_of good good' dacc x tenv x_m d (unary_kind u)
        (only (unknown (unary_kind u))) ->
      if_returns
        (SimplifyPort.Simplify_unary_primitive
           .Unary_int_arith_naked_int8.simplify op dacc term arg arg_ty x)
        (fun r : SPR.t =>
           (result_binds good good' R x_m (unary_kind u) tenv d r
            /\ does_not_reify r)
           \/ computed_type_not_read term r
           \/ invalid_not_shown r).

Definition int_arith_int16_cases_statement : Prop :=
  forall (R : readings) (X : expr_readings)
    (name_of : SimplifyPort.decl.Name.t -> option FlambdaTypeGrammar.name)
    (var_of : SimplifyPort.decl.Variable_.t -> FlambdaModel.variable)
    (kind_of : K.t -> flambda_kind)
    (subkind_of : K.With_subkind.t -> option (flambda_kind * param_subkind)),
    unary_binds_groups R X name_of var_of kind_of subkind_of ->
    forall (good good' : start_property) (x_m : FlambdaModel.variable)
      (op : P.unary_int_arith_op) (dacc : DA.t) (term : Named.t)
      (arg : Simple.t) (arg_ty : T.t) (x : Bound_var.t)
      (tenv : FlambdaTypingEnv.Typing_env.t)
      (arg_m : FlambdaModel.simple),
      let u :=
        (FlambdaPrimitiveModel.Unary_int_arith
           FlambdaKindModel.Standard_naked_int16
           (unary_int_arith_op_of_compiler op))
      in
      let d := unary_term u arg_m in
      kinds_inputs_read R dacc term arg tenv d arg_m ->
      binds_premises R X var_of good good' dacc x tenv x_m d (unary_kind u)
        (only (unknown (unary_kind u))) ->
      if_returns
        (SimplifyPort.Simplify_unary_primitive
           .Unary_int_arith_naked_int16.simplify op dacc term arg arg_ty x)
        (fun r : SPR.t =>
           (result_binds good good' R x_m (unary_kind u) tenv d r
            /\ does_not_reify r)
           \/ computed_type_not_read term r
           \/ invalid_not_shown r).

Definition int_arith_int32_cases_statement : Prop :=
  forall (R : readings) (X : expr_readings)
    (name_of : SimplifyPort.decl.Name.t -> option FlambdaTypeGrammar.name)
    (var_of : SimplifyPort.decl.Variable_.t -> FlambdaModel.variable)
    (kind_of : K.t -> flambda_kind)
    (subkind_of : K.With_subkind.t -> option (flambda_kind * param_subkind)),
    unary_binds_groups R X name_of var_of kind_of subkind_of ->
    forall (good good' : start_property) (x_m : FlambdaModel.variable)
      (op : P.unary_int_arith_op) (dacc : DA.t) (term : Named.t)
      (arg : Simple.t) (arg_ty : T.t) (x : Bound_var.t)
      (tenv : FlambdaTypingEnv.Typing_env.t)
      (arg_m : FlambdaModel.simple),
      let u :=
        (FlambdaPrimitiveModel.Unary_int_arith
           FlambdaKindModel.Standard_naked_int32
           (unary_int_arith_op_of_compiler op))
      in
      let d := unary_term u arg_m in
      kinds_inputs_read R dacc term arg tenv d arg_m ->
      binds_premises R X var_of good good' dacc x tenv x_m d (unary_kind u)
        (only (unknown (unary_kind u))) ->
      if_returns
        (SimplifyPort.Simplify_unary_primitive
           .Unary_int_arith_naked_int32.simplify op dacc term arg arg_ty x)
        (fun r : SPR.t =>
           (result_binds good good' R x_m (unary_kind u) tenv d r
            /\ does_not_reify r)
           \/ computed_type_not_read term r
           \/ invalid_not_shown r).

Definition int_arith_int64_cases_statement : Prop :=
  forall (R : readings) (X : expr_readings)
    (name_of : SimplifyPort.decl.Name.t -> option FlambdaTypeGrammar.name)
    (var_of : SimplifyPort.decl.Variable_.t -> FlambdaModel.variable)
    (kind_of : K.t -> flambda_kind)
    (subkind_of : K.With_subkind.t -> option (flambda_kind * param_subkind)),
    unary_binds_groups R X name_of var_of kind_of subkind_of ->
    forall (good good' : start_property) (x_m : FlambdaModel.variable)
      (op : P.unary_int_arith_op) (dacc : DA.t) (term : Named.t)
      (arg : Simple.t) (arg_ty : T.t) (x : Bound_var.t)
      (tenv : FlambdaTypingEnv.Typing_env.t)
      (arg_m : FlambdaModel.simple),
      let u :=
        (FlambdaPrimitiveModel.Unary_int_arith
           FlambdaKindModel.Standard_naked_int64
           (unary_int_arith_op_of_compiler op))
      in
      let d := unary_term u arg_m in
      kinds_inputs_read R dacc term arg tenv d arg_m ->
      binds_premises R X var_of good good' dacc x tenv x_m d (unary_kind u)
        (only (unknown (unary_kind u))) ->
      if_returns
        (SimplifyPort.Simplify_unary_primitive
           .Unary_int_arith_naked_int64.simplify op dacc term arg arg_ty x)
        (fun r : SPR.t =>
           (result_binds good good' R x_m (unary_kind u) tenv d r
            /\ does_not_reify r)
           \/ computed_type_not_read term r
           \/ invalid_not_shown r).

Definition int_arith_nativeint_cases_statement : Prop :=
  forall (R : readings) (X : expr_readings)
    (name_of : SimplifyPort.decl.Name.t -> option FlambdaTypeGrammar.name)
    (var_of : SimplifyPort.decl.Variable_.t -> FlambdaModel.variable)
    (kind_of : K.t -> flambda_kind)
    (subkind_of : K.With_subkind.t -> option (flambda_kind * param_subkind)),
    unary_binds_groups R X name_of var_of kind_of subkind_of ->
    forall (good good' : start_property) (x_m : FlambdaModel.variable)
      (op : P.unary_int_arith_op) (dacc : DA.t) (term : Named.t)
      (arg : Simple.t) (arg_ty : T.t) (x : Bound_var.t)
      (tenv : FlambdaTypingEnv.Typing_env.t)
      (arg_m : FlambdaModel.simple),
      let u :=
        (FlambdaPrimitiveModel.Unary_int_arith
           FlambdaKindModel.Standard_naked_nativeint
           (unary_int_arith_op_of_compiler op))
      in
      let d := unary_term u arg_m in
      kinds_inputs_read R dacc term arg tenv d arg_m ->
      binds_premises R X var_of good good' dacc x tenv x_m d (unary_kind u)
        (only (unknown (unary_kind u))) ->
      if_returns
        (SimplifyPort.Simplify_unary_primitive
           .Unary_int_arith_naked_nativeint.simplify op dacc term arg arg_ty x)
        (fun r : SPR.t =>
           (result_binds good good' R x_m (unary_kind u) tenv d r
            /\ does_not_reify r)
           \/ computed_type_not_read term r
           \/ invalid_not_shown r).

Definition string_length_cases_statement : Prop :=
  forall (R : readings) (X : expr_readings)
    (name_of : SimplifyPort.decl.Name.t -> option FlambdaTypeGrammar.name)
    (var_of : SimplifyPort.decl.Variable_.t -> FlambdaModel.variable)
    (kind_of : K.t -> flambda_kind)
    (subkind_of : K.With_subkind.t -> option (flambda_kind * param_subkind)),
    unary_binds_groups R X name_of var_of kind_of subkind_of ->
    forall (good good' : start_property) (x_m : FlambdaModel.variable)
      (dacc : DA.t) (term : Named.t) (arg : Simple.t) (arg_ty : T.t)
      (x : Bound_var.t) (tenv : FlambdaTypingEnv.Typing_env.t)
      (arg_m : FlambdaModel.simple),
      let u := FlambdaPrimitiveModel.String_length in
      let d := unary_term u arg_m in
      kinds_inputs_read R dacc term arg tenv d arg_m ->
      binds_premises R X var_of good good' dacc x tenv x_m d (unary_kind u)
        (only (unknown (unary_kind u))) ->
      if_returns
        (SimplifyPort.Simplify_unary_primitive.simplify_string_length dacc
           term arg arg_ty x)
        (fun r : SPR.t =>
           (result_binds good good' R x_m (unary_kind u) tenv d r
            /\ does_not_reify r)
           \/ computed_type_not_read term r
           \/ invalid_not_shown r).

Definition int_conv_tagged_cases_statement : Prop :=
  forall (R : readings) (X : expr_readings)
    (name_of : SimplifyPort.decl.Name.t -> option FlambdaTypeGrammar.name)
    (var_of : SimplifyPort.decl.Variable_.t -> FlambdaModel.variable)
    (kind_of : K.t -> flambda_kind)
    (subkind_of : K.With_subkind.t -> option (flambda_kind * param_subkind)),
    unary_binds_groups R X name_of var_of kind_of subkind_of ->
    forall (good good' : start_property) (x_m : FlambdaModel.variable)
      (dst : K.Standard_int_or_float.t)
      (dst_m : FlambdaKindModel.standard_int) (dacc : DA.t)
      (term : Named.t) (arg : Simple.t) (arg_ty : T.t) (x : Bound_var.t)
      (tenv : FlambdaTypingEnv.Typing_env.t)
      (arg_m : FlambdaModel.simple),
      standard_int_of_int_or_float dst = Some dst_m ->
      let u :=
        (FlambdaPrimitiveModel.Num_conv
           FlambdaKindModel.Standard_tagged_immediate dst_m)
      in
      let d := unary_term u arg_m in
      kinds_inputs_read R dacc term arg tenv d arg_m ->
      binds_premises R X var_of good good' dacc x tenv x_m d (unary_kind u)
        (only (unknown (unary_kind u))) ->
      if_returns
        (SimplifyPort.Simplify_unary_primitive
           .Simplify_int_conv_tagged_immediate.simplify dst dacc term arg
           arg_ty x)
        (fun r : SPR.t =>
           (result_binds good good' R x_m (unary_kind u) tenv d r
            /\ does_not_reify r)
           \/ argument_not_shown arg r
           \/ computed_type_not_read term r
           \/ invalid_not_shown r).

Definition int_conv_naked_imm_cases_statement : Prop :=
  forall (R : readings) (X : expr_readings)
    (name_of : SimplifyPort.decl.Name.t -> option FlambdaTypeGrammar.name)
    (var_of : SimplifyPort.decl.Variable_.t -> FlambdaModel.variable)
    (kind_of : K.t -> flambda_kind)
    (subkind_of : K.With_subkind.t -> option (flambda_kind * param_subkind)),
    unary_binds_groups R X name_of var_of kind_of subkind_of ->
    forall (good good' : start_property) (x_m : FlambdaModel.variable)
      (dst : K.Standard_int_or_float.t)
      (dst_m : FlambdaKindModel.standard_int) (dacc : DA.t)
      (term : Named.t) (arg : Simple.t) (arg_ty : T.t) (x : Bound_var.t)
      (tenv : FlambdaTypingEnv.Typing_env.t)
      (arg_m : FlambdaModel.simple),
      standard_int_of_int_or_float dst = Some dst_m ->
      let u :=
        (FlambdaPrimitiveModel.Num_conv
           FlambdaKindModel.Standard_naked_immediate dst_m)
      in
      let d := unary_term u arg_m in
      kinds_inputs_read R dacc term arg tenv d arg_m ->
      binds_premises R X var_of good good' dacc x tenv x_m d (unary_kind u)
        (only (unknown (unary_kind u))) ->
      if_returns
        (SimplifyPort.Simplify_unary_primitive
           .Simplify_int_conv_naked_immediate.simplify dst dacc term arg
           arg_ty x)
        (fun r : SPR.t =>
           (result_binds good good' R x_m (unary_kind u) tenv d r
            /\ does_not_reify r)
           \/ argument_not_shown arg r
           \/ computed_type_not_read term r
           \/ invalid_not_shown r).

Definition int_conv_int8_cases_statement : Prop :=
  forall (R : readings) (X : expr_readings)
    (name_of : SimplifyPort.decl.Name.t -> option FlambdaTypeGrammar.name)
    (var_of : SimplifyPort.decl.Variable_.t -> FlambdaModel.variable)
    (kind_of : K.t -> flambda_kind)
    (subkind_of : K.With_subkind.t -> option (flambda_kind * param_subkind)),
    unary_binds_groups R X name_of var_of kind_of subkind_of ->
    forall (good good' : start_property) (x_m : FlambdaModel.variable)
      (dst : K.Standard_int_or_float.t)
      (dst_m : FlambdaKindModel.standard_int) (dacc : DA.t)
      (term : Named.t) (arg : Simple.t) (arg_ty : T.t) (x : Bound_var.t)
      (tenv : FlambdaTypingEnv.Typing_env.t)
      (arg_m : FlambdaModel.simple),
      standard_int_of_int_or_float dst = Some dst_m ->
      let u :=
        (FlambdaPrimitiveModel.Num_conv
           FlambdaKindModel.Standard_naked_int8 dst_m)
      in
      let d := unary_term u arg_m in
      kinds_inputs_read R dacc term arg tenv d arg_m ->
      binds_premises R X var_of good good' dacc x tenv x_m d (unary_kind u)
        (only (unknown (unary_kind u))) ->
      if_returns
        (SimplifyPort.Simplify_unary_primitive
           .Simplify_int_conv_naked_int8.simplify dst dacc term arg
           arg_ty x)
        (fun r : SPR.t =>
           (result_binds good good' R x_m (unary_kind u) tenv d r
            /\ does_not_reify r)
           \/ argument_not_shown arg r
           \/ computed_type_not_read term r
           \/ invalid_not_shown r).

Definition int_conv_int16_cases_statement : Prop :=
  forall (R : readings) (X : expr_readings)
    (name_of : SimplifyPort.decl.Name.t -> option FlambdaTypeGrammar.name)
    (var_of : SimplifyPort.decl.Variable_.t -> FlambdaModel.variable)
    (kind_of : K.t -> flambda_kind)
    (subkind_of : K.With_subkind.t -> option (flambda_kind * param_subkind)),
    unary_binds_groups R X name_of var_of kind_of subkind_of ->
    forall (good good' : start_property) (x_m : FlambdaModel.variable)
      (dst : K.Standard_int_or_float.t)
      (dst_m : FlambdaKindModel.standard_int) (dacc : DA.t)
      (term : Named.t) (arg : Simple.t) (arg_ty : T.t) (x : Bound_var.t)
      (tenv : FlambdaTypingEnv.Typing_env.t)
      (arg_m : FlambdaModel.simple),
      standard_int_of_int_or_float dst = Some dst_m ->
      let u :=
        (FlambdaPrimitiveModel.Num_conv
           FlambdaKindModel.Standard_naked_int16 dst_m)
      in
      let d := unary_term u arg_m in
      kinds_inputs_read R dacc term arg tenv d arg_m ->
      binds_premises R X var_of good good' dacc x tenv x_m d (unary_kind u)
        (only (unknown (unary_kind u))) ->
      if_returns
        (SimplifyPort.Simplify_unary_primitive
           .Simplify_int_conv_naked_int16.simplify dst dacc term arg
           arg_ty x)
        (fun r : SPR.t =>
           (result_binds good good' R x_m (unary_kind u) tenv d r
            /\ does_not_reify r)
           \/ argument_not_shown arg r
           \/ computed_type_not_read term r
           \/ invalid_not_shown r).

Definition int_conv_int32_cases_statement : Prop :=
  forall (R : readings) (X : expr_readings)
    (name_of : SimplifyPort.decl.Name.t -> option FlambdaTypeGrammar.name)
    (var_of : SimplifyPort.decl.Variable_.t -> FlambdaModel.variable)
    (kind_of : K.t -> flambda_kind)
    (subkind_of : K.With_subkind.t -> option (flambda_kind * param_subkind)),
    unary_binds_groups R X name_of var_of kind_of subkind_of ->
    forall (good good' : start_property) (x_m : FlambdaModel.variable)
      (dst : K.Standard_int_or_float.t)
      (dst_m : FlambdaKindModel.standard_int) (dacc : DA.t)
      (term : Named.t) (arg : Simple.t) (arg_ty : T.t) (x : Bound_var.t)
      (tenv : FlambdaTypingEnv.Typing_env.t)
      (arg_m : FlambdaModel.simple),
      standard_int_of_int_or_float dst = Some dst_m ->
      let u :=
        (FlambdaPrimitiveModel.Num_conv
           FlambdaKindModel.Standard_naked_int32 dst_m)
      in
      let d := unary_term u arg_m in
      kinds_inputs_read R dacc term arg tenv d arg_m ->
      binds_premises R X var_of good good' dacc x tenv x_m d (unary_kind u)
        (only (unknown (unary_kind u))) ->
      if_returns
        (SimplifyPort.Simplify_unary_primitive
           .Simplify_int_conv_naked_int32.simplify dst dacc term arg
           arg_ty x)
        (fun r : SPR.t =>
           (result_binds good good' R x_m (unary_kind u) tenv d r
            /\ does_not_reify r)
           \/ argument_not_shown arg r
           \/ computed_type_not_read term r
           \/ invalid_not_shown r).

Definition int_conv_int64_cases_statement : Prop :=
  forall (R : readings) (X : expr_readings)
    (name_of : SimplifyPort.decl.Name.t -> option FlambdaTypeGrammar.name)
    (var_of : SimplifyPort.decl.Variable_.t -> FlambdaModel.variable)
    (kind_of : K.t -> flambda_kind)
    (subkind_of : K.With_subkind.t -> option (flambda_kind * param_subkind)),
    unary_binds_groups R X name_of var_of kind_of subkind_of ->
    forall (good good' : start_property) (x_m : FlambdaModel.variable)
      (dst : K.Standard_int_or_float.t)
      (dst_m : FlambdaKindModel.standard_int) (dacc : DA.t)
      (term : Named.t) (arg : Simple.t) (arg_ty : T.t) (x : Bound_var.t)
      (tenv : FlambdaTypingEnv.Typing_env.t)
      (arg_m : FlambdaModel.simple),
      standard_int_of_int_or_float dst = Some dst_m ->
      let u :=
        (FlambdaPrimitiveModel.Num_conv
           FlambdaKindModel.Standard_naked_int64 dst_m)
      in
      let d := unary_term u arg_m in
      kinds_inputs_read R dacc term arg tenv d arg_m ->
      binds_premises R X var_of good good' dacc x tenv x_m d (unary_kind u)
        (only (unknown (unary_kind u))) ->
      if_returns
        (SimplifyPort.Simplify_unary_primitive
           .Simplify_int_conv_naked_int64.simplify dst dacc term arg
           arg_ty x)
        (fun r : SPR.t =>
           (result_binds good good' R x_m (unary_kind u) tenv d r
            /\ does_not_reify r)
           \/ argument_not_shown arg r
           \/ computed_type_not_read term r
           \/ invalid_not_shown r).

Definition int_conv_nativeint_cases_statement : Prop :=
  forall (R : readings) (X : expr_readings)
    (name_of : SimplifyPort.decl.Name.t -> option FlambdaTypeGrammar.name)
    (var_of : SimplifyPort.decl.Variable_.t -> FlambdaModel.variable)
    (kind_of : K.t -> flambda_kind)
    (subkind_of : K.With_subkind.t -> option (flambda_kind * param_subkind)),
    unary_binds_groups R X name_of var_of kind_of subkind_of ->
    forall (good good' : start_property) (x_m : FlambdaModel.variable)
      (dst : K.Standard_int_or_float.t)
      (dst_m : FlambdaKindModel.standard_int) (dacc : DA.t)
      (term : Named.t) (arg : Simple.t) (arg_ty : T.t) (x : Bound_var.t)
      (tenv : FlambdaTypingEnv.Typing_env.t)
      (arg_m : FlambdaModel.simple),
      standard_int_of_int_or_float dst = Some dst_m ->
      let u :=
        (FlambdaPrimitiveModel.Num_conv
           FlambdaKindModel.Standard_naked_nativeint dst_m)
      in
      let d := unary_term u arg_m in
      kinds_inputs_read R dacc term arg tenv d arg_m ->
      binds_premises R X var_of good good' dacc x tenv x_m d (unary_kind u)
        (only (unknown (unary_kind u))) ->
      if_returns
        (SimplifyPort.Simplify_unary_primitive
           .Simplify_int_conv_naked_nativeint.simplify dst dacc term arg
           arg_ty x)
        (fun r : SPR.t =>
           (result_binds good good' R x_m (unary_kind u) tenv d r
            /\ does_not_reify r)
           \/ argument_not_shown arg r
           \/ computed_type_not_read term r
           \/ invalid_not_shown r).

Definition reinterp_tagged_int64_cases_statement : Prop :=
  forall (R : readings) (X : expr_readings)
    (name_of : SimplifyPort.decl.Name.t -> option FlambdaTypeGrammar.name)
    (var_of : SimplifyPort.decl.Variable_.t -> FlambdaModel.variable)
    (kind_of : K.t -> flambda_kind)
    (subkind_of : K.With_subkind.t -> option (flambda_kind * param_subkind)),
    unary_binds_groups R X name_of var_of kind_of subkind_of ->
    forall (good good' : start_property) (x_m : FlambdaModel.variable)
      (dacc : DA.t) (term : Named.t) (arg : Simple.t) (arg_ty : T.t)
      (x : Bound_var.t) (tenv : FlambdaTypingEnv.Typing_env.t)
      (arg_m : FlambdaModel.simple),
      let u :=
        (FlambdaPrimitiveModel.Reinterpret_64_bit_word
           FlambdaPrimitiveModel.Tagged_int63_as_unboxed_int64)
      in
      let d := unary_term u arg_m in
      kinds_inputs_read R dacc term arg tenv d arg_m ->
      binds_premises R X var_of good good' dacc x tenv x_m d (unary_kind u)
        (only (unknown (unary_kind u))) ->
      if_returns
        (SimplifyPort.Simplify_unary_primitive
           .Simplify_reinterpret_tagged_int63_as_unboxed_int64.simplify dacc
           term arg arg_ty x)
        (fun r : SPR.t =>
           (result_binds good good' R x_m (unary_kind u) tenv d r
            /\ does_not_reify r)
           \/ computed_type_not_read term r
           \/ invalid_not_shown r).

(* [Is_int] with or without [variant_only]: with it, the case is
   relational, NOT COVERED, shown in the conclusion
   ([kept_type_not_read]: the term is kept, and nothing is said of the
   type nor of the accumulator). *)
Definition simplify_is_int_cases_statement : Prop :=
  forall (R : readings) (X : expr_readings)
    (name_of : SimplifyPort.decl.Name.t -> option FlambdaTypeGrammar.name)
    (var_of : SimplifyPort.decl.Variable_.t -> FlambdaModel.variable)
    (kind_of : K.t -> flambda_kind)
    (subkind_of : K.With_subkind.t -> option (flambda_kind * param_subkind)),
    unary_binds_groups R X name_of var_of kind_of subkind_of ->
    accumulator R -> unary_provers R ->
    forall (good good' : start_property) (x_m : FlambdaModel.variable)
      (variant_only : bool) (dacc : DA.t) (term : Named.t) (arg : Simple.t)
      (arg_ty : T.t) (x : Bound_var.t) (tenv : FlambdaTypingEnv.Typing_env.t)
      (arg_m : FlambdaModel.simple) (ty_m : flambda_type),
      let u := FlambdaPrimitiveModel.Is_int variant_only in
      let d := unary_term u arg_m in
      unary_inputs_read R dacc term arg arg_ty tenv d arg_m ty_m ->
      argument_typed tenv arg_m ty_m ->
      FlambdaProversSpec.well_formed_input tenv ty_m ->
      binds_premises R X var_of good good' dacc x tenv x_m d (unary_kind u)
        is_int_types ->
      if_returns
        (SimplifyPort.Simplify_unary_primitive.simplify_is_int variant_only
           dacc term arg arg_ty x)
        (fun r : SPR.t =>
           (result_binds good good' R x_m (unary_kind u) tenv d r
            /\ does_not_reify r)
           \/ (variant_only = true /\ kept_type_not_read term r)).

(* [Get_tag]. THE CONCLUSION: [result_binds] and [does_not_reify], or
   [kept_type_not_read]. In the text, where the prover proves the
   argument an immediate, the result is Invalid and the proof shows the
   first part by [never_runs] (FlambdaModelPrimitiveRunsSpec.v),
   which asks nothing of the binding, so [binds_premises] is not a
   premise; otherwise the case is relational and NOT COVERED. *)
Definition simplify_get_tag_cases_statement : Prop :=
  forall (R : readings), makers R -> accumulator R -> unary_provers R ->
    forall (good good' : start_property) (x_m : FlambdaModel.variable)
      (dacc : DA.t) (term : Named.t) (arg : Simple.t) (arg_ty : T.t)
      (x : Bound_var.t) (tenv : FlambdaTypingEnv.Typing_env.t)
      (arg_m : FlambdaModel.simple) (ty_m : flambda_type),
      let u := FlambdaPrimitiveModel.Get_tag in
      let d := unary_term u arg_m in
      unary_inputs_read R dacc term arg arg_ty tenv d arg_m ty_m ->
      argument_typed tenv arg_m ty_m ->
      FlambdaProversSpec.well_formed_input tenv ty_m ->
      if_returns
        (SimplifyPort.Simplify_unary_primitive.simplify_get_tag dacc term arg
           arg_ty x)
        (fun r : SPR.t =>
           (result_binds good good' R x_m (unary_kind u) tenv d r
            /\ does_not_reify r)
           \/ kept_type_not_read term r).
