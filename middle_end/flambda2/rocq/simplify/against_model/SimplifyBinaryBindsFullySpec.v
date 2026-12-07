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


(* The four theorems here, proved in SimplifyBinaryBindsFullyProofs.v, are
   about [Tagged_arith.simplify], [Tagged_comp.simplify] and
   [simplify_phys_equal], which simplify three binary primitives bound by a
   [Let], and about their dispatcher [simplify_binary_primitive]. README.md
   explains the terms reading, contract, model and Rocq text of Simplify, and
   the definitions [result_binds], [does_not_reify] and [binds_premises].

   Each statement takes the readings, contracts and premises of the
   statement about the same function in SimplifyIntArithTaggedBindsSpec.v,
   SimplifyIntCompTaggedBindsSpec.v, SimplifyPhysEqualBindsSpec.v or
   SimplifyBinaryPrimitiveBindsSpec.v, and also a reading [U] of sets of
   names, the contracts [result_names] and the premise [kept_by_add_variable]
   on a relation [kept] between accumulators (SimplifyBindsFullySpec.v).

   Covered cases give [does_not_reify] and, in place of [result_binds],
   [result_binds_fully] (SimplifyBindsFullySpec.v). Of a result that is not
   Invalid, this says more: the free names of its term correspond under [U]
   to the free variables of a reading of the term, and its accumulator
   satisfies [binding_after]: it is related to [dacc] by [kept], and
   [accumulator_reads] gives it a reading that keeps [tenv]. Of the term it
   says less: [named_no_value] and [named_as] (SimplifyNamedBindsAsSpec.v)
   stand in place of [never_runs] and [runs_as]. Neither group of theorems
   follows from the other. The file writes out no function of Simplify and
   follows no file of the compiler. *)

From Stdlib Require Import ZArith List.
From Simplify Require Import Port_monad Kit_laws.
Require Simplify.Simplify_binary_primitive.
From Simplify.decl Require Bound_var Debuginfo Downwards_acc Flambda
  Flambda2_types Flambda_kind Flambda_primitive Name Simple
  Simplify_primitive_result Variable_.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaValueSpec FlambdaSemanticsSpec FlambdaSubkindSpec.
From OxCamlFlambda2Types Require Import FlambdaBindingTime
  FlambdaTypeGrammar FlambdaTypingEnv FlambdaTypingEnvInvariantSpec
  FlambdaMeetSpec.
From OxCamlFlambda2Types Require FlambdaProversSpec.
From SimplifyAgainstModel Require Export SimplifyBinaryPrimitiveBindsSpec
  SimplifyBindsFullySpec.
Import ListNotations.

(* ======================================================================== *)
(* 1. The three functions                                                   *)
(* ======================================================================== *)

(* This is [simplify_arith_tagged_binds_statement] of
   SimplifyIntArithTaggedBindsSpec.v, about [Tagged_arith.simplify], with the
   conclusion [result_binds_fully]. *)
Definition arith_tagged_binds_fully_statement : Prop :=
  forall (R : readings) (X : expr_readings)
    (U : up_readings)
    (name_of : Simplify.decl.Name.t -> option name)
    (var_of : Simplify.decl.Variable_.t -> variable)
    (kind_of : K.t -> flambda_kind)
    (subkind_of :
       K.With_subkind.t -> option (flambda_kind * param_subkind)),
    numbers R -> sets R -> lists -> makers R -> provers R ->
    texts X -> binding_texts X -> definitions R name_of var_of kind_of ->
    environments R name_of subkind_of -> result_flags -> alias_types R ->
    result_names R U ->
    forall (kept : DA.t -> DA.t -> Prop)
      (good good' : Typing_env.t -> static_env -> env -> Prop)
      (op : P.binary_int_arith_op) (dacc : DA.t) (term : Named.t)
      (dbg : Debuginfo.t) (arg1 : Simple.t) (arg1_ty : T.t)
      (arg2 : Simple.t) (arg2_ty : T.t) (x : Bound_var.t)
      (tenv : Typing_env.t) (arg1_m : simple) (ty1_m : flambda_type)
      (arg2_m : simple) (ty2_m : flambda_type) (x_m : variable),
      kept_by_add_variable kept ->
      inputs_read R dacc term arg1 arg1_ty arg2 arg2_ty tenv
        (arith op arg1_m arg2_m) arg1_m ty1_m arg2_m ty2_m ->
      (* CR-someday mshinwell: [arith_tagged_binds_fully_statement] uses
         [width_is_64] to exclude widths other than 64 bits. If the prover
         returns a known set for either argument type, [answer_fits] requires
         every number in the reading of that set to satisfy [fits]. *)
      width_is_64 dacc ->
      answer_fits R dacc arg1_ty ->
      answer_fits R dacc arg2_ty ->
      argument_typed tenv arg1_m ty1_m ->
      argument_typed tenv arg2_m ty2_m ->
      FlambdaTypeGrammar.kind ty1_m = Value ->
      FlambdaTypeGrammar.kind ty2_m = Value ->
      FlambdaProversSpec.well_formed_input tenv ty1_m ->
      FlambdaProversSpec.well_formed_input tenv ty2_m ->
      binds_premises R X var_of good good' dacc x tenv x_m
        (arith op arg1_m arg2_m) Value (arith_result_type arg1_m arg2_m) ->
      if_returns
        (Tagged_arith.simplify op dacc term dbg arg1 arg1_ty arg2 arg2_ty x)
        (fun r : SPR.t =>
           result_binds_fully (result_term_reads R) U kept good good' R x_m
             Value tenv (arith op arg1_m arg2_m) dacc r
           /\ does_not_reify r).

(* This is [simplify_comp_tagged_binds_statement] of
   SimplifyIntCompTaggedBindsSpec.v, about [Tagged_comp.simplify], with the
   conclusion [result_binds_fully]. *)
Definition comp_tagged_binds_fully_statement : Prop :=
  forall (R : readings) (Q : result_readings) (X : expr_readings)
    (U : up_readings)
    (name_of : Simplify.decl.Name.t -> option name)
    (var_of : Simplify.decl.Variable_.t -> variable)
    (kind_of : K.t -> flambda_kind)
    (subkind_of :
       K.With_subkind.t -> option (flambda_kind * param_subkind)),
    sets R -> lists -> makers R -> provers R ->
    comparisons R -> results Q -> result_makers R Q ->
    texts X -> binding_texts X -> definitions R name_of var_of kind_of ->
    environments R name_of subkind_of -> result_flags ->
    result_names R U ->
    forall (kept : DA.t -> DA.t -> Prop)
      (good good' : Typing_env.t -> static_env -> env -> Prop)
      (behaviour : P.comparison_behaviour P.signed_or_unsigned)
      (dacc : DA.t) (term : Named.t) (dbg : Debuginfo.t)
      (arg1 : Simple.t) (arg1_ty : T.t) (arg2 : Simple.t)
      (arg2_ty : T.t) (x : Bound_var.t) (tenv : Typing_env.t)
      (arg1_m : simple) (ty1_m : flambda_type) (arg2_m : simple)
      (ty2_m : flambda_type) (x_m : variable),
      kept_by_add_variable kept ->
      int_comp_inputs_read R dacc term behaviour arg1 arg1_ty arg2
        arg2_ty tenv arg1_m ty1_m arg2_m ty2_m ->
      (* CR-someday mshinwell: [comp_tagged_binds_fully_statement] uses
         [width_is_64] to exclude widths other than 64 bits. If the prover
         returns a known set for either argument type, [answer_fits] requires
         every number in the reading of that set to satisfy [fits]. *)
      width_is_64 dacc ->
      answer_fits R dacc arg1_ty ->
      answer_fits R dacc arg2_ty ->
      argument_typed tenv arg1_m ty1_m ->
      argument_typed tenv arg2_m ty2_m ->
      FlambdaProversSpec.well_formed_input tenv ty1_m ->
      FlambdaProversSpec.well_formed_input tenv ty2_m ->
      binds_premises R X var_of good good' dacc x tenv x_m
        (comparison behaviour arg1_m arg2_m)
        (Naked_number Kind_naked_immediate) naked_immediates_of_a_list ->
      if_returns
        (Tagged_comp.simplify behaviour dacc term dbg arg1 arg1_ty arg2
           arg2_ty x)
        (fun r : SPR.t =>
           result_binds_fully (result_term_reads R) U kept good good' R x_m
             (Naked_number Kind_naked_immediate) tenv
             (comparison behaviour arg1_m arg2_m) dacc r
           /\ does_not_reify r).

(* This is [simplify_phys_equal_binds_statement] of
   SimplifyPhysEqualBindsSpec.v, about [simplify_phys_equal], with the
   conclusion [result_binds_fully]. *)
Definition phys_equal_binds_fully_statement : Prop :=
  forall (R : readings) (X : expr_readings)
    (U : up_readings)
    (name_of : Simplify.decl.Name.t -> option name)
    (var_of : Simplify.decl.Variable_.t -> variable)
    (kind_of : K.t -> flambda_kind)
    (subkind_of :
       K.With_subkind.t -> option (flambda_kind * param_subkind)),
    makers R -> accumulator R -> physical_equality R -> unary_makers R ->
    texts X -> binding_texts X -> definitions R name_of var_of kind_of ->
    environments R name_of subkind_of -> result_flags ->
    result_names R U ->
    forall (kept : DA.t -> DA.t -> Prop)
      (good good' : Typing_env.t -> static_env -> env -> Prop)
      (op : P.equality_comparison) (dacc : DA.t) (term : Named.t)
      (dbg : Debuginfo.t) (arg1 : Simple.t) (arg1_ty : T.t)
      (arg2 : Simple.t) (arg2_ty : T.t) (x : Bound_var.t)
      (tenv : Typing_env.t) (arg1_m : simple) (ty1_m : flambda_type)
      (arg2_m : simple) (ty2_m : flambda_type) (x_m : variable),
      kept_by_add_variable kept ->
      phys_equal_inputs_read R dacc term op arg1 arg1_ty arg2 arg2_ty tenv
        arg1_m ty1_m arg2_m ty2_m ->
      argument_typed tenv arg1_m ty1_m ->
      argument_typed tenv arg2_m ty2_m ->
      FlambdaProversSpec.well_formed_input tenv ty1_m ->
      FlambdaProversSpec.well_formed_input tenv ty2_m ->
      (* CR-someday mshinwell: This premise leaves out two arguments whose types
         are both the alias type of the poison constant of one kind
         ([two_poisons_of_one_kind], SimplifyPhysEqualContractsSpec.v). *)
      ~ two_poisons_of_one_kind ty1_m ty2_m ->
      binds_premises R X var_of good good' dacc x tenv x_m
        (phys_equal op arg1_m arg2_m) (Naked_number Kind_naked_immediate)
        naked_immediates_of_a_list ->
      if_returns
        (Simplify.Simplify_binary_primitive.simplify_phys_equal op dacc
           term dbg arg1 arg1_ty arg2 arg2_ty x)
        (fun r : SPR.t =>
           result_binds_fully (result_term_reads R) U kept good good' R x_m
             (Naked_number Kind_naked_immediate) tenv
             (phys_equal op arg1_m arg2_m) dacc r
           /\ does_not_reify r).

(* ======================================================================== *)
(* 2. The dispatcher                                                        *)
(* ======================================================================== *)

(* By the primitive, the dispatcher's result gives what [binary_binds_answer]
   (SimplifyBinaryPrimitiveBindsSpec.v) says, with [result_binds_fully] in the
   three cases that have a theorem; [dacc] is the accumulator it is given. *)
Definition binary_binds_fully_answer (R : readings) (U : up_readings)
    (kept : DA.t -> DA.t -> Prop)
    (good good' : Typing_env.t -> static_env -> env -> Prop)
    (prim : P.binary_primitive) (arg1_m arg2_m : simple) (x_m : variable)
    (tenv : Typing_env.t) (dacc : DA.t) (r : SPR.t) : Prop :=
  let binds (kind : flambda_kind) (d : named) :=
    result_binds_fully (result_term_reads R) U kept good good' R x_m kind
      tenv d dacc r
    /\ does_not_reify r
  in
  match prim with
  (* the arithmetic of tagged immediates *)
  | P.Int_arith_ K.Standard_int.Tagged_immediate op =>
    binds Value (arith op arg1_m arg2_m)
  (* the comparison of tagged immediates *)
  | P.Int_comp K.Standard_int.Tagged_immediate behaviour =>
    binds (Naked_number Kind_naked_immediate)
      (comparison behaviour arg1_m arg2_m)
  (* physical equality *)
  | P.Phys_equal test =>
    binds (Naked_number Kind_naked_immediate)
      (phys_equal test arg1_m arg2_m)
  (* CR-someday mshinwell: The conclusion is [True] for every other binary
     primitive ([binary_not_covered], with a reason of [binary_gap] in
     SimplifyBinaryPrimitiveSpec.v). *)
  | P.Int_arith_ _ _ | P.Int_comp _ _ | P.Int_shift _ _
  | P.Array_load _ _ _ | P.String_or_bigstring_load _ _
  | P.Block_set _ _ _ =>
    binary_not_covered No_theorem_yet
  | P.Float_arith_ _ _ | P.Float_comp _ _ | P.Bigarray_load _ _ _
  | P.Bigarray_get_alignment _ | P.Atomic_load _ _ | P.Poke _
  | P.Read_offset _ _ =>
    binary_not_covered Not_in_the_model
  end.

(* This is [binary_primitive_binds_statement] of
   SimplifyBinaryPrimitiveBindsSpec.v, about [simplify_binary_primitive], with
   the conclusion [binary_binds_fully_answer]. *)
Definition binary_primitive_binds_fully_statement : Prop :=
  forall (R : readings) (Q : result_readings) (X : expr_readings)
    (U : up_readings)
    (name_of : Simplify.decl.Name.t -> option name)
    (var_of : Simplify.decl.Variable_.t -> variable)
    (kind_of : K.t -> flambda_kind)
    (subkind_of :
       K.With_subkind.t -> option (flambda_kind * param_subkind)),
    numbers R -> sets R -> lists -> makers R -> provers R ->
    comparisons R -> results Q -> result_makers R Q ->
    accumulator R -> physical_equality R -> unary_makers R ->
    texts X -> binding_texts X -> definitions R name_of var_of kind_of ->
    environments R name_of subkind_of -> result_flags -> alias_types R ->
    result_names R U ->
    forall (kept : DA.t -> DA.t -> Prop)
      (good good' : Typing_env.t -> static_env -> env -> Prop)
      (dacc : DA.t) (original_prim : P.t) (prim : P.binary_primitive)
      (a1 a2 arg1 : Simple.t) (arg1_ty : T.t) (arg2 : Simple.t)
      (arg2_ty : T.t) (dbg : Debuginfo.t) (x : Bound_var.t)
      (tenv : Typing_env.t) (arg1_m : simple) (ty1_m : flambda_type)
      (arg2_m : simple) (ty2_m : flambda_type) (x_m : variable),
      kept_by_add_variable kept ->
      original_prim = P.Binary prim a1 a2 ->
      simple_reads R a1 arg1_m ->
      simple_reads R a2 arg2_m ->
      accumulator_reads R dacc tenv ->
      simple_reads R arg1 arg1_m ->
      type_reads R arg1_ty ty1_m ->
      simple_reads R arg2 arg2_m ->
      type_reads R arg2_ty ty2_m ->
      argument_typed tenv arg1_m ty1_m ->
      argument_typed tenv arg2_m ty2_m ->
      FlambdaProversSpec.well_formed_input tenv ty1_m ->
      FlambdaProversSpec.well_formed_input tenv ty2_m ->
      binary_binds_premises R X var_of good good' dacc prim arg1 arg1_ty
        arg2 arg2_ty x tenv x_m arg1_m arg2_m ty1_m ty2_m ->
      if_returns
        (Simplify.Simplify_binary_primitive.simplify_binary_primitive
           dacc original_prim prim arg1 arg1_ty arg2 arg2_ty dbg x)
        (fun r : SPR.t =>
           binary_binds_fully_answer R U kept good good' prim arg1_m arg2_m
             x_m tenv dacc r).
