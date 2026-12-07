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


(* The theorem here, proved in SimplifyPhysEqualBindsProofs.v, is about
   [simplify_phys_equal] (Simplify_binary_primitive.v), which simplifies a
   physical equality [op] of two arguments. README.md explains the terms
   reading, contract, model and Rocq text of Simplify, and the definitions
   [result_binds], [does_not_reify] and [binds_premises].

   If the function returns a result [r], [result_binds] and [does_not_reify]
   hold of [r]. There [d] is the model's term [phys_equal op arg1_m arg2_m],
   and the kind of the [Let] is that of naked immediates.

   The theorem assumes nine groups of contracts. It assumes
   [phys_equal_inputs_read] (SimplifyPhysEqualContractsSpec.v): [dacc] has
   [tenv] as a reading, the arguments and their types have the readings
   [arg1_m], [ty1_m], [arg2_m] and [ty2_m], and [term] is the physical
   equality [op] of two simples with the readings [arg1_m] and [arg2_m]. It
   assumes that the argument types and the types of [tenv] are well formed
   ([well_formed_input]), [argument_typed] of each argument, and that the
   argument types are not both the alias type of the poison constant of one
   kind. Last, it assumes [binds_premises], which the caller must
   establish. *)

From Stdlib Require Import ZArith List.
From Simplify Require Import Port_monad Kit_laws.
Require Simplify.Simplify_binary_primitive.
From Simplify.decl Require Bound_var Debuginfo Downwards_acc Flambda
  Flambda2_types Flambda_kind Flambda_primitive Name Simple
  Simplify_primitive_result Variable_.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaValueSpec FlambdaSemanticsSpec FlambdaSubkindSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar FlambdaTypingEnv
  FlambdaTypingEnvInvariantSpec FlambdaMeetSpec.
From OxCamlFlambda2Types Require FlambdaProversSpec.
From SimplifyAgainstModel Require Export SimplifyResultBindsSpec
  SimplifyAccumulatorContractsSpec.
Import ListNotations.

(* [term] is the term given to Simplify, and [x] the result variable. *)
Definition simplify_phys_equal_binds_statement : Prop :=
  forall (R : readings) (X : expr_readings)
    (name_of : Simplify.decl.Name.t -> option name)
    (var_of : Simplify.decl.Variable_.t -> variable)
    (kind_of : K.t -> flambda_kind)
    (subkind_of :
       K.With_subkind.t -> option (flambda_kind * param_subkind)),
    makers R -> accumulator R -> physical_equality R -> unary_makers R ->
    texts X -> binding_texts X -> definitions R name_of var_of kind_of ->
    environments R name_of subkind_of -> result_flags ->
    forall (good good' : Typing_env.t -> static_env -> env -> Prop)
      (op : P.equality_comparison) (dacc : DA.t) (term : Named.t)
      (dbg : Debuginfo.t) (arg1 : Simple.t) (arg1_ty : T.t)
      (arg2 : Simple.t) (arg2_ty : T.t) (x : Bound_var.t)
      (tenv : Typing_env.t) (arg1_m : simple) (ty1_m : flambda_type)
      (arg2_m : simple) (ty2_m : flambda_type) (x_m : variable),
      phys_equal_inputs_read R dacc term op arg1 arg1_ty arg2 arg2_ty tenv
        arg1_m ty1_m arg2_m ty2_m ->
      argument_typed tenv arg1_m ty1_m ->
      argument_typed tenv arg2_m ty2_m ->
      FlambdaProversSpec.well_formed_input tenv ty1_m ->
      FlambdaProversSpec.well_formed_input tenv ty2_m ->
      (* CR-someday mshinwell: This premise leaves out two arguments whose types
         are both the alias type of the poison constant of one kind. The comment
         on [two_poisons_of_one_kind] (SimplifyPhysEqualContractsSpec.v) says
         how the compiler and the model differ there. *)
      ~ two_poisons_of_one_kind ty1_m ty2_m ->
      binds_premises R X var_of good good' dacc x tenv x_m
        (phys_equal op arg1_m arg2_m) (Naked_number Kind_naked_immediate)
        naked_immediates_of_a_list ->
      if_returns
        (Simplify.Simplify_binary_primitive.simplify_phys_equal op dacc
           term dbg arg1 arg1_ty arg2 arg2_ty x)
        (fun r : SPR.t =>
           result_binds good good' R x_m
             (Naked_number Kind_naked_immediate) tenv
             (phys_equal op arg1_m arg2_m) r
           /\ does_not_reify r).
