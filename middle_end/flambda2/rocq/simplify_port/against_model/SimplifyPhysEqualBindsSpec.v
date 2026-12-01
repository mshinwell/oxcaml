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


(* PHYSICAL EQUALITY GIVES THE [Let] WHAT ITS RULES TAKE: one statement
   of the whole function [simplify_phys_equal] of Simplify
   (Simplify_binary_primitive.v). It is the function of
   SimplifyPhysEqualSpec.v. THE CONCLUSION IS ANOTHER: not that the
   result reads as a decision that is right of a [Let]
   ([decision_correct]), but what the model's rules for a [Let] take
   ([result_binds], SimplifyResultBindsSpec.v), said of the RUNS of the
   model's term of physical equality:
   - the result is Invalid, and physical equality has no value;
   - or the result has a term that reads as SOME term of the model,
     physical equality runs as that term, and the accumulator of the
     result reads as SOME environment that follows the [Let]
     ([let_starts]: from a start under the environment given
     ([starts good]), where physical equality has run in range to a
     value of the kind, a run starts under it with the variable of the
     result bound to the value).
   And the result does not ask for reification ([does_not_reify]: it
   is not rewritten, and it is Invalid or its flag is false).
   THE CONCLUSION DOES NOT SAY WHICH TERM AN OK RESULT HAS (a result
   with a term), NOR THAT THE RESULT IS NOT INVALID: of an Ok result
   [result_binds] says that its term reads as SOME term of the model.
   OF AN INVALID RESULT IT ASKS ONLY THAT PHYSICAL EQUALITY HAS NO
   VALUE ([never_runs]): nothing of the result is read, and its flag
   is not constrained. WHAT THE TEXT OF SIMPLIFY DOES, which the
   conclusion does not encode, for both answers of the prover:
   - [Proved b]: the result has the term of a constant, and physical
     equality runs as that constant. The constant is that of [b] for
     the test of equality ([P.Eq_]) and that of [negb b] for the test
     of inequality ([P.Neq_]);
   - [Unknown]: the result has the term given, which runs as itself.
   The text makes no result that is Invalid.

   Under the readings and nine groups of contracts: the three of
   SimplifyPhysEqualSpec.v; [unary_makers] (SimplifyUnaryContractsSpec.v),
   OF WHICH ONE FIELD IS USED, [type_this_bool]: the type that Simplify
   gives the variable where the prover proves a boolean reads as the
   model's type of that one number; [texts]
   (SimplifyExprContractsSpec.v), [binding_texts] and [definitions]
   (SimplifyBindingSpec.v), [environments]
   (SimplifyTypingEnvContractsSpec.v) and [result_flags]
   (SimplifyResultBindsSpec.v). AND UNDER ALL THE PREMISES OF THE
   STATEMENT.

   THE PREMISES OF SimplifyPhysEqualSpec.v THAT STAY. The inputs read as
   the model's; the types of the two arguments are well formed
   ([well_formed_input], twice); the two types are not the alias types
   of the poison constant of one kind (NOT COVERED, as there).
   THE PREMISES THAT CHANGE.
   - The type of each argument: [argument_typed]
     (FlambdaModelPrimitiveRunsSpec.v), which asks less than
     [argument_type].
   - NO PREMISE says that the environment is not bottom, and none
     reads the type of the variable of the result. The claim about
     [DA.add_variable] of SimplifyContractsSpec.v ([make_variable]) is
     not used. In its place is the theorem of the binding
     (SimplifyBindingSpec.v). Its premises that no claim gives are ONE
     PREMISE here, [binds_premises] (SimplifyResultBindsSpec.v): the
     variable of the result reads as the model's variable [x_m] at the
     normal mode; the environment is well formed, has not the variable
     at any mode, and fits; [binding_keeps], for every type that reads
     as the type of the naked immediates of a list, and for no
     other; [good_valid] and [good_kept_by_binding], at the kind of
     the naked immediates.
   - THAT THE ENVIRONMENT FITS ([typing_env_fits]) IS SHOWN BY NO
     THEOREM HERE. A caller has to show it.
   - [binding_keeps] IS A NEST OF PREMISES ON WHAT THE CALLS RETURN,
     and not one trace of a run: what the equation of the variable
     answers keeps the environment that the definition answered.
     The two types that this function gives the variable read as the
     type of the naked immediates of a list: the type of one boolean,
     and the type of the two booleans.
     The like is known false of some equations
     (SimplifyTypingEnvContractsSpec.v, the head, 2); nothing false is
     known of an equation with such a type on a variable that the
     environment has not.

   WHERE A RUN OF THE MODEL'S TERM HAS NO VALUE, NOTHING IS ASKED OF
   THAT RUN: a term runs as another where it has a value, and a start
   after the [Let] is asked only after a run to a value
   (SimplifyPhysEqualSpec.v says on which values physical equality has
   none). THAT EMPTIES THE TWO OBLIGATIONS ON THE RUN AND ON THE START,
   AND NO OTHER, FOR AN OK RESULT (a result with a term): its term
   still reads, its accumulator still reads as an environment, and its
   flag is false. For an Invalid result [result_binds] asks only
   [never_runs]: no reading of data, and the flag is not constrained.

   THE TYPE OF THE VARIABLE IS NOT READ BACK from the accumulator of
   the result, and no environment of the model is named
   (SimplifyBindingSpec.v says why).

   NOT SAID: that [simplify_phys_equal] returns; what the caller does
   with the result, and [recover_comparison_primitive], which runs
   before it. The limits of every theorem over the contracts are in the
   head of SimplifyContractsSpec.v. No premise is on the machine width.

   REACH: SAYS NOTHING OF THE COMPILER AS STATED: it assumes
   [make_constant_of_number] and [make_zero] of [makers];
   [make_bool_constant] of [physical_equality], which cannot all hold of
   the compiler, with no condition on the reading (README.md, the
   section CLAIMS THAT DO NOT HOLD OF THE COMPILER).

   ON RUNS: reach not shown. By a count outside this tree (version 7 of
   the table of reach, row simplify_phys_equal_binds), on runs of
   Simplify on the tree's test units the premises that it checks hold
   together on 153 of the 170 calls of the dispatcher on a physical
   equality ([binding_keeps] in part, and for the type that the function
   gave only). On the others the environment does not read as one of the
   model's (8 calls), or an argument that is a symbol is not known to
   the environment at the normal name mode, and [argument_typed] fails
   (9). It does not check what is asked of the term given, [good_valid]
   nor [good_kept_by_binding].

   The proof is in SimplifyPhysEqualBindsProofs.v. This file follows no
   file of the compiler. *)

From Stdlib Require Import ZArith List.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Simplify_binary_primitive.
From SimplifyPort.decl Require Bound_var Debuginfo Downwards_acc Flambda
  Flambda2_types Flambda_kind Flambda_primitive Name Simple
  Simplify_primitive_result Variable_.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaValueSpec FlambdaSemanticsSpec FlambdaSubkindSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar FlambdaTypingEnv
  FlambdaTypingEnvInvariantSpec FlambdaMeetSpec.
From OxCamlFlambda2Types Require FlambdaProversSpec.
From SimplifyPortAgainstModel Require Export SimplifyResultBindsSpec
  SimplifyAccumulatorContractsSpec.
Import ListNotations.

(* [term] is the term that Simplify is given, [x] the variable of the
   result, which reads as [x_m]. The model's term is the physical
   equality [op] of what the two arguments read as. [good] and [good']
   are the properties of the valuation before and after the [Let]
   (FlambdaModelExitsSpec.v). *)
Definition simplify_phys_equal_binds_statement : Prop :=
  forall (R : readings) (X : expr_readings)
    (name_of : SimplifyPort.decl.Name.t -> option name)
    (var_of : SimplifyPort.decl.Variable_.t -> variable)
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
      ~ two_poisons_of_one_kind ty1_m ty2_m ->
      binds_premises R X var_of good good' dacc x tenv x_m
        (phys_equal op arg1_m arg2_m) (Naked_number Kind_naked_immediate)
        naked_immediates_of_a_list ->
      if_returns
        (SimplifyPort.Simplify_binary_primitive.simplify_phys_equal op dacc
           term dbg arg1 arg1_ty arg2 arg2_ty x)
        (fun r : SPR.t =>
           result_binds good good' R x_m
             (Naked_number Kind_naked_immediate) tenv
             (phys_equal op arg1_m arg2_m) r
           /\ does_not_reify r).
