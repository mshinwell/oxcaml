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


(* THE COMPARISON OF TAGGED IMMEDIATES GIVES THE [Let] WHAT ITS RULES
   TAKE: one statement of the whole function [simplify] of Simplify's
   [Binary_arith_like], at the comparisons of the tagged immediates
   ([Binary_int_comp_tagged_immediate.simplify]). It is the function of
   SimplifyIntCompTaggedSpec.v, and both forms of a comparison. THE
   CONCLUSION IS ANOTHER: not that the result reads as a decision that
   is right of a [Let] ([decision_correct]), but what the model's rules
   for a [Let] take ([result_binds], SimplifyResultBindsSpec.v), said
   of the RUNS of the comparison:
   - the result is Invalid, and the comparison has no value;
   - or the result has a term that reads as SOME term of the model,
     the comparison runs as that term, and the accumulator of the
     result reads as SOME environment that follows the [Let]
     ([let_starts]: from a start under the environment given
     ([starts good]), where the comparison has run in range to a value
     of the kind, a run starts under it with the variable of the
     result bound to the value).
   And the result does not ask for reification ([does_not_reify]: it
   is not rewritten, and it is Invalid or its flag is false).
   THE CONCLUSION DOES NOT SAY WHICH TERM AN OK RESULT HAS (a result
   with a term): of such a result [result_binds] says that its term
   reads as SOME term of the model. OF AN INVALID RESULT IT ASKS ONLY
   THAT THE COMPARISON HAS NO VALUE ([never_runs]): nothing of the
   result is read, and its flag is not constrained. WHAT THE TEXT OF
   SIMPLIFY DOES, which the conclusion does not encode: the term
   is the constant of a naked immediate, or the comparison given.

   Under the readings and twelve groups of contracts: the seven of
   SimplifyIntCompTaggedSpec.v; [texts] (SimplifyExprContractsSpec.v),
   [binding_texts] and [definitions] (SimplifyBindingSpec.v),
   [environments] (SimplifyTypingEnvContractsSpec.v) and [result_flags]
   (SimplifyResultBindsSpec.v). AND UNDER ALL THE PREMISES OF THE
   STATEMENT.

   THE PREMISES OF SimplifyIntCompTaggedSpec.v THAT STAY. The inputs
   read as the model's; the 64-bit width; the numbers that the provers
   answer fit; the types of the two arguments are well formed
   ([well_formed_input], twice).
   THE PREMISES THAT CHANGE.
   - The type of each argument: [argument_typed]
     (FlambdaModelPrimitiveRunsSpec.v), which asks less than
     [argument_type]: the type may be that of a simple of which the
     argument is the canonical element.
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
     Every type that this function gives the variable on a result that
     is not Invalid reads as the type of the naked immediates of a
     list.
     The like is known false of some equations
     (SimplifyTypingEnvContractsSpec.v, the head, 2); nothing false is
     known of an equation with such a type on a variable that the
     environment has not.

   THE TYPE OF THE VARIABLE IS NOT READ BACK from the accumulator of
   the result, and no environment of the model is named
   (SimplifyBindingSpec.v says why).

   NOT COVERED: a run on which a prover answers a number that does not
   fit (the two premises [answer_fits]).
   NOT SAID: that [simplify] returns (SimplifyIntCompTaggedSpec.v names
   the three places where the text asserts).
   NOT SAID: which numbers the type of the variable has. The first
   statement (SimplifyIntCompTaggedSpec.v) reads the result as a
   decision, BY ITS CONSTRUCTOR: where the term stays, the decision
   has the type; where the result is Invalid or becomes a constant, no
   type is read. Here the start of the run is all that is said of the
   accumulator.
   NOT SAID: what the caller does with the result.
   The limits of every theorem over the contracts are in the head of
   SimplifyContractsSpec.v.

   REACH: SAYS NOTHING OF THE COMPILER AS STATED: it assumes
   [make_constant_of_number] and [make_zero] of [makers];
   [make_naked_constant] of [result_makers], which cannot all hold of
   the compiler, with no condition on the reading (README.md, the
   section CLAIMS THAT DO NOT HOLD OF THE COMPILER).

   ON RUNS: reach not shown. By a count outside this tree (version 7 of
   the table of reach, row simplify_comp_tagged_binds), on runs of
   Simplify on the tree's test units the cited checker reports no
   failure among its selected checks on 541 of the 564 calls of the
   dispatcher on a comparison of tagged immediates that it checked (of
   765; 541 and 564 as version 21 of the table of reach gives them, with
   the bound 33000 on the checker's work in a unit) ([binding_keeps] in
   part, and for the type that the function gave only). On the others
   the environment does not read as one of the model's. Version 21
   reports 541 of 564 checked calls with no failure among its selected
   checks. In each of two reported default-flag runs of version 25, with
   the same work bound, 537 calls have no failure among its selected
   checks. The tester's comparison attributes the difference to four
   calls failing the added row-admissibility check L1, with no failure
   among the older checks. L1 requires recovery of a comparison to
   answer no primitive; it is a limit of the checker row, not a formal
   premise of the theorem of the comparison. At those four calls the
   checker's copy of recovery returns a primitive. These counts do not
   assert every premise of the theorem. It does not check what is asked
   of the term given, [good_valid] nor [good_kept_by_binding].

   The proof is in SimplifyIntCompTaggedBindsProofs.v. This file
   follows no file of the compiler. *)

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
From SimplifyPortAgainstModel Require Export SimplifyResultBindsSpec.
Import ListNotations.

(* [term] is the term that Simplify is given, [x] the variable of the
   result, which reads as [x_m]. The model's term is the comparison
   [behaviour] of what the two arguments read as. [good] and [good']
   are the properties of the valuation before and after the [Let]
   (FlambdaModelExitsSpec.v). FOR THE 64-BIT WIDTH ONLY: the premise
   [width_is_64]. *)
Definition simplify_comp_tagged_binds_statement : Prop :=
  forall (R : readings) (Q : result_readings) (X : expr_readings)
    (name_of : SimplifyPort.decl.Name.t -> option name)
    (var_of : SimplifyPort.decl.Variable_.t -> variable)
    (kind_of : K.t -> flambda_kind)
    (subkind_of :
       K.With_subkind.t -> option (flambda_kind * param_subkind)),
    sets R -> lists -> makers R -> provers R ->
    comparisons R -> results Q -> result_makers R Q ->
    texts X -> binding_texts X -> definitions R name_of var_of kind_of ->
    environments R name_of subkind_of -> result_flags ->
    forall (good good' : Typing_env.t -> static_env -> env -> Prop)
      (behaviour : P.comparison_behaviour P.signed_or_unsigned)
      (dacc : DA.t) (term : Named.t) (dbg : Debuginfo.t)
      (arg1 : Simple.t) (arg1_ty : T.t) (arg2 : Simple.t)
      (arg2_ty : T.t) (x : Bound_var.t) (tenv : Typing_env.t)
      (arg1_m : simple) (ty1_m : flambda_type) (arg2_m : simple)
      (ty2_m : flambda_type) (x_m : variable),
      int_comp_inputs_read R dacc term behaviour arg1 arg1_ty arg2
        arg2_ty tenv arg1_m ty1_m arg2_m ty2_m ->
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
           result_binds good good' R x_m
             (Naked_number Kind_naked_immediate) tenv
             (comparison behaviour arg1_m arg2_m) r
           /\ does_not_reify r).
