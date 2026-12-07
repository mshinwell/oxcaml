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


(* [Tagged_comp.simplify] handles both forms of comparison of tagged
   immediates. [Tagged_comp] is an instance of [Binary_arith_like]. The
   theorem is proved in SimplifyIntCompTaggedBindsProofs.v.
   README.md explains the terms reading, contract, model
   and Rocq text of Simplify, and the other common terms used here.

   If the function returns a result [r], [r] satisfies [does_not_reify], and
   [result_binds] holds of [r] at the kind of naked immediates, for the
   model's comparison of [arg1_m] and [arg2_m], the readings of the
   arguments.

   The theorem assumes the twelve groups of contracts in its statement. It
   assumes that the inputs have readings ([int_comp_inputs_read]), including
   that, if the calls that fetch the typing environment of [dacc] return,
   that environment has the reading [tenv]. It assumes [width_is_64] of
   [dacc]. Both argument types must satisfy [answer_fits] and
   [well_formed_input]. By [argument_typed], each argument's type may be
   that of a simple whose canonical alias in [tenv] at the normal name mode
   is the argument. The theorem assumes [binds_premises] with
   [naked_immediates_of_a_list] as its [may_give] predicate. *)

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
From SimplifyAgainstModel Require Export SimplifyResultBindsSpec.
Import ListNotations.

(* [term] is the input comparison. The theorem assumes that the result
   variable [x] has the reading [x_m]. *)
Definition simplify_comp_tagged_binds_statement : Prop :=
  forall (R : readings) (Q : result_readings) (X : expr_readings)
    (name_of : Simplify.decl.Name.t -> option name)
    (var_of : Simplify.decl.Variable_.t -> variable)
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
      (* CR-someday mshinwell: [width_is_64] excludes any other machine width
         that the environment of [dacc] gives. On either argument type,
         [answer_fits] excludes a known answer of the prover of tagged
         immediates whose set has, under [contents_of], a number that fails
         [fits]. See SimplifyReadingsSpec.v. *)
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
