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


(* The theorem here is about [simplify_block_set]
   (Simplify_binary_primitive.v), which simplifies a store to a field of a
   block. The Rocq text of the function keeps the term given and gives the
   result variable the type of the tagged immediate 0, which is how the
   compiler writes the unit value. README.md explains the terms reading,
   contract, model and Rocq text of Simplify. The proof is in
   SimplifyBlockSetProofs.v. This file follows no file of the compiler.

   If the function returns a result [r], [result_binds_as] and
   [does_not_reify] hold of [r], where [d] is the model's store ([block_set],
   FlambdaModelBlockSetRunsSpec.v) and the kind of the [Let] is [Value].
   [result_binds_as] (SimplifyBlockAccessContractsSpec.v) is [result_binds]
   with [block_result_term_reads] as the reading of the term of an Ok result
   (a result with a term): a load or a store of the model.

   The theorem assumes five groups of contracts: [texts]
   (SimplifyExprContractsSpec.v), [binding_texts] and [definitions]
   (SimplifyBindingSpec.v), [environments] (SimplifyTypingEnvContractsSpec.v),
   and [block_access] (SimplifyBlockAccessContractsSpec.v), of which the proof
   uses [type_this_tagged_zero], [named_of_term] and [text_create_unit]. The
   parameter [B] interprets tags, target integers and initialization or
   assignment marks ([block_readings]). The theorem assumes
   [block_set_inputs_read] for the accumulator and the store in [term], and
   [binds_premises] at the kind [Value], with [unit_type] selecting the types
   for which [binding_keeps] is assumed. *)

From Stdlib Require Import ZArith List.
From Simplify Require Import Port_monad Kit_laws.
Require Simplify.Simplify_binary_primitive.
From Simplify.decl Require Bound_var Debuginfo Downwards_acc Flambda
  Flambda2_types Flambda_kind Flambda_primitive Name Simple
  Simplified_named Simplify_primitive_result Target_ocaml_int Variable_.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaValueSpec FlambdaSemanticsSpec FlambdaSubkindSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar FlambdaTypingEnv.
From SimplifyAgainstModel Require Export
  SimplifyBlockAccessContractsSpec.
Import ListNotations.

Local Open Scope Z_scope.

(* [tenv] is a reading of the accumulator, and the term given is a
   primitive, with some debugging information, that has the store [d] as a
   reading ([block_set_reads]). *)
Definition block_set_inputs_read (R : readings) (B : block_readings)
    (dacc : DA.t) (term : Named.t) (tenv : Typing_env.t) (d : named)
    : Prop :=
  accumulator_reads R dacc tenv
  /\ exists (prim : P.t) (dbg0 : Debuginfo.t),
       term = Simplify.decl.Flambda.Prim prim dbg0
       /\ block_set_reads R B prim d.

(* [unit_type] holds of the type of the tagged immediate 0, the one type
   that the function may give the result variable. *)
Definition unit_type (ty_m : flambda_type) : Prop :=
  ty_m = this_tagged_immediate 0.

(* [term] is the term given to Simplify and [x] the result variable, with
   the reading [x_m]. The function uses only [dacc], [term] and [x]. *)
Definition simplify_block_set_binds_statement : Prop :=
  forall (R : readings) (X : expr_readings) (B : block_readings)
    (name_of : Simplify.decl.Name.t -> option name)
    (var_of : Simplify.decl.Variable_.t -> variable)
    (kind_of : K.t -> flambda_kind)
    (subkind_of :
       K.With_subkind.t -> option (flambda_kind * param_subkind)),
    texts X -> binding_texts X -> definitions R name_of var_of kind_of ->
    environments R name_of subkind_of -> block_access R ->
    forall (good good' : Typing_env.t -> static_env -> env -> Prop)
      (access_kind : P.Block_access_kind.t) (init : P.Init_or_assign.t)
      (field : Simplify.decl.Target_ocaml_int.t) (dacc : DA.t)
      (term : Named.t) (dbg : Debuginfo.t) (arg1 : Simple.t)
      (arg1_ty : T.t) (arg2 : Simple.t) (arg2_ty : T.t) (x : Bound_var.t)
      (tenv : Typing_env.t) (d : named) (x_m : variable),
      (* CR-someday mshinwell: This premise leaves out a store into a block
         of floats or into a mixed block, which the model does not have, and a
         store whose mark has no reading by [init_of] ([block_set_reads],
         SimplifyBlockAccessContractsSpec.v). *)
      block_set_inputs_read R B dacc term tenv d ->
      binds_premises R X var_of good good' dacc x tenv x_m d Value
        unit_type ->
      if_returns
        (Simplify.Simplify_binary_primitive.simplify_block_set
           access_kind init field dacc term dbg arg1 arg1_ty arg2 arg2_ty x)
        (fun r : SPR.t =>
           result_binds_as (block_result_term_reads R B) good good' R x_m
             Value tenv d r
           /\ does_not_reify r).
