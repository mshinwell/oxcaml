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


(* The theorems here are about [simplify_mutable_block_load]
   (Simplify_unary_primitive.v), which simplifies a load from a field of a
   block. The dispatcher of the unary primitives calls it for a load marked
   [Mutable] only. If [Simple.is_const] answers yes of the argument, the
   function answers Invalid; otherwise it keeps the term given and gives the
   result variable the unknown type of the result kind of the primitive.
   README.md explains the terms
   reading, contract, model and Rocq text of Simplify, and the definitions
   [result_binds], [does_not_reify] and [binds_premises]. The proofs are in
   SimplifyMutableBlockLoadProofs.v.

   [simplify_mutable_load_binds_statement]: if the function returns a
   result [r], [does_not_reify] holds of [r], and so does [result_binds_as]
   (SimplifyBlockAccessContractsSpec.v) for the model's load [block_load]
   (FlambdaModelBlockLoadRunsSpec.v) at the kind [Value]. [result_binds_as]
   is [result_binds] with the reading of the term of a result as a
   parameter; here it is [block_result_term_reads], which covers a load or
   a store, to which [result_term_reads] gives no reading. The theorem
   assumes six groups of contracts, that the inputs have readings
   ([block_load_inputs_read]), and [binds_premises] with [unknown_value].
   It asks nothing of the type of the argument or of the mark of the load.

   [result_binds_as_itself_statement]: [result_binds] is [result_binds_as]
   at [result_term_reads]. *)

From Stdlib Require Import ZArith List.
From Simplify Require Import Port_monad Kit_laws.
Require Simplify.Simplify_unary_primitive.
From Simplify.decl Require Bound_var Debuginfo Downwards_acc Flambda
  Flambda2_types Flambda_kind Flambda_primitive Mutability Name Simple
  Simplified_named Simplify_primitive_result Target_ocaml_int Variable_.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaValueSpec FlambdaSemanticsSpec FlambdaSubkindSpec.
From OxCamlFlambda2 Require FlambdaPrimitiveModel.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar FlambdaTypingEnv.
From SimplifyAgainstModel Require Export
  SimplifyBlockAccessContractsSpec.
Import ListNotations.

(* [dacc] and [arg] have the readings [tenv] and [arg_m]. [term] is the load
   [original_prim] with debugging information. Its mark is [mut]; its access
   kind, field and argument have the readings [kind_m], [field_m], [arg_m]. *)
Definition block_load_inputs_read (R : readings) (B : block_readings)
    (dacc : DA.t) (term : Named.t) (original_prim : P.t) (arg : Simple.t)
    (tenv : Typing_env.t)
    (kind_m : FlambdaPrimitiveModel.block_access_kind)
    (mut : Simplify.decl.Mutability.t) (field_m : Z) (arg_m : simple)
    : Prop :=
  accumulator_reads R dacc tenv
  /\ simple_reads R arg arg_m
  /\ exists (kind : P.Block_access_kind.t)
       (field : Simplify.decl.Target_ocaml_int.t) (a : Simple.t)
       (dbg0 : Debuginfo.t),
       original_prim = P.Unary (P.Block_load kind mut field) a
       /\ term = Simplify.decl.Flambda.Prim original_prim dbg0
       (* CR-someday mshinwell: This conjunct leaves out the loads from a
          block of floats or from a mixed block, which the model does not
          have: [access_kind_of_compiler] gives them no access kind. *)
       /\ access_kind_of_compiler B kind = Some kind_m
       /\ int_of B field = field_m
       /\ simple_reads R a arg_m.

(* The model's type [unknown Value]. Here [binds_premises] requires
   [binding_keeps] for every type of the compiler with this reading. *)
Definition unknown_value (ty_m : flambda_type) : Prop :=
  ty_m = unknown Value.

(* [term] is the term given to Simplify and [original_prim] its primitive;
   [x] is the result variable, with the reading [x_m], and [d] the model's
   load. The function does not use [access_kind] and [field]. *)
Definition simplify_mutable_load_binds_statement : Prop :=
  forall (R : readings) (X : expr_readings) (B : block_readings)
    (name_of : Simplify.decl.Name.t -> option name)
    (var_of : Simplify.decl.Variable_.t -> variable)
    (kind_of : K.t -> flambda_kind)
    (subkind_of :
       K.With_subkind.t -> option (flambda_kind * param_subkind)),
    makers R -> texts X -> binding_texts X ->
    definitions R name_of var_of kind_of ->
    environments R name_of subkind_of -> block_access R ->
    forall (good good' : Typing_env.t -> static_env -> env -> Prop)
      (access_kind : P.Block_access_kind.t)
      (field : Simplify.decl.Target_ocaml_int.t) (original_prim : P.t)
      (dacc : DA.t) (term : Named.t) (dbg : Debuginfo.t) (arg : Simple.t)
      (arg_ty : T.t) (x : Bound_var.t) (tenv : Typing_env.t)
      (kind_m : FlambdaPrimitiveModel.block_access_kind)
      (mut : Simplify.decl.Mutability.t) (field_m : Z) (arg_m : simple)
      (x_m : variable),
      let d :=
        block_load kind_m (mutability_of_compiler mut) field_m arg_m
      in
      block_load_inputs_read R B dacc term original_prim arg tenv kind_m
        mut field_m arg_m ->
      binds_premises R X var_of good good' dacc x tenv x_m d Value
        unknown_value ->
      if_returns
        (Simplify.Simplify_unary_primitive.simplify_mutable_block_load
           access_kind field original_prim dacc term dbg arg arg_ty x)
        (fun r : SPR.t =>
           result_binds_as (block_result_term_reads R B) good good' R x_m
             Value tenv d r
           /\ does_not_reify r).

(* [result_binds] and [result_binds_as] differ only in the reading of the
   term of a result. *)
Definition result_binds_as_itself_statement : Prop :=
  forall (good good' : Typing_env.t -> static_env -> env -> Prop)
    (R : readings) (x_m : variable) (kind : flambda_kind)
    (tenv : Typing_env.t) (d : named) (r : SPR.t),
    result_binds good good' R x_m kind tenv d r
    <-> result_binds_as (result_term_reads R) good good' R x_m kind tenv d
          r.
