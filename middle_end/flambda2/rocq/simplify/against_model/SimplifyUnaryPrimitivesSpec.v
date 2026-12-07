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


(* The four statements here are about four functions of
   Simplify_unary_primitive.v in the Rocq text of Simplify:
   [simplify_tag_immediate], [simplify_box_number], [simplify_is_int] and
   [simplify_get_tag]. README.md explains the terms reading, contract, model
   and Rocq text of Simplify. The proofs are in
   SimplifyUnaryPrimitivesProofs.v.

   If the function returns, the result of [simplify_tag_immediate] and
   [simplify_box_number] has a reading as a decision that [decision_correct]
   accepts for the model's term of the primitive ([result_correct]). For
   [Is_int], if [variant_only] is true, the conclusion also allows a result
   that keeps the primitive and its debugging information
   ([kept_type_not_read]); for [Get_tag] it allows the same alternative with
   no guard. Simplify adds a relation between the result variable and the
   argument through the meet for [Is_int] with [variant_only], and for
   [Get_tag] where the prover does not prove the argument an immediate.

   Each statement assumes groups of contracts, including [unary_makers]
   (SimplifyUnaryContractsSpec.v). It assumes that the inputs have readings,
   with [tenv] a reading of the accumulator ([unary_inputs_read]), and that
   the argument has its type in the model's sense ([argument_type]). For
   [Is_int] and [Get_tag] it assumes that this type and the types of [tenv]
   are well formed ([well_formed_input]). Last, it assumes that [tenv] is
   not bottom and that the accumulator has no type for the result variable
   ([type_of_variable]), as Simplify's binders are fresh. *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2 Require FlambdaTermLanguage FlambdaPrimitive.
From OxCamlFlambda2Types Require FlambdaTypeGrammar FlambdaTypingEnv
  FlambdaProversSpec FlambdaSimplifyPrimitivesSpec.
From Simplify Require Import Port_monad Kit_laws.
Require Simplify.Simplify_unary_primitive.
From Simplify.decl Require Alloc_mode Bound_var Debuginfo Flambda
  Flambda2_types
  Flambda_kind Or_invalid Simple Simplified_named
  Simplify_primitive_result.
From SimplifyAgainstModel Require Export SimplifyAccumulatorContractsSpec
  SimplifyUnaryContractsSpec.
Import ListNotations.

(* The result has a reading as a decision that [decision_correct]
   (SimplifyOutcomeSpec.v) accepts for [d]. *)
Definition result_correct (R : readings) (term : Named.t) (x : Bound_var.t)
    (tenv : FlambdaTypingEnv.Typing_env.t) (d : FlambdaTermLanguage.named)
    (r : SPR.t) : Prop :=
  exists a : decision, result_reads R term x r a /\ decision_correct tenv d a.

(* The conclusion where the relation goes through the meet: the result is
   neither Invalid nor rewritten, and its term is the primitive of [term]
   with its debugging information. It allows any change of the types. *)
Definition kept_type_not_read (term : Named.t) (r : SPR.t) : Prop :=
  match r with
  | Simplify.decl.Simplified_named.Simplified simplified =>
    match SPR.simplified_named simplified with
    | Simplify.decl.Or_invalid.Ok sn =>
      exists (prim : P.t) (dbg : Debuginfo.t),
        term = Simplify.decl.Flambda.Prim prim dbg
        /\ Simplify.decl.Simplified_named.named sn
           = Simplify.decl.Simplified_named.Prim prim dbg
    | Simplify.decl.Or_invalid.Invalid => False
    end
  | Simplify.decl.Simplified_named.Rewritten _ => False
  end.

(* [term] is the term given to Simplify, [arg] its argument and [x] the
   result variable. [d] is the model's [Tag_immediate] on the reading
   [arg_m] of the argument. *)
Definition simplify_tag_immediate_correct_statement : Prop :=
  forall R : readings,
    makers R -> unary_makers R ->
    forall (dacc : DA.t) (term : Named.t) (arg : Simple.t) (arg_ty : T.t)
      (x : Bound_var.t) (tenv : FlambdaTypingEnv.Typing_env.t)
      (arg_m : FlambdaIdentifiers.simple)
      (ty_m : FlambdaTypeGrammar.flambda_type),
      let d :=
        FlambdaTermLanguage.Prim
          (FlambdaPrimitive.Unary FlambdaPrimitive.Tag_immediate)
          [arg_m]
      in
      unary_inputs_read R dacc term arg arg_ty tenv d arg_m ty_m ->
      FlambdaSimplifyPrimitivesSpec.argument_type tenv arg_m ty_m ->
      (* CR-someday mshinwell: This premise, and the same premise of the three
         statements below, exclude a bottom reading [tenv] of the accumulator.
         In a bottom compiler environment, if lookup finds the name in the
         current names-to-types map, it returns the bottom type of the stored
         type's kind (types/env/typing_env.ml 472). *)
      FlambdaTypingEnv.Typing_env.is_bottom tenv = false ->
      type_of_variable R dacc x = None ->
      if_returns
        (Simplify.Simplify_unary_primitive.simplify_tag_immediate dacc
           term arg arg_ty x)
        (fun r : SPR.t => result_correct R term x tenv d r).

(* The statement is the same for [Box_number] of the kind [kind], with any
   allocation mode. The model's [Box_number] has no allocation mode and makes
   a value with no identity; the model's meaning of a type ignores its mode. *)
Definition simplify_box_number_correct_statement : Prop :=
  forall R : readings,
    makers R -> unary_makers R ->
    forall (kind : K.Boxable_number.t)
      (alloc_mode : Alloc_mode.For_allocations.t) (dacc : DA.t)
      (term : Named.t) (arg : Simple.t) (arg_ty : T.t) (x : Bound_var.t)
      (tenv : FlambdaTypingEnv.Typing_env.t)
      (arg_m : FlambdaIdentifiers.simple)
      (ty_m : FlambdaTypeGrammar.flambda_type),
      let d :=
        FlambdaTermLanguage.Prim
          (FlambdaPrimitive.Unary
             (FlambdaPrimitive.Box_number (boxable_of_compiler kind)))
          [arg_m]
      in
      unary_inputs_read R dacc term arg arg_ty tenv d arg_m ty_m ->
      FlambdaSimplifyPrimitivesSpec.argument_type tenv arg_m ty_m ->
      FlambdaTypingEnv.Typing_env.is_bottom tenv = false ->
      type_of_variable R dacc x = None ->
      if_returns
        (Simplify.Simplify_unary_primitive.simplify_box_number kind
           alloc_mode dacc term arg arg_ty x)
        (fun r : SPR.t => result_correct R term x tenv d r).

(* The statement is the same for [Is_int]. Without [variant_only] the
   result is right, whatever the prover answers. *)
Definition simplify_is_int_correct_statement : Prop :=
  forall R : readings,
    accumulator R -> makers R -> unary_makers R -> unary_provers R ->
    forall (variant_only : bool) (dacc : DA.t) (term : Named.t)
      (arg : Simple.t) (arg_ty : T.t) (x : Bound_var.t)
      (tenv : FlambdaTypingEnv.Typing_env.t)
      (arg_m : FlambdaIdentifiers.simple)
      (ty_m : FlambdaTypeGrammar.flambda_type),
      let d :=
        FlambdaTermLanguage.Prim
          (FlambdaPrimitive.Unary
             (FlambdaPrimitive.Is_int variant_only))
          [arg_m]
      in
      unary_inputs_read R dacc term arg arg_ty tenv d arg_m ty_m ->
      FlambdaSimplifyPrimitivesSpec.argument_type tenv arg_m ty_m ->
      FlambdaProversSpec.well_formed_input tenv ty_m ->
      FlambdaTypingEnv.Typing_env.is_bottom tenv = false ->
      type_of_variable R dacc x = None ->
      if_returns
        (Simplify.Simplify_unary_primitive.simplify_is_int variant_only
           dacc term arg arg_ty x)
        (fun r : SPR.t =>
           result_correct R term x tenv d r
           (* CR-someday mshinwell: With [variant_only], Simplify adds the
              relation through the meet ([add_is_int_relation],
              types/flambda2_types.ml), which may make the environment
              bottom; the second disjunct requires only [kept_type_not_read].
              The model has no statement that the environment with the two
              equations is satisfied. *)
           \/ (variant_only = true /\ kept_type_not_read term r)).

(* The statement is the same for [Get_tag]. Where the prover proves the
   argument an immediate the result is Invalid, which is right; an Invalid
   result never satisfies [kept_type_not_read]. *)
Definition simplify_get_tag_correct_statement : Prop :=
  forall R : readings,
    accumulator R -> makers R -> unary_makers R -> unary_provers R ->
    forall (dacc : DA.t) (term : Named.t) (arg : Simple.t) (arg_ty : T.t)
      (x : Bound_var.t) (tenv : FlambdaTypingEnv.Typing_env.t)
      (arg_m : FlambdaIdentifiers.simple)
      (ty_m : FlambdaTypeGrammar.flambda_type),
      let d :=
        FlambdaTermLanguage.Prim
          (FlambdaPrimitive.Unary FlambdaPrimitive.Get_tag)
          [arg_m]
      in
      unary_inputs_read R dacc term arg arg_ty tenv d arg_m ty_m ->
      FlambdaSimplifyPrimitivesSpec.argument_type tenv arg_m ty_m ->
      FlambdaProversSpec.well_formed_input tenv ty_m ->
      FlambdaTypingEnv.Typing_env.is_bottom tenv = false ->
      type_of_variable R dacc x = None ->
      if_returns
        (Simplify.Simplify_unary_primitive.simplify_get_tag dacc term arg
           arg_ty x)
        (fun r : SPR.t =>
           (* CR-someday mshinwell: Where the prover does not prove the
              argument an immediate, Simplify adds the relation through the
              meet ([add_get_tag_relation], types/flambda2_types.ml); the
              second disjunct requires only [kept_type_not_read]. The model
              has no statement that the environment with the two equations
              is satisfied. *)
           result_correct R term x tenv d r \/ kept_type_not_read term r).
