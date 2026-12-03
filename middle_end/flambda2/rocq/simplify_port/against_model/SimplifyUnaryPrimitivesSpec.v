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


(* FOUR UNARY PRIMITIVES: RIGHT WHERE THE RESULT DOES NOT GO THROUGH A
   RELATION. One statement of each whole function of Simplify
   ([Simplify_unary_primitive]): [simplify_tag_immediate],
   [simplify_box_number], [simplify_is_int], [simplify_get_tag].

   REACH OF [simplify_is_int_correct] and [simplify_get_tag_correct]: SAYS
   NOTHING OF THE COMPILER UNDER ANY READING SATISFYING THE STATED
   COVERAGE AND CONDITIONS: each of them assumes
   [add_variable_no_singleton_answer] of [unary_makers] (coverage and
   conditions: the whole tagged type whose inner naked-immediate alias
   holds tagged 0, and the public accumulator read as the empty
   nonbottom model environment, with the chosen variable given no type);
   [prove_is_int_proved] of [unary_provers] (coverage and conditions:
   the alias of the null constant and the empty environment), which fail
   separately or cannot hold together, as specified in their respective
   entries (README.md, the section CLAIMS THAT DO NOT HOLD OF THE
   COMPILER). A reading outside an entry's coverage and conditions is
   not classified by that entry; another entry may still apply.

   REACH OF [simplify_tag_immediate_correct] and
   [simplify_box_number_correct]: SAYS NOTHING OF THE COMPILER UNDER ANY
   READING SATISFYING THE STATED COVERAGE AND CONDITIONS: each of them
   assumes [add_variable_no_singleton_answer] of [unary_makers]
   (coverage and conditions: the whole tagged type whose inner
   naked-immediate alias holds tagged 0, and the public accumulator read
   as the empty nonbottom model environment, with the chosen variable
   given no type), which fails as specified in its entry (README.md, the
   section CLAIMS THAT DO NOT HOLD OF THE COMPILER). A reading outside
   an entry's coverage and conditions is not classified by that entry;
   another entry may still apply.

   ON RUNS: reach not shown. On runs of Simplify on the tree's test
   units (a count outside this tree, at the default flags: 975 units
   simplified), the following counts are of
   checked calls on which the cited checker reports no failure among its
   selected checks of these statements and of their twins of the [Let]
   (SimplifyUnaryBindsSpec.v), counted together: 1256 of the 1272 calls
   of [simplify_tag_immediate] that were checked (of 1712; with the
   bound 33000 on the checker's work in a unit), all 168 of
   [simplify_box_number],
   153 of the 159 of [simplify_is_int] (with or without [variant_only]:
   the count does not split them) and all 36 of [simplify_get_tag]; on
   the 22 others the environment does not read as one of the model's (a
   type that the model has not), and there [typing_env_fits] and the
   other premises on the environment are not decided; elsewhere
   [typing_env_fits] is decided of the environment read. The claims of
   the groups of contracts are not counted, and [binding_keeps] of the
   twins is decided only in part.

   Under the readings and the groups of contracts that each statement
   shows (SimplifyReadingsSpec.v, SimplifyContractsSpec.v,
   SimplifyAccumulatorContractsSpec.v, SimplifyUnaryContractsSpec.v): if
   the inputs read as the model's, the argument has its type in the
   model's sense ([argument_type]), for [Is_int] and [Get_tag] that type
   is a well-formed input of the prover ([well_formed_input]), and the
   function returns, then its
   result reads as a decision that is right of the model's term of the
   primitive (SimplifyOutcomeSpec.v): the primitive stays and every
   value of it has the type that the variable gets, or the [Let] is
   [Invalid]; OR, in the relational cases named below, the result holds
   the primitive that was given, and nothing is said of the type that
   its variable gets nor of what the accumulator has become.

   NOT COVERED: THE RELATIONAL CASES, [Is_int] with [variant_only] and
   [Get_tag] where the prover does not prove the argument an immediate.
   There Simplify gives the variable a type that says that it is the
   result of the relation on the argument, and the argument a type that
   names the variable: the typing environment adds both through the
   meet (types/flambda2_types.ml, [add_is_int_relation] and
   [add_get_tag_relation]), which may make it bottom, and the model
   states the type of the value of the relation for the pure evaluation
   only, and has no statement that the environment with the two
   equations is satisfied. Of those cases the statements say only
   [kept_type_not_read]: the term is kept, and nothing is said of the
   type. THE CONCLUSION SHOWS IT: it is a disjunction, and its second
   part is that.

   NOT COVERED: AN ACCUMULATOR WHOSE TYPING ENVIRONMENT IS BOTTOM: each
   statement has the premise that the environment of the model that the
   accumulator reads as is not bottom ([Typing_env.is_bottom]); of a
   bottom environment the compiler answers the bottom type for every
   variable, and for a symbol that has an equation
   (types/env/typing_env.ml 472).

   THE VARIABLE OF THE RESULT IS FRESH: each statement has the premise
   that the accumulator has no type for it ([type_of_variable]).
   Simplify's binders are fresh; the model's statements for a [Let]
   have the same premise.

   NOT HERE: [simplify_is_null], which is relational in every case;
   the other unary primitives; the reification that [Simplify_named]
   makes after; what the caller does with the result.

   The limits of every theorem over the contracts are in the head of
   SimplifyContractsSpec.v. The proofs are in
   SimplifyUnaryPrimitivesProofs.v.

   This file follows no file of the compiler: it names the functions of
   the Rocq text of Simplify, and writes out none of them. *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2 Require FlambdaModel FlambdaPrimitiveModel.
From OxCamlFlambda2Types Require FlambdaTypeGrammar FlambdaTypingEnv
  FlambdaProversSpec FlambdaSimplifyPrimitivesSpec.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Simplify_unary_primitive.
From SimplifyPort.decl Require Alloc_mode Bound_var Debuginfo Flambda
  Flambda2_types
  Flambda_kind Or_invalid Simple Simplified_named
  Simplify_primitive_result.
From SimplifyPortAgainstModel Require Export SimplifyAccumulatorContractsSpec
  SimplifyUnaryContractsSpec.
Import ListNotations.

(* A result of Simplify reads as a decision that is right of [d]. *)
Definition result_correct (R : readings) (term : Named.t) (x : Bound_var.t)
    (tenv : FlambdaTypingEnv.Typing_env.t) (d : FlambdaModel.named)
    (r : SPR.t) : Prop :=
  exists a : decision, result_reads R term x r a /\ decision_correct tenv d a.

(* NOT COVERED: the relation goes through the meet. The result is not
   Invalid and holds the primitive that Simplify was given, with its
   debugging information: the term is kept. NOTHING IS SAID OF THE TYPE
   THAT THE VARIABLE GETS, nor of the type that the argument gets. This
   excludes an Invalid result and a rewritten one, but allows any type
   and any change of the accumulator: IT IS NOT A PROOF ABOUT THE
   RELATION. *)
Definition kept_type_not_read (term : Named.t) (r : SPR.t) : Prop :=
  match r with
  | SimplifyPort.decl.Simplified_named.Simplified simplified =>
    match SPR.simplified_named simplified with
    | SimplifyPort.decl.Or_invalid.Ok sn =>
      exists (prim : P.t) (dbg : Debuginfo.t),
        term = SimplifyPort.decl.Flambda.Prim prim dbg
        /\ SimplifyPort.decl.Simplified_named.named sn
           = SimplifyPort.decl.Simplified_named.Prim prim dbg
    | SimplifyPort.decl.Or_invalid.Invalid => False
    end
  | SimplifyPort.decl.Simplified_named.Rewritten _ => False
  end.

(* [term] is the term that Simplify is given, [arg] its argument, [x]
   the variable of the result. The model's term is [Tag_immediate] on
   what the argument reads as. *)
Definition simplify_tag_immediate_correct_statement : Prop :=
  forall R : readings,
    makers R -> unary_makers R ->
    forall (dacc : DA.t) (term : Named.t) (arg : Simple.t) (arg_ty : T.t)
      (x : Bound_var.t) (tenv : FlambdaTypingEnv.Typing_env.t)
      (arg_m : FlambdaModel.simple)
      (ty_m : FlambdaTypeGrammar.flambda_type),
      let d :=
        FlambdaModel.Prim
          (FlambdaPrimitiveModel.Unary FlambdaPrimitiveModel.Tag_immediate)
          [arg_m]
      in
      unary_inputs_read R dacc term arg arg_ty tenv d arg_m ty_m ->
      FlambdaSimplifyPrimitivesSpec.argument_type tenv arg_m ty_m ->
      FlambdaTypingEnv.Typing_env.is_bottom tenv = false ->
      type_of_variable R dacc x = None ->
      if_returns
        (SimplifyPort.Simplify_unary_primitive.simplify_tag_immediate dacc
           term arg arg_ty x)
        (fun r : SPR.t => result_correct R term x tenv d r).

(* The same of [Box_number] of the kind [kind], with any allocation
   mode. The model's [Box_number] has no allocation mode, and the value
   that it makes has no identity; the type that Simplify gives may have
   any mode, which the model's meaning of the type does not read. *)
Definition simplify_box_number_correct_statement : Prop :=
  forall R : readings,
    makers R -> unary_makers R ->
    forall (kind : K.Boxable_number.t)
      (alloc_mode : Alloc_mode.For_allocations.t) (dacc : DA.t)
      (term : Named.t) (arg : Simple.t) (arg_ty : T.t) (x : Bound_var.t)
      (tenv : FlambdaTypingEnv.Typing_env.t)
      (arg_m : FlambdaModel.simple)
      (ty_m : FlambdaTypeGrammar.flambda_type),
      let d :=
        FlambdaModel.Prim
          (FlambdaPrimitiveModel.Unary
             (FlambdaPrimitiveModel.Box_number (boxable_of_compiler kind)))
          [arg_m]
      in
      unary_inputs_read R dacc term arg arg_ty tenv d arg_m ty_m ->
      FlambdaSimplifyPrimitivesSpec.argument_type tenv arg_m ty_m ->
      FlambdaTypingEnv.Typing_env.is_bottom tenv = false ->
      type_of_variable R dacc x = None ->
      if_returns
        (SimplifyPort.Simplify_unary_primitive.simplify_box_number kind
           alloc_mode dacc term arg arg_ty x)
        (fun r : SPR.t => result_correct R term x tenv d r).

(* [Is_int]. WITHOUT [variant_only] THE RESULT IS RIGHT, whatever the
   prover answers. With it, the case is relational: NOT COVERED. *)
Definition simplify_is_int_correct_statement : Prop :=
  forall R : readings,
    accumulator R -> makers R -> unary_makers R -> unary_provers R ->
    forall (variant_only : bool) (dacc : DA.t) (term : Named.t)
      (arg : Simple.t) (arg_ty : T.t) (x : Bound_var.t)
      (tenv : FlambdaTypingEnv.Typing_env.t)
      (arg_m : FlambdaModel.simple)
      (ty_m : FlambdaTypeGrammar.flambda_type),
      let d :=
        FlambdaModel.Prim
          (FlambdaPrimitiveModel.Unary
             (FlambdaPrimitiveModel.Is_int variant_only))
          [arg_m]
      in
      unary_inputs_read R dacc term arg arg_ty tenv d arg_m ty_m ->
      FlambdaSimplifyPrimitivesSpec.argument_type tenv arg_m ty_m ->
      FlambdaProversSpec.well_formed_input tenv ty_m ->
      FlambdaTypingEnv.Typing_env.is_bottom tenv = false ->
      type_of_variable R dacc x = None ->
      if_returns
        (SimplifyPort.Simplify_unary_primitive.simplify_is_int variant_only
           dacc term arg arg_ty x)
        (fun r : SPR.t =>
           result_correct R term x tenv d r
           \/ (variant_only = true /\ kept_type_not_read term r)).

(* [Get_tag]. Where the prover proves the argument an immediate the
   result is Invalid, and that is right; a result that is Invalid is
   never [kept_type_not_read]. Otherwise the case is relational: NOT
   COVERED. *)
Definition simplify_get_tag_correct_statement : Prop :=
  forall R : readings,
    accumulator R -> makers R -> unary_makers R -> unary_provers R ->
    forall (dacc : DA.t) (term : Named.t) (arg : Simple.t) (arg_ty : T.t)
      (x : Bound_var.t) (tenv : FlambdaTypingEnv.Typing_env.t)
      (arg_m : FlambdaModel.simple)
      (ty_m : FlambdaTypeGrammar.flambda_type),
      let d :=
        FlambdaModel.Prim
          (FlambdaPrimitiveModel.Unary FlambdaPrimitiveModel.Get_tag)
          [arg_m]
      in
      unary_inputs_read R dacc term arg arg_ty tenv d arg_m ty_m ->
      FlambdaSimplifyPrimitivesSpec.argument_type tenv arg_m ty_m ->
      FlambdaProversSpec.well_formed_input tenv ty_m ->
      FlambdaTypingEnv.Typing_env.is_bottom tenv = false ->
      type_of_variable R dacc x = None ->
      if_returns
        (SimplifyPort.Simplify_unary_primitive.simplify_get_tag dacc term arg
           arg_ty x)
        (fun r : SPR.t =>
           result_correct R term x tenv d r \/ kept_type_not_read term r).
