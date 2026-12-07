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


(* The theorem here, proved in SimplifyBinaryPrimitiveProofs.v, is about
   [simplify_binary_primitive] (Simplify_binary_primitive.v), the dispatcher
   for binary primitives.
   README.md explains the terms reading, contract, model, Rocq text of
   Simplify, accumulator and covered.

   If the function returns a result [r], [binary_answer] holds of [r]. For
   the arithmetic and the comparison of tagged immediates and for physical
   equality, this is the conclusion of the theorem of
   SimplifyIntArithTaggedSpec.v, SimplifyIntCompTaggedSpec.v or
   SimplifyPhysEqualSpec.v: [r] has a reading as a decision that is correct
   for the model's term of the primitive ([binary_correct]). For every other
   primitive the conclusion is [True].

   The theorem assumes the ten groups of contracts that those three theorems
   take. It assumes [accumulator_reads] of [dacc] and [tenv], that the
   arguments and their types have readings, and that the primitive given to
   Simplify is [prim] on two simples with the same readings as the
   arguments. It assumes [argument_type] and [well_formed_input] of each
   argument's type, that [tenv] is not bottom, and that [type_of_variable]
   gives the result variable no type in [dacc]. The remaining premises
   depend on the primitive ([binary_premises]).

   This file transcribes no file of the compiler: it names functions of the
   Rocq text of Simplify and writes out none of them. *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2 Require FlambdaTermLanguage.
From OxCamlFlambda2Types Require FlambdaTypeGrammar FlambdaTypingEnv
  FlambdaProversSpec FlambdaSimplifyPrimitivesSpec.
From Simplify Require Import Port_monad Kit_laws.
Require Simplify.Simplify_binary_primitive.
From Simplify.decl Require Bound_var Debuginfo Downwards_acc Flambda
  Flambda2_types Flambda_kind Flambda_primitive Simple
  Simplify_primitive_result.
From SimplifyAgainstModel Require Export SimplifyIntArithTaggedSpec
  SimplifyIntCompTaggedSpec SimplifyPhysEqualSpec.

(* Why a case is not covered. *)
Inductive binary_gap : Type :=
  (* The model has the primitive, but no theorem of this folder is about
     the function that Simplify calls for it, or this theorem does not use
     the one that is ([simplify_block_set_binds], SimplifyBlockSetSpec.v). *)
  | No_theorem_yet
  (* The model does not have the primitive. *)
  | Not_in_the_model.

(* The conclusion for a primitive that is not covered, for the reason [g]. *)
Definition binary_not_covered (g : binary_gap) : Prop := True.

(* Wherever [recover_comparison_primitive] returns, it returns [None].
   Before it dispatches, Simplify calls it to look for a test of the result
   of a three-way comparison that it has recorded. *)
Definition recovers_nothing (dacc : DA.t) (prim : P.binary_primitive)
    (arg1 arg2 : Simple.t) : Prop :=
  if_returns
    (Simplify.Simplify_binary_primitive.recover_comparison_primitive
       dacc prim arg1 arg2)
    (fun answer : option P.t => answer = None).

(* The premises of the dispatcher that depend on the primitive.
   [numbers_fit] is [width_is_64] and [answer_fits] of each argument type. *)
Definition binary_premises (R : readings) (dacc : DA.t)
    (prim : P.binary_primitive) (arg1 : Simple.t) (arg1_ty : T.t)
    (arg2 : Simple.t) (arg2_ty : T.t)
    (ty1_m ty2_m : FlambdaTypeGrammar.flambda_type) : Prop :=
  (* CR-someday mshinwell: The arms for tagged immediates require that every
     machine width returned for [dacc] is 64 bits, and that every number of
     a known set that the prover of tagged immediates returns for an
     argument type satisfies [fits]. *)
  let numbers_fit :=
    width_is_64 dacc
    /\ answer_fits R dacc arg1_ty
    /\ answer_fits R dacc arg2_ty
  in
  match prim with
  | P.Int_arith_ K.Standard_int.Tagged_immediate _ => numbers_fit
  (* CR-someday mshinwell: This arm and the arm of [P.Phys_equal] leave out
     runs in which [recover_comparison_primitive] returns a primitive. *)
  | P.Int_comp K.Standard_int.Tagged_immediate (P.Yielding_bool _) =>
    numbers_fit /\ recovers_nothing dacc prim arg1 arg2
  | P.Int_comp K.Standard_int.Tagged_immediate
      (P.Yielding_int_like_compare_functions _) =>
    numbers_fit
  (* CR-someday mshinwell: This arm also leaves out two arguments whose
     types are both the alias type of the poison constant of one kind. *)
  | P.Phys_equal _ =>
    ~ two_poisons_of_one_kind ty1_m ty2_m
    /\ recovers_nothing dacc prim arg1 arg2
  | _ => True
  end.

(* [r] has a reading as a decision that is correct for the model's term [d]
   (SimplifyOutcomeSpec.v): the conclusion of each of the three theorems. *)
Definition binary_correct (R : readings) (term : Named.t) (x : Bound_var.t)
    (tenv : FlambdaTypingEnv.Typing_env.t) (d : FlambdaTermLanguage.named)
    (r : SPR.t) : Prop :=
  exists a : decision,
    result_reads R term x r a /\ decision_correct tenv d a.

(* The conclusion for each binary primitive: [binary_correct] for the
   model's term of the primitive on [arg1_m] and [arg2_m], the readings of
   the arguments, or [binary_not_covered] with the reason. *)
Definition binary_answer (R : readings) (prim : P.binary_primitive)
    (arg1_m arg2_m : FlambdaIdentifiers.simple) (term : Named.t)
    (x : Bound_var.t) (tenv : FlambdaTypingEnv.Typing_env.t) (r : SPR.t)
    : Prop :=
  let right (d : FlambdaTermLanguage.named) := binary_correct R term x tenv d r in
  match prim with
  (* SimplifyIntArithTaggedSpec.v *)
  | P.Int_arith_ K.Standard_int.Tagged_immediate op =>
    right (arith op arg1_m arg2_m)
  (* SimplifyIntCompTaggedSpec.v *)
  | P.Int_comp K.Standard_int.Tagged_immediate behaviour =>
    right (comparison behaviour arg1_m arg2_m)
  (* SimplifyPhysEqualSpec.v *)
  | P.Phys_equal test => right (phys_equal test arg1_m arg2_m)
  (* CR-someday mshinwell: For the primitives of the next two arms the
     conclusion is [True]: this theorem uses no theorem about the function
     that Simplify calls for them, or the model does not have them. *)
  | P.Int_arith_ _ _ | P.Int_comp _ _ | P.Int_shift _ _
  | P.Array_load _ _ _ | P.String_or_bigstring_load _ _
  | P.Block_set _ _ _ =>
    binary_not_covered No_theorem_yet
  | P.Float_arith_ _ _ | P.Float_comp _ _ | P.Bigarray_load _ _ _
  | P.Bigarray_get_alignment _ | P.Atomic_load _ _ | P.Poke _
  | P.Read_offset _ _ =>
    binary_not_covered Not_in_the_model
  end.

(* [original_prim] is [prim] on two simples [a1] and [a2] with the same
   readings as the arguments, and the conclusion is about the term of that
   primitive with the debugging information [dbg]. [ty1_m] and [ty2_m] are
   the readings of the types of the arguments. *)
Definition binary_primitive_correct_statement : Prop :=
  forall (R : readings) (Q : result_readings),
    numbers R -> sets R -> lists -> makers R -> provers R ->
    comparisons R -> results Q -> result_makers R Q ->
    accumulator R -> physical_equality R ->
    forall (dacc : DA.t) (original_prim : P.t) (prim : P.binary_primitive)
      (a1 a2 arg1 : Simple.t) (arg1_ty : T.t) (arg2 : Simple.t)
      (arg2_ty : T.t) (dbg : Debuginfo.t) (x : Bound_var.t)
      (tenv : FlambdaTypingEnv.Typing_env.t)
      (arg1_m : FlambdaIdentifiers.simple)
      (ty1_m : FlambdaTypeGrammar.flambda_type)
      (arg2_m : FlambdaIdentifiers.simple)
      (ty2_m : FlambdaTypeGrammar.flambda_type),
      original_prim = P.Binary prim a1 a2 ->
      simple_reads R a1 arg1_m ->
      simple_reads R a2 arg2_m ->
      accumulator_reads R dacc tenv ->
      simple_reads R arg1 arg1_m ->
      type_reads R arg1_ty ty1_m ->
      simple_reads R arg2 arg2_m ->
      type_reads R arg2_ty ty2_m ->
      FlambdaSimplifyPrimitivesSpec.argument_type tenv arg1_m ty1_m ->
      FlambdaSimplifyPrimitivesSpec.argument_type tenv arg2_m ty2_m ->
      FlambdaProversSpec.well_formed_input tenv ty1_m ->
      FlambdaProversSpec.well_formed_input tenv ty2_m ->
      (* CR-someday mshinwell: This premise leaves out bottom typing
         environments. *)
      FlambdaTypingEnv.Typing_env.is_bottom tenv = false ->
      (* CR-someday mshinwell: This premise leaves out calls for which the
         reading gives the result variable a type in the accumulator. *)
      type_of_variable R dacc x = None ->
      binary_premises R dacc prim arg1 arg1_ty arg2 arg2_ty ty1_m ty2_m ->
      if_returns
        (Simplify.Simplify_binary_primitive.simplify_binary_primitive
           dacc original_prim prim arg1 arg1_ty arg2 arg2_ty dbg x)
        (fun r : SPR.t =>
           binary_answer R prim arg1_m arg2_m
             (Simplify.decl.Flambda.Prim original_prim dbg) x tenv r).
