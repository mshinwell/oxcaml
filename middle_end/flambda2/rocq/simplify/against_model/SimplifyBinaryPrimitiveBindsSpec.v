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


(* The theorem here is about [simplify_binary_primitive]
   (Simplify_binary_primitive.v), which dispatches a binary primitive to the
   simplifier for that primitive. The proof is in
   SimplifyBinaryPrimitiveBindsProofs.v. README.md explains the terms
   reading, contract, model and Rocq text of Simplify.

   The theorem covers three families of primitives: the arithmetic of
   tagged immediates, their comparison in both its forms, and physical
   equality. If [simplify_binary_primitive] returns a result [r], then
   [binary_binds_answer] holds of [r]. For a covered primitive this is the
   conclusion of the theorem about it: [r] satisfies [result_binds] and
   [does_not_reify] (SimplifyResultBindsSpec.v) for the model's term of the
   primitive. For any other primitive the conclusion is [True].

   For every primitive the theorem assumes seventeen groups of contracts,
   readings of the arguments and their types, [accumulator_reads] of [dacc]
   and [tenv], and the model's conditions on the argument types. For a
   covered primitive it also assumes the premises of
   [binary_binds_premises], which the caller must establish. *)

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
From SimplifyAgainstModel Require Export SimplifyIntArithTaggedBindsSpec
  SimplifyIntCompTaggedBindsSpec SimplifyPhysEqualBindsSpec
  SimplifyBinaryPrimitiveSpec.
Import ListNotations.

(* The premises of a covered primitive that are specific to its own theorem,
   and [recovers_nothing] for the boolean comparison and physical equality.
   [numbers_fit] groups the premises on the machine width and the prover. *)
Definition binary_binds_premises (R : readings) (X : expr_readings)
    (var_of : Simplify.decl.Variable_.t -> variable)
    (good good' : Typing_env.t -> static_env -> env -> Prop) (dacc : DA.t)
    (prim : P.binary_primitive) (arg1 : Simple.t) (arg1_ty : T.t)
    (arg2 : Simple.t) (arg2_ty : T.t) (x : Bound_var.t)
    (tenv : Typing_env.t) (x_m : variable) (arg1_m arg2_m : simple)
    (ty1_m ty2_m : flambda_type) : Prop :=
  let numbers_fit :=
    width_is_64 dacc
    /\ answer_fits R dacc arg1_ty
    /\ answer_fits R dacc arg2_ty
  in
  match prim with
  | P.Int_arith_ K.Standard_int.Tagged_immediate op =>
    numbers_fit
    /\ FlambdaTypeGrammar.kind ty1_m = Value
    /\ FlambdaTypeGrammar.kind ty2_m = Value
    /\ binds_premises R X var_of good good' dacc x tenv x_m
         (arith op arg1_m arg2_m) Value (arith_result_type arg1_m arg2_m)
  | P.Int_comp K.Standard_int.Tagged_immediate behaviour =>
    numbers_fit
    /\ match behaviour with
       (* CR-someday mshinwell: by [recovers_nothing], here and in the arm of
          [P.Phys_equal], the theorem does not cover the calls on which
          [recover_comparison_primitive] returns a primitive. It can when
          the primitive tests the result of a three-way comparison that
          Simplify has recorded (SimplifyBinaryPrimitiveSpec.v). *)
       | P.Yielding_bool _ => recovers_nothing dacc prim arg1 arg2
       | P.Yielding_int_like_compare_functions _ => True
       end
    /\ binds_premises R X var_of good good' dacc x tenv x_m
         (comparison behaviour arg1_m arg2_m)
         (Naked_number Kind_naked_immediate) naked_immediates_of_a_list
  | P.Phys_equal test =>
    ~ two_poisons_of_one_kind ty1_m ty2_m
    /\ recovers_nothing dacc prim arg1 arg2
    /\ binds_premises R X var_of good good' dacc x tenv x_m
         (phys_equal test arg1_m arg2_m)
         (Naked_number Kind_naked_immediate) naked_immediates_of_a_list
  | _ => True
  end.

(* In a covered case, the conclusion is about the model's term of the
   primitive applied to [arg1_m] and [arg2_m], readings of the arguments. *)
Definition binary_binds_answer (R : readings)
    (good good' : Typing_env.t -> static_env -> env -> Prop)
    (prim : P.binary_primitive) (arg1_m arg2_m : simple) (x_m : variable)
    (tenv : Typing_env.t) (r : SPR.t) : Prop :=
  let binds (kind : flambda_kind) (d : named) :=
    result_binds good good' R x_m kind tenv d r /\ does_not_reify r
  in
  match prim with
  (* The conclusion of SimplifyIntArithTaggedBindsSpec.v. *)
  | P.Int_arith_ K.Standard_int.Tagged_immediate op =>
    binds Value (arith op arg1_m arg2_m)
  (* The conclusion of SimplifyIntCompTaggedBindsSpec.v. *)
  | P.Int_comp K.Standard_int.Tagged_immediate behaviour =>
    binds (Naked_number Kind_naked_immediate)
      (comparison behaviour arg1_m arg2_m)
  (* The conclusion of SimplifyPhysEqualBindsSpec.v. *)
  | P.Phys_equal test =>
    binds (Naked_number Kind_naked_immediate)
      (phys_equal test arg1_m arg2_m)
  (* CR-someday mshinwell: the conclusion is [True] for the primitives of these
     two arms, so the theorem gives no binding result for them; [binary_gap]
     gives the reason for each arm. *)
  | P.Int_arith_ _ _ | P.Int_comp _ _ | P.Int_shift _ _
  | P.Array_load _ _ _ | P.String_or_bigstring_load _ _
  | P.Block_set _ _ _ =>
    binary_not_covered No_theorem_yet
  | P.Float_arith_ _ _ | P.Float_comp _ _ | P.Bigarray_load _ _ _
  | P.Bigarray_get_alignment _ | P.Atomic_load _ _ | P.Poke _
  | P.Read_offset _ _ =>
    binary_not_covered Not_in_the_model
  end.

(* [original_prim] is [prim] applied to [a1] and [a2], which have the same
   readings as [arg1] and [arg2]. [argument_typed] and [well_formed_input]
   are the model's conditions on the argument types and on [tenv]. *)
Definition binary_primitive_binds_statement : Prop :=
  forall (R : readings) (Q : result_readings) (X : expr_readings)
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
    forall (good good' : Typing_env.t -> static_env -> env -> Prop)
      (dacc : DA.t) (original_prim : P.t) (prim : P.binary_primitive)
      (a1 a2 arg1 : Simple.t) (arg1_ty : T.t) (arg2 : Simple.t)
      (arg2_ty : T.t) (dbg : Debuginfo.t) (x : Bound_var.t)
      (tenv : Typing_env.t) (arg1_m : simple) (ty1_m : flambda_type)
      (arg2_m : simple) (ty2_m : flambda_type) (x_m : variable),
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
           binary_binds_answer R good good' prim arg1_m arg2_m x_m tenv r).
