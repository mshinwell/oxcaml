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


(* THE DISPATCHER OF THE BINARY PRIMITIVES GIVES THE [Let] WHAT ITS
   RULES TAKE: one statement of [simplify_binary_primitive] of Simplify
   (Simplify_binary_primitive.v). It is the function of
   SimplifyBinaryPrimitiveSpec.v. THE CONCLUSION IS ANOTHER: by the
   primitive, the conclusion of the theorem of that form of the
   function that the dispatcher calls ([result_binds] and
   [does_not_reify], SimplifyResultBindsSpec.v), said of the RUNS of
   the model's term of the primitive.

   Under the readings, the seventeen groups of contracts of the three
   theorems that it uses AND ALL THE PREMISES OF THE STATEMENT: if
   [simplify_binary_primitive] returns, its result has
   [binary_binds_answer] of the primitive, which is a table.
   - The arithmetic of two tagged immediates: the conclusion of the
     theorem of SimplifyIntArithTaggedBindsSpec.v, at the kind of the
     values.
   - The comparison of two tagged immediates, in both forms: that of
     the theorem of SimplifyIntCompTaggedBindsSpec.v, at the kind of
     the naked immediates.
   - Physical equality: that of the theorem of
     SimplifyPhysEqualBindsSpec.v, at the kind of the naked immediates.
   - EVERY OTHER PRIMITIVE: [binary_not_covered] with the reason, which
     is [True]. THE DISPATCHER SAYS NOTHING OF IT.

   THE PREMISES. THE SEVENTEEN GROUPS ARE PREMISES OF EVERY CASE, also
   of the cases of which nothing is said. THEN, OF EVERY CASE: the
   accumulator, the two arguments and their types read; the primitive
   that Simplify is given is the binary primitive on two simples that
   read as the two arguments read; the premises of the model on the
   types of the arguments ([argument_typed] and [well_formed_input],
   twice each). THEN THOSE OF ONE CASE ([binary_binds_premises]): each
   covered case has the others of its own theorem, and not those of
   another case. EACH COVERED CASE HAS THE PREMISES ON THE BINDING
   ([binds_premises], SimplifyResultBindsSpec.v), for the model's term
   of its primitive, the kind of its results and the types that its
   function may give the variable: the variable of the result reads as
   the model's variable at the normal mode; the environment is well
   formed, has not the variable, and fits; [binding_keeps] for those
   types; [good_valid] and [good_kept_by_binding]. The arithmetic and
   the comparison: the 64-bit width, and the numbers that the prover
   answers fit. The arithmetic: the types of the arguments are of the
   kind of the values. The comparison that yields a boolean:
   [recovers_nothing]. Physical equality: the two types are not the
   alias types of the poison constant of one kind; [recovers_nothing].
   THAT THE ENVIRONMENT FITS IS SHOWN BY NO THEOREM HERE.

   NOT COVERED: [recover_comparison_primitive] ANSWERING A PRIMITIVE
   (SimplifyBinaryPrimitiveSpec.v says where the text can answer one).

   NOT SAID: that [simplify_binary_primitive] returns; what the caller
   does with the result. What each of the three theorems does not cover
   and does not say is in its file. The limits of every theorem over
   the contracts are in the head of SimplifyContractsSpec.v.

   REACH: SAYS NOTHING OF THE COMPILER AS STATED: it assumes
   [make_constant_of_number] and [make_zero] of [makers];
   [make_naked_constant] of [result_makers]; [make_bool_constant] of
   [physical_equality]; [num_minus_one] of [numbers], which cannot all
   hold of the compiler, with no condition on the reading (README.md,
   the section CLAIMS THAT DO NOT HOLD OF THE COMPILER).

   ON RUNS: reach not shown. By a count outside this tree (version 7 of
   the table of reach, row binary_primitive_binds), on runs of Simplify
   on the tree's test units the cited checker reports no failure among
   its selected checks on 2536 of the 2650 calls of
   [simplify_binary_primitive] on a primitive of the three cases that it
   checked (of 2930; 2536 and 2650 as version 21 of the table of reach
   gives them, with the bound 33000 on the checker's work in a unit)
   ([binding_keeps] in part, and for the type that the function gave
   only). On the others the environment does not read as one of the
   model's (101 calls), [recover_comparison_primitive] answers a
   primitive (4), or an argument that is a symbol is not known to the
   environment at the normal name mode (9). It does not check
   [good_valid] nor [good_kept_by_binding], and it counts no call on a
   primitive of another case.

   The proof is in SimplifyBinaryPrimitiveBindsProofs.v. This file
   follows no file of the compiler: it names the functions of the Rocq
   text of Simplify, and writes out none of them. *)

From Stdlib Require Import ZArith List.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Simplify_binary_primitive.
From SimplifyPort.decl Require Bound_var Debuginfo Downwards_acc Flambda
  Flambda2_types Flambda_kind Flambda_primitive Name Simple
  Simplify_primitive_result Variable_.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaValueSpec FlambdaSemanticsSpec FlambdaSubkindSpec.
From OxCamlFlambda2Types Require Import FlambdaBindingTime
  FlambdaTypeGrammar FlambdaTypingEnv FlambdaTypingEnvInvariantSpec
  FlambdaMeetSpec.
From OxCamlFlambda2Types Require FlambdaProversSpec.
From SimplifyPortAgainstModel Require Export SimplifyIntArithTaggedBindsSpec
  SimplifyIntCompTaggedBindsSpec SimplifyPhysEqualBindsSpec
  SimplifyBinaryPrimitiveSpec.
Import ListNotations.

(* THE PREMISES OF ONE CASE, by the primitive. [numbers_fit]: the
   64-bit width, and the numbers that the prover of the tagged
   immediates answers for the type of each argument fit. The others are
   those of the theorem of the case. *)
Definition binary_binds_premises (R : readings) (X : expr_readings)
    (var_of : SimplifyPort.decl.Variable_.t -> variable)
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

(* WHAT THE DISPATCHER'S RESULT SAYS, BY THE PRIMITIVE: the conclusion
   of the theorem of the function that it calls, on the model's term of
   the primitive and at the kind of its results, or
   [binary_not_covered] with the reason. [arg1_m] and [arg2_m] are what
   the two arguments read as. *)
Definition binary_binds_answer (R : readings)
    (good good' : Typing_env.t -> static_env -> env -> Prop)
    (prim : P.binary_primitive) (arg1_m arg2_m : simple) (x_m : variable)
    (tenv : Typing_env.t) (r : SPR.t) : Prop :=
  let binds (kind : flambda_kind) (d : named) :=
    result_binds good good' R x_m kind tenv d r /\ does_not_reify r
  in
  match prim with
  (* SimplifyIntArithTaggedBindsSpec.v *)
  | P.Int_arith_ K.Standard_int.Tagged_immediate op =>
    binds Value (arith op arg1_m arg2_m)
  (* SimplifyIntCompTaggedBindsSpec.v *)
  | P.Int_comp K.Standard_int.Tagged_immediate behaviour =>
    binds (Naked_number Kind_naked_immediate)
      (comparison behaviour arg1_m arg2_m)
  (* SimplifyPhysEqualBindsSpec.v *)
  | P.Phys_equal test =>
    binds (Naked_number Kind_naked_immediate)
      (phys_equal test arg1_m arg2_m)
  (* not covered *)
  | P.Int_arith_ _ _ | P.Int_comp _ _ | P.Int_shift _ _
  | P.Array_load _ _ _ | P.String_or_bigstring_load _ _
  | P.Block_set _ _ _ =>
    binary_not_covered No_theorem_yet
  | P.Float_arith_ _ _ | P.Float_comp _ _ | P.Bigarray_load _ _ _
  | P.Bigarray_get_alignment _ | P.Atomic_load _ _ | P.Poke _
  | P.Read_offset _ _ =>
    binary_not_covered Not_in_the_model
  end.

(* THE DISPATCHER. [original_prim] is the primitive [prim] on two
   simples [a1] and [a2] that read as the two arguments read. The types
   of the two arguments read as [ty1_m] and [ty2_m]; the variable of
   the result reads as [x_m]. *)
Definition binary_primitive_binds_statement : Prop :=
  forall (R : readings) (Q : result_readings) (X : expr_readings)
    (name_of : SimplifyPort.decl.Name.t -> option name)
    (var_of : SimplifyPort.decl.Variable_.t -> variable)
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
        (SimplifyPort.Simplify_binary_primitive.simplify_binary_primitive
           dacc original_prim prim arg1 arg1_ty arg2 arg2_ty dbg x)
        (fun r : SPR.t =>
           binary_binds_answer R good good' prim arg1_m arg2_m x_m tenv r).
