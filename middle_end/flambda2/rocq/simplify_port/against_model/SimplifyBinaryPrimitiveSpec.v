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


(* THE DISPATCHER OF THE BINARY PRIMITIVES: one statement of
   [simplify_binary_primitive] of Simplify (Simplify_binary_primitive.v),
   the function that calls, by the primitive, the function that
   simplifies it. The statement has the form of the one of the
   dispatcher of the unary primitives.

   Under the readings, the ten groups of contracts of the three
   theorems that it uses AND ALL THE PREMISES OF THE STATEMENT (THE
   PREMISES, below): if [simplify_binary_primitive] returns, its result
   has [binary_answer] of the primitive. [binary_answer] is a table.
   - The arithmetic of two tagged immediates: the conclusion of the
     theorem of SimplifyIntArithTaggedSpec.v.
   - The comparison of two tagged immediates, in both forms: that of
     the theorem of SimplifyIntCompTaggedSpec.v.
   - Physical equality: that of the theorem of SimplifyPhysEqualSpec.v.
   - EVERY OTHER PRIMITIVE: [binary_not_covered] with the reason, which
     is [True]. THE DISPATCHER SAYS NOTHING OF IT.
   In the three cases the conclusion is one ([binary_correct]): the
   result reads as a decision that is right of the model's term of the
   primitive on what the two arguments read as (SimplifyOutcomeSpec.v).

   THE PREMISES. THE TEN GROUPS OF CONTRACTS ARE PREMISES OF EVERY
   CASE: also of physical equality, whose theorem takes three of them,
   and of the cases of which nothing is said. THEN, OF EVERY CASE: the
   accumulator, the two arguments and their types read; the primitive
   that Simplify is given is the binary primitive on two simples that
   read as the two arguments read; the four premises of the model on
   the types of the arguments ([argument_type] and [well_formed_input],
   twice each); the environment is not bottom; the variable of the
   result is fresh. THEN THOSE OF ONE CASE ([binary_premises]): of the
   premises that are not groups, each covered case has the others of
   its own theorem, and not those of another case. The arithmetic and
   the comparison: the 64-bit width, and the numbers that the prover
   answers fit. Physical equality: the two types are not the alias
   types of the poison constant of one kind.

   NOT COVERED: [recover_comparison_primitive] ANSWERING A PRIMITIVE.
   Before it dispatches, Simplify asks that function whether the
   primitive tests the result of a three-way comparison that it has
   recorded; if it answers a primitive, Simplify goes on with that one.
   The premise [recovers_nothing] says that it answers none. It is a
   premise only where the text can answer a primitive: for physical
   equality, and for the comparison of tagged immediates that yields a
   boolean. For every other primitive the text answers none, and that
   is proved.

   WHY A CASE IS NOT COVERED ([binary_gap]). The model has the
   primitive, and no theorem of this folder is about the function that
   Simplify calls for it: the arithmetic and the comparison of the six
   other kinds of integers, the shifts, the load from an array, the
   load from a string or a bigstring. Or this theorem does not use the
   one that is: the store in a block ([simplify_block_set_binds], in
   SimplifyBlockSetSpec.v). Or the model has not the primitive: the
   arithmetic and the comparison of floats, the load from a bigarray
   and its alignment, the atomic load, the poke, the read at an offset.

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
   gives them, with the bound 33000 on the checker's work in a unit).
   THE ROW COUNTS THE PREMISES OF THE LATER STATEMENT of the same
   function (SimplifyBinaryPrimitiveBindsSpec.v). Of the premises of
   this one it does not check that the environment is not bottom, nor
   [type_of_variable], and TWO IT DECIDES IN PART ONLY. That the
   primitive given is [prim] on two simples that read as the arguments:
   it checks that the primitive given is a binary primitive and that its
   two simples read as the arguments, not that its operator is [prim].
   [recovers_nothing], which is of every run on which
   [recover_comparison_primitive] returns: it runs a copy of that
   function once, on the arguments of the call. The other premises are
   among those that it checks. It counts no claim of the groups that the
   statement takes, and no call on a primitive of another case.

   The proof is in SimplifyBinaryPrimitiveProofs.v. This file follows
   no file of the compiler: it names the functions of the Rocq text of
   Simplify, and writes out none of them. *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2 Require FlambdaModel.
From OxCamlFlambda2Types Require FlambdaTypeGrammar FlambdaTypingEnv
  FlambdaProversSpec FlambdaSimplifyPrimitivesSpec.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Simplify_binary_primitive.
From SimplifyPort.decl Require Bound_var Debuginfo Downwards_acc Flambda
  Flambda2_types Flambda_kind Flambda_primitive Simple
  Simplify_primitive_result.
From SimplifyPortAgainstModel Require Export SimplifyIntArithTaggedSpec
  SimplifyIntCompTaggedSpec SimplifyPhysEqualSpec.

(* WHY A CASE IS NOT COVERED. *)
Inductive binary_gap : Type :=
  (* The model has the primitive. No theorem of this folder is about
     the function of Simplify that the dispatcher calls for it, or the
     theorem of the dispatcher does not use the one that is. *)
  | No_theorem_yet
  (* The model has not the primitive. *)
  | Not_in_the_model.

(* NOT COVERED, for the reason [g]: NOTHING IS SAID of the result. *)
Definition binary_not_covered (g : binary_gap) : Prop := True.

(* [recover_comparison_primitive] answers no primitive: on every run on
   which it returns, it returns none. *)
Definition recovers_nothing (dacc : DA.t) (prim : P.binary_primitive)
    (arg1 arg2 : Simple.t) : Prop :=
  if_returns
    (SimplifyPort.Simplify_binary_primitive.recover_comparison_primitive
       dacc prim arg1 arg2)
    (fun answer : option P.t => answer = None).

(* THE PREMISES OF ONE CASE, by the primitive. [numbers_fit]: the
   64-bit width, and the numbers that the prover of the tagged
   immediates answers for the type of each argument fit. *)
Definition binary_premises (R : readings) (dacc : DA.t)
    (prim : P.binary_primitive) (arg1 : Simple.t) (arg1_ty : T.t)
    (arg2 : Simple.t) (arg2_ty : T.t)
    (ty1_m ty2_m : FlambdaTypeGrammar.flambda_type) : Prop :=
  let numbers_fit :=
    width_is_64 dacc
    /\ answer_fits R dacc arg1_ty
    /\ answer_fits R dacc arg2_ty
  in
  match prim with
  | P.Int_arith_ K.Standard_int.Tagged_immediate _ => numbers_fit
  | P.Int_comp K.Standard_int.Tagged_immediate (P.Yielding_bool _) =>
    numbers_fit /\ recovers_nothing dacc prim arg1 arg2
  | P.Int_comp K.Standard_int.Tagged_immediate
      (P.Yielding_int_like_compare_functions _) =>
    numbers_fit
  | P.Phys_equal _ =>
    ~ two_poisons_of_one_kind ty1_m ty2_m
    /\ recovers_nothing dacc prim arg1 arg2
  | _ => True
  end.

(* The result [r] reads as a decision that is right of the model's
   term [d]: the conclusion of each of the three theorems. *)
Definition binary_correct (R : readings) (term : Named.t) (x : Bound_var.t)
    (tenv : FlambdaTypingEnv.Typing_env.t) (d : FlambdaModel.named)
    (r : SPR.t) : Prop :=
  exists a : decision,
    result_reads R term x r a /\ decision_correct tenv d a.

(* WHAT THE DISPATCHER'S RESULT SAYS, BY THE PRIMITIVE: the conclusion
   of the theorem of the function that it calls, on the model's term of
   the primitive, or [binary_not_covered] with the reason. [arg1_m] and
   [arg2_m] are what the two arguments read as. *)
Definition binary_answer (R : readings) (prim : P.binary_primitive)
    (arg1_m arg2_m : FlambdaModel.simple) (term : Named.t)
    (x : Bound_var.t) (tenv : FlambdaTypingEnv.Typing_env.t) (r : SPR.t)
    : Prop :=
  let right (d : FlambdaModel.named) := binary_correct R term x tenv d r in
  match prim with
  (* SimplifyIntArithTaggedSpec.v *)
  | P.Int_arith_ K.Standard_int.Tagged_immediate op =>
    right (arith op arg1_m arg2_m)
  (* SimplifyIntCompTaggedSpec.v *)
  | P.Int_comp K.Standard_int.Tagged_immediate behaviour =>
    right (comparison behaviour arg1_m arg2_m)
  (* SimplifyPhysEqualSpec.v *)
  | P.Phys_equal test => right (phys_equal test arg1_m arg2_m)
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
   simples [a1] and [a2] that read as the two arguments read; the term
   of which the result speaks is that primitive with the debugging
   information [dbg]. The types of the two arguments read as [ty1_m]
   and [ty2_m]. *)
Definition binary_primitive_correct_statement : Prop :=
  forall (R : readings) (Q : result_readings),
    numbers R -> sets R -> lists -> makers R -> provers R ->
    comparisons R -> results Q -> result_makers R Q ->
    accumulator R -> physical_equality R ->
    forall (dacc : DA.t) (original_prim : P.t) (prim : P.binary_primitive)
      (a1 a2 arg1 : Simple.t) (arg1_ty : T.t) (arg2 : Simple.t)
      (arg2_ty : T.t) (dbg : Debuginfo.t) (x : Bound_var.t)
      (tenv : FlambdaTypingEnv.Typing_env.t)
      (arg1_m : FlambdaModel.simple)
      (ty1_m : FlambdaTypeGrammar.flambda_type)
      (arg2_m : FlambdaModel.simple)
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
      FlambdaTypingEnv.Typing_env.is_bottom tenv = false ->
      type_of_variable R dacc x = None ->
      binary_premises R dacc prim arg1 arg1_ty arg2 arg2_ty ty1_m ty2_m ->
      if_returns
        (SimplifyPort.Simplify_binary_primitive.simplify_binary_primitive
           dacc original_prim prim arg1 arg1_ty arg2 arg2_ty dbg x)
        (fun r : SPR.t =>
           binary_answer R prim arg1_m arg2_m
             (SimplifyPort.decl.Flambda.Prim original_prim dbg) x tenv r).
