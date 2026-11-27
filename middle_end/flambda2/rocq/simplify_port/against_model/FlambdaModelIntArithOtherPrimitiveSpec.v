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


(* The lines of the tables of the arithmetic of tagged immediates that
   make another primitive: a lemma of the model.

   THIS FILE NAMES THE MODEL ONLY, and no file of Simplify in Rocq. It
   is in this folder because nothing lands outside the folder until the
   model's stage 140 has landed. After that it moves to the model,
   beside simplify/FlambdaSimplifyArithSpec.v, which it continues, and
   its owner is the owner of that file.

   This file is to be reviewed: the two definitions and the two
   statements, against
   middle_end/flambda2/simplify/simplify_binary_primitive.ml (the
   functor [Binary_arith_like] at [Int_ops_for_binary_arith] of the
   tagged immediates).

   What Simplify does. Where one prover of the tagged immediates
   answers numbers and the other does not know, Simplify looks each
   number up in a table of the operation. Four lines of the tables
   answer another primitive on the other argument (the lines are of
   that file):
   - [Mul] with minus one on either side
     ([symmetric_op_one_side_unknown], line 363), [Sub] with zero on
     the left ([op_rhs_unknown], line 435) and the signed [Div] with
     minus one on the right ([op_lhs_unknown], line 411): the negation
     of the other argument. Simplify writes it as [Sub] of the constant
     zero and the other argument (line 224).
   - [Xor] with minus one on either side
     ([symmetric_op_one_side_unknown], line 381): the bitwise
     complement of the other argument, which is the unary [Not] (line
     228).
   FlambdaSimplifyArithSpec.v leaves these lines out.

   What is here.
   - [negation_of] and [complement_of]: the two primitives, as terms
     of the model.
   - [int_arith_prim_identities_statement]: what the
     operation is on those lines, at the width of any kind of integer
     and for every integer. [Mul] with minus one and the signed [Div]
     by minus one are [Sub] from zero; [Xor] with minus one is [Not].
     The line of [Sub] with zero on the left needs no fact: the
     operation is then the negation as it is written.
   - [let_int_arith_tagged_prim_statement]: four conclusions
     more, in the form of the four of
     [FlambdaSimplifyArithSpec.let_int_arith_tagged_statement] and
     under its premises. Over the numbers that the two arguments may
     be ([possible_tagged_immediate]): if the operation has no result
     but the negation of its second argument, the primitive is
     [negation_of] that argument; likewise for the first; if it has no
     result but the complement of its second argument, the primitive
     is [complement_of] that argument; likewise for the first.

   Each conclusion is a refinement, one way: the [Let] of the operation
   is the source. A pair of numbers on which the operation has no
   result (a division by zero) asks nothing; so, if the operation has a
   result on no pair, each conclusion holds, and the [Let] refines any
   of the four.

   What is assumed is what FlambdaSimplifyArithSpec.v assumes: the
   states satisfy the environment strictly (decision D26); the types
   asked about and the types of the environment are well formed
   (decision D32); the width of the tagged immediates is that of a
   64-bit target (decision D17); a division by zero has no value
   (decision D14).

   Not here: that Simplify makes these rewrites, and on which inputs;
   the type that the variable is given; the arithmetic of the naked
   integers.

   The proofs are in FlambdaModelIntArithOtherPrimitiveProofs.v, which
   needs no review. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaMapSpec FlambdaValueSpec FlambdaPrimitiveModel FlambdaPrimitiveSpec
  FlambdaSemanticsSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaBindingTime FlambdaEnvAliases
  FlambdaEnvAliasesSpec FlambdaTypingEnv FlambdaTypingEnvSpec
  FlambdaTypingEnvInvariantSpec FlambdaTypingEnvExamplesSpec
  FlambdaTypingEnvRefinementSpec FlambdaProvers
  FlambdaProversSpec FlambdaSimplifyPrimitivesSpec FlambdaSimplifyArithSpec.
Import ListNotations.

Local Open Scope Z_scope.

(* ======================================================================== *)
(* The two primitives                                                       *)
(* ======================================================================== *)

(* The negation of an argument, as Simplify writes it: the subtraction
   of the argument from the constant zero, at the tagged immediates. *)
Definition negation_of (arg : simple) : named :=
  Prim (Binary (Int_arith Standard_tagged_immediate Sub))
    [Const (Tagged_immediate 0); arg].

(* The bitwise complement of an argument, at the tagged immediates. *)
Definition complement_of (arg : simple) : named :=
  Prim (Unary (Unary_int_arith Standard_tagged_immediate Not)) [arg].

(* ======================================================================== *)
(* The identities                                                           *)
(* ======================================================================== *)

(* The lines of the tables of [Int_ops_for_binary_arith] that are
   [Negation_of_the_other_side] or [Bitwise_not_of_the_other_side]:
   what the operation is there, at the width of any kind of integer.
   No premise on the range: each side is wrapped. *)
Definition int_arith_prim_identities_statement : Prop :=
  ∀ (kind : standard_int) (j : Z),
    let width := int_width kind in
    (* [Mul]: minus one on either side. *)
    eval_int_arith width Mul (-1) j = eval_int_arith width Sub 0 j
    ∧ eval_int_arith width Mul j (-1) = eval_int_arith width Sub 0 j
    (* The signed [Div]: minus one on the right. *)
    ∧ eval_int_arith width (Div Signed) j (-1) = eval_int_arith width Sub 0 j
    (* [Xor]: minus one on either side. *)
    ∧ eval_int_arith width Xor (-1) j
      = Some (eval_unary_int_arith kind Not j)
    ∧ eval_int_arith width Xor j (-1)
      = Some (eval_unary_int_arith kind Not j).

(* ======================================================================== *)
(* The four conclusions                                                     *)
(* ======================================================================== *)

(* [Simplify_binary_primitive], for [Int_arith] on tagged immediates,
   where the answer is another primitive. Over the numbers that the two
   arguments may be:
   - if the operation has no result but the negation of its second
     argument, the primitive is the negation of that argument;
     likewise for the first;
   - if it has no result but the complement of its second argument, the
     primitive is the complement of that argument; likewise for the
     first. *)
Definition let_int_arith_tagged_prim_statement : Prop :=
  ∀ (tenv : Typing_env.t) (x : variable) (declared : flambda_kind)
    (op : binary_int_arith_op) (arg1 arg2 : simple) (ty1 ty2 : flambda_type)
    (body : expr),
    argument_type tenv arg1 ty1 ->
    argument_type tenv arg2 ty2 ->
    well_formed_input tenv ty1 ->
    well_formed_input tenv ty2 ->
    let arith :=
      Prim (Binary (Int_arith Standard_tagged_immediate op)) [arg1; arg2]
    in
    let results (holds : Z -> Z -> option Z -> Prop) : Prop :=
      ∀ i1 i2 : Z,
        possible_tagged_immediate tenv ty1 i1 ->
        possible_tagged_immediate tenv ty2 i2 ->
        holds i1 i2 (eval_int_arith tagged_width op i1 i2)
    in
    (results
       (fun _ i2 r =>
          ∀ r' : Z,
            r = Some r' -> eval_int_arith tagged_width Sub 0 i2 = Some r') ->
     expr_refines_under tenv (Let x declared arith body)
       (Let x declared (negation_of arg2) body))
    ∧ (results
         (fun i1 _ r =>
            ∀ r' : Z,
              r = Some r' -> eval_int_arith tagged_width Sub 0 i1 = Some r') ->
       expr_refines_under tenv (Let x declared arith body)
         (Let x declared (negation_of arg1) body))
    ∧ (results
         (fun _ i2 r =>
            ∀ r' : Z,
              r = Some r' ->
              r' = eval_unary_int_arith Standard_tagged_immediate Not i2) ->
       expr_refines_under tenv (Let x declared arith body)
         (Let x declared (complement_of arg2) body))
    ∧ (results
         (fun i1 _ r =>
            ∀ r' : Z,
              r = Some r' ->
              r' = eval_unary_int_arith Standard_tagged_immediate Not i1) ->
       expr_refines_under tenv (Let x declared arith body)
         (Let x declared (complement_of arg1) body)).
