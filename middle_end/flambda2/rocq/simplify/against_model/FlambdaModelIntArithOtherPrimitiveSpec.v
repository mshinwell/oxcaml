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


(* Two theorems of the model on four lines of the tables of
   [Int_ops_for_binary_arith] (simplify/simplify_binary_primitive.ml). When
   the prover gives a set of numbers for one argument of an operation on
   tagged immediates and does not know the other, Simplify consults the
   table for each number; these four lines give candidate primitives on the
   other argument. The file names the model only and extends
   deprecated/simplify/FlambdaSimplifyArithSpec.v. README.md explains the
   terms model and strictly satisfies. The proofs are in
   FlambdaModelIntArithOtherPrimitiveProofs.v.

   [Mul] with minus one on either side (line 363), [Sub] with zero on the
   left (line 435) and the signed [Div] by minus one (line 411) give the
   negation, written as [Sub] of zero and the other argument (line 224).
   [Xor] with minus one on either side (line 381) gives the unary [Not]
   (line 228). On these lines the operation is the negation or the
   complement ([int_arith_prim_identities_statement]), and the [Let] of the
   operation refines to the [Let] of that primitive where the operation has
   no other result ([let_int_arith_tagged_prim_statement]).

   The second theorem assumes, as [let_int_arith_tagged_statement] does, that
   the argument types and the types of the environment are well formed
   (decision D32). In the model, refinement is over states that strictly
   satisfy the environment (D26), the arithmetic of tagged immediates uses
   63 bits on the model's 64-bit target (D17), and a division by zero has no
   value (D14). *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec FlambdaValueSpec FlambdaPrimitive FlambdaPrimitiveSpec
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

(* The negation of an argument as Simplify writes it: [Sub] of the constant
   zero and the argument, at the tagged immediates. *)
Definition negation_of (arg : simple) : named :=
  Prim (Binary (Int_arith Standard_tagged_immediate Sub))
    [Const (Tagged_immediate 0); arg].

(* The bitwise complement of an argument, at the tagged immediates. *)
Definition complement_of (arg : simple) : named :=
  Prim (Unary (Unary_int_arith Standard_tagged_immediate Not)) [arg].

(* ======================================================================== *)
(* The identities                                                           *)
(* ======================================================================== *)

(* The identities hold for every integer at the width of each standard
   integer kind; both sides wrap to that width. The line of [Sub] from zero
   needs none, since the negation is written as that subtraction. *)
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

(* If every result on the pairs that [possible_tagged_immediate] admits is
   the negation of one argument, the [Let] of the operation refines to the
   [Let] of [negation_of] that argument; the same holds for [complement_of]. *)
(* CR-someday mshinwell: [let_int_arith_tagged_prim_statement] is stated at
   the tagged immediates only; the [Let] at another integer kind is not
   stated. *)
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
