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


(* The arithmetic of integers of every kind on runs: the statements of
   FlambdaModelPrimitiveRunsSpec.v about the arithmetic of tagged
   immediates, said of every kind of integer of the model. A lemma of the
   model.

   THIS FILE NAMES THE MODEL ONLY, and two files that move to the model
   with it (FlambdaModelPrimitiveRunsSpec.v, FlambdaModelResultTypesFitSpec.v
   for what they define). It names no file of Simplify in Rocq.

   This file is to be reviewed: the definitions and the statements.

   What Simplify does. The functor [Binary_arith_like] at
   [Int_ops_for_binary_arith] of a module of integers
   (middle_end/flambda2/simplify/simplify_binary_primitive.ml) asks the
   prover of the module about the type of each argument: for the tagged
   immediates [Provers.meet_equals_tagged_immediates], for the naked
   immediates [Provers.meet_naked_immediates], for the naked integers of
   8, 16, 32 and 64 bits and the native integers
   [Provers.meet_naked_number] at their kind. It then computes as the head
   of deprecated/simplify/FlambdaSimplifyArithSpec.v says, at the width of the
   kind.

   What is here.
   - [kind_prover k]: that prover of the model, for the kind [k].
   - [possible_int k tenv ty i]: the numbers that an argument of the type
     may be, by its answer: those answered; any number in the range of the
     kind, if it does not know; none, if it answers Invalid. For the
     tagged immediates it is [possible_tagged_immediate].
   - [negation_at k arg] and [complement_at k arg]: the two primitives
     that Simplify writes where the table answers the negation or the
     complement of the other argument, at the kind.
   - [these_of_kind k l] and [any_of_kind k]: the types that Simplify
     gives the variable where the primitive stays (the numbers of a list,
     at the kind) and where nothing is known.
   - THE STATEMENTS, each for every kind: the four conclusions of
     [int_arith_tagged_runs_statement] ([int_arith_kinds_runs]), the
     four of [int_arith_tagged_prim_runs_statement]
     ([int_arith_kinds_prim_runs]), the type of the results
     ([int_arith_kinds_these_runs]), the type of every value
     ([int_arith_kinds_any_runs]); and that the two types fit every
     environment ([kinds_result_types_fit]).

   What is assumed is what FlambdaModelPrimitiveRunsSpec.v assumes: the
   states satisfy the environment strictly (decision D26); the types
   asked about and the types of the environment are well formed
   (decision D32); the widths are those of a 64-bit target (decision
   D17); a division by zero has no value (decision D14).

   The proofs are in FlambdaModelIntArithKindsProofs.v, which needs no
   review. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaMapSpec FlambdaValueSpec FlambdaPrimitiveModel FlambdaPrimitiveSpec
  FlambdaHeapSpec FlambdaSemanticsSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaTypingEnv FlambdaTypingEnvInvariantSpec
  FlambdaMeetSpec FlambdaProvers FlambdaProversSpec
  FlambdaSimplifyPrimitivesSpec FlambdaSimplifyArithSpec.
From SimplifyPortAgainstModel Require Import FlambdaModelPrimitiveRunsSpec.
Import ListNotations.

Local Open Scope Z_scope.

(* ======================================================================== *)
(* The numbers that an argument may be                                      *)
(* ======================================================================== *)

(* The prover of the model that Simplify asks for the integers of a
   kind. *)
Definition kind_prover (k : standard_int)
    : Typing_env.t -> flambda_type -> option (Meet_shortcut.t (list Z)) :=
  match k with
  | Standard_tagged_immediate => Provers.meet_equals_tagged_immediates
  | Standard_naked_immediate => Provers.meet_naked_immediates
  | Standard_naked_int8 => Provers.meet_naked_number Kind_naked_int8
  | Standard_naked_int16 => Provers.meet_naked_number Kind_naked_int16
  | Standard_naked_int32 => Provers.meet_naked_number Kind_naked_int32
  | Standard_naked_int64 => Provers.meet_naked_number Kind_naked_int64
  | Standard_naked_nativeint =>
    Provers.meet_naked_number Kind_naked_nativeint
  end.

(* The numbers of the width that an answer of a prover allows: those
   answered; any, if it does not know; none, if it answers Invalid. *)
Definition possible_of_answer (width : Z)
    (answer : option (Meet_shortcut.t (list Z))) (i : Z) : Prop :=
  in_range width i = true
  /\ match answer with
     | Some (Meet_shortcut.Known_result imms) => In i imms
     | Some Meet_shortcut.Invalid => False
     | Some Meet_shortcut.Need_meet | None => True
     end.

(* The numbers that an argument of the type may be, at the kind. *)
Definition possible_int (k : standard_int) (tenv : Typing_env.t)
    (ty : flambda_type) (i : Z) : Prop :=
  possible_of_answer (int_width k) (kind_prover k tenv ty) i.

(* ======================================================================== *)
(* The terms and the types that Simplify writes                             *)
(* ======================================================================== *)

(* The negation of an argument, as Simplify writes it: the subtraction of
   the argument from the constant zero of the kind. *)
Definition negation_at (k : standard_int) (arg : simple) : named :=
  Prim (Binary (Int_arith k Sub)) [Const (const_of_int k 0); arg].

(* The bitwise complement of an argument, at the kind. *)
Definition complement_at (k : standard_int) (arg : simple) : named :=
  Prim (Unary (Unary_int_arith k Not)) [arg].

(* The type of the numbers of a list, at the kind. *)
Definition these_of_kind (k : standard_int) (l : list Z) : flambda_type :=
  match k with
  | Standard_tagged_immediate => these_tagged_immediates l
  | Standard_naked_immediate => these_naked_numbers Kind_naked_immediate l
  | Standard_naked_int8 => these_naked_numbers Kind_naked_int8 l
  | Standard_naked_int16 => these_naked_numbers Kind_naked_int16 l
  | Standard_naked_int32 => these_naked_numbers Kind_naked_int32 l
  | Standard_naked_int64 => these_naked_numbers Kind_naked_int64 l
  | Standard_naked_nativeint => these_naked_numbers Kind_naked_nativeint l
  end.

(* The type of every number of the kind. *)
Definition any_of_kind (k : standard_int) : flambda_type :=
  match k with
  | Standard_tagged_immediate => any_tagged_immediate
  | _ => unknown (kind_of_standard_int k)
  end.

(* ======================================================================== *)
(* The statements                                                           *)
(* ======================================================================== *)

(* Over the numbers that the two arguments may be, at the kind:
   - if the operation has no result but one number, the primitive runs
     as that constant of the kind;
   - if it has no result but its second argument, the primitive runs as
     that argument; likewise for the first;
   - if it has no result, the primitive has no value. *)
Definition int_arith_kinds_runs_statement : Prop :=
  forall (k : standard_int) (tenv : Typing_env.t)
    (op : binary_int_arith_op) (arg1 arg2 : simple)
    (ty1 ty2 : flambda_type),
    argument_typed tenv arg1 ty1 ->
    argument_typed tenv arg2 ty2 ->
    well_formed_input tenv ty1 ->
    well_formed_input tenv ty2 ->
    let arith := Prim (Binary (Int_arith k op)) [arg1; arg2] in
    let results (holds : Z -> Z -> option Z -> Prop) : Prop :=
      forall i1 i2 : Z,
        possible_int k tenv ty1 i1 ->
        possible_int k tenv ty2 i2 ->
        holds i1 i2 (eval_int_arith (int_width k) op i1 i2)
    in
    (forall result : Z,
       results (fun _ _ r => forall r' : Z, r = Some r' -> r' = result) ->
       runs_as tenv arith (Simple (Const (const_of_int k result))))
    /\ (results (fun _ i2 r => forall r' : Z, r = Some r' -> r' = i2) ->
        runs_as tenv arith (Simple arg2))
    /\ (results (fun i1 _ r => forall r' : Z, r = Some r' -> r' = i1) ->
        runs_as tenv arith (Simple arg1))
    /\ (results (fun _ _ r => r = None) -> never_runs tenv arith).

(* Where the answer is another primitive, at the kind:
   - if the operation has no result but the negation of its second
     argument, the primitive runs as that negation; likewise for the
     first;
   - if it has no result but the complement of its second argument, the
     primitive runs as that complement; likewise for the first. *)
Definition int_arith_kinds_prim_runs_statement : Prop :=
  forall (k : standard_int) (tenv : Typing_env.t)
    (op : binary_int_arith_op) (arg1 arg2 : simple)
    (ty1 ty2 : flambda_type),
    argument_typed tenv arg1 ty1 ->
    argument_typed tenv arg2 ty2 ->
    well_formed_input tenv ty1 ->
    well_formed_input tenv ty2 ->
    let arith := Prim (Binary (Int_arith k op)) [arg1; arg2] in
    let results (holds : Z -> Z -> option Z -> Prop) : Prop :=
      forall i1 i2 : Z,
        possible_int k tenv ty1 i1 ->
        possible_int k tenv ty2 i2 ->
        holds i1 i2 (eval_int_arith (int_width k) op i1 i2)
    in
    (results
       (fun _ i2 r =>
          forall r' : Z,
            r = Some r' -> eval_int_arith (int_width k) Sub 0 i2 = Some r') ->
     runs_as tenv arith (negation_at k arg2))
    /\ (results
          (fun i1 _ r =>
             forall r' : Z,
               r = Some r' ->
               eval_int_arith (int_width k) Sub 0 i1 = Some r') ->
        runs_as tenv arith (negation_at k arg1))
    /\ (results
          (fun _ i2 r =>
             forall r' : Z,
               r = Some r' -> r' = eval_unary_int_arith k Not i2) ->
        runs_as tenv arith (complement_at k arg2))
    /\ (results
          (fun i1 _ r =>
             forall r' : Z,
               r = Some r' -> r' = eval_unary_int_arith k Not i1) ->
        runs_as tenv arith (complement_at k arg1)).

(* Where the primitive stays with the type of the results: every value of
   the primitive has the type of the numbers of a list that has every
   result, at the kind. *)
Definition int_arith_kinds_these_runs_statement : Prop :=
  forall (k : standard_int) (tenv : Typing_env.t)
    (op : binary_int_arith_op) (arg1 arg2 : simple)
    (ty1 ty2 : flambda_type) (results : list Z),
    argument_typed tenv arg1 ty1 ->
    argument_typed tenv arg2 ty2 ->
    well_formed_input tenv ty1 ->
    well_formed_input tenv ty2 ->
    (forall i1 i2 r : Z,
       possible_int k tenv ty1 i1 ->
       possible_int k tenv ty2 i2 ->
       eval_int_arith (int_width k) op i1 i2 = Some r ->
       In r results) ->
    runs_typed tenv (Prim (Binary (Int_arith k op)) [arg1; arg2])
      (these_of_kind k results).

(* Whatever the arguments are, every value of the primitive is a number
   of the kind. *)
Definition int_arith_kinds_any_runs_statement : Prop :=
  forall (k : standard_int) (tenv : Typing_env.t)
    (op : binary_int_arith_op) (arg1 arg2 : simple),
    runs_typed tenv (Prim (Binary (Int_arith k op)) [arg1; arg2])
      (any_of_kind k).

(* The two types fit every environment, have the kind of the integers of
   the kind, and have no free variable. *)
Definition kinds_result_types_fit_statement : Prop :=
  forall (k : standard_int) (tenv : Typing_env.t) (l : list Z),
    type_fits tenv (these_of_kind k l)
    /\ type_fits tenv (any_of_kind k)
    /\ FlambdaTypeGrammar.kind (these_of_kind k l) = kind_of_standard_int k
    /\ FlambdaTypeGrammar.kind (any_of_kind k) = kind_of_standard_int k
    /\ free_variables (these_of_kind k l) = []
    /\ free_variables (any_of_kind k) = [].
