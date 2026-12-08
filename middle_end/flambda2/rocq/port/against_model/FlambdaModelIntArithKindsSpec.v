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


(* This file states lemmas of the model about the binary arithmetic of
   integers of every kind [k : standard_int]: the statements of
   FlambdaModelPrimitiveRunsSpec.v about tagged immediates, said of each
   kind. README.md explains the terms model and strictly satisfies.

   In the compiler, the functor [Binary_arith_like] is applied to
   [Int_ops_for_binary_arith] of a module of integers
   (middle_end/flambda2/simplify/simplify_binary_primitive.ml). It asks the
   prover of the module about the type of each argument, then computes at
   the width of the kind, as the head of
   deprecated/simplify/FlambdaSimplifyArithSpec.v describes.

   The statements, proved in FlambdaModelIntArithKindsProofs.v, give at every
   kind the four conclusions of [int_arith_tagged_runs_statement] and the four
   of [int_arith_tagged_prim_runs_statement], the type of the results, the type
   of every value, and that these two types fit every typing environment.
   [runs_as tenv d d'] says that wherever [d] returns, in a state that satisfies
   [tenv] strictly, [d'] returns the same value, heap and record; the statements
   about runs speak only of such states (decision D26).
   [int_arith_kinds_runs_statement], [int_arith_kinds_prim_runs_statement] and
   [int_arith_kinds_these_runs_statement] assume [argument_typed] of each
   argument and [well_formed_input] of its type (decision D32). In the model the
   widths are those of a 64-bit target (decision D17), and a division by zero
   has no value (decision D14). *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec FlambdaValueSpec FlambdaPrimitive FlambdaPrimitiveSpec
  FlambdaHeapSpec FlambdaSemanticsSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaTypingEnv FlambdaTypingEnvInvariantSpec
  FlambdaMeetSpec FlambdaProvers FlambdaProversSpec
  FlambdaSimplifyPrimitivesSpec FlambdaSimplifyArithSpec.
From SimplifyAgainstModel Require Import FlambdaModelPrimitiveRunsSpec.
Import ListNotations.

Local Open Scope Z_scope.

(* ======================================================================== *)
(* The numbers that an argument may be                                      *)
(* ======================================================================== *)

(* The prover of the model that Simplify asks about the integers of a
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

(* The numbers in the range of [width] that an answer of a prover allows:
   those answered; any, if the prover does not know; none, if it answers
   Invalid. *)
Definition possible_of_answer (width : Z)
    (answer : option (Meet_shortcut.t (list Z))) (i : Z) : Prop :=
  in_range width i = true
  /\ match answer with
     | Some (Meet_shortcut.Known_result imms) => In i imms
     | Some Meet_shortcut.Invalid => False
     | Some Meet_shortcut.Need_meet | None => True
     end.

(* The numbers that an argument of type [ty] may be, at the kind. For the
   tagged immediates it is [possible_tagged_immediate]. *)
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

(* The type of every number of the kind, which Simplify gives the variable
   where nothing is known. *)
Definition any_of_kind (k : standard_int) : flambda_type :=
  match k with
  | Standard_tagged_immediate => any_tagged_immediate
  | _ => unknown (kind_of_standard_int k)
  end.

(* ======================================================================== *)
(* The statements                                                           *)
(* ======================================================================== *)

(* Over the numbers that the arguments may be, the primitive runs as the
   constant [result] if every result is [result], as an argument if every
   result is that argument, and has no value if there is no result. *)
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

(* Over the numbers that the arguments may be, the primitive runs as the
   negation of an argument if every result is the negation of that
   argument, and as its complement likewise. *)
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

(* If every result of the operation is in [results], every value of the
   primitive has the type [these_of_kind k results] ([runs_typed]). *)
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

(* Whatever the arguments, every value of the primitive has the type
   [any_of_kind k]. *)
Definition int_arith_kinds_any_runs_statement : Prop :=
  forall (k : standard_int) (tenv : Typing_env.t)
    (op : binary_int_arith_op) (arg1 arg2 : simple),
    runs_typed tenv (Prim (Binary (Int_arith k op)) [arg1; arg2])
      (any_of_kind k).

(* The two types fit every typing environment ([type_fits]), have the kind
   [kind_of_standard_int k] and have no free variable. *)
Definition kinds_result_types_fit_statement : Prop :=
  forall (k : standard_int) (tenv : Typing_env.t) (l : list Z),
    type_fits tenv (these_of_kind k l)
    /\ type_fits tenv (any_of_kind k)
    /\ FlambdaTypeGrammar.kind (these_of_kind k l) = kind_of_standard_int k
    /\ FlambdaTypeGrammar.kind (any_of_kind k) = kind_of_standard_int k
    /\ free_variables (these_of_kind k l) = []
    /\ free_variables (any_of_kind k) = [].
