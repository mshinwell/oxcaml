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

(* Statements that three of the answers of Simplify's table for integer
   arithmetic with one argument unknown agree with the model's operation.
   The table is the functor [Int_ops_for_binary_arith] of
   Simplify_binary_primitive.v, which follows simplify_binary_primitive.ml of
   the compiler; this file takes it at the tagged immediates
   ([Int_ops_for_binary_arith_tagged_immediate]). The proofs are in
   FlambdaPortIntArithTableProofs.v. README.md explains the terms model,
   contract and Rocq text of Simplify.

   [op_lhs_unknown_statement] concludes that, for an operation and a known
   right argument in [compatible] (meant to be the numbers that fit the
   machine width), [op_lhs_unknown] does not raise and, if it returns,
   leaves the state unchanged. Its answer is then sound for the model's
   [eval_int_arith] at [tagged_width], the 63 bits of the model's tagged
   immediates, whatever machine width the table is given: for every unknown
   argument [j] in that range, the result is the value of [r] if the answer
   is [Exactly r], [j] if it is [The_other_side], and there is none if it is
   [Invalid]. [op_rhs_unknown_statement] is the same with the known argument
   on the left.

   The numbers of the table have the declared type [Num.t]. The statements
   assume four contracts, unproved claims about [Num.zero], [Num.one],
   [Num.minus_one] and [Num.equal], and hold for every machine width, map
   [value] from numbers to integers and set [compatible] for which the four
   contracts hold. *)

From Stdlib Require Import ZArith Bool.
From OxCamlFlambda2 Require Import FlambdaPrimitiveModel
  FlambdaPrimitiveSpec.
From OxCamlFlambda2Types Require Import FlambdaSimplifyArithSpec.
From Simplify Require Import Port_monad Kit_laws.
From Simplify Require Simplify_binary_primitive.
From Simplify.decl Require Flambda_primitive Scalar Target_system.

Local Open Scope Z_scope.

(* [P] is decl/Flambda_primitive.v of the Rocq text and [Model] is
   terms/FlambdaPrimitiveModel.v of the model. Names from
   Simplify_binary_primitive.v are written in full, from [Simplify], since
   decl/ has a file of that name too. *)
Module P := Simplify.decl.Flambda_primitive.
Module Model := OxCamlFlambda2.FlambdaPrimitiveModel.

(* ======================================================================== *)
(* Maps from the port's types to the model's                                  *)
(* ======================================================================== *)

(* [Scalar.Signedness.t] of the compiler, as decl/ declares it, mapped to
   the model's [signedness]. *)
Definition signedness_of_port (s : Scalar.Signedness.t) : Model.signedness :=
  match s with
  | Scalar.Signedness.Signed => Model.Signed
  | Scalar.Signedness.Unsigned => Model.Unsigned
  end.

(* [Flambda_primitive.binary_int_arith_op] of the compiler, as decl/
   declares it, mapped to the model's [binary_int_arith_op]. *)
Definition int_arith_op_of_port (op : P.binary_int_arith_op)
    : Model.binary_int_arith_op :=
  match op with
  | P.Add => Model.Add
  | P.Sub => Model.Sub
  | P.Mul => Model.Mul
  | P.Div s => Model.Div (signedness_of_port s)
  | P.Mod s => Model.Mod (signedness_of_port s)
  | P.And => Model.And
  | P.Or => Model.Or
  | P.Xor => Model.Xor
  end.

(* ======================================================================== *)
(* Calls that do not raise and keep the state                                 *)
(* ======================================================================== *)

(* At every fuel and from every state, [m] does not raise, and if it
   returns, [Q] holds of its value and the state is unchanged. [m] may run
   out of fuel. *)
Definition pure_if_returns {A : Type} (m : M A) (Q : A -> Prop) : Prop :=
  forall (n : nat) (s : ocaml_state),
    wp m (fun a s' => Q a /\ s' = s) no_exn n s.

(* ======================================================================== *)
(* The form of the contracts                                                *)
(* ======================================================================== *)

(* The form of the contracts, over a type [num] of numbers, a map [value]
   to integers and a set [compatible]. For the compiler's numbers,
   [compatible] is meant to be those that fit the machine width: its test of
   equality fails with a fatal error on numbers of two machine widths. *)
Section Any_numbers.

  Variable num : Type.
  Variable value : num -> Z.
  Variable compatible : num -> Prop.

  (* [constant] does not raise, and if it returns, the number is compatible
     and has the value [c], and the state is unchanged. *)
  Definition constant_reads_as (constant : M num) (c : Z) : Prop :=
    pure_if_returns constant (fun z => compatible z /\ value z = c).

  (* On two compatible numbers, [equal] does not raise, and if it returns,
     it says whether their values are equal, and the state is unchanged. *)
  Definition tests_equality (equal : num -> num -> M bool) : Prop :=
    forall a b : num,
      compatible a -> compatible b ->
      pure_if_returns (equal a b) (fun r => r = (value a =? value b)).

End Any_numbers.

Arguments constant_reads_as {num}.
Arguments tests_equality {num}.

(* [contracts_have_a_model_statement]: the four contracts hold of numbers
   that are integers with a mark of compatibility, where [model_equal] fails
   with a fatal error on two numbers with different marks. So the contracts
   are not contradictory. *)
Definition model_equal (a b : bool * Z) : M bool :=
  if Bool.eqb (fst a) (fst b)
  then ret (snd a =? snd b)
  else raise_ Fatal_error tt.

Definition contracts_have_a_model_statement : Prop :=
  let value := fun x : bool * Z => snd x in
  let compatible := fun x : bool * Z => fst x = true in
  constant_reads_as value compatible (ret (true, 0)) 0
  /\ constant_reads_as value compatible (ret (true, 1)) 1
  /\ constant_reads_as value compatible (ret (true, -1)) (-1)
  /\ tests_equality value compatible model_equal.

(* ======================================================================== *)
(* Soundness of an answer of the table                                        *)
(* ======================================================================== *)

(* The answers of the table over a type of numbers: the port's
   [binary_arith_outcome_for_one_side_only]. *)
Definition answer (num : Type) : Type :=
  Simplify.Simplify_binary_primitive.binary_arith_outcome_for_one_side_only
    num.

(* [result j] is the model's result when the unknown argument is [j]. The
   answer is sound if the result is what it says for every [j] in the range
   of the integers of [width] bits; outside it, the model's operation wraps. *)
Definition answer_is_sound {num : Type} (width : Z) (value : num -> Z)
    (a : answer num) (result : Z -> option Z) : Prop :=
  forall j : Z,
    in_range width j = true ->
    match a with
    | Simplify.Simplify_binary_primitive.Exactly r =>
      result j = Some (value r)
    | Simplify.Simplify_binary_primitive.The_other_side =>
      result j = Some j
    | Simplify.Simplify_binary_primitive.Invalid =>
      result j = None
    (* CR-someday mshinwell: The arm of [Negation_of_the_other_side],
       [Bitwise_not_of_the_other_side], [Float_negation_of_the_other_side]
       and [Cannot_simplify] asks nothing of the result. Integer negation and
       bitwise complement need lemmas about the model first. *)
    | Simplify.Simplify_binary_primitive.Negation_of_the_other_side
    | Simplify.Simplify_binary_primitive.Bitwise_not_of_the_other_side _
    | Simplify.Simplify_binary_primitive.Float_negation_of_the_other_side _
    | Simplify.Simplify_binary_primitive.Cannot_simplify =>
      True
    end.

(* ======================================================================== *)
(* The tagged immediates                                                    *)
(* ======================================================================== *)

(* The port's table at the tagged immediates. Its module of numbers is
   [Number_adjuncts.For_tagged_immediates.Num] of decl/Number_adjuncts.v,
   whose entries are declared, not those of the ported Number_adjuncts.v. *)
Module Tagged :=
  Simplify.Simplify_binary_primitive
    .Int_ops_for_binary_arith_tagged_immediate.
Module Num := Tagged.Num.

Section Tagged_immediates.

  (* The parameters of the statements: the machine width given to the
     table, a map from numbers to integers, and a set of compatible numbers,
     meant to be those that fit that machine width. *)
  Variable machine_width : Target_system.Machine_width.t.
  Variable value : Num.t -> Z.
  Variable compatible : Num.t -> Prop.

  (* The four contracts. *)

  (* At the machine width, [Num.zero] does not raise, and if it returns, the
     number is compatible and has the value 0, and the state is unchanged. *)
  Definition zero_is_0 : Prop :=
    constant_reads_as value compatible (Num.zero machine_width) 0.

  (* [Num.one] is like [Num.zero], with the value 1. *)
  Definition one_is_1 : Prop :=
    constant_reads_as value compatible (Num.one machine_width) 1.

  (* [Num.minus_one] is like [Num.zero], with the value -1. *)
  Definition minus_one_is_m1 : Prop :=
    constant_reads_as value compatible (Num.minus_one machine_width) (-1).

  (* On two compatible numbers, [Num.equal] does not raise, and if it
     returns, it says whether their values are equal, and the state is
     unchanged. *)
  Definition equal_is_equality : Prop :=
    tests_equality value compatible Num.equal.

  (* For an operation and a compatible right argument, [op_lhs_unknown] does
     not raise, and if it returns, the state is unchanged and its answer is
     sound for the model's operation at [tagged_width], the unknown argument
     on the left. *)
  Definition op_lhs_unknown_answers_soundly : Prop :=
    forall (op : P.binary_int_arith_op) (rhs : Num.t),
      (* CR-someday mshinwell: [compatible rhs], and [compatible lhs] in
         [op_rhs_unknown_answers_soundly]: both statements leave out calls
         whose known argument is not compatible, on which the contract of
         [Num.equal] asks nothing. *)
      compatible rhs ->
      pure_if_returns (Tagged.op_lhs_unknown machine_width op rhs)
        (fun a =>
           answer_is_sound tagged_width value a
             (fun j =>
                eval_int_arith tagged_width (int_arith_op_of_port op) j
                  (value rhs))).

  (* This is [op_lhs_unknown_answers_soundly] for [op_rhs_unknown], with the
     unknown argument on the right. *)
  Definition op_rhs_unknown_answers_soundly : Prop :=
    forall (op : P.binary_int_arith_op) (lhs : Num.t),
      compatible lhs ->
      pure_if_returns (Tagged.op_rhs_unknown machine_width op lhs)
        (fun a =>
           answer_is_sound tagged_width value a
             (fun j =>
                eval_int_arith tagged_width (int_arith_op_of_port op)
                  (value lhs) j)).

End Tagged_immediates.

(* The two statements quantify over every machine width, map [value] and
   set [compatible] for which the four contracts hold. *)
Definition op_lhs_unknown_statement : Prop :=
  forall (machine_width : Target_system.Machine_width.t)
    (value : Num.t -> Z) (compatible : Num.t -> Prop),
    zero_is_0 machine_width value compatible ->
    one_is_1 machine_width value compatible ->
    minus_one_is_m1 machine_width value compatible ->
    equal_is_equality value compatible ->
    op_lhs_unknown_answers_soundly machine_width value compatible.

Definition op_rhs_unknown_statement : Prop :=
  forall (machine_width : Target_system.Machine_width.t)
    (value : Num.t -> Z) (compatible : Num.t -> Prop),
    zero_is_0 machine_width value compatible ->
    one_is_1 machine_width value compatible ->
    minus_one_is_m1 machine_width value compatible ->
    equal_is_equality value compatible ->
    op_rhs_unknown_answers_soundly machine_width value compatible.
