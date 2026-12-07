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


(* The three theorems here, proved in FlambdaPortIntArithTwoNumbersProofs.v,
   are about [op] of [Int_ops_for_binary_arith] at the tagged immediates
   (Simplify_binary_primitive.v, lines 824 to 842): the operation of the Rocq
   text of Simplify on two known numbers. It ignores the machine width that
   it is given, and for each operation it calls one declared function of
   [Num] (decl/Number_adjuncts.v, lines 3110 to 3167). README.md explains the
   terms contract, model and Rocq text of Simplify, and [if_returns].

   - [op_of_two_numbers_statement]: if [op] answers [Some e] on two
     compatible numbers whose values are in the 63-bit range of
     [tagged_width], every result of the model's [eval_int_arith] on their
     values is [value e].
   - [op_answers_a_number_statement]: for an operation other than division
     and remainder, [op], if it returns, answers [Some] of a number.
   - [model_let_of_two_numbers_statement]: if [op] answers [Some e] on two
     compatible numbers, [e] has the property [model_let_is_the_number]: in
     the model, the [Let] of the operation on two arguments whose types allow
     no other numbers than these refines the [Let] of the constant [value e].

   [value] gives the integer that a number stands for, and the parameter
   [compatible] is meant to hold of the numbers that fit the machine width
   (FlambdaPortIntArithTableSpec.v). The first and third theorems assume
   that the machine width is [Target_system.Machine_width.mk_Sixty_four], and
   they assume the ten contracts below. The second assumes no contract. *)

From Stdlib Require Import ZArith Bool List.
From OxCamlFlambda2 Require Import FlambdaPrimitive
  FlambdaPrimitiveSpec.
From OxCamlFlambda2 Require FlambdaTermLanguage FlambdaKind.
From OxCamlFlambda2Types Require Import FlambdaSimplifyArithSpec.
From OxCamlFlambda2Types Require FlambdaTypeGrammar FlambdaTypingEnv
  FlambdaTypingEnvInvariantSpec FlambdaSimplifyPrimitivesSpec.
From Simplify Require Import Port_monad Kit_laws.
Require Simplify.Simplify_binary_primitive.
From Simplify.decl Require Flambda_primitive Number_adjuncts Scalar
  Target_system.
From SimplifyAgainstModel Require Export
  FlambdaPortIntArithExactlySpec.
Import ListNotations.

Local Open Scope Z_scope.

(* [P], [Tagged], [Num] and [Model] are the short names of
   FlambdaPortIntArithTableSpec.v: [Tagged.op] is the Rocq text's [op], and
   [Num] the declared module of its numbers. [if_returns] is that of
   FlambdaPortIntArithInvalidSpec.v. [mk_Sixty_four] is a declared value,
   which the extraction replaces by the compiler's constructor Sixty_four
   (utils/target_system.mli, line 52). *)

(* ======================================================================== *)
(* The two forms of a claim                                                 *)
(* ======================================================================== *)

(* A form of contract for [f] of the type of [Num.add]: on two compatible
   numbers whose values are in range, if [f] returns [c], the model's
   operation for [op] on their values has the result [value c]. *)
Definition result_is_sound {num : Type} (value : num -> Z)
    (compatible : num -> Prop) (f : num -> num -> M num)
    (op : P.binary_int_arith_op) : Prop :=
  forall a b : num,
    compatible a ->
    compatible b ->
    in_range tagged_width (value a) = true ->
    in_range tagged_width (value b) = true ->
    if_returns (f a b)
      (fun c =>
         eval_int_arith tagged_width (int_arith_op_of_port op) (value a)
           (value b)
         = Some (value c)).

(* The form for [f] of the type of [Num.div]: on the same numbers, if [f]
   returns [Some c], every result of the model's operation is [value c]. It
   has none on a zero divisor (decision D14 of the model). *)
Definition some_result_is_sound {num : Type} (value : num -> Z)
    (compatible : num -> Prop) (f : num -> num -> M (option num))
    (op : P.binary_int_arith_op) : Prop :=
  forall a b : num,
    compatible a ->
    compatible b ->
    in_range tagged_width (value a) = true ->
    in_range tagged_width (value b) = true ->
    if_returns (f a b)
      (fun answer =>
         forall c : num,
           answer = Some c ->
           forall r : Z,
             eval_int_arith tagged_width (int_arith_op_of_port op)
               (value a) (value b)
             = Some r ->
             r = value c).

(* ======================================================================== *)
(* The ten claims                                                           *)
(* ======================================================================== *)

(* Each of the ten contracts assumes, at the machine width [mk_Sixty_four],
   that a declared function of [Num] agrees with the model's operation at
   [tagged_width], in the form [result_is_sound] or [some_result_is_sound].
   They speak only of compatible numbers: in the compiler the functions of
   division and remainder assert that their two numbers have the same
   machine width, and the functions under them end in a fatal error on two
   numbers of different forms.

   They follow these lines of the compiler. In
   middle_end/flambda2/simplify/number_adjuncts.ml, lines 198 to 199 make
   the numbers of the tagged immediates those of target_ocaml_int.ml, and
   lines 200 to 291 define no [add], [sub], [mul], [and_], [or_] or [xor] of
   their own. In lines 216 to 229, each function of division or remainder
   asserts that its two numbers have the same machine width, answers None
   where the second number is zero, and otherwise answers Some of the result
   of the function of target_ocaml_int.ml. In
   middle_end/flambda2/numbers/target_ocaml_int.ml, lines 19 to 22 give a
   number one of the forms Int31, Int32 and Int63; lines 232 to 256 take the
   64-bit operations from OCaml's Int64; lines 264 to 265 make Int63
   One_bit_fewer.Make of them, and lines 272 to 275 make it the form of the
   machine width Sixty_four only; in lines 452 to 562, each function
   computes in the form of its two numbers and ends in a fatal error on two
   numbers of different forms. In middle_end/flambda2/numbers/one_bit_fewer.ml,
   lines 137 to 139 define sign and zero extension by one bit, and in lines
   210 to 231 each operation is the 64-bit one, with sign extension of the
   result for [add], [sub], [mul], [div], [unsigned_div] and [unsigned_mod],
   and zero extension of the arguments for the last two. At the other machine
   widths the compiler computes on 31 or 32 bits (line 113 of
   target_ocaml_int.ml takes the 32-bit [add] from Int32), so each contract
   assumes the equation of the machine width. *)

Definition add_is_sound (machine_width : Target_system.Machine_width.t)
    (value : Num.t -> Z) (compatible : Num.t -> Prop) : Prop :=
  machine_width = Target_system.Machine_width.mk_Sixty_four ->
  result_is_sound value compatible Num.add P.Add.

Definition sub_is_sound (machine_width : Target_system.Machine_width.t)
    (value : Num.t -> Z) (compatible : Num.t -> Prop) : Prop :=
  machine_width = Target_system.Machine_width.mk_Sixty_four ->
  result_is_sound value compatible Num.sub P.Sub.

Definition mul_is_sound (machine_width : Target_system.Machine_width.t)
    (value : Num.t -> Z) (compatible : Num.t -> Prop) : Prop :=
  machine_width = Target_system.Machine_width.mk_Sixty_four ->
  result_is_sound value compatible Num.mul P.Mul.

Definition and_is_sound (machine_width : Target_system.Machine_width.t)
    (value : Num.t -> Z) (compatible : Num.t -> Prop) : Prop :=
  machine_width = Target_system.Machine_width.mk_Sixty_four ->
  result_is_sound value compatible Num.and_ P.And.

Definition or_is_sound (machine_width : Target_system.Machine_width.t)
    (value : Num.t -> Z) (compatible : Num.t -> Prop) : Prop :=
  machine_width = Target_system.Machine_width.mk_Sixty_four ->
  result_is_sound value compatible Num.or_ P.Or.

Definition xor_is_sound (machine_width : Target_system.Machine_width.t)
    (value : Num.t -> Z) (compatible : Num.t -> Prop) : Prop :=
  machine_width = Target_system.Machine_width.mk_Sixty_four ->
  result_is_sound value compatible Num.xor P.Xor.

(* The four contracts of division and remainder. *)

Definition div_is_sound (machine_width : Target_system.Machine_width.t)
    (value : Num.t -> Z) (compatible : Num.t -> Prop) : Prop :=
  machine_width = Target_system.Machine_width.mk_Sixty_four ->
  some_result_is_sound value compatible Num.div
    (P.Div Scalar.Signedness.Signed).

Definition mod_is_sound (machine_width : Target_system.Machine_width.t)
    (value : Num.t -> Z) (compatible : Num.t -> Prop) : Prop :=
  machine_width = Target_system.Machine_width.mk_Sixty_four ->
  some_result_is_sound value compatible Num.mod_
    (P.Mod Scalar.Signedness.Signed).

Definition unsigned_div_is_sound
    (machine_width : Target_system.Machine_width.t) (value : Num.t -> Z)
    (compatible : Num.t -> Prop) : Prop :=
  machine_width = Target_system.Machine_width.mk_Sixty_four ->
  some_result_is_sound value compatible Num.unsigned_div
    (P.Div Scalar.Signedness.Unsigned).

Definition unsigned_mod_is_sound
    (machine_width : Target_system.Machine_width.t) (value : Num.t -> Z)
    (compatible : Num.t -> Prop) : Prop :=
  machine_width = Target_system.Machine_width.mk_Sixty_four ->
  some_result_is_sound value compatible Num.unsigned_mod
    (P.Mod Scalar.Signedness.Unsigned).

(* ======================================================================== *)
(* 1. The port's [op] is sound for the model's operation on two numbers     *)
(* ======================================================================== *)

(* Under the machine width [mk_Sixty_four] and the ten contracts, on two
   compatible numbers whose values are in range: if [op] answers [Some e],
   every result of the model's operation on their values is [value e]. *)
Definition op_of_two_numbers_statement : Prop :=
  forall (machine_width : Target_system.Machine_width.t)
    (value : Num.t -> Z) (compatible : Num.t -> Prop),
    (* CR-someday mshinwell: The equation of the machine width leaves out the
       compiler's other machine widths, whose numbers have 31 or 32 bits. The
       model takes the target to have 64 bits (its decision D17). *)
    machine_width = Target_system.Machine_width.mk_Sixty_four ->
    add_is_sound machine_width value compatible ->
    sub_is_sound machine_width value compatible ->
    mul_is_sound machine_width value compatible ->
    and_is_sound machine_width value compatible ->
    or_is_sound machine_width value compatible ->
    xor_is_sound machine_width value compatible ->
    div_is_sound machine_width value compatible ->
    mod_is_sound machine_width value compatible ->
    unsigned_div_is_sound machine_width value compatible ->
    unsigned_mod_is_sound machine_width value compatible ->
    forall (op : P.binary_int_arith_op) (c1 c2 : Num.t),
      compatible c1 ->
      compatible c2 ->
      in_range tagged_width (value c1) = true ->
      in_range tagged_width (value c2) = true ->
      if_returns (Tagged.op machine_width op c1 c2)
        (fun answer =>
           forall e : Num.t,
             (* CR-someday mshinwell: An answer [None] of [op] gets no
                conclusion: nothing relates it to the model's operation,
                which has no result on a zero divisor. *)
             answer = Some e ->
             forall r : Z,
               eval_int_arith tagged_width (int_arith_op_of_port op)
                 (value c1) (value c2)
               = Some r ->
               r = value e).

(* ======================================================================== *)
(* 2. For six operations the port's [op] answers a number                   *)
(* ======================================================================== *)

(* The six operations other than division and remainder. *)
Definition is_not_a_division (op : P.binary_int_arith_op) : Prop :=
  match op with
  | P.Add | P.Sub | P.Mul | P.And | P.Or | P.Xor => True
  | P.Div _ | P.Mod _ => False
  end.

(* For those six, at any machine width and on any two numbers, [op], if it
   returns, answers [Some] of a number, since the Rocq text wraps what the
   declared function returns. No contract is assumed. *)
Definition op_answers_a_number_statement : Prop :=
  forall (machine_width : Target_system.Machine_width.t)
    (op : P.binary_int_arith_op) (c1 c2 : Num.t),
    (* CR-someday mshinwell: [is_not_a_division] leaves out division and
       remainder, even with a divisor other than zero. *)
    is_not_a_division op ->
    if_returns (Tagged.op machine_width op c1 c2)
      (fun answer => exists e : Num.t, answer = Some e).

(* ======================================================================== *)
(* 3. The model's term for two numbers                                      *)
(* ======================================================================== *)

(* [c] covers [ty_m]: every number possible in the model for [ty_m] in
   [tenv] is [value c]. When the prover returns the specified known set,
   [known_result_covers] gives this for the corresponding environment and
   type if its list consists of [c] alone. *)
Definition one_number_covers (value : Num.t -> Z)
    (tenv : FlambdaTypingEnv.Typing_env.t)
    (ty_m : FlambdaTypeGrammar.flambda_type) (c : Num.t) : Prop :=
  forall i : Z, possible_tagged_immediate tenv ty_m i -> value c = i.

(* A property of [e]. For every [tenv] with well-formed types, two types
   that [c1] and [c2] cover, and two simples that have those types in [tenv]
   at the normal name mode ([argument_type]), the [Let] of the operation on
   the simples refines the [Let] of [value e] ([model_let_is_the_constant]). *)
Definition model_let_is_the_number (value : Num.t -> Z)
    (op : P.binary_int_arith_op) (c1 c2 e : Num.t) : Prop :=
  forall (tenv : FlambdaTypingEnv.Typing_env.t)
    (ty1_m ty2_m : FlambdaTypeGrammar.flambda_type),
    (* CR-someday mshinwell: The covers leave out argument types for which
       the model allows more than one tagged immediate. *)
    one_number_covers value tenv ty1_m c1 ->
    one_number_covers value tenv ty2_m c2 ->
    (* The premises of the model's statement. *)
    forall arg1_m arg2_m : FlambdaIdentifiers.simple,
      FlambdaSimplifyPrimitivesSpec.argument_type tenv arg1_m ty1_m ->
      FlambdaSimplifyPrimitivesSpec.argument_type tenv arg2_m ty2_m ->
      FlambdaTypingEnvInvariantSpec.types_well_formed tenv ->
      model_let_is_the_constant tenv op arg1_m arg2_m (value e).

(* Under the machine width [mk_Sixty_four] and the ten contracts, on two
   compatible numbers: if [op] answers [Some e], [e] has the property
   [model_let_is_the_number]. This is the first conclusion of the model's
   [let_int_arith_tagged_statement], at two known numbers. *)
Definition model_let_of_two_numbers_statement : Prop :=
  forall (machine_width : Target_system.Machine_width.t)
    (value : Num.t -> Z) (compatible : Num.t -> Prop),
    (* CR-someday mshinwell: [model_let_of_two_numbers_statement] is stated
       only at the machine width [mk_Sixty_four]. *)
    machine_width = Target_system.Machine_width.mk_Sixty_four ->
    add_is_sound machine_width value compatible ->
    sub_is_sound machine_width value compatible ->
    mul_is_sound machine_width value compatible ->
    and_is_sound machine_width value compatible ->
    or_is_sound machine_width value compatible ->
    xor_is_sound machine_width value compatible ->
    div_is_sound machine_width value compatible ->
    mod_is_sound machine_width value compatible ->
    unsigned_div_is_sound machine_width value compatible ->
    unsigned_mod_is_sound machine_width value compatible ->
    forall (op : P.binary_int_arith_op) (c1 c2 : Num.t),
      compatible c1 ->
      compatible c2 ->
      if_returns (Tagged.op machine_width op c1 c2)
        (fun answer =>
           forall e : Num.t,
             (* CR-someday mshinwell: Here an answer [None] of [op] gets no
                conclusion, so nothing says that the term is Invalid. *)
             answer = Some e ->
             model_let_is_the_number value op c1 c2 e).
