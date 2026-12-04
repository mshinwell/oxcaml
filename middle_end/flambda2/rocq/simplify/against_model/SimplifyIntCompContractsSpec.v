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


(* THE COMPARISON OF TAGGED IMMEDIATES: what the theorem about it takes
   beside SimplifyReadingsSpec.v and SimplifyContractsSpec.v, which stay
   as they are. Three things.

   1. THE TERM AND THE INPUTS. The behaviour of a comparison of the
      compiler read as the model's; the model's term of the comparison;
      and what it is for the inputs of Simplify's function to read as
      the model's ([int_comp_inputs_read]). The reading of a primitive
      of SimplifyReadingsSpec.v has no comparison, so the term is read
      here: it IS the comparison of two simples that read as the two
      arguments.
   2. THE READINGS OF THE RESULT NUMBERS, a record [result_readings].
      The result of a comparison is a number of the compiler's
      [Target_ocaml_int], which Rocq has as a declared type that is not
      the type of the numbers of the arguments. In the compiler the two
      are one type.
   3. THREE GROUPS OF CONTRACTS, 11 fields: [comparisons] (the two
      compare functions of the numbers of the arguments), [results]
      (the result numbers and their sets) and [result_makers] (the type
      and the constant of naked immediates).

   A CONTRACT IS ASSUMED, NOT PROVED, as in SimplifyContractsSpec.v:
   each field has one line of what it says and one line of evidence
   (READ, TESTED or NONE), evidence is no proof, and Rocq can state no
   model of a group. The lines are named as there: a file without a
   folder before it is under middle_end/flambda2/ of the tree of this
   commit. THE LIMITS of every theorem over the contracts are in the
   head of that file.

   THE TEST OUTSIDE THIS TREE. The lines of evidence of the eleven
   fields name one test that is not in this tree. It ran the compiler's
   functions at the 64-bit width on 98 numbers: 0, 1, 2 and their
   negatives, the least tagged immediate and its neighbours, the
   greatest one, powers of two, and 60 generated ones. The numbers of
   the arguments were made as Simplify gets them, from a type by the
   prover. Its readings: [result_value] is the integer of a number, and
   [result_contents] the elements of a set in the order of the set. The
   model's comparison was the model's [eval_int_comp], as Rocq extracts
   it. It was also run at the two 32-bit widths, where no field fails:
   the fields that name the 64-bit width, and the two compare functions
   (no number fits by the reading there), have no case there. NOT RUN:
   a number outside the 98. A test shows nothing of the other numbers.

   This file follows no file of the compiler: the lines that it names
   as read are named, and none is taken. *)

From Stdlib Require Import ZArith Bool List.
From OxCamlFlambda2 Require Import FlambdaPrimitiveModel
  FlambdaPrimitiveSpec.
From OxCamlFlambda2 Require FlambdaModel FlambdaKindModel.
From OxCamlFlambda2Types Require Import FlambdaSimplifyArithSpec.
From OxCamlFlambda2Types Require FlambdaTypeGrammar FlambdaTypingEnv.
From Simplify Require Import Port_monad Kit_laws.
Require Simplify.Simplify_binary_primitive.
From Simplify.decl Require Debuginfo Downwards_acc Flambda
  Flambda2_types Flambda_kind Flambda_primitive Number_adjuncts
  Reg_width_const Simple Target_ocaml_int Target_system.
From SimplifyAgainstModel Require Export SimplifyContractsSpec.
Import ListNotations.

Local Open Scope Z_scope.

(* Simplify's functor at the comparison of tagged immediates, the module
   of its operations, its possible results, and the compiler's module
   of the result numbers. *)
Module Tagged_comp :=
  Simplify.Simplify_binary_primitive.Binary_int_comp_tagged_immediate.
Module Tagged_comp_ops :=
  Simplify.Simplify_binary_primitive
    .Int_ops_for_binary_comp_tagged_immediate.
Module Comp_result := Tagged_comp.Possible_result.
Module Imm := Simplify.decl.Target_ocaml_int.

(* ======================================================================== *)
(* 1. The term and the inputs                                               *)
(* ======================================================================== *)

(* [Flambda_primitive.signed_or_unsigned], [comparison] and
   [comparison_behaviour] of the compiler, as decl/ has them, read as
   the model's. *)
Definition model_signedness (s : P.signed_or_unsigned)
    : Model.signedness :=
  match s with
  | P.Signed => Model.Signed
  | P.Unsigned => Model.Unsigned
  end.

Definition model_int_comparison (c : P.comparison P.signed_or_unsigned)
    : Model.int_comparison :=
  match c with
  | P.Eq => Model.Int_eq
  | P.Neq => Model.Int_neq
  | P.Lt s => Model.Int_lt (model_signedness s)
  | P.Gt s => Model.Int_gt (model_signedness s)
  | P.Le s => Model.Int_le (model_signedness s)
  | P.Ge s => Model.Int_ge (model_signedness s)
  end.

Definition model_behaviour (b : P.comparison_behaviour P.signed_or_unsigned)
    : Model.int_comparison_behaviour :=
  match b with
  | P.Yielding_bool c => Model.Yielding_bool (model_int_comparison c)
  | P.Yielding_int_like_compare_functions s =>
    Model.Yielding_int_like_compare_functions
      (model_signedness s)
  end.

(* The model's term of the comparison of two tagged immediates. *)
Definition comparison
    (behaviour : P.comparison_behaviour P.signed_or_unsigned)
    (arg1_m arg2_m : FlambdaModel.simple) : FlambdaModel.named :=
  FlambdaModel.Prim
    (Model.Binary
       (Model.Int_comp FlambdaKindModel.Standard_tagged_immediate
          (model_behaviour behaviour)))
    [arg1_m; arg2_m].

(* The inputs of Simplify's function on a comparison of tagged
   immediates read as the model's: those of [inputs_read] of
   SimplifyReadingsSpec.v, but the term, which is the comparison
   [behaviour] of two simples that read as [arg1_m] and [arg2_m], with
   any debugging information. *)
Definition int_comp_inputs_read (R : readings) (dacc : DA.t)
    (term : Named.t)
    (behaviour : P.comparison_behaviour P.signed_or_unsigned)
    (arg1 : Simple.t) (arg1_ty : T.t) (arg2 : Simple.t) (arg2_ty : T.t)
    (tenv : FlambdaTypingEnv.Typing_env.t)
    (arg1_m : FlambdaModel.simple)
    (ty1_m : FlambdaTypeGrammar.flambda_type)
    (arg2_m : FlambdaModel.simple)
    (ty2_m : FlambdaTypeGrammar.flambda_type) : Prop :=
  accumulator_reads R dacc tenv
  /\ simple_reads R arg1 arg1_m
  /\ type_reads R arg1_ty ty1_m
  /\ simple_reads R arg2 arg2_m
  /\ type_reads R arg2_ty ty2_m
  /\ exists (a1 a2 : Simple.t) (dbg : Debuginfo.t),
       term
       = Simplify.decl.Flambda.Prim
           (P.Binary
              (P.Int_comp K.Standard_int.Tagged_immediate behaviour) a1 a2)
           dbg
       /\ simple_reads R a1 arg1_m
       /\ simple_reads R a2 arg2_m.

(* ======================================================================== *)
(* 2. The readings of the result numbers                                    *)
(* ======================================================================== *)

Record result_readings : Type := {
  (* A result number of the compiler, as an integer. MEANT: what
     [value_of] of SimplifyReadingsSpec.v is for a number of an
     argument. A constant function makes the claim of
     [Target_ocaml_int.bool_] false of the compiler. *)
  result_value : Imm.t -> Z;
  (* A set of result numbers as its finite contents. If every set reads
     as empty, the claim of [Target_ocaml_int.all_bools] is false. *)
  result_contents : Imm.Set_.t -> list Imm.t
}.

(* ======================================================================== *)
(* 3. The contracts                                                         *)
(* ======================================================================== *)

(* What a compare function says by the integer that it returns: -1 for
   a negative integer, 0 for 0, 1 for a positive one. *)
Definition sign_of (c : int) : Z :=
  if c <? 0 then -1 else if c =? 0 then 0 else 1.

(* Of a compare function of the numbers of the arguments, on two
   numbers that fit and read in the range of the tagged immediates:
   the integer that it returns says what the model's comparison of the
   two integers is, where it behaves as the compare functions do. *)
Definition compare_is_the_models (R : readings)
    (compare : Num.t -> Num.t -> M int) (s : Model.signedness) : Prop :=
  forall a b : Num.t,
    fits R a ->
    fits R b ->
    in_range tagged_width (value_of R a) = true ->
    in_range tagged_width (value_of R b) = true ->
    if_returns (compare a b)
      (fun c =>
         sign_of c
         = eval_int_comp tagged_width
             (Model.Yielding_int_like_compare_functions s) (value_of R a)
             (value_of R b)).

Record comparisons (R : readings) : Prop := {
  (* [Num.compare]: the model's comparison of the two integers as
     signed. *)
  (* ASSUMED. Read: numbers/target_ocaml_int.ml 277 to 286 (two numbers
     of one form are compared, it stops on two forms);
     numbers/one_bit_fewer.ml 125; simplify/number_adjuncts.ml 198 to
     199. NOT READ: the comparison of OCaml's 64-bit integers. Tested:
     the test outside this tree (the head) ran [Num.compare] on the
     9604 pairs of its 98 numbers and compared the sign of what it
     returns with the model's comparison as signed: none fails. *)
  compare_signed : compare_is_the_models R Num.compare Model.Signed;
  (* [Num.compare_unsigned]: the model's comparison of the two integers
     as unsigned, at the width of the tagged immediates. *)
  (* ASSUMED. Read: simplify/number_adjuncts.ml 187 to 195 and 211 to
     214 (a negative number is above one that is not; two of one sign
     are compared as signed). That this order by signs is the order of
     the model's unsigned readings, on two integers in the range of the
     tagged immediates, is a theorem of the model:
     [unsigned_compare_by_signs] (FlambdaModelUnsignedCompareSpec.v).
     THE FIELD STAYS A CLAIM ABOUT THE COMPILER'S FUNCTION: that the
     function does what the lines read say is not proved. Tested: the
     test outside this tree ran [Num.compare_unsigned] on the same 9604
     pairs and compared with the model's comparison as unsigned: none
     fails. (Against the model's comparison as signed 4784 of them
     fail, as they must.) *)
  compare_unsigned :
    compare_is_the_models R Num.compare_unsigned Model.Unsigned
}.

(* THE THREE CLAIMS ABOUT SETS BELOW ([result_all_bools],
   [result_zero_one_and_minus_one] and [result_set_of_list]) SAY WHICH
   NUMBERS A SET HAS, and not that it has no other. So a theorem over
   them shows that a set of result numbers COVERS the results. It does
   not show that the set is the results exactly, nor the least set. *)
Record results (Q : result_readings) : Prop := {
  (* [Target_ocaml_int.bool_] at the 64-bit width: a number that reads
     as 1 for true and as 0 for false. *)
  (* ASSUMED. Read: numbers/target_ocaml_int.ml 295 to 305 and 337 to
     342. Tested: the test outside this tree ran it on the two
     booleans: none fails. *)
  result_bool :
    forall b : bool,
      if_returns (Imm.bool_ Target_system.Machine_width.mk_Sixty_four b)
        (fun e => result_value Q e = if b then 1 else 0);
  (* [Target_ocaml_int.of_int] at the 64-bit width, of the integer -1,
     0 or 1: a number that reads as that integer. *)
  (* ASSUMED. Read: numbers/target_ocaml_int.ml 361 to 365;
     numbers/one_bit_fewer.ml 169. Tested: the test outside this tree
     ran it on -1, 0 and 1: none fails. *)
  result_of_int :
    forall i : int,
      i = -1 \/ i = 0 \/ i = 1 ->
      if_returns (Imm.of_int Target_system.Machine_width.mk_Sixty_four i)
        (fun e => result_value Q e = i);
  (* [Target_ocaml_int.all_bools] at the 64-bit width: a set that has a
     number that reads as 0 and one that reads as 1. *)
  (* ASSUMED. Read: numbers/target_ocaml_int.ml 615 to 616. Tested: the
     test outside this tree ran it: the set has 0 and 1. *)
  result_all_bools :
    if_returns (Imm.all_bools Target_system.Machine_width.mk_Sixty_four)
      (fun s =>
         In 0 (map (result_value Q) (result_contents Q s))
         /\ In 1 (map (result_value Q) (result_contents Q s)));
  (* [Target_ocaml_int.zero_one_and_minus_one] at the 64-bit width: a
     set that has numbers that read as -1, as 0 and as 1. *)
  (* ASSUMED. Read: numbers/target_ocaml_int.ml 618 to 619. Tested: the
     test outside this tree ran it: the set has -1, 0 and 1. *)
  result_zero_one_and_minus_one :
    if_returns
      (Imm.zero_one_and_minus_one
         Target_system.Machine_width.mk_Sixty_four)
      (fun s =>
         In (-1) (map (result_value Q) (result_contents Q s))
         /\ In 0 (map (result_value Q) (result_contents Q s))
         /\ In 1 (map (result_value Q) (result_contents Q s)));
  (* [Target_ocaml_int.compare] returns 0 only on two numbers that read
     as one integer. *)
  (* ASSUMED. Read: numbers/target_ocaml_int.ml 277 to 286. Tested: the
     test outside this tree ran it on the 9604 pairs of its 98 numbers:
     none fails. ON TWO NUMBERS MADE AT TWO MACHINE WIDTHS the function
     did not return in that test (a fatal error), on each of the 24
     pairs that it ran: the field says nothing there. *)
  result_compare :
    forall a b : Imm.t,
      if_returns (Imm.compare a b)
        (fun c => c = 0 -> result_value Q a = result_value Q b);
  (* [Target_ocaml_int.Set_.of_list]: for each number of the list, the
     set returned has a number that reads as the same integer. *)
  (* ASSUMED. Read: algorithms/container_types.ml 278 to 282;
     numbers/target_ocaml_int.ml 613. Tested: the test outside this
     tree ran it on 45 lists, some with a number twice: none fails. *)
  result_set_of_list :
    forall l : list Imm.t,
      if_returns (Imm.Set_.of_list l)
        (fun s =>
           forall c : Imm.t,
             In c l ->
             exists c' : Imm.t,
               In c' (result_contents Q s)
               /\ result_value Q c' = result_value Q c);
  (* [Target_ocaml_int.Set_.get_singleton]: a number is returned of a
     set whose contents are that one number, and none of any other
     set. *)
  (* ASSUMED. Read: algorithms/container_types.ml 299 to 312. Tested:
     the test outside this tree ran it on 63 sets (the empty one, sets
     of one number, sets of several): none fails. *)
  result_set_get_singleton :
    forall s : Imm.Set_.t,
      if_returns (Imm.Set_.get_singleton s)
        (fun answer =>
           match answer with
           | Some c => result_contents Q s = [c]
           | None => forall c : Imm.t, result_contents Q s <> [c]
           end)
}.

Record result_makers (R : readings) (Q : result_readings) : Prop := {
  (* The type of the naked immediates of a set reads as the model's
     type of the naked immediates of the integers that its contents
     read as. OF EVERY SET: of one number the model's type is the alias
     type of that constant, and of no number the bottom type, as the
     compiler's (FlambdaTypeGrammar.v, [these_naked_immediates]). *)
  (* ASSUMED. Tested: the creator is run in the model and in the
     compiler and the two types are compared
     (tests/semantics/types/types_difftest.ml 468 and 626;
     types_difftest.expected 135). ITS LIMIT: the tests compare types
     in a normal form of their own; whether that form keeps the order
     of a list of numbers was not read, and this field has the list in
     the order of [result_contents]. Read:
     types/grammar/more_type_creators.ml 64. Tested also: the test
     outside this tree ran the creator on 63 sets and compared the
     reading of its type with the model's type of the list of the
     elements, IN THE ORDER OF THE SET, by equality: none fails, the
     empty set and the sets of one number among them. That test sees
     the order: with the list in the other order it fails on each of
     the 61 sets of two numbers or more. *)
  type_these_naked :
    forall s : Imm.Set_.t,
      if_returns (T.these_naked_immediates s)
        (fun ty =>
           type_reads R ty
             (FlambdaTypeGrammar.these_naked_immediates
                (map (result_value Q) (result_contents Q s))));
  (* The simple of the constant of a naked immediate reads as the
     model's constant of the naked immediate that the number reads
     as. *)
  (* ASSUMED. Read: identifiers/int_ids.ml 376. The reading of the
     constant: tests/semantics/types/type_converter.ml 387, which Rocq
     does not have. Tested: the test outside this tree ran the two
     functions on its 98 numbers: none fails. *)
  (* CR mshinwell: this field cannot hold together with
     [make_constant_of_number] and [make_zero] of [makers]; the CR at
     [make_constant_of_number] in SimplifyContractsSpec.v says why. *)
  make_naked_constant :
    forall i : Imm.t,
      if_returns (Simplify.decl.Reg_width_const.naked_immediate i)
        (fun c =>
           if_returns (Simplify.decl.Simple.const c)
             (fun s =>
                simple_reads R s
                  (FlambdaModel.Const
                     (FlambdaModel.Naked_immediate (result_value Q i)))))
}.
