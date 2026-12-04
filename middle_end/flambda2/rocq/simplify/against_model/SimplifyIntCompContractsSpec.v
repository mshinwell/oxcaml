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


(* This file defines what the theorems about Simplify's comparison of
   tagged immediates assume in addition to SimplifyReadingsSpec.v and
   SimplifyContractsSpec.v. README.md explains the terms reading, contract,
   model and Rocq text of Simplify.

   First, it defines the model's term of a comparison of two tagged
   immediates, and [int_comp_inputs_read], which says that the inputs of
   Simplify's function have readings. The reading of terms [term_reads] of
   SimplifyReadingsSpec.v has no comparison, so the term is given here.
   Second, it defines the record [result_readings], which interprets the
   result numbers. These have the compiler's type [Target_ocaml_int], which
   Rocq declares apart from the type of the numbers of the arguments; in the
   compiler the two are one type. Third, it declares three groups of
   contracts: [comparisons], about the two compare functions of the numbers
   of the arguments; [results], about the result numbers and their sets;
   and [result_makers], about the type and the constant of naked immediates.

   The fields of the three groups are unproved claims about calls that
   return. The two fields of [comparisons] constrain only the sign of the
   answer, for numbers that fit and whose integers are in range. The fields
   cite the compiler lines that were read, in files under
   middle_end/flambda2/ at this commit. The file does not follow a compiler
   source file and takes no line from one. *)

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

(* Short names for Simplify's functor at the comparison of tagged
   immediates, its module of operations, its possible results, and the
   compiler's module of the result numbers. *)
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

(* These functions map the compiler's [Flambda_primitive.signed_or_unsigned],
   [comparison] and [comparison_behaviour], as decl/ declares them, to the
   model's. *)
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

(* The inputs of Simplify's function on a comparison of tagged immediates
   have readings. This is [inputs_read] (SimplifyReadingsSpec.v), except
   that the term is the comparison [behaviour] of two simples with the
   readings [arg1_m] and [arg2_m], with any debugging information. *)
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
  (* A result number as an integer: for the result numbers, what
     [value_of] (SimplifyReadingsSpec.v) is for the numbers of the
     arguments. *)
  result_value : Imm.t -> Z;
  (* A set of result numbers as the list of its contents. *)
  result_contents : Imm.Set_.t -> list Imm.t
}.

(* ======================================================================== *)
(* 3. The contracts                                                         *)
(* ======================================================================== *)

(* The sign of the integer that a compare function returns: -1, 0 or 1. *)
Definition sign_of (c : int) : Z :=
  if c <? 0 then -1 else if c =? 0 then 0 else 1.

(* On two numbers that fit and whose integers are in the range of the
   tagged immediates, the sign of what [compare] returns is the model's
   comparison of the two integers with the signedness [s]. Here [fits] and
   [value_of] are those of SimplifyReadingsSpec.v. *)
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
  (* [compare_is_the_models] holds of [Num.compare] as signed. Read:
     numbers/target_ocaml_int.ml 277 to 286, which compare two numbers of
     one form and stop on two of different forms;
     numbers/one_bit_fewer.ml 125; simplify/number_adjuncts.ml 198 to 199. *)
  compare_signed : compare_is_the_models R Num.compare Model.Signed;
  (* [compare_is_the_models] holds of [Num.compare_unsigned] as unsigned.
     Read: simplify/number_adjuncts.ml 187 to 195 and 211 to 214, which put
     a negative number above one that is not and compare two of one sign as
     signed. The model's theorem [unsigned_compare_by_signs]
     (FlambdaModelUnsignedCompareSpec.v) shows that this order is the
     model's unsigned order on integers in the range of the tagged
     immediates. *)
  compare_unsigned :
    compare_is_the_models R Num.compare_unsigned Model.Unsigned
}.

(* Contracts about the result numbers and their sets. The integer of a
   result number is its [result_value], and the contents of a set are its
   [result_contents]. *)
Record results (Q : result_readings) : Prop := {
  (* A number that [Target_ocaml_int.bool_] returns at the 64-bit width has
     the integer 1 for true and 0 for false. Read:
     numbers/target_ocaml_int.ml 295 to 305 and 337 to 342. *)
  result_bool :
    forall b : bool,
      if_returns (Imm.bool_ Target_system.Machine_width.mk_Sixty_four b)
        (fun e => result_value Q e = if b then 1 else 0);
  (* A number that [Target_ocaml_int.of_int] returns at the 64-bit width,
     applied to -1, 0 or 1, has that integer. Read:
     numbers/target_ocaml_int.ml 361 to 365; numbers/one_bit_fewer.ml 169. *)
  result_of_int :
    forall i : int,
      i = -1 \/ i = 0 \/ i = 1 ->
      if_returns (Imm.of_int Target_system.Machine_width.mk_Sixty_four i)
        (fun e => result_value Q e = i);
  (* A set that [Target_ocaml_int.all_bools] returns at the 64-bit width
     has a number whose integer is 0 and one whose integer is 1. Read:
     numbers/target_ocaml_int.ml 615 to 616. *)
  result_all_bools :
    if_returns (Imm.all_bools Target_system.Machine_width.mk_Sixty_four)
      (fun s =>
         In 0 (map (result_value Q) (result_contents Q s))
         /\ In 1 (map (result_value Q) (result_contents Q s)));
  (* A set that [Target_ocaml_int.zero_one_and_minus_one] returns at the
     64-bit width has numbers whose integers are -1, 0 and 1. Read:
     numbers/target_ocaml_int.ml 618 to 619. *)
  result_zero_one_and_minus_one :
    if_returns
      (Imm.zero_one_and_minus_one
         Target_system.Machine_width.mk_Sixty_four)
      (fun s =>
         In (-1) (map (result_value Q) (result_contents Q s))
         /\ In 0 (map (result_value Q) (result_contents Q s))
         /\ In 1 (map (result_value Q) (result_contents Q s)));
  (* [Target_ocaml_int.compare] returns 0 only on two numbers with the
     same integer. Read: numbers/target_ocaml_int.ml 277 to 286. *)
  result_compare :
    forall a b : Imm.t,
      if_returns (Imm.compare a b)
        (fun c => c = 0 -> result_value Q a = result_value Q b);
  (* For each number of the list, the set that
     [Target_ocaml_int.Set_.of_list] returns has a number with the same
     integer. Read: algorithms/container_types.ml 278 to 282;
     numbers/target_ocaml_int.ml 613. *)
  result_set_of_list :
    forall l : list Imm.t,
      if_returns (Imm.Set_.of_list l)
        (fun s =>
           forall c : Imm.t,
             In c l ->
             exists c' : Imm.t,
               In c' (result_contents Q s)
               /\ result_value Q c' = result_value Q c);
  (* If [Target_ocaml_int.Set_.get_singleton] returns [Some c], the
     contents of the set are the number [c] alone; if it returns [None],
     they are not one number. Read: algorithms/container_types.ml 299 to
     312. *)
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
  (* [T.these_naked_immediates] of a set returns a type whose reading is the
     model's type of the naked immediates of the integers of the set's
     contents, in the order of [result_contents]. Read:
     types/grammar/more_type_creators.ml 64. Tested:
     tests/semantics/types/types_difftest.ml 468 and 626 compare the types
     of the model and of the compiler in a normal form that sorts the naked
     immediates (model_type.ml 109 to 115; types_difftest.expected 135). *)
  type_these_naked :
    forall s : Imm.Set_.t,
      if_returns (T.these_naked_immediates s)
        (fun ty =>
           type_reads R ty
             (FlambdaTypeGrammar.these_naked_immediates
                (map (result_value Q) (result_contents Q s))));
  (* The simple of the constant of a naked immediate has as a reading the
     model's constant naked immediate of the number's integer. Read:
     identifiers/int_ids.ml 376; the reading of the constant follows
     tests/semantics/types/type_converter.ml 387, which Rocq does not
     have. *)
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
