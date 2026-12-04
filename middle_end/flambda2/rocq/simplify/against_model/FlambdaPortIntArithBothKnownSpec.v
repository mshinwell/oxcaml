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


(* The theorem here, proved in FlambdaPortIntArithBothKnownProofs.v, is
   about the port's [simplify] of [Binary_int_arith_tagged_immediate]
   (Simplify_binary_primitive.v), for an operation [op] on two tagged
   immediates whose provers both answer a set of known numbers. It names
   nothing of the model. README.md explains the terms contract, the port
   and if_returns.

   On this path [simplify] asserts that neither set is empty, and returns
   what [simplify_result_unknown] returns if the [cardinal] of a set is
   more than [max_num_possible_results], 10 (lines 459 and 696 to 703 of
   Simplify_binary_primitive.v; lines 133 and 245 to 248 of the
   compiler's simplify_binary_primitive.ml). Otherwise it folds over the
   [cross_product] of the two sets, adding [Exactly e] for each number [e]
   that [op] answers on a pair. On a set of one element [Exactly e] the
   check that follows, [simplify_check_possible_results], is the kernel of
   FlambdaPortIntArithExactlyKernelSpec.v.

   [gives_number_both_known_statement]: if [fold_visits], the rule of the
   fold of FlambdaPortIntArithInvalidSpec.v, holds of each set for a list
   of one number, [c1] and [c2], and [op] on [c1] and [c2], if it returns,
   answers a number with the property [number_has], then a result of
   [simplify] is the term of a simple that the relation [num_simple]
   relates to a number with that property. It assumes the seven premises
   of the kernel, the unproved claim [cross_product_of_one_number_each],
   and premises on what the calls of the path return. *)

From Stdlib Require Import ZArith List.
From Simplify Require Import Port_monad Kit_laws.
Require Simplify.Simplify_binary_primitive.
From Simplify.contracts Require List.
From Simplify.decl Require Bound_var Debuginfo Downwards_acc
  Downwards_env Flambda Flambda2_types Flambda_kind Flambda_primitive
  Number_adjuncts Simple Simplify_primitive_result Target_system.
From SimplifyAgainstModel Require Export
  FlambdaPortIntArithExactlyKernelSpec.
Import ListNotations.

Local Open Scope Z_scope.

(* [Num] is the declared module of the numbers of tagged immediates; its
   [cross_product], its sets [Num.Set_] and the sets of its pairs
   [Num.Pair.Set_] are declared, while [Tagged.op] is the port's own text.
   [Simplify.contracts.List] holds the contracts of [List]. [fold_visits]
   is defined in FlambdaPortIntArithInvalidSpec.v, [is_simple_result] and
   the two claims on the makers in FlambdaPortIntArithOtherSideResultSpec.v,
   and [set_of_one_number], [term_of_a_number] and [constant_of_a_number]
   in FlambdaPortIntArithExactlyKernelSpec.v. *)

(* ======================================================================== *)
(* The claim about cross_product                                            *)
(* ======================================================================== *)

(* Evidence for the claim below, for two sets of one number each: in
   middle_end/flambda2/numbers/target_ocaml_int.ml, lines 628 to 632,
   [cross_product] folds over the first set and, inside, over the second,
   adding each pair to a set of pairs that starts empty; lines 613 and 621
   to 626 make the sets of numbers and of pairs with Container_types.Make.
   In middle_end/flambda2/simplify/number_adjuncts.ml, lines 197 to 199
   include that file for tagged immediates, and lines 200 to 291 add no
   [cross_product]. In middle_end/flambda2/algorithms/container_types.ml,
   lines 268 to 270 and 316 to 321, these sets are Set.Make of the
   standard library, and the functions added at lines 271 to 313 include
   no fold, add or empty. In stdlib/set.ml, in [Make] (line 77), [add] to
   the empty set (lines 136 to 137) builds one node without a comparison,
   [empty] is at line 247, and [fold] (lines 385 to 388) of one node calls
   its function once. Neither that [add] nor that [fold] calls the
   comparison of pairs (container_types.ml, lines 19 to 24). *)

(* If the declared fold of numbers has the rule [fold_visits] on [nums1]
   for the list of the one number [c1], and on [nums2] for that of [c2],
   the declared [cross_product] of [nums1] and [nums2], if it returns,
   returns a set of pairs on which the declared fold of pairs has the rule
   for the list of the one pair of [c1] and [c2]. *)
Definition cross_product_of_one_number_each : Prop :=
  forall (nums1 nums2 : Num.Set_.t) (c1 c2 : Num.t),
    fold_visits Num.t Num.Set_.t (@Num.Set_.fold) nums1 [c1] ->
    fold_visits Num.t Num.Set_.t (@Num.Set_.fold) nums2 [c2] ->
    if_returns (Num.cross_product nums1 nums2)
      (fun all_pairs : Num.Pair.Set_.t =>
         fold_visits (Num.t * Num.t)%type Num.Pair.Set_.t
           (@Num.Pair.Set_.fold) all_pairs [(c1, c2)]).

(* ======================================================================== *)
(* What [simplify] returns where both arguments have known numbers          *)
(* ======================================================================== *)

(* [num_simple] relates numbers to simples, and [number_has] is a property
   of numbers; the caller chooses both. *)
Definition gives_number_both_known_statement : Prop :=
  forall num_simple : Num.t -> Simple.t -> Prop,
  Simplify.contracts.List.length_is_its_text ->
  Simplify.contracts.List.filter_map_is_its_text ->
  create_simple_is_simple ->
  create_of_simple_is_simple ->
  set_of_one_number ->
  term_of_a_number num_simple ->
  constant_of_a_number num_simple ->
  cross_product_of_one_number_each ->
  forall (machine_width : Target_system.Machine_width.t)
    (nums1 nums2 : Num.Set_.t) (c1 c2 : Num.t),
    (* CR-someday mshinwell: These two premises require the rule of the
       fold for lists of one number. For longer lists, the step may add a
       result to a set that is not empty, which may need a law of the
       declared comparison of numbers; none is assumed here. *)
    fold_visits Num.t Num.Set_.t (@Num.Set_.fold) nums1 [c1] ->
    fold_visits Num.t Num.Set_.t (@Num.Set_.fold) nums2 [c2] ->
    forall (op : P.binary_int_arith_op) (dacc : DA.t)
      (original_term : Named.t) (dbg : Debuginfo.t)
      (arg1 : Simple.t) (arg1_ty : T.t) (arg2 : Simple.t) (arg2_ty : T.t)
      (result_var : Bound_var.t) (denv : DE.t) (te : T.Typing_env.t)
      (number_has : Num.t -> Prop),
      (* The premises on the calls of the path. *)
      if_returns (DA.denv dacc) (fun d => d = denv) ->
      if_returns (DE.typing_env denv) (fun e => e = te) ->
      if_returns (Tagged.prover_lhs te arg1_ty)
        (fun answer => answer = T.Known_result nums1) ->
      if_returns (Tagged.prover_rhs te arg2_ty)
        (fun answer => answer = T.Known_result nums2) ->
      (* CR-someday mshinwell: These two premises leave out the calls of
         [cardinal] that answer more than 10. Where [simplify] reaches such
         an answer, it returns what [simplify_result_unknown] returns. *)
      if_returns (Num.Set_.cardinal nums1) (fun n => n <= 10) ->
      if_returns (Num.Set_.cardinal nums2) (fun n => n <= 10) ->
      if_returns (DE.machine_width denv) (fun w => w = machine_width) ->
      (* CR-someday mshinwell: This premise leaves out the calls of [op]
         that answer no number, as a division or a remainder may
         (number_adjuncts.ml in simplify/, lines 216 to 229). *)
      if_returns (Tagged.op machine_width op c1 c2)
        (fun a => exists e : Num.t, a = Some e /\ number_has e) ->
      if_returns
        (Simplify.Simplify_binary_primitive
           .Binary_int_arith_tagged_immediate.simplify op dacc
           original_term dbg arg1 arg1_ty arg2 arg2_ty result_var)
        (fun r : SPR.t =>
           exists (e : Num.t) (s : Simple.t),
             number_has e /\ num_simple e s /\ is_simple_result s r).
