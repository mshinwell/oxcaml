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


(* The two statements here, proved in
   FlambdaPortIntArithTwoNumbersResultProofs.v, are about [simplify] of
   [Binary_int_arith_tagged_immediate] (Simplify_binary_primitive.v) on an
   integer operation [op] of two tagged immediates, where the provers return
   known sets and the fold rules use the one-element lists [c1] and [c2].
   README.md explains the terms reading, contract, model, Rocq text of
   Simplify and [if_returns]. The readings are parameters: [env_reads],
   [type_reads] and [simple_reads] at a numbering [n]; [value], the integer
   of a number; and [num_simple], which relates a number to a simple.

   If [simplify] returns [r], there is an integer [result] such that [r] is
   the term of a simple that has the model's tagged immediate constant of
   [result] as a reading at [n], and the model's [Let] of the operation on
   [arg1_m] and [arg2_m] refines the [Let] of that constant under [tenv]
   ([model_let_is_the_constant]). Here [tenv] is a reading of the typing
   environment, and [arg1_m] and [arg2_m] are simples of the model whose
   types in [tenv] are readings of the argument types.

   Both statements assume the 64-bit machine width and selected contracts
   from other files, including the ten claims such as [add_is_sound] and,
   for each argument, the claim [known_result_covers] on the prover. They
   assume the law [constants_read_as_constants], that [c1] and [c2] satisfy
   the parameter [compatible], and that the types of [tenv] are well formed.
   The second statement, for the operations that are not divisions or
   remainders, drops the premise on what [op] returns. *)

From Stdlib Require Import ZArith Bool List.
From OxCamlFlambda2 Require FlambdaTermLanguage FlambdaKind.
From OxCamlFlambda2Types Require Import FlambdaSimplifyArithSpec.
From OxCamlFlambda2Types Require FlambdaTypeGrammar FlambdaTypingEnv
  FlambdaTypingEnvInvariantSpec FlambdaTypingEnvRefinementSpec
  FlambdaSimplifyPrimitivesSpec.
From Simplify Require Import Port_monad Kit_laws.
Require Simplify.Simplify_binary_primitive.
From Simplify.contracts Require List.
From Simplify.decl Require Bound_var Debuginfo Downwards_acc
  Downwards_env Flambda Flambda2_types Flambda_kind Flambda_primitive
  Number_adjuncts Simple Simplify_primitive_result Target_system.
From SimplifyAgainstModel Require Export
  FlambdaPortIntArithExactlyResultSpec FlambdaPortIntArithBothKnownSpec
  FlambdaPortIntArithTwoNumbersSpec.
Import ListNotations.

Local Open Scope Z_scope.

(* The short names [P], [Tagged], [Num], [DA], [DE], [T], [Named] and [SPR]
   are those of the earlier files of this folder. [fold_visits] is defined in
   FlambdaPortIntArithInvalidSpec.v, [known_result_covers] in
   FlambdaPortIntArithInvalidTermSpec.v, and [is_simple_result] in
   FlambdaPortIntArithOtherSideResultSpec.v. *)

(* ======================================================================== *)
(* 1. Both together, where [op] answers a number                            *)
(* ======================================================================== *)

(* The statement for every operation. The premises of the case say what the
   calls on the path of [simplify] return, if they return, including that
   the port's [op] on [c1] and [c2] gives [Some] of a number. *)
Definition both_of_two_numbers_statement : Prop :=
  forall num_simple : Num.t -> Simple.t -> Prop,
  Simplify.contracts.List.length_is_its_text ->
  Simplify.contracts.List.filter_map_is_its_text ->
  create_simple_is_simple ->
  create_of_simple_is_simple ->
  set_of_one_number ->
  term_of_a_number num_simple ->
  constant_of_a_number num_simple ->
  cross_product_of_one_number_each ->
  forall (numbering : Type)
    (env_reads :
       numbering -> T.Typing_env.t -> FlambdaTypingEnv.Typing_env.t -> Prop)
    (type_reads :
       numbering -> T.t -> FlambdaTypeGrammar.flambda_type -> Prop)
    (simple_reads : numbering -> Simple.t -> FlambdaIdentifiers.simple -> Prop)
    (n : numbering)
    (machine_width : Target_system.Machine_width.t)
    (value : Num.t -> Z) (compatible : Num.t -> Prop),
    (* The 64-bit machine width, and the ten claims. *)
    (* CR-someday mshinwell: The equation of the machine width leaves out
       32-bit targets, in this statement and in
       [both_of_two_numbers_no_div_statement] (decision D17). *)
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
    (* The law, for the same [value] and [num_simple], at [n]. *)
    constants_read_as_constants numbering simple_reads n value num_simple ->
    forall (nums1 nums2 : Num.Set_.t) (c1 c2 : Num.t),
      (* CR-someday mshinwell: The fold rules at [c1] and [c2] limit both
         statements to known prover answers with a one-element list in the
         fold rule of each set. *)
      fold_visits Num.t Num.Set_.t (@Num.Set_.fold) nums1 [c1] ->
      fold_visits Num.t Num.Set_.t (@Num.Set_.fold) nums2 [c2] ->
      compatible c1 ->
      compatible c2 ->
      (* The claim on the prover, for each set and the corresponding
         one-element list. *)
      known_result_covers numbering env_reads type_reads n value nums1
        [c1] ->
      known_result_covers numbering env_reads type_reads n value nums2
        [c2] ->
      forall (op : P.binary_int_arith_op) (dacc : DA.t)
        (original_term : Named.t) (dbg : Debuginfo.t)
        (arg1 : Simple.t) (arg1_ty : T.t) (arg2 : Simple.t) (arg2_ty : T.t)
        (result_var : Bound_var.t) (denv : DE.t) (te : T.Typing_env.t),
        (* The case. *)
        if_returns (DA.denv dacc) (fun d => d = denv) ->
        if_returns (DE.typing_env denv) (fun e => e = te) ->
        if_returns (Tagged.prover_lhs te arg1_ty)
          (fun answer => answer = T.Known_result nums1) ->
        if_returns (Tagged.prover_rhs te arg2_ty)
          (fun answer => answer = T.Known_result nums2) ->
        (* CR-someday mshinwell: The premises on [cardinal] leave out, in both
           statements, inputs for which either call can return more than 10. *)
        if_returns (Num.Set_.cardinal nums1) (fun k => k <= 10) ->
        if_returns (Num.Set_.cardinal nums2) (fun k => k <= 10) ->
        if_returns (DE.machine_width denv) (fun w => w = machine_width) ->
        (* CR-someday mshinwell: The premise on the port's [op] leaves out a
           division or remainder for which [op] can return [None] on [c1]
           and [c2]; the model's conclusion for that case (decision D14) is
           not stated. *)
        if_returns (Tagged.op machine_width op c1 c2)
          (fun a => exists e : Num.t, a = Some e) ->
        (* The readings at [n]. *)
        forall (tenv : FlambdaTypingEnv.Typing_env.t)
          (ty1_m ty2_m : FlambdaTypeGrammar.flambda_type),
          env_reads n te tenv ->
          type_reads n arg1_ty ty1_m ->
          type_reads n arg2_ty ty2_m ->
          (* The premises of the model. *)
          forall arg1_m arg2_m : FlambdaIdentifiers.simple,
            FlambdaSimplifyPrimitivesSpec.argument_type tenv arg1_m ty1_m ->
            FlambdaSimplifyPrimitivesSpec.argument_type tenv arg2_m ty2_m ->
            FlambdaTypingEnvInvariantSpec.types_well_formed tenv ->
            if_returns
              (Simplify.Simplify_binary_primitive
                 .Binary_int_arith_tagged_immediate.simplify op dacc
                 original_term dbg arg1 arg1_ty arg2 arg2_ty result_var)
              (fun r : SPR.t =>
                 exists result : Z,
                   (exists s : Simple.t,
                      is_simple_result s r
                      /\ simple_reads n s
                           (FlambdaIdentifiers.Const
                              (FlambdaIdentifiers.Tagged_immediate result)))
                   /\ model_let_is_the_constant tenv op arg1_m arg2_m
                        result).

(* ======================================================================== *)
(* 2. Both together, for the operations that are not divisions              *)
(* ======================================================================== *)

(* The same for an operation that is not a division or a remainder, without
   the premise on [op]: for these six operations, [op] gives [Some] of a
   number if it returns ([op_answers_a_number_statement]). *)
Definition both_of_two_numbers_no_div_statement : Prop :=
  forall num_simple : Num.t -> Simple.t -> Prop,
  Simplify.contracts.List.length_is_its_text ->
  Simplify.contracts.List.filter_map_is_its_text ->
  create_simple_is_simple ->
  create_of_simple_is_simple ->
  set_of_one_number ->
  term_of_a_number num_simple ->
  constant_of_a_number num_simple ->
  cross_product_of_one_number_each ->
  forall (numbering : Type)
    (env_reads :
       numbering -> T.Typing_env.t -> FlambdaTypingEnv.Typing_env.t -> Prop)
    (type_reads :
       numbering -> T.t -> FlambdaTypeGrammar.flambda_type -> Prop)
    (simple_reads : numbering -> Simple.t -> FlambdaIdentifiers.simple -> Prop)
    (n : numbering)
    (machine_width : Target_system.Machine_width.t)
    (value : Num.t -> Z) (compatible : Num.t -> Prop),
    (* The 64-bit machine width, and the ten claims. *)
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
    (* The law, for the same [value] and [num_simple], at [n]. *)
    constants_read_as_constants numbering simple_reads n value num_simple ->
    forall (nums1 nums2 : Num.Set_.t) (c1 c2 : Num.t),
      fold_visits Num.t Num.Set_.t (@Num.Set_.fold) nums1 [c1] ->
      fold_visits Num.t Num.Set_.t (@Num.Set_.fold) nums2 [c2] ->
      compatible c1 ->
      compatible c2 ->
      (* The claim on the prover, for each set and the corresponding
         one-element list. *)
      known_result_covers numbering env_reads type_reads n value nums1
        [c1] ->
      known_result_covers numbering env_reads type_reads n value nums2
        [c2] ->
      forall (op : P.binary_int_arith_op) (dacc : DA.t)
        (original_term : Named.t) (dbg : Debuginfo.t)
        (arg1 : Simple.t) (arg1_ty : T.t) (arg2 : Simple.t) (arg2_ty : T.t)
        (result_var : Bound_var.t) (denv : DE.t) (te : T.Typing_env.t),
        (* The operation is not a division or a remainder. *)
        is_not_a_division op ->
        (* The case. *)
        if_returns (DA.denv dacc) (fun d => d = denv) ->
        if_returns (DE.typing_env denv) (fun e => e = te) ->
        if_returns (Tagged.prover_lhs te arg1_ty)
          (fun answer => answer = T.Known_result nums1) ->
        if_returns (Tagged.prover_rhs te arg2_ty)
          (fun answer => answer = T.Known_result nums2) ->
        if_returns (Num.Set_.cardinal nums1) (fun k => k <= 10) ->
        if_returns (Num.Set_.cardinal nums2) (fun k => k <= 10) ->
        if_returns (DE.machine_width denv) (fun w => w = machine_width) ->
        (* The readings at [n]. *)
        forall (tenv : FlambdaTypingEnv.Typing_env.t)
          (ty1_m ty2_m : FlambdaTypeGrammar.flambda_type),
          env_reads n te tenv ->
          type_reads n arg1_ty ty1_m ->
          type_reads n arg2_ty ty2_m ->
          (* The premises of the model. *)
          forall arg1_m arg2_m : FlambdaIdentifiers.simple,
            FlambdaSimplifyPrimitivesSpec.argument_type tenv arg1_m ty1_m ->
            FlambdaSimplifyPrimitivesSpec.argument_type tenv arg2_m ty2_m ->
            FlambdaTypingEnvInvariantSpec.types_well_formed tenv ->
            if_returns
              (Simplify.Simplify_binary_primitive
                 .Binary_int_arith_tagged_immediate.simplify op dacc
                 original_term dbg arg1 arg1_ty arg2 arg2_ty result_var)
              (fun r : SPR.t =>
                 exists result : Z,
                   (exists s : Simple.t,
                      is_simple_result s r
                      /\ simple_reads n s
                           (FlambdaIdentifiers.Const
                              (FlambdaIdentifiers.Tagged_immediate result)))
                   /\ model_let_is_the_constant tenv op arg1_m arg2_m
                        result).
