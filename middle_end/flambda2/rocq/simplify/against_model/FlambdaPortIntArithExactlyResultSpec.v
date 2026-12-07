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


(* The four theorems here, proved in FlambdaPortIntArithExactlyResultProofs.v,
   are about [simplify] of the port's [Binary_int_arith_tagged_immediate].
   README.md explains the terms reading, contract, model, the port and
   [if_returns]. The theorems cover one case. The prover of one argument
   answers the known numbers [nums], and that of the other [Need_meet]. The
   declared fold over [nums] has the rule [fold_visits]
   (FlambdaPortIntArithInvalidSpec.v) for the list of the one number [c]. The
   call of [op_lhs_unknown] or [op_rhs_unknown] on [c], if it returns,
   answers [Exactly e] for a number [e] with a given property. [num_simple] is
   a parameter: a relation between the compiler's numbers and simples.

   1. [gives_exactly_right_known_statement], where the right argument is
      known: if [simplify] returns [r], [r] is the term of a simple that
      [num_simple] relates to a number with the property.
   2. [gives_exactly_left_known_statement]: the same, with the left known.
   3. [both_exactly_right_known_statement]: with the property
      [value e = result], [r] is the term of a simple that [simple_reads]
      relates at [n] to the model's constant of the tagged immediate
      [result], and [model_let_is_the_constant] holds.
   4. [both_exactly_left_known_statement]: the same, with the left known.

   All four theorems assume the seven claims of the kernel of
   FlambdaPortIntArithExactlyKernelSpec.v and [fold_visits]; 3 and 4 also
   assume the premises of FlambdaPortIntArithExactlySpec.v and the law
   [constants_read_as_constants]. *)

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
  FlambdaPortIntArithExactlySpec FlambdaPortIntArithExactlyKernelSpec.
Import ListNotations.

Local Open Scope Z_scope.

(* The model's names are written with their files; [Simple.t] is the
   compiler's type of simples (decl/Simple.v). [is_simple_result] and the
   claims on the makers are of FlambdaPortIntArithOtherSideResultSpec.v,
   [set_of_one_number], [term_of_a_number] and [constant_of_a_number] of
   FlambdaPortIntArithExactlyKernelSpec.v, and [model_let_is_the_constant] of
   FlambdaPortIntArithExactlySpec.v. *)

(* ======================================================================== *)
(* 1 and 2. What [simplify] returns in the case: the port alone             *)
(* ======================================================================== *)

(* The right argument is known. If [simplify] returns [r], [r] is the term
   of a simple that [num_simple] relates to a number with the property
   [number_has]. The first seven premises are the claims of the kernel. *)
Definition gives_exactly_right_known_statement : Prop :=
  forall num_simple : Num.t -> Simple.t -> Prop,
  Simplify.contracts.List.length_is_its_text ->
  Simplify.contracts.List.filter_map_is_its_text ->
  create_simple_is_simple ->
  create_of_simple_is_simple ->
  set_of_one_number ->
  term_of_a_number num_simple ->
  constant_of_a_number num_simple ->
  forall (machine_width : Target_system.Machine_width.t)
    (nums : Num.Set_.t) (c : Num.t),
    (* CR-someday mshinwell: All four statements take the fold rule for the
       list [c]. Extend them to lists with more than one number, such as the
       divisors 1 and -1 for signed [Mod]. *)
    fold_visits Num.t Num.Set_.t (@Num.Set_.fold) nums [c] ->
    forall (op : P.binary_int_arith_op) (dacc : DA.t)
      (original_term : Named.t) (dbg : Debuginfo.t)
      (arg1 : Simple.t) (arg1_ty : T.t) (arg2 : Simple.t) (arg2_ty : T.t)
      (result_var : Bound_var.t) (denv : DE.t) (te : T.Typing_env.t)
      (number_has : Num.t -> Prop),
      (* The premises that select the case. *)
      if_returns (DA.denv dacc) (fun d => d = denv) ->
      if_returns (DE.typing_env denv) (fun e => e = te) ->
      if_returns (Tagged.prover_lhs te arg1_ty)
        (fun answer => answer = T.Need_meet) ->
      if_returns (Tagged.prover_rhs te arg2_ty)
        (fun answer => answer = T.Known_result nums) ->
      if_returns (DE.machine_width denv) (fun w => w = machine_width) ->
      if_returns (Tagged.op_lhs_unknown machine_width op c)
        (fun a =>
           exists e : Num.t,
             a = Simplify.Simplify_binary_primitive.Exactly e
             /\ number_has e) ->
      if_returns
        (Simplify.Simplify_binary_primitive
           .Binary_int_arith_tagged_immediate.simplify op dacc
           original_term dbg arg1 arg1_ty arg2 arg2_ty result_var)
        (fun r : SPR.t =>
           exists (e : Num.t) (s : Simple.t),
             number_has e /\ num_simple e s /\ is_simple_result s r).

(* The mirror of [gives_exactly_right_known_statement]: the left argument is
   known, the right is not, and the call on [c] is [op_rhs_unknown]. *)
Definition gives_exactly_left_known_statement : Prop :=
  forall num_simple : Num.t -> Simple.t -> Prop,
  Simplify.contracts.List.length_is_its_text ->
  Simplify.contracts.List.filter_map_is_its_text ->
  create_simple_is_simple ->
  create_of_simple_is_simple ->
  set_of_one_number ->
  term_of_a_number num_simple ->
  constant_of_a_number num_simple ->
  forall (machine_width : Target_system.Machine_width.t)
    (nums : Num.Set_.t) (c : Num.t),
    fold_visits Num.t Num.Set_.t (@Num.Set_.fold) nums [c] ->
    forall (op : P.binary_int_arith_op) (dacc : DA.t)
      (original_term : Named.t) (dbg : Debuginfo.t)
      (arg1 : Simple.t) (arg1_ty : T.t) (arg2 : Simple.t) (arg2_ty : T.t)
      (result_var : Bound_var.t) (denv : DE.t) (te : T.Typing_env.t)
      (number_has : Num.t -> Prop),
      (* The premises that select the case. *)
      if_returns (DA.denv dacc) (fun d => d = denv) ->
      if_returns (DE.typing_env denv) (fun e => e = te) ->
      if_returns (Tagged.prover_lhs te arg1_ty)
        (fun answer => answer = T.Known_result nums) ->
      if_returns (Tagged.prover_rhs te arg2_ty)
        (fun answer => answer = T.Need_meet) ->
      if_returns (DE.machine_width denv) (fun w => w = machine_width) ->
      if_returns (Tagged.op_rhs_unknown machine_width op c)
        (fun a =>
           exists e : Num.t,
             a = Simplify.Simplify_binary_primitive.Exactly e
             /\ number_has e) ->
      if_returns
        (Simplify.Simplify_binary_primitive
           .Binary_int_arith_tagged_immediate.simplify op dacc
           original_term dbg arg1 arg1_ty arg2 arg2_ty result_var)
        (fun r : SPR.t =>
           exists (e : Num.t) (s : Simple.t),
             number_has e /\ num_simple e s /\ is_simple_result s r).

(* ======================================================================== *)
(* The law [constants_read_as_constants]                                    *)
(* ======================================================================== *)

(* The law: a simple that [num_simple] relates to a number [e] is related by
   [simple_reads] at [n] to the model's constant of the tagged immediate
   [value e]. It is an unproved premise of statements 3 and 4. *)
(* For the relations that are meant, the simple of [e] is [Simple.const] of
   [Reg_width_const.tagged_immediate] of [e]
   (middle_end/flambda2/simplify/number_adjuncts.ml, line 256 and lines 288 to
   289). The reading of a simple is [simple_to_model] of
   middle_end/flambda2/tests/semantics/types/type_converter.ml: a constant goes
   to [Const] (line 451), a tagged immediate [i] to [Tagged_immediate] of
   [z_of_target_int] of [i] (line 388), and [z_of_target_int] is [N.z_of_int64]
   of [Target_ocaml_int.to_int64] (lines 172 to 173). The converter also
   applies [z_of_target_int] to each element of a known set of naked
   immediates (lines 546 to 556, line 555 in particular). *)
Definition constants_read_as_constants (numbering : Type)
    (simple_reads : numbering -> Simple.t -> FlambdaIdentifiers.simple -> Prop)
    (n : numbering) (value : Num.t -> Z)
    (num_simple : Num.t -> Simple.t -> Prop) : Prop :=
  forall (e : Num.t) (s : Simple.t),
    num_simple e s ->
    simple_reads n s
      (FlambdaIdentifiers.Const (FlambdaIdentifiers.Tagged_immediate (value e))).

(* ======================================================================== *)
(* 3 and 4. Both together: the port's answer and the model's refinement     *)
(* ======================================================================== *)

(* The statement takes the premises of [gives_exactly_right_known_statement]
   with the property [value e = result], those of
   [term_exactly_right_known_statement] for the list [c], and the law. *)
Definition both_exactly_right_known_statement : Prop :=
  forall num_simple : Num.t -> Simple.t -> Prop,
  Simplify.contracts.List.length_is_its_text ->
  Simplify.contracts.List.filter_map_is_its_text ->
  create_simple_is_simple ->
  create_of_simple_is_simple ->
  set_of_one_number ->
  term_of_a_number num_simple ->
  constant_of_a_number num_simple ->
  forall (numbering : Type)
    (env_reads :
       numbering -> T.Typing_env.t -> FlambdaTypingEnv.Typing_env.t -> Prop)
    (type_reads :
       numbering -> T.t -> FlambdaTypeGrammar.flambda_type -> Prop)
    (simple_reads : numbering -> Simple.t -> FlambdaIdentifiers.simple -> Prop)
    (n : numbering)
    (machine_width : Target_system.Machine_width.t)
    (value : Num.t -> Z) (compatible : Num.t -> Prop),
    zero_is_0 machine_width value compatible ->
    one_is_1 machine_width value compatible ->
    minus_one_is_m1 machine_width value compatible ->
    equal_is_equality value compatible ->
    (* The law, for the same [value] and [num_simple]. *)
    constants_read_as_constants numbering simple_reads n value num_simple ->
    forall (nums : Num.Set_.t) (c : Num.t),
      fold_visits Num.t Num.Set_.t (@Num.Set_.fold) nums [c] ->
      compatible c ->
      (* The prover's clause, for the same [value] and [nums]. *)
      known_result_covers numbering env_reads type_reads n value nums
        [c] ->
      forall (op : P.binary_int_arith_op) (dacc : DA.t)
        (original_term : Named.t) (dbg : Debuginfo.t)
        (arg1 : Simple.t) (arg1_ty : T.t) (arg2 : Simple.t) (arg2_ty : T.t)
        (result_var : Bound_var.t) (denv : DE.t) (te : T.Typing_env.t)
        (result : Z),
        (* The premises that select the case. *)
        if_returns (DA.denv dacc) (fun d => d = denv) ->
        if_returns (DE.typing_env denv) (fun e => e = te) ->
        if_returns (Tagged.prover_lhs te arg1_ty)
          (fun answer => answer = T.Need_meet) ->
        if_returns (Tagged.prover_rhs te arg2_ty)
          (fun answer => answer = T.Known_result nums) ->
        if_returns (DE.machine_width denv) (fun w => w = machine_width) ->
        if_returns (Tagged.op_lhs_unknown machine_width op c)
          (fun a =>
             exists e : Num.t,
               a = Simplify.Simplify_binary_primitive.Exactly e
               /\ value e = result) ->
        (* The readings of the inputs at [n]. *)
        forall (tenv : FlambdaTypingEnv.Typing_env.t)
          (ty1_m ty2_m : FlambdaTypeGrammar.flambda_type),
          env_reads n te tenv ->
          type_reads n arg1_ty ty1_m ->
          type_reads n arg2_ty ty2_m ->
          (* The model's premises. *)
          forall arg1_m arg2_m : FlambdaIdentifiers.simple,
            FlambdaSimplifyPrimitivesSpec.argument_type tenv arg1_m ty1_m ->
            FlambdaSimplifyPrimitivesSpec.argument_type tenv arg2_m ty2_m ->
            FlambdaTypingEnvInvariantSpec.types_well_formed tenv ->
            if_returns
              (Simplify.Simplify_binary_primitive
                 .Binary_int_arith_tagged_immediate.simplify op dacc
                 original_term dbg arg1 arg1_ty arg2 arg2_ty result_var)
              (fun r : SPR.t =>
                 (exists s : Simple.t,
                    is_simple_result s r
                    /\ simple_reads n s
                         (FlambdaIdentifiers.Const
                            (FlambdaIdentifiers.Tagged_immediate result)))
                 /\ model_let_is_the_constant tenv op arg1_m arg2_m result).

(* The mirror of [both_exactly_right_known_statement]: the left argument is
   known, with [op_rhs_unknown] and the premises of
   [term_exactly_left_known_statement]. *)
Definition both_exactly_left_known_statement : Prop :=
  forall num_simple : Num.t -> Simple.t -> Prop,
  Simplify.contracts.List.length_is_its_text ->
  Simplify.contracts.List.filter_map_is_its_text ->
  create_simple_is_simple ->
  create_of_simple_is_simple ->
  set_of_one_number ->
  term_of_a_number num_simple ->
  constant_of_a_number num_simple ->
  forall (numbering : Type)
    (env_reads :
       numbering -> T.Typing_env.t -> FlambdaTypingEnv.Typing_env.t -> Prop)
    (type_reads :
       numbering -> T.t -> FlambdaTypeGrammar.flambda_type -> Prop)
    (simple_reads : numbering -> Simple.t -> FlambdaIdentifiers.simple -> Prop)
    (n : numbering)
    (machine_width : Target_system.Machine_width.t)
    (value : Num.t -> Z) (compatible : Num.t -> Prop),
    zero_is_0 machine_width value compatible ->
    one_is_1 machine_width value compatible ->
    minus_one_is_m1 machine_width value compatible ->
    equal_is_equality value compatible ->
    (* The law, for the same [value] and [num_simple]. *)
    constants_read_as_constants numbering simple_reads n value num_simple ->
    forall (nums : Num.Set_.t) (c : Num.t),
      fold_visits Num.t Num.Set_.t (@Num.Set_.fold) nums [c] ->
      compatible c ->
      (* The prover's clause, for the same [value] and [nums]. *)
      known_result_covers numbering env_reads type_reads n value nums
        [c] ->
      forall (op : P.binary_int_arith_op) (dacc : DA.t)
        (original_term : Named.t) (dbg : Debuginfo.t)
        (arg1 : Simple.t) (arg1_ty : T.t) (arg2 : Simple.t) (arg2_ty : T.t)
        (result_var : Bound_var.t) (denv : DE.t) (te : T.Typing_env.t)
        (result : Z),
        (* The premises that select the case. *)
        if_returns (DA.denv dacc) (fun d => d = denv) ->
        if_returns (DE.typing_env denv) (fun e => e = te) ->
        if_returns (Tagged.prover_lhs te arg1_ty)
          (fun answer => answer = T.Known_result nums) ->
        if_returns (Tagged.prover_rhs te arg2_ty)
          (fun answer => answer = T.Need_meet) ->
        if_returns (DE.machine_width denv) (fun w => w = machine_width) ->
        if_returns (Tagged.op_rhs_unknown machine_width op c)
          (fun a =>
             exists e : Num.t,
               a = Simplify.Simplify_binary_primitive.Exactly e
               /\ value e = result) ->
        (* The readings of the inputs at [n]. *)
        forall (tenv : FlambdaTypingEnv.Typing_env.t)
          (ty1_m ty2_m : FlambdaTypeGrammar.flambda_type),
          env_reads n te tenv ->
          type_reads n arg1_ty ty1_m ->
          type_reads n arg2_ty ty2_m ->
          (* The model's premises. *)
          forall arg1_m arg2_m : FlambdaIdentifiers.simple,
            FlambdaSimplifyPrimitivesSpec.argument_type tenv arg1_m ty1_m ->
            FlambdaSimplifyPrimitivesSpec.argument_type tenv arg2_m ty2_m ->
            FlambdaTypingEnvInvariantSpec.types_well_formed tenv ->
            if_returns
              (Simplify.Simplify_binary_primitive
                 .Binary_int_arith_tagged_immediate.simplify op dacc
                 original_term dbg arg1 arg1_ty arg2 arg2_ty result_var)
              (fun r : SPR.t =>
                 (exists s : Simple.t,
                    is_simple_result s r
                    /\ simple_reads n s
                         (FlambdaIdentifiers.Const
                            (FlambdaIdentifiers.Tagged_immediate result)))
                 /\ model_let_is_the_constant tenv op arg1_m arg2_m result).
