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


(* The theorems here are about [simplify] of
   [Binary_int_arith_tagged_immediate] (Simplify_binary_primitive.v), where
   the prover of one argument answers [Need_meet], the prover of the other
   answers a set with the fold rule [fold_visits] for the singleton list of
   [c], and the table ([op_lhs_unknown] or [op_rhs_unknown]) answers
   [The_other_side] for [c]: if [simplify] returns, its result is the term
   of the argument whose prover answers [Need_meet]. The proofs are in
   FlambdaPortIntArithOtherSideResultProofs.v. README.md explains the terms
   reading, contract, model and Rocq text of Simplify.

   In this case [simplify_check_possible_results] is given the set whose one
   element is [Simple s], a list in the Rocq text. It keeps the elements
   that are numbers with the declared [List.filter_map], compares the
   declared [List.length] of the set and of what the filter returns, and
   makes the term with the declared [Named.create_simple] and [SPR.create].
   The four claims below are about these calls; they are unproved, and
   statements 1, 2, 3, 6 and 7 assume them.

   1. [check_of_one_simple_statement]: the check on that set.
   2, 3. [gives_other_side_right_known_statement] and its mirror: what
      [simplify] returns when the right or the left prover answers the set.
   4, 5. [ported_create_keeps_statement], [ported_named_of_simple_statement]:
      the Rocq texts of [Simplify_primitive_result.create] and
      [Simplified_named.create].
   6, 7. [both_other_side_right_known_statement] and its mirror: 2 and 3
      with the model's refinement of FlambdaPortIntArithOtherSideSpec.v. *)

From Stdlib Require Import ZArith Bool List.
From OxCamlFlambda2 Require FlambdaTermLanguage FlambdaKind.
From OxCamlFlambda2Types Require Import FlambdaSimplifyArithSpec.
From OxCamlFlambda2Types Require FlambdaTypeGrammar FlambdaTypingEnv
  FlambdaTypingEnvInvariantSpec FlambdaTypingEnvRefinementSpec
  FlambdaSimplifyPrimitivesSpec.
From Simplify Require Import Port_monad Kit_laws.
Require Simplify.Simplify_binary_primitive
  Simplify.Simplify_primitive_result Simplify.Simplified_named.
From Simplify.decl Require Bound_var Debuginfo Downwards_acc
  Downwards_env Flambda Flambda2_types Flambda_kind Flambda_primitive List
  Number_adjuncts Or_invalid Simple Simplified_named
  Simplify_primitive_result Target_system.
From SimplifyAgainstModel Require Export
  FlambdaPortIntArithOtherSideSpec.
Import ListNotations.

Local Open Scope Z_scope.

(* [Tagged_arith] is the module of the Rocq text for the tagged immediates,
   and [Possible_result] its possible results. [SPR], [DA], [DE], [K], [T]
   and [Named] are modules of decl/; [P], [Tagged] and [Num] are short names
   of FlambdaPortIntArithTableSpec.v. [Simplify.Simplified_named] and
   [Simplify.Simplify_primitive_result] are Rocq texts of Simplify; the same
   names under [Simplify.decl] are declared modules. *)

(* ======================================================================== *)
(* A result that is the term of a simple                                    *)
(* ======================================================================== *)

(* [r] is the term of the simple [s]: a [Simplified] result whose named term
   is [Simple s], equal in [Simple.t]. An Invalid or [Rewritten] result is
   not. *)
Definition is_simple_result (s : Simple.t) (r : SPR.t) : Prop :=
  match r with
  | Simplify.decl.Simplified_named.Simplified simplified =>
    match SPR.simplified_named simplified with
    | Simplify.decl.Or_invalid.Ok sn =>
      Simplify.decl.Simplified_named.named sn
      = Simplify.decl.Simplified_named.Simple s
    | Simplify.decl.Or_invalid.Invalid => False
    end
  | Simplify.decl.Simplified_named.Rewritten _ => False
  end.

(* ======================================================================== *)
(* The four claims                                                          *)
(* ======================================================================== *)

(* The declared [Named.create_simple], if it returns, returns the named
   [Simple] of its argument (terms/flambda.ml, line 1398). *)
Definition create_simple_is_simple : Prop :=
  forall s : Simple.t,
    if_returns (Named.create_simple s)
      (fun named => named = Simplify.decl.Flambda.Simple s).

(* The declared [SPR.create] of the named [Simple s], if it returns,
   returns the term of [s]. Statements 4 and 5, about the Rocq texts of this
   maker and of [Simplified_named.create], do not prove it. *)
Definition create_of_simple_is_simple : Prop :=
  forall (s : Simple.t) (try_reify : bool) (dacc : DA.t),
    if_returns
      (SPR.create (Simplify.decl.Flambda.Simple s) try_reify dacc)
      (is_simple_result s).

(* The declared [List.filter_map], with a function that is [ret None] on
   every element of the list, returns the empty list if it returns
   (stdlib/list.ml, lines 283 to 288). *)
Definition filter_map_of_none : Prop :=
  forall (A B : Type) (f : A -> M (option B)) (l : list A),
    (forall a : A, In a l -> f a = ret None) ->
    if_returns (Simplify.decl.List.filter_map f l) (fun r => r = []).

(* The declared [List.length], if it returns, returns the length of the
   list (stdlib/list.ml, lines 25 to 29). *)
Definition length_is_length : Prop :=
  forall (A : Type) (l : list A),
    if_returns (Simplify.decl.List.length l)
      (fun n => n = Z.of_nat (Datatypes.length l)).

(* ======================================================================== *)
(* 1. The check on the set of the one element [Simple s]                    *)
(* ======================================================================== *)

(* Under the four claims, [simplify_check_possible_results] on the set whose
   one element is [Simple s] returns the term of [s] if it returns. It does
   not call [result_invalid], which may be any function. *)
Definition check_of_one_simple_statement : Prop :=
  create_simple_is_simple ->
  create_of_simple_is_simple ->
  filter_map_of_none ->
  length_is_length ->
  forall (op : P.binary_int_arith_op) (dacc : DA.t)
    (original_term : Named.t) (dbg : Debuginfo.t)
    (result_var : Bound_var.t) (denv : DE.t) (kind : K.t)
    (result_invalid : unit -> M SPR.t) (s : Simple.t),
    if_returns
      (Tagged_arith.simplify_check_possible_results op dacc original_term
         dbg result_var denv kind result_invalid
         [Possible_result.Simple s])
      (is_simple_result s).

(* ======================================================================== *)
(* 2 and 3. What [simplify] returns                                         *)
(* ======================================================================== *)

(* Where the prover of the left argument answers [Need_meet], the prover of
   the right answers [nums], with the fold rule for the singleton list of
   [c], and [op_lhs_unknown] answers [The_other_side] for [c]: if [simplify]
   returns, its result is the term of [arg1]. *)
Definition gives_other_side_right_known_statement : Prop :=
  create_simple_is_simple ->
  create_of_simple_is_simple ->
  filter_map_of_none ->
  length_is_length ->
  forall (machine_width : Target_system.Machine_width.t)
    (nums : Num.Set_.t) (c : Num.t),
    (* CR-someday mshinwell: [fold_visits] is taken only for the singleton list
       of [c], in statements 2, 3, 6 and 7. For a longer list, adding the same
       simple again uses the declared [Simple.compare], of which the
       statements assume nothing. *)
    fold_visits Num.t Num.Set_.t (@Num.Set_.fold) nums [c] ->
    forall (op : P.binary_int_arith_op) (dacc : DA.t)
      (original_term : Named.t) (dbg : Debuginfo.t)
      (arg1 : Simple.t) (arg1_ty : T.t) (arg2 : Simple.t) (arg2_ty : T.t)
      (result_var : Bound_var.t) (denv : DE.t) (te : T.Typing_env.t),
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
           a = Simplify.Simplify_binary_primitive.The_other_side) ->
      if_returns
        (Simplify.Simplify_binary_primitive
           .Binary_int_arith_tagged_immediate.simplify op dacc
           original_term dbg arg1 arg1_ty arg2 arg2_ty result_var)
        (is_simple_result arg1).

(* The mirror of statement 2: the left prover gives the set, with the fold
   rule for the singleton list of [c], the table is [op_rhs_unknown], and
   the result is the term of [arg2]. *)
Definition gives_other_side_left_known_statement : Prop :=
  create_simple_is_simple ->
  create_of_simple_is_simple ->
  filter_map_of_none ->
  length_is_length ->
  forall (machine_width : Target_system.Machine_width.t)
    (nums : Num.Set_.t) (c : Num.t),
    fold_visits Num.t Num.Set_.t (@Num.Set_.fold) nums [c] ->
    forall (op : P.binary_int_arith_op) (dacc : DA.t)
      (original_term : Named.t) (dbg : Debuginfo.t)
      (arg1 : Simple.t) (arg1_ty : T.t) (arg2 : Simple.t) (arg2_ty : T.t)
      (result_var : Bound_var.t) (denv : DE.t) (te : T.Typing_env.t),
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
           a = Simplify.Simplify_binary_primitive.The_other_side) ->
      if_returns
        (Simplify.Simplify_binary_primitive
           .Binary_int_arith_tagged_immediate.simplify op dacc
           original_term dbg arg1 arg1_ty arg2 arg2_ty result_var)
        (is_simple_result arg2).

(* ======================================================================== *)
(* 4 and 5. The Rocq texts of the two makers                                *)
(* ======================================================================== *)

(* For every property [R]: if what the declared [Simplified_named.create]
   returns has [R] at every machine width, then the Rocq text of
   [Simplify_primitive_result.create], if it returns, returns [Simplified]
   of a record whose [simplified_named] is [Ok] of a record with [R]. *)
Definition ported_create_keeps_statement : Prop :=
  forall (R : Simplify.decl.Simplified_named.t -> Prop)
    (named : Named.t) (try_reify : bool) (dacc : DA.t),
    (forall machine_width : Target_system.Machine_width.t,
       if_returns
         (Simplify.decl.Simplified_named.create machine_width named) R) ->
    if_returns
      (Simplify.Simplify_primitive_result.create named try_reify dacc)
      (fun r =>
         match r with
         | Simplify.decl.Simplified_named.Simplified simplified =>
           match
             Simplify.Simplify_primitive_result.simplified_named
               simplified
           with
           | Simplify.decl.Or_invalid.Ok sn => R sn
           | Simplify.decl.Or_invalid.Invalid => False
           end
         | Simplify.decl.Simplified_named.Rewritten _ => False
         end).

(* The Rocq text of [Simplified_named.create], on the named [Simple s],
   returns a record whose [named] is [Simple s] if it returns. *)
Definition ported_named_of_simple_statement : Prop :=
  forall (machine_width : Target_system.Machine_width.t) (s : Simple.t),
    if_returns
      (Simplify.Simplified_named.create machine_width
         (Simplify.decl.Flambda.Simple s))
      (fun sn =>
         Simplify.Simplified_named.named sn
         = Simplify.Simplified_named.Simple s).

(* ======================================================================== *)
(* 6 and 7. The result and the refinement of the model                      *)
(* ======================================================================== *)

(* Under the premises of statement 2 and of
   [term_other_side_right_known_statement] at the singleton list of [c],
   and if [simple_reads] relates [arg1] to [arg1_m] and [arg2] to [arg2_m]
   at [n]: if [simplify] returns [r], [r] is the term of [arg1], and the
   model's [Let] of the operation refines the [Let] of [Simple arg1_m]
   under [tenv]. [simple_reads] is a parameter, meant as simple_to_model of
   tests/semantics/types/type_converter.ml. *)
Definition both_other_side_right_known_statement : Prop :=
  create_simple_is_simple ->
  create_of_simple_is_simple ->
  filter_map_of_none ->
  length_is_length ->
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
    forall (nums : Num.Set_.t) (c : Num.t),
      fold_visits Num.t Num.Set_.t (@Num.Set_.fold) nums [c] ->
      compatible c ->
      (* The clause of the prover's contract, for the list of [c]. *)
      known_result_covers numbering env_reads type_reads n value nums
        [c] ->
      forall (op : P.binary_int_arith_op) (dacc : DA.t)
        (original_term : Named.t) (dbg : Debuginfo.t)
        (arg1 : Simple.t) (arg1_ty : T.t) (arg2 : Simple.t) (arg2_ty : T.t)
        (result_var : Bound_var.t) (denv : DE.t) (te : T.Typing_env.t),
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
             a = Simplify.Simplify_binary_primitive.The_other_side) ->
        (* The readings of the inputs, at [n]. *)
        forall (tenv : FlambdaTypingEnv.Typing_env.t)
          (ty1_m ty2_m : FlambdaTypeGrammar.flambda_type)
          (arg1_m arg2_m : FlambdaIdentifiers.simple),
          env_reads n te tenv ->
          type_reads n arg1_ty ty1_m ->
          type_reads n arg2_ty ty2_m ->
          simple_reads n arg1 arg1_m ->
          simple_reads n arg2 arg2_m ->
          (* The premises of the model. *)
          FlambdaSimplifyPrimitivesSpec.argument_type tenv arg1_m ty1_m ->
          FlambdaSimplifyPrimitivesSpec.argument_type tenv arg2_m ty2_m ->
          FlambdaTypingEnvInvariantSpec.types_well_formed tenv ->
          if_returns
            (Simplify.Simplify_binary_primitive
               .Binary_int_arith_tagged_immediate.simplify op dacc
               original_term dbg arg1 arg1_ty arg2 arg2_ty result_var)
            (fun r =>
               is_simple_result arg1 r
               /\ model_let_is_its_first_argument tenv op arg1_m arg2_m).

(* The mirror of statement 6: the left prover gives the set, with the fold
   rule for the singleton list of [c]; the result is the term of [arg2], and
   the model's [Let] refines the [Let] of [Simple arg2_m]. *)
Definition both_other_side_left_known_statement : Prop :=
  create_simple_is_simple ->
  create_of_simple_is_simple ->
  filter_map_of_none ->
  length_is_length ->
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
    forall (nums : Num.Set_.t) (c : Num.t),
      fold_visits Num.t Num.Set_.t (@Num.Set_.fold) nums [c] ->
      compatible c ->
      (* The clause of the prover's contract, for the list of [c]. *)
      known_result_covers numbering env_reads type_reads n value nums
        [c] ->
      forall (op : P.binary_int_arith_op) (dacc : DA.t)
        (original_term : Named.t) (dbg : Debuginfo.t)
        (arg1 : Simple.t) (arg1_ty : T.t) (arg2 : Simple.t) (arg2_ty : T.t)
        (result_var : Bound_var.t) (denv : DE.t) (te : T.Typing_env.t),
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
             a = Simplify.Simplify_binary_primitive.The_other_side) ->
        (* The readings of the inputs, at [n]. *)
        forall (tenv : FlambdaTypingEnv.Typing_env.t)
          (ty1_m ty2_m : FlambdaTypeGrammar.flambda_type)
          (arg1_m arg2_m : FlambdaIdentifiers.simple),
          env_reads n te tenv ->
          type_reads n arg1_ty ty1_m ->
          type_reads n arg2_ty ty2_m ->
          simple_reads n arg1 arg1_m ->
          simple_reads n arg2 arg2_m ->
          (* The premises of the model. *)
          FlambdaSimplifyPrimitivesSpec.argument_type tenv arg1_m ty1_m ->
          FlambdaSimplifyPrimitivesSpec.argument_type tenv arg2_m ty2_m ->
          FlambdaTypingEnvInvariantSpec.types_well_formed tenv ->
          if_returns
            (Simplify.Simplify_binary_primitive
               .Binary_int_arith_tagged_immediate.simplify op dacc
               original_term dbg arg1 arg1_ty arg2 arg2_ty result_var)
            (fun r =>
               is_simple_result arg2 r
               /\ model_let_is_its_second_argument tenv op arg1_m arg2_m).
