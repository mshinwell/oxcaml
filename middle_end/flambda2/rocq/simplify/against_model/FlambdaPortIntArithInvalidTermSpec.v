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


(* This file relates [Binary_int_arith_tagged_immediate.simplify]
   (Simplify_binary_primitive.v) to [Invalid] in the model. README.md
   explains the terms reading, contract, model and Rocq text of Simplify.
   The proofs are in FlambdaPortIntArithInvalidTermProofs.v.

   1. [term_invalid_right_known_statement]: where the prover does not know
      the left argument ([Need_meet]) and answers a set of numbers for the
      right, if [simplify] returns an Invalid result, the model's [Let] of
      the operation is equivalent to [Invalid] ([model_let_is_invalid]).
   2, 3. [term_invalid_left_prover_statement] and
      [term_invalid_right_prover_statement]: where the prover answers
      [Invalid] for one argument, the same holds whatever [simplify] returns.
   4, 5. [answers_invalid_left_prover_statement] and
      [answers_invalid_right_prover_statement]: in those two cases, if
      [simplify] returns, its result is Invalid.
   6. [ported_create_invalid_holds_statement]: the Rocq text of
      [create_invalid] gives an Invalid result if it returns.

   Theorems 1 to 3 are stated for any two relations that give readings in
   the model to the compiler's typing environments and types. They assume
   readings of the inputs, the unproved claim [known_result_covers] or
   [invalid_has_none] about the prover, and the model's premises on two
   simples of the model, which need not be readings of the arguments. Theorem 1
   also assumes the premises of [simplify_invalid_is_sound_statement], and
   4 and 5 the unproved claim [create_invalid_is_invalid]. *)

From Stdlib Require Import ZArith Bool List.
From OxCamlFlambda2 Require FlambdaTermLanguage FlambdaKind.
From OxCamlFlambda2Types Require Import FlambdaSimplifyArithSpec.
From OxCamlFlambda2Types Require FlambdaTypeGrammar FlambdaTypingEnv
  FlambdaTypingEnvRefinementSpec FlambdaProversSpec
  FlambdaSimplifyPrimitivesSpec.
From Simplify Require Import Port_monad Kit_laws.
Require Simplify.Simplify_binary_primitive
  Simplify.Simplify_primitive_result.
From Simplify.decl Require Bound_var Debuginfo Downwards_acc
  Downwards_env Flambda Flambda2_types Flambda_primitive Number_adjuncts
  Or_invalid Simple Simplified_named Simplify_primitive_result
  Target_system.
From SimplifyAgainstModel Require Export FlambdaPortIntArithInvalidSpec.
Import ListNotations.

Local Open Scope Z_scope.

(* Names of the model are written with their module, except
   [possible_tagged_immediate] (deprecated/simplify/FlambdaSimplifyArithSpec.v)
   and the model's primitives, written with [Model]. The short names [P],
   [Tagged], [Num], [Model], [DA], [DE], [T], [Named] and [SPR] are those of
   FlambdaPortIntArithTableSpec.v and FlambdaPortIntArithInvalidSpec.v. [T]
   is decl/Flambda2_types.v, so [T.t] and [T.Typing_env.t] are the
   compiler's types and typing environments. *)

(* ======================================================================== *)
(* One reading, and the two clauses of the prover's contract                *)
(* ======================================================================== *)

Section One_reading.

  (* For each numbering [n] of names, [env_reads n te tenv] says that the
     compiler's typing environment [te] has the reading [tenv] in the model,
     and [type_reads] says the same of types. Nothing is assumed of them. The
     intended readings are those of the model's tests: type_converter.ml for
     types, and the checked replay of provers_of_compilations.ml for typing
     environments (middle_end/flambda2/tests/semantics/types/). *)
  Variable numbering : Type.
  Variable env_reads :
    numbering -> T.Typing_env.t -> FlambdaTypingEnv.Typing_env.t -> Prop.
  Variable type_reads :
    numbering -> T.t -> FlambdaTypeGrammar.flambda_type -> Prop.

  (* The declared prover of tagged immediates, on a typing environment and a
     type with the readings [tenv] and [ty_m] at [n]: if it answers
     [Known_result nums], each [i] with [possible_tagged_immediate tenv ty_m i]
     is [value c] for a [c] of [known]. *)
  (* CR mshinwell: [known_result_covers] fails for relations that cover the
     type and the environment of the witness of [prover_known] in README.md,
     with [nums] the returned set, [known] the list of its one element and
     [value] faithful: the compiler answers the set of the tagged 4294967297,
     while the tagged 0 is possible in the model. *)
  Definition known_result_covers (n : numbering) (value : Num.t -> Z)
      (nums : Num.Set_.t) (known : list Num.t) : Prop :=
    forall (te : T.Typing_env.t) (ty : T.t)
      (tenv : FlambdaTypingEnv.Typing_env.t)
      (ty_m : FlambdaTypeGrammar.flambda_type),
      env_reads n te tenv ->
      type_reads n ty ty_m ->
      if_returns
        (Simplify.decl.Number_adjuncts.For_tagged_immediates
           .unboxed_prover te ty)
        (fun answer =>
           answer = T.Known_result nums ->
           forall i : Z,
             possible_tagged_immediate tenv ty_m i ->
             exists c : Num.t, In c known /\ value c = i).

  (* The same prover, on the same inputs: if it answers [Invalid], no number
     is possible for [ty_m] in the model. *)
  (* CR mshinwell: this premise is false of the compiler for relations that
     cover the type of the tagged 1 and the empty environment of the witness for
     [prover_invalid] (the CR at [prover_known] in SimplifyContractsSpec.v;
     README.md, section "Claims that do not hold of the compiler"). It has no
     guard that the inputs are well formed, and at that witness the compiler
     answers Invalid although the 1 is possible in the model. *)
  Definition invalid_has_none (n : numbering) : Prop :=
    forall (te : T.Typing_env.t) (ty : T.t)
      (tenv : FlambdaTypingEnv.Typing_env.t)
      (ty_m : FlambdaTypeGrammar.flambda_type),
      env_reads n te tenv ->
      type_reads n ty ty_m ->
      if_returns
        (Simplify.decl.Number_adjuncts.For_tagged_immediates
           .unboxed_prover te ty)
        (fun answer =>
           answer = T.Invalid ->
           forall i : Z, ~ possible_tagged_immediate tenv ty_m i).

End One_reading.

(* ======================================================================== *)
(* The model's conclusion                                                   *)
(* ======================================================================== *)

(* The fourth conclusion of the model's [let_int_arith_tagged_statement]:
   for every variable, kind and body, the [Let] of the operation on [arg1_m]
   and [arg2_m] is equivalent to [Invalid] in the states that strictly
   satisfy [tenv]. *)
Definition model_let_is_invalid (tenv : FlambdaTypingEnv.Typing_env.t)
    (op : P.binary_int_arith_op) (arg1_m arg2_m : FlambdaIdentifiers.simple)
    : Prop :=
  forall (x : FlambdaIdentifiers.variable)
    (declared : FlambdaKind.flambda_kind) (body : FlambdaTermLanguage.expr),
    FlambdaTypingEnvRefinementSpec.expr_equivalent_under tenv
      (FlambdaTermLanguage.Let x declared
         (FlambdaTermLanguage.Prim
            (Model.Binary
               (Model.Int_arith FlambdaKind.Standard_tagged_immediate
                  (int_arith_op_of_port op)))
            [arg1_m; arg2_m])
         body)
      FlambdaTermLanguage.Invalid.

(* ======================================================================== *)
(* 1. The right argument has known numbers, the left is not known           *)
(* ======================================================================== *)

(* The premises before the prover's clause, and the case premises, are those
   of [simplify_invalid_is_sound_statement]. [arg1_m] and [arg2_m] are any
   two simples of the model with the types [ty1_m] and [ty2_m] in [tenv]. *)
Definition term_invalid_right_known_statement : Prop :=
  forall (numbering : Type)
    (env_reads :
       numbering -> T.Typing_env.t -> FlambdaTypingEnv.Typing_env.t -> Prop)
    (type_reads :
       numbering -> T.t -> FlambdaTypeGrammar.flambda_type -> Prop)
    (n : numbering)
    (machine_width : Target_system.Machine_width.t)
    (value : Num.t -> Z) (compatible : Num.t -> Prop),
    zero_is_0 machine_width value compatible ->
    one_is_1 machine_width value compatible ->
    minus_one_is_m1 machine_width value compatible ->
    equal_is_equality value compatible ->
    create_is_not_invalid ->
    forall (nums : Num.Set_.t) (known : list Num.t),
      fold_visits Num.t Num.Set_.t (@Num.Set_.fold) nums known ->
      (forall c : Num.t, In c known -> compatible c) ->
      (* The prover, for the same [value], [nums] and [known]. *)
      known_result_covers numbering env_reads type_reads n value nums
        known ->
      forall (op : P.binary_int_arith_op) (dacc : DA.t)
        (original_term : Named.t) (dbg : Debuginfo.t)
        (arg1 : Simple.t) (arg1_ty : T.t) (arg2 : Simple.t) (arg2_ty : T.t)
        (result_var : Bound_var.t) (denv : DE.t) (te : T.Typing_env.t),
        (* The case. *)
        if_returns (DA.denv dacc) (fun d => d = denv) ->
        if_returns (DE.typing_env denv) (fun e => e = te) ->
        (* CR-someday mshinwell: This case leaves out the runs in which both
           arguments have known numbers, and those in which the left argument
           has known numbers and the right does not. *)
        if_returns (Tagged.prover_lhs te arg1_ty)
          (fun answer => answer = T.Need_meet) ->
        if_returns (Tagged.prover_rhs te arg2_ty)
          (fun answer => answer = T.Known_result nums) ->
        if_returns (DE.machine_width denv) (fun w => w = machine_width) ->
        (* Readings at [n]. *)
        forall (tenv : FlambdaTypingEnv.Typing_env.t)
          (ty1_m ty2_m : FlambdaTypeGrammar.flambda_type),
          env_reads n te tenv ->
          type_reads n arg1_ty ty1_m ->
          type_reads n arg2_ty ty2_m ->
          (* The model's premises. *)
          forall arg1_m arg2_m : FlambdaIdentifiers.simple,
            FlambdaSimplifyPrimitivesSpec.argument_type tenv arg1_m ty1_m ->
            FlambdaSimplifyPrimitivesSpec.argument_type tenv arg2_m ty2_m ->
            FlambdaProversSpec.well_formed_input tenv ty1_m ->
            FlambdaProversSpec.well_formed_input tenv ty2_m ->
            if_returns
              (Simplify.Simplify_binary_primitive
                 .Binary_int_arith_tagged_immediate.simplify op dacc
                 original_term dbg arg1 arg1_ty arg2 arg2_ty result_var)
              (fun r =>
                 is_invalid_result r ->
                 model_let_is_invalid tenv op arg1_m arg2_m).

(* ======================================================================== *)
(* 2 and 3. A prover answers that the type has no tagged immediate          *)
(* ======================================================================== *)

(* The same [simplify], where the prover answers [Invalid] for the left
   argument. If [simplify] returns, whatever it returns, the model's [Let]
   is equivalent to [Invalid] under [tenv]. *)
Definition term_invalid_left_prover_statement : Prop :=
  forall (numbering : Type)
    (env_reads :
       numbering -> T.Typing_env.t -> FlambdaTypingEnv.Typing_env.t -> Prop)
    (type_reads :
       numbering -> T.t -> FlambdaTypeGrammar.flambda_type -> Prop)
    (n : numbering),
    (* The prover. *)
    invalid_has_none numbering env_reads type_reads n ->
    forall (op : P.binary_int_arith_op) (dacc : DA.t)
      (original_term : Named.t) (dbg : Debuginfo.t)
      (arg1 : Simple.t) (arg1_ty : T.t) (arg2 : Simple.t) (arg2_ty : T.t)
      (result_var : Bound_var.t) (denv : DE.t) (te : T.Typing_env.t),
      (* The case. *)
      if_returns (DA.denv dacc) (fun d => d = denv) ->
      if_returns (DE.typing_env denv) (fun e => e = te) ->
      if_returns (Tagged.prover_lhs te arg1_ty)
        (fun answer => answer = T.Invalid) ->
      (* Readings at [n]. *)
      forall (tenv : FlambdaTypingEnv.Typing_env.t)
        (ty1_m ty2_m : FlambdaTypeGrammar.flambda_type),
        env_reads n te tenv ->
        type_reads n arg1_ty ty1_m ->
        type_reads n arg2_ty ty2_m ->
        (* The model's premises. *)
        forall arg1_m arg2_m : FlambdaIdentifiers.simple,
          FlambdaSimplifyPrimitivesSpec.argument_type tenv arg1_m ty1_m ->
          FlambdaSimplifyPrimitivesSpec.argument_type tenv arg2_m ty2_m ->
          FlambdaProversSpec.well_formed_input tenv ty1_m ->
          FlambdaProversSpec.well_formed_input tenv ty2_m ->
          if_returns
            (Simplify.Simplify_binary_primitive
               .Binary_int_arith_tagged_immediate.simplify op dacc
               original_term dbg arg1 arg1_ty arg2 arg2_ty result_var)
            (fun _ => model_let_is_invalid tenv op arg1_m arg2_m).

(* The same, where the prover answers [Invalid] for the right argument.
   Nothing is asked of its answer for the left argument. *)
Definition term_invalid_right_prover_statement : Prop :=
  forall (numbering : Type)
    (env_reads :
       numbering -> T.Typing_env.t -> FlambdaTypingEnv.Typing_env.t -> Prop)
    (type_reads :
       numbering -> T.t -> FlambdaTypeGrammar.flambda_type -> Prop)
    (n : numbering),
    (* The prover. *)
    invalid_has_none numbering env_reads type_reads n ->
    forall (op : P.binary_int_arith_op) (dacc : DA.t)
      (original_term : Named.t) (dbg : Debuginfo.t)
      (arg1 : Simple.t) (arg1_ty : T.t) (arg2 : Simple.t) (arg2_ty : T.t)
      (result_var : Bound_var.t) (denv : DE.t) (te : T.Typing_env.t),
      (* The case. *)
      if_returns (DA.denv dacc) (fun d => d = denv) ->
      if_returns (DE.typing_env denv) (fun e => e = te) ->
      if_returns (Tagged.prover_rhs te arg2_ty)
        (fun answer => answer = T.Invalid) ->
      (* Readings at [n]. *)
      forall (tenv : FlambdaTypingEnv.Typing_env.t)
        (ty1_m ty2_m : FlambdaTypeGrammar.flambda_type),
        env_reads n te tenv ->
        type_reads n arg1_ty ty1_m ->
        type_reads n arg2_ty ty2_m ->
        (* The model's premises. *)
        forall arg1_m arg2_m : FlambdaIdentifiers.simple,
          FlambdaSimplifyPrimitivesSpec.argument_type tenv arg1_m ty1_m ->
          FlambdaSimplifyPrimitivesSpec.argument_type tenv arg2_m ty2_m ->
          FlambdaProversSpec.well_formed_input tenv ty1_m ->
          FlambdaProversSpec.well_formed_input tenv ty2_m ->
          if_returns
            (Simplify.Simplify_binary_primitive
               .Binary_int_arith_tagged_immediate.simplify op dacc
               original_term dbg arg1 arg1_ty arg2 arg2_ty result_var)
            (fun _ => model_let_is_invalid tenv op arg1_m arg2_m).

(* ======================================================================== *)
(* 4, 5 and 6. The other half: the port answers Invalid there               *)
(* ======================================================================== *)

(* A claim about the compiler: the declared [SPR.create_invalid], if it
   returns, returns an Invalid result. *)
Definition create_invalid_is_invalid : Prop :=
  forall dacc : DA.t,
    if_returns (SPR.create_invalid dacc) is_invalid_result.

(* [simplify] in the case of [term_invalid_left_prover_statement]: if it
   returns, its result is Invalid. *)
Definition answers_invalid_left_prover_statement : Prop :=
  create_invalid_is_invalid ->
  forall (op : P.binary_int_arith_op) (dacc : DA.t)
    (original_term : Named.t) (dbg : Debuginfo.t)
    (arg1 : Simple.t) (arg1_ty : T.t) (arg2 : Simple.t) (arg2_ty : T.t)
    (result_var : Bound_var.t) (denv : DE.t) (te : T.Typing_env.t),
    (* The case. *)
    if_returns (DA.denv dacc) (fun d => d = denv) ->
    if_returns (DE.typing_env denv) (fun e => e = te) ->
    if_returns (Tagged.prover_lhs te arg1_ty)
      (fun answer => answer = T.Invalid) ->
    if_returns
      (Simplify.Simplify_binary_primitive
         .Binary_int_arith_tagged_immediate.simplify op dacc
         original_term dbg arg1 arg1_ty arg2 arg2_ty result_var)
      is_invalid_result.

(* The same, in the case of [term_invalid_right_prover_statement]. Nothing
   is asked of the prover's answer for the left argument. *)
Definition answers_invalid_right_prover_statement : Prop :=
  create_invalid_is_invalid ->
  forall (op : P.binary_int_arith_op) (dacc : DA.t)
    (original_term : Named.t) (dbg : Debuginfo.t)
    (arg1 : Simple.t) (arg1_ty : T.t) (arg2 : Simple.t) (arg2_ty : T.t)
    (result_var : Bound_var.t) (denv : DE.t) (te : T.Typing_env.t),
    (* The case. *)
    if_returns (DA.denv dacc) (fun d => d = denv) ->
    if_returns (DE.typing_env denv) (fun e => e = te) ->
    if_returns (Tagged.prover_rhs te arg2_ty)
      (fun answer => answer = T.Invalid) ->
    if_returns
      (Simplify.Simplify_binary_primitive
         .Binary_int_arith_tagged_immediate.simplify op dacc
         original_term dbg arg1 arg1_ty arg2 arg2_ty result_var)
      is_invalid_result.

(* The Rocq text of [create_invalid] (Simplify_primitive_result.v) has the
   claim: if it returns, the result is [Simplified] of a record whose
   [simplified_named] is [Invalid]. *)
Definition ported_create_invalid_holds_statement : Prop :=
  forall dacc : DA.t,
    if_returns (Simplify.Simplify_primitive_result.create_invalid dacc)
      (fun r =>
         match r with
         | Simplify.decl.Simplified_named.Simplified simplified =>
           Simplify.Simplify_primitive_result.simplified_named
             simplified
           = Simplify.decl.Or_invalid.Invalid
         | Simplify.decl.Simplified_named.Rewritten _ => False
         end).
