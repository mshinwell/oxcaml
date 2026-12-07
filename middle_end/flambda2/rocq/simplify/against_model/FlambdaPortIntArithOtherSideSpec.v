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


(* The two theorems here are about
   [Binary_int_arith_tagged_immediate.simplify] (Simplify_binary_primitive.v)
   where one argument has known numbers, the other is not known, and the
   port's table gives [The_other_side] whenever a call on a known number
   returns. They end with the second and third conclusions of
   the model's [let_int_arith_tagged_statement]
   (deprecated/simplify/FlambdaSimplifyArithSpec.v), which the model proves.
   README.md explains the terms reading, contract, model and Rocq text of
   Simplify. The proofs are in FlambdaPortIntArithOtherSideProofs.v.

   - [term_other_side_right_known_statement]: the right argument is known.
   - [term_other_side_left_known_statement]: the left argument is known.

   The conclusion holds if some run of [simplify] returns: the run shows that
   the calls before the fold, and the fold, return. The result of [simplify]
   does not show the case, since the table's answer [Exactly] can also give a
   [Simple]: premises on what the calls return select it. Here a reading is
   two relations, [env_reads] and [type_reads], at a numbering [n].

   The theorems assume the four contracts of FlambdaPortIntArithTableSpec.v,
   the rule of the fold [fold_visits], the clause [known_result_covers] of the
   prover's contract, and that the numbers of [known] are [compatible]. Of the
   model they assume [argument_type] of two simples and [types_well_formed]
   of [tenv]; with [argument_type] it gives the model's [well_formed_input]. *)

From Stdlib Require Import ZArith Bool List.
From OxCamlFlambda2 Require FlambdaTermLanguage FlambdaKind.
From OxCamlFlambda2Types Require Import FlambdaSimplifyArithSpec.
From OxCamlFlambda2Types Require FlambdaTypeGrammar FlambdaTypingEnv
  FlambdaTypingEnvInvariantSpec FlambdaTypingEnvRefinementSpec
  FlambdaSimplifyPrimitivesSpec.
From Simplify Require Import Port_monad Kit_laws.
Require Simplify.Simplify_binary_primitive.
From Simplify.decl Require Bound_var Debuginfo Downwards_acc
  Downwards_env Flambda Flambda2_types Flambda_primitive Number_adjuncts
  Simple Target_system.
From SimplifyAgainstModel Require Export
  FlambdaPortIntArithInvalidTermSpec.
Import ListNotations.

Local Open Scope Z_scope.

(* Names of the model are written with their modules:
   [FlambdaTermLanguage.Simple]
   is the model's constructor, and [Simple.t] the compiler's type
   (decl/Simple.v). The short names [P], [Tagged], [Num], [Model], [DA],
   [DE], [T] and [Named] come from the three files that this file exports. *)

(* ======================================================================== *)
(* The model's two conclusions                                              *)
(* ======================================================================== *)

(* This is the model's third conclusion: for every variable, kind and body,
   the [Let] of the operation on two simples of the model refines, one way,
   the [Let] of the first simple under [tenv] ([expr_refines_under]). *)
Definition model_let_is_its_first_argument
    (tenv : FlambdaTypingEnv.Typing_env.t) (op : P.binary_int_arith_op)
    (arg1_m arg2_m : FlambdaIdentifiers.simple) : Prop :=
  forall (x : FlambdaIdentifiers.variable)
    (declared : FlambdaKind.flambda_kind) (body : FlambdaTermLanguage.expr),
    FlambdaTypingEnvRefinementSpec.expr_refines_under tenv
      (FlambdaTermLanguage.Let x declared
         (FlambdaTermLanguage.Prim
            (Model.Binary
               (Model.Int_arith FlambdaKind.Standard_tagged_immediate
                  (int_arith_op_of_port op)))
            [arg1_m; arg2_m])
         body)
      (FlambdaTermLanguage.Let x declared (FlambdaTermLanguage.Simple arg1_m) body).

(* This is the model's second conclusion: the same, with the [Let] of the
   second simple as the target. *)
Definition model_let_is_its_second_argument
    (tenv : FlambdaTypingEnv.Typing_env.t) (op : P.binary_int_arith_op)
    (arg1_m arg2_m : FlambdaIdentifiers.simple) : Prop :=
  forall (x : FlambdaIdentifiers.variable)
    (declared : FlambdaKind.flambda_kind) (body : FlambdaTermLanguage.expr),
    FlambdaTypingEnvRefinementSpec.expr_refines_under tenv
      (FlambdaTermLanguage.Let x declared
         (FlambdaTermLanguage.Prim
            (Model.Binary
               (Model.Int_arith FlambdaKind.Standard_tagged_immediate
                  (int_arith_op_of_port op)))
            [arg1_m; arg2_m])
         body)
      (FlambdaTermLanguage.Let x declared (FlambdaTermLanguage.Simple arg2_m) body).

(* ======================================================================== *)
(* 1. The right argument has known numbers, the left is not known           *)
(* ======================================================================== *)

(* When the right argument is known, each returning call of [op_lhs_unknown]
   on a number of [known] must give [The_other_side]. A return from [simplify]
   then gives the refinement for any two model simples of the given types. *)
Definition term_other_side_right_known_statement : Prop :=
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
    forall (nums : Num.Set_.t) (known : list Num.t),
      fold_visits Num.t Num.Set_.t (@Num.Set_.fold) nums known ->
      (forall c : Num.t, In c known -> compatible c) ->
      (* The prover's clause, for the same [value], [nums] and [known]. *)
      known_result_covers numbering env_reads type_reads n value nums
        known ->
      forall (op : P.binary_int_arith_op) (dacc : DA.t)
        (original_term : Named.t) (dbg : Debuginfo.t)
        (arg1 : Simple.t) (arg1_ty : T.t) (arg2 : Simple.t) (arg2_ty : T.t)
        (result_var : Bound_var.t) (denv : DE.t) (te : T.Typing_env.t),
        (* The case. *)
        if_returns (DA.denv dacc) (fun d => d = denv) ->
        if_returns (DE.typing_env denv) (fun e => e = te) ->
        if_returns (Tagged.prover_lhs te arg1_ty)
          (fun answer => answer = T.Need_meet) ->
        if_returns (Tagged.prover_rhs te arg2_ty)
          (fun answer => answer = T.Known_result nums) ->
        if_returns (DE.machine_width denv) (fun w => w = machine_width) ->
        (* CR-someday mshinwell: The premise on the table's answers leaves out
           the case where some known numbers give [The_other_side] and the
           others [Invalid], which the model's premise allows. *)
        (forall c : Num.t,
           In c known ->
           if_returns (Tagged.op_lhs_unknown machine_width op c)
             (fun a =>
                a = Simplify.Simplify_binary_primitive.The_other_side)) ->
        (* The readings at [n]. *)
        forall (tenv : FlambdaTypingEnv.Typing_env.t)
          (ty1_m ty2_m : FlambdaTypeGrammar.flambda_type),
          env_reads n te tenv ->
          (* CR-someday mshinwell: Both statements require a reading of the
             unknown argument's type, although every number possible for any
             model type is already in range. *)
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
              (fun _ =>
                 model_let_is_its_first_argument tenv op arg1_m arg2_m).

(* ======================================================================== *)
(* 2. The left argument has known numbers, the right is not known           *)
(* ======================================================================== *)

(* When the left argument is known, each returning call of [op_rhs_unknown]
   on a number of [known] must give [The_other_side]. The conclusion is
   [model_let_is_its_second_argument]. *)
Definition term_other_side_left_known_statement : Prop :=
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
    forall (nums : Num.Set_.t) (known : list Num.t),
      fold_visits Num.t Num.Set_.t (@Num.Set_.fold) nums known ->
      (forall c : Num.t, In c known -> compatible c) ->
      (* The prover's clause, for the same [value], [nums] and [known]. *)
      known_result_covers numbering env_reads type_reads n value nums
        known ->
      forall (op : P.binary_int_arith_op) (dacc : DA.t)
        (original_term : Named.t) (dbg : Debuginfo.t)
        (arg1 : Simple.t) (arg1_ty : T.t) (arg2 : Simple.t) (arg2_ty : T.t)
        (result_var : Bound_var.t) (denv : DE.t) (te : T.Typing_env.t),
        (* The case. *)
        if_returns (DA.denv dacc) (fun d => d = denv) ->
        if_returns (DE.typing_env denv) (fun e => e = te) ->
        if_returns (Tagged.prover_lhs te arg1_ty)
          (fun answer => answer = T.Known_result nums) ->
        if_returns (Tagged.prover_rhs te arg2_ty)
          (fun answer => answer = T.Need_meet) ->
        if_returns (DE.machine_width denv) (fun w => w = machine_width) ->
        (forall c : Num.t,
           In c known ->
           if_returns (Tagged.op_rhs_unknown machine_width op c)
             (fun a =>
                a = Simplify.Simplify_binary_primitive.The_other_side)) ->
        (* The readings at [n]. *)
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
              (fun _ =>
                 model_let_is_its_second_argument tenv op arg1_m arg2_m).
