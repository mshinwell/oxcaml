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


(* The two theorems here (proofs in FlambdaPortIntArithExactlyProofs.v) are
   about [Binary_int_arith_tagged_immediate.simplify] of
   Simplify_binary_primitive.v, where the prover of one argument answers a
   set [nums] of known numbers and the prover of the other does not know.
   Simplify then folds over [nums] a step that calls a table:
   [op_lhs_unknown] if the right argument is known, [op_rhs_unknown] if the
   left is. The theorems take the case in which each call of the table on
   a number of the list [known] of [fold_visits], if it returns, answers
   [Exactly e] with [value e = result], for one integer [result]; [value]
   maps a number to an integer. README.md explains the terms contract,
   model and Rocq text of Simplify.

   On every run of [simplify] that returns, whatever it returns, the
   theorems conclude [model_let_is_the_constant], the first conclusion of
   the model's [let_int_arith_tagged_statement] (FlambdaSimplifyArithSpec.v
   in deprecated/simplify/). They assume the four contracts of the table
   (FlambdaPortIntArithTableSpec.v), the rule [fold_visits] of the fold
   (FlambdaPortIntArithInvalidSpec.v), the clause [known_result_covers] of
   the prover's contract (FlambdaPortIntArithInvalidTermSpec.v), and that
   every number of [known] is compatible. A numbering [n] and two relations
   at it, of which nothing is assumed, relate the typing environment that
   [simplify] fetches and the argument types to [tenv], [ty1_m] and
   [ty2_m]. On the model's side they assume [argument_type] of two simples
   [arg1_m] and [arg2_m], chosen independently of the arguments of
   [simplify], and [types_well_formed tenv]. *)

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

(* The model's names are written with their modules, as in
   FlambdaPortIntArithInvalidTermSpec.v; [Simple.t] is the compiler's type
   (decl/Simple.v). The short names [P], [Tagged], [Num], [Model], [DA],
   [DE], [T] and [Named] are those of the files that this file exports. *)

(* ======================================================================== *)
(* The model's conclusion                                                   *)
(* ======================================================================== *)

(* For every variable, declared kind and body, the model's [Let] of the
   operation [op] on [arg1_m] and [arg2_m] refines the [Let] of the tagged
   immediate [result] under [tenv] ([expr_refines_under]). *)
Definition model_let_is_the_constant
    (tenv : FlambdaTypingEnv.Typing_env.t) (op : P.binary_int_arith_op)
    (arg1_m arg2_m : FlambdaIdentifiers.simple) (result : Z) : Prop :=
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
      (FlambdaTermLanguage.Let x declared
         (FlambdaTermLanguage.Simple
            (FlambdaIdentifiers.Const (FlambdaIdentifiers.Tagged_immediate result)))
         body).

(* ======================================================================== *)
(* 1. The right argument has known numbers, the left is not known           *)
(* ======================================================================== *)

(* The right argument has the known numbers [nums], the left is not known,
   and the table is [op_lhs_unknown]. [te] is the typing environment that
   [simplify] fetches. *)
Definition term_exactly_right_known_statement : Prop :=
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
        (result_var : Bound_var.t) (denv : DE.t) (te : T.Typing_env.t)
        (result : Z),
        (* The premises that select the case. *)
        if_returns (DA.denv dacc) (fun d => d = denv) ->
        if_returns (DE.typing_env denv) (fun e => e = te) ->
        (* CR-someday mshinwell: Cover the case where both provers return
           known numbers and every defined result on a pair is [result]. *)
        if_returns (Tagged.prover_lhs te arg1_ty)
          (fun answer => answer = T.Need_meet) ->
        if_returns (Tagged.prover_rhs te arg2_ty)
          (fun answer => answer = T.Known_result nums) ->
        if_returns (DE.machine_width denv) (fun w => w = machine_width) ->
        (* CR-someday mshinwell: This premise leaves out a set of known
           numbers of which some have the answer [Exactly], all with one
           integer, and the others the answer Invalid, as for [Mod] with the
           divisors 0 and 1. The model's first conclusion covers that case. *)
        (forall c : Num.t,
           In c known ->
           if_returns (Tagged.op_lhs_unknown machine_width op c)
             (fun a =>
                exists e : Num.t,
                  a = Simplify.Simplify_binary_primitive.Exactly e
                  /\ value e = result)) ->
        (* The inputs related at [n]. *)
        forall (tenv : FlambdaTypingEnv.Typing_env.t)
          (ty1_m ty2_m : FlambdaTypeGrammar.flambda_type),
          env_reads n te tenv ->
          (* CR-someday mshinwell: Both statements require a reading at [n]
             of the type of the unknown argument. Its possible tagged
             integers are in range whatever the type is. *)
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
                 model_let_is_the_constant tenv op arg1_m arg2_m result).

(* ======================================================================== *)
(* 2. The left argument has known numbers, the right is not known           *)
(* ======================================================================== *)

(* The mirror: the left argument has the known numbers [nums], the right
   is not known, and the table is [op_rhs_unknown]. *)
Definition term_exactly_left_known_statement : Prop :=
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
        (forall c : Num.t,
           In c known ->
           if_returns (Tagged.op_rhs_unknown machine_width op c)
             (fun a =>
                exists e : Num.t,
                  a = Simplify.Simplify_binary_primitive.Exactly e
                  /\ value e = result)) ->
        (* The inputs related at [n]. *)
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
                 model_let_is_the_constant tenv op arg1_m arg2_m result).
