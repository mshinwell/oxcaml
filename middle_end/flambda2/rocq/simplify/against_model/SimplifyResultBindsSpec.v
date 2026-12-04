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


(* This file defines what a result of Simplify on a primitive gives the
   model's rules for the [Let] that binds the result variable
   ([result_binds]), when a result asks for no reification
   ([does_not_reify]), and the premises on that binding that the theorems
   take ([binds_premises]). It also declares one group of two contracts,
   [result_flags], and states no theorem. README.md explains the terms
   reading, contract, model and Rocq text of Simplify, and these three
   definitions.

   The model's rules for a [Let] (FlambdaModelExitsSpec.v) are about runs
   of its defining expression. The model has no rule that leads to them
   from [decision_correct] (SimplifyOutcomeSpec.v), which is about [Let]s.
   So [result_binds] states what those rules need of a result: of an
   Invalid result, [never_runs], which gives the premise of [let_wrong];
   of a result with a term, [runs_as], from which follows [named_as], a
   premise of the rule that rebuilds the [Let], and [let_starts] for the
   environment after the [Let]. [result_binds] does not look at the flag
   [try_reify]; [does_not_reify] does.

   The contracts of [result_flags] give the flag of a [Simplified] result
   of [SPR.create] and of [SPR.create_unknown]; their comments name files
   under middle_end/flambda2/. *)

From Stdlib Require Import ZArith List.
From Simplify Require Import Port_monad Kit_laws.
From Simplify.decl Require Bound_var Downwards_acc Flambda2_types
  Flambda_kind Flambda_primitive Or_invalid Simple Simplified_named
  Simplify_primitive_result.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaValueSpec FlambdaSemanticsSpec.
From OxCamlFlambda2 Require FlambdaPrimitiveModel.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar FlambdaTypingEnv
  FlambdaTypingEnvInvariantSpec FlambdaMeetSpec FlambdaSimplifyPassSpec.
From SimplifyAgainstModel Require Export SimplifyBindingSpec
  SimplifyIntCompContractsSpec SimplifyPhysEqualContractsSpec
  SimplifyUnaryKindsContractsSpec.
Import ListNotations.

(* ======================================================================== *)
(* 1. The term of a result                                                  *)
(* ======================================================================== *)

(* This gives the model's primitive for each of the three binary
   primitives that the theorems are about: the arithmetic and the
   comparison of tagged immediates, and physical equality. *)
Definition binary_primitive_reads (prim : P.binary_primitive)
    : option FlambdaPrimitiveModel.binary_primitive :=
  match prim with
  | P.Int_arith_ K.Standard_int.Tagged_immediate op =>
    Some
      (FlambdaPrimitiveModel.Int_arith Standard_tagged_immediate
         (int_arith_op_of_port op))
  | P.Int_comp K.Standard_int.Tagged_immediate behaviour =>
    Some
      (FlambdaPrimitiveModel.Int_comp Standard_tagged_immediate
         (model_behaviour behaviour))
  | P.Phys_equal test =>
    Some (FlambdaPrimitiveModel.Phys_equal (equality_of_compiler test))
  | _ => None
  end.

(* This is the model's term of a binary primitive on two simples. *)
Definition binary_term (prim_m : FlambdaPrimitiveModel.binary_primitive)
    (arg1_m arg2_m : simple) : named :=
  Prim (FlambdaPrimitiveModel.Binary prim_m) [arg1_m; arg2_m].

(* If a simple has the reading [s_m], its reading as a term is
   [FlambdaModel.Simple s_m]. A primitive has the reading [d'] if any of
   the four alternatives below relates it to [d']. *)
Definition result_term_reads (R : readings)
    (term : Simplify.decl.Simplified_named.simplified_named)
    (d' : named) : Prop :=
  match term with
  | Simplify.decl.Simplified_named.Simple s =>
    exists s_m : simple, simple_reads R s s_m /\ d' = FlambdaModel.Simple s_m
  | Simplify.decl.Simplified_named.Prim prim _ =>
    primitive_reads R prim d'
    \/ (exists (binary : P.binary_primitive) (arg1 arg2 : Simple.t)
         (prim_m : FlambdaPrimitiveModel.binary_primitive)
         (arg1_m arg2_m : simple),
         prim = P.Binary binary arg1 arg2
         /\ binary_primitive_reads binary = Some prim_m
         /\ simple_reads R arg1 arg1_m
         /\ simple_reads R arg2 arg2_m
         /\ d' = binary_term prim_m arg1_m arg2_m)
    \/ unary_primitive_reads R prim d'
    \/ kinds_primitive_reads R prim d'
  | Simplify.decl.Simplified_named.Set_of_closures _ _
  | Simplify.decl.Simplified_named.Rec_info _ =>
    False
  end.

(* ======================================================================== *)
(* 2. What a result gives the [Let]                                         *)
(* ======================================================================== *)

(* [d] is the defining expression of the [Let], [x_m] its variable and
   [kind] its kind, and [tenv] the typing environment of the model before
   it. A [Rewritten] result gives [False]. An Invalid result gives
   [never_runs]. A result with a term gives a reading [d'] of the term with
   [runs_as], and a reading [tenv'] of the result's accumulator with
   [let_starts]. *)
Definition result_binds
    (good good' : Typing_env.t -> static_env -> env -> Prop) (R : readings)
    (x_m : variable) (kind : flambda_kind) (tenv : Typing_env.t) (d : named)
    (r : SPR.t) : Prop :=
  match r with
  | Simplify.decl.Simplified_named.Rewritten _ => False
  | Simplify.decl.Simplified_named.Simplified simplified =>
    match SPR.simplified_named simplified with
    | Simplify.decl.Or_invalid.Invalid => never_runs tenv d
    | Simplify.decl.Or_invalid.Ok sn =>
      exists (d' : named) (tenv' : Typing_env.t),
        result_term_reads R (Simplify.decl.Simplified_named.named sn) d'
        /\ runs_as tenv d d'
        /\ accumulator_reads R (SPR.dacc simplified) tenv'
        /\ let_starts good good' tenv x_m kind d tenv'
    end
  end.

(* The result does not ask for reification: it is not [Rewritten], and if
   it has a term, its flag [try_reify] is false. An Invalid result
   satisfies it whatever its flag. *)
Definition does_not_reify (r : SPR.t) : Prop :=
  match r with
  | Simplify.decl.Simplified_named.Rewritten _ => False
  | Simplify.decl.Simplified_named.Simplified simplified =>
    match SPR.simplified_named simplified with
    | Simplify.decl.Or_invalid.Invalid => True
    | Simplify.decl.Or_invalid.Ok _ => SPR.try_reify simplified = false
    end
  end.

(* ======================================================================== *)
(* 3. The flag of the results that two makers return                        *)
(* ======================================================================== *)

Record result_flags : Prop := {
  (* [SPR.create] gives a [Simplified] result the flag that it is
     given. *)
  (* This is assumed, after a reading of
     simplify/simplify_primitive_result.ml, lines 27 to 33. *)
  flag_of_create :
    forall (term : Named.t) (try_reify : bool) (dacc : DA.t),
      if_returns (SPR.create term try_reify dacc)
        (fun r =>
           match r with
           | Simplify.decl.Simplified_named.Simplified simplified =>
             SPR.try_reify simplified = try_reify
           | Simplify.decl.Simplified_named.Rewritten _ => True
           end);
  (* [SPR.create_unknown] gives a [Simplified] result the flag false. *)
  (* This is assumed, after a reading of
     simplify/simplify_primitive_result.ml, lines 51 to 54 and 27 to 33. *)
  flag_of_create_unknown :
    forall (dacc : DA.t) (x : Bound_var.t) (kind : K.t) (term : Named.t),
      if_returns (SPR.create_unknown dacc x kind term)
        (fun r =>
           match r with
           | Simplify.decl.Simplified_named.Simplified simplified =>
             SPR.try_reify simplified = false
           | Simplify.decl.Simplified_named.Rewritten _ => True
           end)
}.

(* ======================================================================== *)
(* 4. The premises on the binding                                           *)
(* ======================================================================== *)

(* These are the premises of [add_variable_starts] (SimplifyBindingSpec.v)
   that no contract gives; the caller must establish them. [x] is the
   result variable and [kind_m] the kind of the [Let]. [binding_keeps] is
   assumed for each type with a reading that satisfies [may_give]. *)
Definition binds_premises (R : readings) (X : expr_readings)
    (var_of : Simplify.decl.Variable_.t -> variable)
    (good good' : Typing_env.t -> static_env -> env -> Prop) (dacc : DA.t)
    (x : Bound_var.t) (tenv : Typing_env.t) (x_m : variable) (d : named)
    (kind_m : flambda_kind) (may_give : flambda_type -> Prop) : Prop :=
  bound_variable_reads var_of x x_m
  /\ Typing_env.mem None tenv (Name_var x_m) = false
  /\ typing_env_well_formed tenv = true
  /\ typing_env_fits tenv
  /\ (forall (ty : T.t) (ty_m : flambda_type),
        type_reads R ty ty_m ->
        may_give ty_m ->
        binding_keeps R X dacc x ty)
  /\ good_valid good
  /\ good_kept_by_binding good good' tenv x_m kind_m d.

(* These are the types of the naked immediates of a list: the types that
   the comparison of tagged immediates and physical equality may give the
   result variable. *)
Definition naked_immediates_of_a_list (ty_m : flambda_type) : Prop :=
  exists l : list Z, ty_m = these_naked_immediates l.
