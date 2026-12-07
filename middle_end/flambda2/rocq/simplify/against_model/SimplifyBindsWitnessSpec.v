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


(* This file shows that the premises about the model in the theorems that
   conclude [result_binds] can hold together, at two closed instances. The
   proofs are in SimplifyBindsWitnessProofs.v; the file follows no file of
   the compiler. README.md explains the terms model and declared function.

   [binds_premises_split] says that [binds_premises] is the conjunction of
   [binds_calls_side], its premises on what declared calls return, and
   [binds_model_side], its premises about the model alone.
   [property_side_holds] says that, with [valid_with_tags] as [good] and as
   [good'], the premises [good_valid] and [good_kept_by_binding] hold for
   every environment, variable, kind and defining expression.
   [constant_side] says that every constant satisfies [argument_side], the
   premises on an argument, under every environment whose types are well
   formed.

   [model_side_at_start] and [model_side_with_a_variable] are the two
   instances: the typing environment that knows nothing, and one that
   defines a single variable. At each, [binds_model_side] holds with
   [valid_with_tags], three arguments satisfy [argument_side], the types of
   the environment are well formed, the first two argument types are not
   both aliases of the poison constant of one kind, and a start exists: a
   valuation from which a run may start under the environment ([starts],
   FlambdaModelExitsSpec.v). *)

From Stdlib Require Import ZArith List.
From Simplify Require Import Port_monad Kit_laws.
From Simplify.decl Require Bound_var Downwards_acc Flambda2_types
  Variable_.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaValueSpec FlambdaSemanticsSpec FlambdaClosuresSpec
  FlambdaImportsSpec.
From OxCamlFlambda2Types Require Import FlambdaBindingTime
  FlambdaTypeGrammar FlambdaTypingEnv FlambdaTypingEnvInvariantSpec
  FlambdaMeetSpec.
From OxCamlFlambda2Types Require FlambdaProversSpec.
From SimplifyAgainstModel Require Export SimplifyResultBindsSpec.
Import ListNotations.

(* ======================================================================== *)
(* 1. The two sides of the premises on the binding                          *)
(* ======================================================================== *)

(* The conjuncts of [binds_premises] (SimplifyResultBindsSpec.v) that
   are about what calls return. *)
Definition binds_calls_side (R : readings) (X : expr_readings)
    (var_of : Simplify.decl.Variable_.t -> variable) (dacc : DA.t)
    (x : Bound_var.t) (x_m : variable) (may_give : flambda_type -> Prop)
    : Prop :=
  bound_variable_reads var_of x x_m
  /\ (forall (ty : T.t) (ty_m : flambda_type),
        type_reads R ty ty_m ->
        may_give ty_m ->
        binding_keeps R X dacc x ty).

(* The conjuncts of [binds_premises] that are about the model alone. *)
Definition binds_model_side
    (good good' : Typing_env.t -> static_env -> env -> Prop)
    (tenv : Typing_env.t) (x_m : variable) (d : named)
    (kind_m : flambda_kind) : Prop :=
  Typing_env.mem None tenv (Name_var x_m) = false
  /\ typing_env_well_formed tenv = true
  /\ typing_env_fits tenv
  /\ good_valid good
  /\ good_kept_by_binding good good' tenv x_m kind_m d.

(* [binds_premises] is the conjunction of the two sides. *)
Definition binds_premises_split_statement : Prop :=
  forall (R : readings) (X : expr_readings)
    (var_of : Simplify.decl.Variable_.t -> variable)
    (good good' : Typing_env.t -> static_env -> env -> Prop) (dacc : DA.t)
    (x : Bound_var.t) (tenv : Typing_env.t) (x_m : variable) (d : named)
    (kind_m : flambda_kind) (may_give : flambda_type -> Prop),
    binds_premises R X var_of good good' dacc x tenv x_m d kind_m may_give
    <-> (binds_calls_side R X var_of dacc x x_m may_give
         /\ binds_model_side good good' tenv x_m d kind_m).

(* ======================================================================== *)
(* 2. The property of the instances                                         *)
(* ======================================================================== *)

(* The static environment is valid, and no name under a [Get_tag]
   relation of the typing environment holds an immediate. *)
Definition valid_with_tags : Typing_env.t -> static_env -> env -> Prop :=
  fun (tenv : Typing_env.t) (statics : static_env) (valuation : env) =>
    statics_valid statics /\ tags_of_blocks valuation tenv.

(* With [valid_with_tags] before and after the [Let], [good_valid] and
   [good_kept_by_binding] hold for every environment, variable, kind and
   defining expression. *)
Definition property_side_holds_statement : Prop :=
  good_valid valid_with_tags
  /\ forall (tenv : Typing_env.t) (x_m : variable) (kind_m : flambda_kind)
       (d : named),
       good_kept_by_binding valid_with_tags valid_with_tags tenv x_m kind_m
         d.

(* ======================================================================== *)
(* 3. The side of an argument                                               *)
(* ======================================================================== *)

(* What the theorems for a [Let] assume, on the model's side, of an
   argument and of its type, which has the kind [kind_m]. *)
Definition argument_side (tenv : Typing_env.t) (arg : simple)
    (ty : flambda_type) (kind_m : flambda_kind) : Prop :=
  Typing_env.mem_simple (Some Name_mode.normal) tenv arg = true
  /\ argument_typed tenv arg ty
  /\ FlambdaProversSpec.well_formed_input tenv ty
  /\ FlambdaTypeGrammar.kind ty = kind_m.

(* A constant satisfies [argument_side] under every environment whose
   types are well formed, with its alias type [this_const] and at its own
   kind. *)
Definition constant_side_statement : Prop :=
  forall (tenv : Typing_env.t) (c : const),
    types_well_formed tenv ->
    argument_side tenv (Const c) (this_const c) (kind_of_const c).

(* ======================================================================== *)
(* 4. The first instance: the environment that knows nothing                *)
(* ======================================================================== *)

(* The static environment of a unit that imports nothing. *)
Definition no_statics : static_env := imports_statics [].

(* At [Typing_env.create], the arguments are the tagged immediates of [i]
   and [j] and any constant [c]. The result variable [x_m], the defining
   expression [d] and the kind [kind_m] of the [Let] are arbitrary. *)
Definition model_side_at_start_statement : Prop :=
  forall (i j : Z) (c : const) (x_m : variable) (d : named)
    (kind_m : flambda_kind),
    let tenv := Typing_env.create in
    let arg1 := Const (Tagged_immediate i) in
    let arg2 := Const (Tagged_immediate j) in
    let ty1 := alias_type_of Value arg1 in
    let ty2 := alias_type_of Value arg2 in
    binds_model_side valid_with_tags valid_with_tags tenv x_m d kind_m
    /\ argument_side tenv arg1 ty1 Value
    /\ argument_side tenv arg2 ty2 Value
    /\ argument_side tenv (Const c) (this_const c) (kind_of_const c)
    /\ types_well_formed tenv
    /\ ~ two_poisons_of_one_kind ty1 ty2
    /\ exists valuation : env,
         starts valid_with_tags tenv no_statics [] valuation.

(* ======================================================================== *)
(* 5. The second instance: one variable in the environment                  *)
(* ======================================================================== *)

(* The variable of the environment, and the result variable. *)
Definition known_variable : variable := 1%positive.
Definition result_variable : variable := 2%positive.

(* The typing environment in which [known_variable] is defined, of the
   kind of values and at the normal name mode. *)
Definition one_variable_env : Typing_env.t :=
  Typing_env.add_variable_definition Typing_env.create known_variable Value
    Name_mode.normal.

(* The arguments are [known_variable], the tagged immediate of [j] and any
   constant [c]. At the start, [known_variable] holds [v] of kind [Value].
   The result variable is [result_variable]. *)
Definition model_side_with_a_variable_statement : Prop :=
  forall (j : Z) (c : const) (d : named) (kind_m : flambda_kind)
    (v : value),
    kind_of_value v = Value ->
    let tenv := one_variable_env in
    let arg1 := Var known_variable in
    let arg2 := Const (Tagged_immediate j) in
    let ty1 := alias_type_of Value arg1 in
    let ty2 := alias_type_of Value arg2 in
    binds_model_side valid_with_tags valid_with_tags tenv result_variable d
      kind_m
    /\ argument_side tenv arg1 ty1 Value
    /\ argument_side tenv arg2 ty2 Value
    /\ argument_side tenv (Const c) (this_const c) (kind_of_const c)
    /\ types_well_formed tenv
    /\ ~ two_poisons_of_one_kind ty1 ty2
    /\ exists valuation : env,
         starts valid_with_tags tenv no_statics [(known_variable, v)]
           valuation.
