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


(* A WITNESS, NOT A RESULT ABOUT SIMPLIFY: that the premises on the
   model's side of the theorems for a [Let] can hold together. The
   theorems that carry a result to its [Let]
   (SimplifyResultBindsSpec.v and the files that take its
   [binds_premises]) are under premises that no theorem shows. A
   premise that nothing can satisfy makes a theorem that says nothing.
   This file shows, of TWO CLOSED INSTANCES, that the premises that
   are about the model hold TOGETHER. It has no theorem about Simplify
   and no claim about the compiler. FOUR OF ITS FIVE STATEMENTS ARE
   LEMMAS ABOUT THE MODEL ALONE; THE FIFTH ([binds_premises_split])
   ONLY REARRANGES the premises on the binding in two sides. NO
   THEOREM HERE ESTABLISHES A PREMISE OF THE SIDE ON CALLS. All five
   are proved (SimplifyBindsWitnessProofs.v).

   THE TWO SIDES OF [binds_premises]. Its seven conjuncts are of two
   kinds, and the first statement says that it is the two together
   and no more ([binds_premises_split]).
   - ON THE CALLS ([binds_calls_side]): the variable reads at the
     normal mode, and what the equation answers keeps the environment
     ([binding_keeps], a nest on what the calls return). NO THEOREM
     OF THIS FILE SHOWS THAT THEY HOLD: the first one names them as
     one side, and discharges nothing of them. What can hold of a
     declared call is seen on test calls of the compiler's functions,
     on states built by hand.
   - ON THE MODEL ([binds_model_side]): the environment has not the
     variable; it is well formed; it fits ([typing_env_fits]); the
     property of the valuation of a start says that the static
     environment is valid and that no name under a [Get_tag] relation
     holds an immediate ([good_valid]); the property asked after the
     [Let] holds of a valuation that an equation gives
     ([good_kept_by_binding]).

   THE PROPERTY OF THE INSTANCES, [valid_with_tags], before and after
   the [Let]: the static environment is valid, and no name under a
   [Get_tag] relation of the environment holds an immediate. WITH IT
   THE TWO PREMISES ON THE PROPERTY HOLD OF EVERY ENVIRONMENT, EVERY
   VARIABLE, EVERY KIND AND EVERY DEFINING EXPRESSION
   ([property_side_holds]): for this property they are theorems, and
   not only of the instances.

   A CONSTANT AS AN ARGUMENT ([constant_side]): under every
   environment whose types are well formed, every constant has the
   side of an argument ([argument_side]) with the type of that one
   constant, at the kind of the constant: the environment has it at
   the normal mode; the type is one that the model answers for it
   ([argument_typed]: the model's account of the type that Simplify
   has for an argument, AND NO PROOF OF WHICH TYPE SIMPLIFY RETURNED);
   the type is an input that the provers take ([well_formed_input]);
   the type is of the kind.

   THE FIRST INSTANCE ([model_side_at_start]): the environment that
   knows nothing ([Typing_env.create]); any variable for the result;
   any defining expression and any kind; as arguments, two tagged
   immediates, any two numbers (for a primitive of two values), and
   any constant (for a primitive of one argument of another kind: a
   naked immediate, a naked 64-bit integer, a float).
   THE SECOND INSTANCE ([model_side_with_a_variable]): the environment
   in which ONE VARIABLE is defined, of the kind of values and at the
   normal name mode ([one_variable_env]); another variable for the
   result; as arguments, the variable of the environment and a tagged
   immediate, and any constant.
   OF EACH INSTANCE, IN ONE STATEMENT:
   - [binds_model_side] with the property;
   - [argument_side] of each argument, with the alias type of the
     argument, at the kind of values for the first two and at the kind
     of the constant for the third;
   - the types of the environment are well formed, and the types of
     the first two arguments are not two poisons of one kind (the
     premise of physical equality);
   - A START EXISTS under the environment with the property
     ([starts]): so the premises that begin from a start, here
     [good_kept_by_binding], are not true for want of a start.

   WHAT THIS DOES NOT SHOW. That the premises hold of an environment
   that Simplify builds: [typing_env_fits] is shown of the two
   environments of the instances only. That the premises on the calls
   hold: a test decides parts of them on the test calls tried and on
   no other, and a premise that is of every fuel and every state is
   not proved by it. NO JOINT INSTANCE HAS BEEN ESTABLISHED, HERE OR
   BY THE TESTS: none is shown to have all the premises of a theorem
   for a [Let] at once. That the premises that are about
   a run of the defining expression and a type ([runs_typed],
   [type_tags_hold], of the theorem of the binding) hold: they are not
   in [binds_premises]. An
   instance with an equation in the environment, with an alias, with a
   symbol or with a relation is not here.

   The limits of every theorem over the contracts are in the head of
   SimplifyContractsSpec.v. This file follows no file of the
   compiler. *)

From Stdlib Require Import ZArith List.
From SimplifyPort Require Import Port_monad Kit_laws.
From SimplifyPort.decl Require Bound_var Downwards_acc Flambda2_types
  Variable_.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaValueSpec FlambdaSemanticsSpec FlambdaClosuresSpec
  FlambdaImportsSpec.
From OxCamlFlambda2Types Require Import FlambdaBindingTime
  FlambdaTypeGrammar FlambdaTypingEnv FlambdaTypingEnvInvariantSpec
  FlambdaMeetSpec.
From OxCamlFlambda2Types Require FlambdaProversSpec.
From SimplifyPortAgainstModel Require Export SimplifyResultBindsSpec.
Import ListNotations.

(* ======================================================================== *)
(* 1. The two sides of the premises on the binding                          *)
(* ======================================================================== *)

(* The conjuncts of [binds_premises] (SimplifyResultBindsSpec.v) that
   are about what calls return. *)
Definition binds_calls_side (R : readings) (X : expr_readings)
    (var_of : SimplifyPort.decl.Variable_.t -> variable) (dacc : DA.t)
    (x : Bound_var.t) (x_m : variable) (may_give : flambda_type -> Prop)
    : Prop :=
  bound_variable_reads var_of x x_m
  /\ (forall (ty : T.t) (ty_m : flambda_type),
        type_reads R ty ty_m ->
        may_give ty_m ->
        binding_keeps R X dacc x ty).

(* Its conjuncts that are about the model alone. *)
Definition binds_model_side
    (good good' : Typing_env.t -> static_env -> env -> Prop)
    (tenv : Typing_env.t) (x_m : variable) (d : named)
    (kind_m : flambda_kind) : Prop :=
  Typing_env.mem None tenv (Name_var x_m) = false
  /\ typing_env_well_formed tenv = true
  /\ typing_env_fits tenv
  /\ good_valid good
  /\ good_kept_by_binding good good' tenv x_m kind_m d.

(* [binds_premises] is the two sides, and no more. *)
Definition binds_premises_split_statement : Prop :=
  forall (R : readings) (X : expr_readings)
    (var_of : SimplifyPort.decl.Variable_.t -> variable)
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
   relation of the environment holds an immediate. *)
Definition valid_with_tags : Typing_env.t -> static_env -> env -> Prop :=
  fun (tenv : Typing_env.t) (statics : static_env) (valuation : env) =>
    statics_valid statics /\ tags_of_blocks valuation tenv.

(* With that property before and after the [Let], the two premises on
   the property hold, whatever the environment, the variable, the kind
   and the defining expression are. *)
Definition property_side_holds_statement : Prop :=
  good_valid valid_with_tags
  /\ forall (tenv : Typing_env.t) (x_m : variable) (kind_m : flambda_kind)
       (d : named),
       good_kept_by_binding valid_with_tags valid_with_tags tenv x_m kind_m
         d.

(* ======================================================================== *)
(* 3. The side of an argument                                               *)
(* ======================================================================== *)

(* What the theorems for the [Let] ask, on the model's side, of an
   argument and of its type, which is of the kind [kind_m]. *)
Definition argument_side (tenv : Typing_env.t) (arg : simple)
    (ty : flambda_type) (kind_m : flambda_kind) : Prop :=
  Typing_env.mem_simple (Some Name_mode.normal) tenv arg = true
  /\ argument_typed tenv arg ty
  /\ FlambdaProversSpec.well_formed_input tenv ty
  /\ FlambdaTypeGrammar.kind ty = kind_m.

(* A constant has that side under every environment whose types are
   well formed, with the type of that one constant ([this_const], the
   alias type of the constant) and at the kind of the constant. *)
Definition constant_side_statement : Prop :=
  forall (tenv : Typing_env.t) (c : const),
    types_well_formed tenv ->
    argument_side tenv (Const c) (this_const c) (kind_of_const c).

(* ======================================================================== *)
(* 4. The first instance: the environment that knows nothing                *)
(* ======================================================================== *)

(* The static environment of a unit that imports nothing. *)
Definition no_statics : static_env := imports_statics [].

(* [i] and [j] are the numbers of the two tagged immediates and [c]
   is any constant; [x_m] is the variable of the result, [d] the
   defining expression and [kind_m] its kind. *)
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

(* The variable of the environment, and the variable of the result. *)
Definition known_variable : variable := 1%positive.
Definition result_variable : variable := 2%positive.

(* The environment in which the one variable is defined, of the kind
   of values and at the normal name mode. *)
Definition one_variable_env : Typing_env.t :=
  Typing_env.add_variable_definition Typing_env.create known_variable Value
    Name_mode.normal.

(* [j] is the number of the tagged immediate and [c] is any constant;
   [v] is a value of the kind of values, which the machine has for the
   variable of the environment at the start. *)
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
