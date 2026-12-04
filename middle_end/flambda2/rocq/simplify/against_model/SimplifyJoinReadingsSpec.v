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

(* The readings of the parameters of a continuation, for the theorems about
   the functions of Simplify that make the environment of a handler
   (Join_points.v). README.md explains the terms reading, contract, model and
   Rocq text of Simplify. The file adds to the readings of
   SimplifyExprReadingsSpec.v and changes none of them.

   The Rocq text of Simplify leaves the types of the compiler's variables,
   names and bound parameters abstract. The record [join_readings] gives
   their readings: the model's variable for a variable, the model's name for
   a name, the list of the parameters of a continuation, and the variable and
   the kind with a subkind of a parameter. Each field is a function: a value
   has one reading at most.

   The file then defines [kind_of], the model's kind for a kind of the
   compiler, and [params_read], which relates the parameters of a
   continuation to the model's variables, kinds and subkinds.

   This file follows no file of the compiler. *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2 Require FlambdaModel FlambdaKindModel.
From OxCamlFlambda2Types Require FlambdaTypeGrammar.
From Simplify Require Import Port_monad Kit_laws.
From Simplify.decl Require Bound_parameter Bound_parameters Flambda_kind
  Name Variable_.
From SimplifyAgainstModel Require Export SimplifyExprReadingsSpec.
Import ListNotations.

(* ======================================================================== *)
(* 1. What is given                                                         *)
(* ======================================================================== *)

Record join_readings : Type := {
  (* The model's variable for a variable. If two variables have the same
     reading, a parameter's reading may be a variable that the environment
     already binds. *)
  var_of : Simplify.decl.Variable_.t -> FlambdaModel.variable;
  (* The model's name for a name, if it has one. The claims about
     [T.Typing_env.add_equation] are about names with a reading
     ([equation_asked], SimplifyTypingEnvContractsSpec.v). *)
  name_of : Simplify.decl.Name.t -> option FlambdaTypeGrammar.name;
  (* The parameters of a continuation, in their order. If
     [Bound_parameters.to_list] returns, [params_to_list]
     (SimplifyJoinContractsSpec.v) requires its result to equal this list. *)
  params_of :
    Simplify.decl.Bound_parameters.t ->
    list Simplify.decl.Bound_parameter.t;
  (* The variable of a parameter and its kind with a subkind. If they return,
     [Bound_parameter.name] gives a name whose reading names that variable and
     [Bound_parameter.kind] gives that kind ([param_name], [param_kind]). *)
  param_parts :
    Simplify.decl.Bound_parameter.t ->
    Simplify.decl.Variable_.t
    * Simplify.decl.Flambda_kind.With_subkind.t
}.

(* ======================================================================== *)
(* 2. What is defined                                                       *)
(* ======================================================================== *)

(* The model's kind for a kind of naked numbers of the compiler. *)
Definition number_kind_of
    (k : Simplify.decl.Flambda_kind.Naked_number_kind.t)
    : FlambdaKindModel.naked_number_kind :=
  match k with
  | Simplify.decl.Flambda_kind.Naked_number_kind.Naked_immediate =>
    FlambdaKindModel.Kind_naked_immediate
  | Simplify.decl.Flambda_kind.Naked_number_kind.Naked_float32 =>
    FlambdaKindModel.Kind_naked_float32
  | Simplify.decl.Flambda_kind.Naked_number_kind.Naked_float =>
    FlambdaKindModel.Kind_naked_float
  | Simplify.decl.Flambda_kind.Naked_number_kind.Naked_int8 =>
    FlambdaKindModel.Kind_naked_int8
  | Simplify.decl.Flambda_kind.Naked_number_kind.Naked_int16 =>
    FlambdaKindModel.Kind_naked_int16
  | Simplify.decl.Flambda_kind.Naked_number_kind.Naked_int32 =>
    FlambdaKindModel.Kind_naked_int32
  | Simplify.decl.Flambda_kind.Naked_number_kind.Naked_int64 =>
    FlambdaKindModel.Kind_naked_int64
  | Simplify.decl.Flambda_kind.Naked_number_kind.Naked_nativeint =>
    FlambdaKindModel.Kind_naked_nativeint
  | Simplify.decl.Flambda_kind.Naked_number_kind.Naked_vec128 =>
    FlambdaKindModel.Kind_naked_vec128
  | Simplify.decl.Flambda_kind.Naked_number_kind.Naked_vec256 =>
    FlambdaKindModel.Kind_naked_vec256
  | Simplify.decl.Flambda_kind.Naked_number_kind.Naked_vec512 =>
    FlambdaKindModel.Kind_naked_vec512
  | Simplify.decl.Flambda_kind.Naked_number_kind.Naked_mask =>
    FlambdaKindModel.Kind_naked_mask
  end.

(* The model's kind for a kind of the compiler, constructor for
   constructor. *)
Definition kind_of (k : Simplify.decl.Flambda_kind.t)
    : FlambdaKindModel.flambda_kind :=
  match k with
  | Simplify.decl.Flambda_kind.Value => FlambdaKindModel.Value
  | Simplify.decl.Flambda_kind.Naked_number nk =>
    FlambdaKindModel.Naked_number (number_kind_of nk)
  | Simplify.decl.Flambda_kind.Region => FlambdaKindModel.Region
  | Simplify.decl.Flambda_kind.Rec_info => FlambdaKindModel.Rec_info
  end.

(* The model's variable for a parameter. *)
Definition param_var (J : join_readings)
    (p : Simplify.decl.Bound_parameter.t) : FlambdaModel.variable :=
  var_of J (fst (param_parts J p)).

(* In the order of [params_of J params'], [params] lists the variables that
   [param_var J] gives, and [kinds] the pairs of a kind and a subkind that
   [subkind_of X] gives (SimplifyExprReadingsSpec.v) for those parameters. *)
Definition params_read (X : expr_readings) (J : join_readings)
    (params' : Simplify.decl.Bound_parameters.t)
    (params : list FlambdaModel.variable)
    (kinds : list (FlambdaKindModel.flambda_kind
                   * FlambdaKindModel.param_subkind)) : Prop :=
  params = map (param_var J) (params_of J params')
  /\ Forall2
       (fun p k => subkind_of X (snd (param_parts J p)) = Some k)
       (params_of J params') kinds.
