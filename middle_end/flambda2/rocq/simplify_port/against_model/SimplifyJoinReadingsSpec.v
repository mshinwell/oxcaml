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

(* THE READINGS OF THE PARAMETERS OF A CONTINUATION, for the theorems
   about the functions of Simplify that make the environment of a
   handler (Join_points.v). They continue SimplifyExprReadingsSpec.v
   and change nothing of it.

   1. THE RECORD [join_readings] holds what Rocq cannot define: the
      variables, the names and the parameters of the compiler are
      declared names without a text.
   2. DEFINED: the reading of a kind of the compiler, whose type Rocq
      has with its constructors ([kind_of]); and of the parameters of
      a continuation as the model's variables, kinds and subkinds
      ([params_read]).

   A field that reads nothing. Each field is a FUNCTION: it reads a
   value as one thing at most. Each field says below what follows if
   it reads too little.

   This file follows no file of the compiler. *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2 Require FlambdaModel FlambdaKindModel.
From OxCamlFlambda2Types Require FlambdaTypeGrammar.
From SimplifyPort Require Import Port_monad Kit_laws.
From SimplifyPort.decl Require Bound_parameter Bound_parameters Flambda_kind
  Name Variable_.
From SimplifyPortAgainstModel Require Export SimplifyExprReadingsSpec.
Import ListNotations.

(* ======================================================================== *)
(* 1. What is given                                                         *)
(* ======================================================================== *)

Record join_readings : Type := {
  (* A variable of the compiler, as the model's. If two variables read
     as one, a parameter may read as a variable that the environment
     has already. *)
  var_of : SimplifyPort.decl.Variable_.t -> FlambdaModel.variable;
  (* A name of the compiler, as the model's, if it reads. If none
     reads, the claims about [T.Typing_env.add_equation] say nothing. *)
  name_of : SimplifyPort.decl.Name.t -> option FlambdaTypeGrammar.name;
  (* The parameters of a continuation, in their order. If the list is
     wrong, the claim of [Bound_parameters.to_list] is false. *)
  params_of :
    SimplifyPort.decl.Bound_parameters.t ->
    list SimplifyPort.decl.Bound_parameter.t;
  (* The variable of a parameter and its kind with a subkind. If they
     are wrong, the claims of the getters of [Bound_parameter] are
     false. Its debugging identifier is not read. *)
  param_parts :
    SimplifyPort.decl.Bound_parameter.t ->
    SimplifyPort.decl.Variable_.t
    * SimplifyPort.decl.Flambda_kind.With_subkind.t
}.

(* ======================================================================== *)
(* 2. What is defined                                                       *)
(* ======================================================================== *)

(* A kind of naked numbers of the compiler, as the model's. *)
Definition number_kind_of
    (k : SimplifyPort.decl.Flambda_kind.Naked_number_kind.t)
    : FlambdaKindModel.naked_number_kind :=
  match k with
  | SimplifyPort.decl.Flambda_kind.Naked_number_kind.Naked_immediate =>
    FlambdaKindModel.Kind_naked_immediate
  | SimplifyPort.decl.Flambda_kind.Naked_number_kind.Naked_float32 =>
    FlambdaKindModel.Kind_naked_float32
  | SimplifyPort.decl.Flambda_kind.Naked_number_kind.Naked_float =>
    FlambdaKindModel.Kind_naked_float
  | SimplifyPort.decl.Flambda_kind.Naked_number_kind.Naked_int8 =>
    FlambdaKindModel.Kind_naked_int8
  | SimplifyPort.decl.Flambda_kind.Naked_number_kind.Naked_int16 =>
    FlambdaKindModel.Kind_naked_int16
  | SimplifyPort.decl.Flambda_kind.Naked_number_kind.Naked_int32 =>
    FlambdaKindModel.Kind_naked_int32
  | SimplifyPort.decl.Flambda_kind.Naked_number_kind.Naked_int64 =>
    FlambdaKindModel.Kind_naked_int64
  | SimplifyPort.decl.Flambda_kind.Naked_number_kind.Naked_nativeint =>
    FlambdaKindModel.Kind_naked_nativeint
  | SimplifyPort.decl.Flambda_kind.Naked_number_kind.Naked_vec128 =>
    FlambdaKindModel.Kind_naked_vec128
  | SimplifyPort.decl.Flambda_kind.Naked_number_kind.Naked_vec256 =>
    FlambdaKindModel.Kind_naked_vec256
  | SimplifyPort.decl.Flambda_kind.Naked_number_kind.Naked_vec512 =>
    FlambdaKindModel.Kind_naked_vec512
  | SimplifyPort.decl.Flambda_kind.Naked_number_kind.Naked_mask =>
    FlambdaKindModel.Kind_naked_mask
  end.

(* A kind of the compiler, as the model's: constructor for
   constructor. *)
Definition kind_of (k : SimplifyPort.decl.Flambda_kind.t)
    : FlambdaKindModel.flambda_kind :=
  match k with
  | SimplifyPort.decl.Flambda_kind.Value => FlambdaKindModel.Value
  | SimplifyPort.decl.Flambda_kind.Naked_number nk =>
    FlambdaKindModel.Naked_number (number_kind_of nk)
  | SimplifyPort.decl.Flambda_kind.Region => FlambdaKindModel.Region
  | SimplifyPort.decl.Flambda_kind.Rec_info => FlambdaKindModel.Rec_info
  end.

(* The variable of a parameter, as the model's. *)
Definition param_var (J : join_readings)
    (p : SimplifyPort.decl.Bound_parameter.t) : FlambdaModel.variable :=
  var_of J (fst (param_parts J p)).

(* THE PARAMETERS OF A CONTINUATION read as the variables [params], in
   their order, and as the kinds and the subkinds [kinds], one for each
   ([subkind_of], SimplifyExprReadingsSpec.v). For a handler of the
   model with the metadata [metadata] they are its parameters where
   [hm_params_kinds metadata = map fst kinds] and
   [hm_params_subkinds metadata = map snd kinds]. *)
Definition params_read (X : expr_readings) (J : join_readings)
    (params' : SimplifyPort.decl.Bound_parameters.t)
    (params : list FlambdaModel.variable)
    (kinds : list (FlambdaKindModel.flambda_kind
                   * FlambdaKindModel.param_subkind)) : Prop :=
  params = map (param_var J) (params_of J params')
  /\ Forall2
       (fun p k => subkind_of X (snd (param_parts J p)) = Some k)
       (params_of J params') kinds.
