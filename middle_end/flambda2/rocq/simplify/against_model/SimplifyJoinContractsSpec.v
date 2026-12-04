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

(* This file declares the group of contracts [parameters], about the
   parameters of a continuation. Some theorems about the functions of
   Join_points.v assume it, alongside contracts from other files. Its
   fields use the readings [J] of SimplifyJoinReadingsSpec.v. These give
   the list of the parameters of a continuation, and the variable and the
   kind with a subkind of each parameter. README.md explains the terms
   contract, declared function, reading and [if_returns].

   The five fields are unproved claims about declared functions of the
   compiler. Each constrains what a call returns, if it returns.

   Each field cites the lines of the OCaml source that were read, in files
   under middle_end/flambda2/ at this commit. The file does not follow a
   compiler source file and takes no line from one. *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2 Require FlambdaModel FlambdaKindModel.
From OxCamlFlambda2Types Require FlambdaTypeGrammar.
From Simplify Require Import Port_monad Kit_laws.
From Simplify.decl Require Bound_parameter Bound_parameters
  Flambda2_types Flambda_kind Name.
From SimplifyAgainstModel Require Export SimplifyContractsSpec
  SimplifyJoinReadingsSpec.
Import ListNotations.

Record parameters (R : readings) (X : expr_readings) (J : join_readings)
    : Prop := {
  (* [Bound_parameters.to_list params'] returns [params_of J params'].
     Read: bound_identifiers/bound_parameters.ml 19 and 45 (the
     type is the list, and the function returns it). *)
  params_to_list :
    forall params' : Simplify.decl.Bound_parameters.t,
      if_returns (Simplify.decl.Bound_parameters.to_list params')
        (fun l => l = params_of J params');
  (* [Bound_parameter.name] returns a name whose reading is the variable
     [param_var J p] of the parameter. Read:
     bound_identifiers/bound_parameter.ml 19 to 23, 71 and 75 (the name of
     the variable of the record). *)
  param_name :
    forall p : Simplify.decl.Bound_parameter.t,
      if_returns (Simplify.decl.Bound_parameter.name p)
        (fun nm =>
           name_of J nm
           = Some (FlambdaTypeGrammar.Name_var (param_var J p)));
  (* [Bound_parameter.kind] returns the kind with a subkind that
     [param_parts J] gives the parameter. Read:
     bound_identifiers/bound_parameter.ml 79 (the field of the record). *)
  param_kind :
    forall p : Simplify.decl.Bound_parameter.t,
      if_returns (Simplify.decl.Bound_parameter.kind p)
        (fun ks => ks = snd (param_parts J p));
  (* If a kind with a subkind has the reading [(k, sk)] by [subkind_of],
     [K.With_subkind.kind] returns a kind whose reading by [kind_of] is
     [k]. Read: kinds/flambda_kind.ml 904 (the field of the record). *)
  subkind_kind :
    forall (ks : K.With_subkind.t) (k : FlambdaKindModel.flambda_kind)
      (sk : FlambdaKindModel.param_subkind),
      subkind_of X ks = Some (k, sk) ->
      if_returns (K.With_subkind.kind ks) (fun k' => kind_of k' = k);
  (* [T.bottom k'] returns a type whose reading is the model's bottom type
     of the kind [kind_of k']. Read: types/grammar/more_type_creators.ml 44
     to 60 (the bottom type of each kind); in the model, [bottom] in
     rocq/types/grammar/FlambdaTypeGrammar.v. The converter of the tests
     maps the compiler's [Bottom] constructor to the model's [Bottom]
     (tests/semantics/types/type_converter.ml 478 to 480). *)
  bottom_reads :
    forall k' : K.t,
      if_returns (T.bottom k')
        (fun ty => type_reads R ty (FlambdaTypeGrammar.bottom (kind_of k')))
}.
