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

(* THE CONTRACTS OF THE PARAMETERS OF A CONTINUATION: the claims about
   the compiler that the theorems about the functions of Join_points.v
   take, beside the groups of SimplifyContractsSpec.v,
   SimplifyExprContractsSpec.v and SimplifyTypingEnvContractsSpec.v,
   under the readings of SimplifyJoinReadingsSpec.v. ONE NEW GROUP,
   [parameters]. It changes no other group.

   A CONTRACT IS ASSUMED, NOT PROVED. Each field has one line of what
   it says and one line of evidence that begins ASSUMED: READ (lines of
   the OCaml original) or NONE. Evidence is not a proof. A file without
   a folder before it is under middle_end/flambda2/ of the tree of this
   commit.

   NO FIELD SAYS THAT A FUNCTION RETURNS. LIMITS: those of
   SimplifyContractsSpec.v.

   This file follows no file of the compiler: the lines that it names
   as read are named, and none is taken. *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2 Require FlambdaModel FlambdaKindModel.
From OxCamlFlambda2Types Require FlambdaTypeGrammar.
From SimplifyPort Require Import Port_monad Kit_laws.
From SimplifyPort.decl Require Bound_parameter Bound_parameters
  Flambda2_types Flambda_kind Name.
From SimplifyPortAgainstModel Require Export SimplifyContractsSpec
  SimplifyJoinReadingsSpec.
Import ListNotations.

Record parameters (R : readings) (X : expr_readings) (J : join_readings)
    : Prop := {
  (* [Bound_parameters.to_list] returns the parameters. *)
  (* ASSUMED. Read: bound_identifiers/bound_parameters.ml 19 and 45
     (the type is the list, and the function returns it). Tested,
     outside the tree: on 400 lists of 0 to 6 parameters, read as the
     list that the parameters were made of. *)
  params_to_list :
    forall params' : SimplifyPort.decl.Bound_parameters.t,
      if_returns (SimplifyPort.decl.Bound_parameters.to_list params')
        (fun l => l = params_of J params');
  (* [Bound_parameter.name] returns a name that reads as the variable
     of the parameter. *)
  (* ASSUMED. Read: bound_identifiers/bound_parameter.ml 19 to 23, 71
     and 75 (the name of the variable of the record). Tested, outside
     the tree: on 1197 parameters, the name read by the converter of
     the tests, which Rocq does not have. *)
  param_name :
    forall p : SimplifyPort.decl.Bound_parameter.t,
      if_returns (SimplifyPort.decl.Bound_parameter.name p)
        (fun nm =>
           name_of J nm
           = Some (FlambdaTypeGrammar.Name_var (param_var J p)));
  (* [Bound_parameter.kind] returns the kind with a subkind of the
     parameter. *)
  (* ASSUMED. Read: bound_identifiers/bound_parameter.ml 79 (the field
     of the record). Tested, outside the tree: on 1197 parameters, of
     24 kinds with a subkind. *)
  param_kind :
    forall p : SimplifyPort.decl.Bound_parameter.t,
      if_returns (SimplifyPort.decl.Bound_parameter.kind p)
        (fun ks => ks = snd (param_parts J p));
  (* [K.With_subkind.kind] of a kind with a subkind that reads returns
     a kind that reads as the kind of the reading. *)
  (* ASSUMED. Read: kinds/flambda_kind.ml 904 (the field of the
     record). NONE for the reading: that [subkind_of] reads the kind
     from that field. A test cannot tell: the reading of a test takes
     the kind from this function. *)
  subkind_kind :
    forall (ks : K.With_subkind.t) (k : FlambdaKindModel.flambda_kind)
      (sk : FlambdaKindModel.param_subkind),
      subkind_of X ks = Some (k, sk) ->
      if_returns (K.With_subkind.kind ks) (fun k' => kind_of k' = k);
  (* [T.bottom] returns a type that reads as the model's bottom type
     of the kind. *)
  (* ASSUMED. Read: types/grammar/more_type_creators.ml 44 to 60 (the
     bottom type of each kind); the model: rocq/types/grammar/
     FlambdaTypeGrammar.v, [bottom]. The reading: the converter of the
     tests reads [Bottom] in a type as the model's
     (tests/semantics/types/type_converter.ml 478 to 480), which Rocq
     does not have. Tested, outside the tree: at the 15 kinds, with
     that converter. *)
  bottom_reads :
    forall k' : K.t,
      if_returns (T.bottom k')
        (fun ty => type_reads R ty (FlambdaTypeGrammar.bottom (kind_of k')))
}.
