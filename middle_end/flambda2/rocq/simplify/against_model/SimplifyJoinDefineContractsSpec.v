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

(* This file declares three groups of contracts that the theorem about
   [DE.define_parameters] assumes; its statement is
   [define_parameters_statement] of SimplifyJoinDefineSpec.v. The theorem
   also assumes the groups [parameters] of SimplifyJoinContractsSpec.v and
   [definitions] of SimplifyBindingSpec.v. README.md explains the terms
   contract, declared function, reading, Rocq text of Simplify,
   [if_returns] and claim of text.

   - [denv_texts]: [DE.define_parameters] runs as its Rocq text, through
     the reading [de_text] of downwards environments as the records of the
     text ([runs_as_text], SimplifyExprContractsSpec.v). What the function
     does is then proved from the text.
   - [folds]: if an invariant holds at the start and each step keeps it,
     it holds of any value that [List.fold_left] returns.
   - [parameter_variables]: if [Bound_parameter.var_and_uid] returns a
     pair, its first component is the variable of the parameter.

   The fields are unproved claims about declared functions of the
   compiler. Each cites the lines of the OCaml source that were read, under
   middle_end/flambda2/ at this commit or in stdlib/ at the root of the
   tree; [denv_texts] also cites the lines of the Rocq text of Simplify,
   under its folder. The file does not follow a compiler source file and
   takes no line from one. *)

From Stdlib Require Import ZArith List.
From Simplify Require Import Port_monad Kit_laws.
Require Simplify.env.Downwards_env.
From Simplify.decl Require Bound_parameter Bound_parameters
  Downwards_env List.
From SimplifyAgainstModel Require Export SimplifyExprContractsSpec
  SimplifyJoinReadingsSpec.
Import ListNotations.

(* ======================================================================== *)
(* 1. A function of the downwards environment, as its text                  *)
(* ======================================================================== *)

Record denv_texts (X : expr_readings) : Prop := {
  (* [DE.define_parameters] runs as its text, through the reading
     [de_text X] of downwards environments. Read, line for line: the text
     env/Downwards_env.v 1019 to 1029, and 439 to 487 for
     [define_variable0], which it calls, beside the original
     simplify/env/downwards_env.ml 479 to 486 and 196 to 232. *)
  text_de_define_parameters :
    forall (extra : bool) (denv : Simplify.decl.Downwards_env.t)
      (params : Simplify.decl.Bound_parameters.t),
      runs_as_text
        (Simplify.decl.Downwards_env.define_parameters extra denv params)
        (de_text X)
        (Simplify.env.Downwards_env.define_parameters extra
           (de_text X denv) params)
}.

(* ======================================================================== *)
(* 2. The fold of a list                                                    *)
(* ======================================================================== *)

Record folds : Prop := {
  (* [inv] is an invariant of the elements gone through and of the value
     reached. If it holds at the start and each call of [f] keeps it, it
     holds of what [List.fold_left] returns. Read: stdlib/list.ml 126 to
     129. *)
  fold_left_inv :
    forall (Acc A : Type) (f : Acc -> A -> M Acc) (acc : Acc) (l : list A)
      (inv : list A -> Acc -> Prop),
      inv [] acc ->
      (forall (pre rest : list A) (a : A) (acc' : Acc),
         l = pre ++ a :: rest ->
         inv pre acc' ->
         if_returns (f acc' a) (inv (pre ++ [a]))) ->
      if_returns (Simplify.decl.List.fold_left f acc l) (inv l)
}.

(* ======================================================================== *)
(* 3. The variable of a parameter                                           *)
(* ======================================================================== *)

Record parameter_variables (J : join_readings) : Prop := {
  (* The variable in the pair that [Bound_parameter.var_and_uid p] returns
     is the one that [param_parts J] gives [p]. Read:
     bound_identifiers/bound_parameter.ml 19 to 23 and 73 (the record, and
     the two of its fields that the function returns). *)
  param_var_and_uid :
    forall p : Simplify.decl.Bound_parameter.t,
      if_returns (Simplify.decl.Bound_parameter.var_and_uid p)
        (fun var_and_uid => fst var_and_uid = fst (param_parts J p))
}.
