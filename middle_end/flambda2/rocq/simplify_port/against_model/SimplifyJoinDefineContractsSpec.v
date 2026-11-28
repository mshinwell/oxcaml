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

(* THE CONTRACTS OF THE DEFINITION OF THE PARAMETERS: the claims about
   the compiler that the theorem about [DE.define_parameters]
   (SimplifyJoinDefineSpec.v) takes, beside the group [parameters] of
   SimplifyJoinContractsSpec.v and the group [definitions] of
   SimplifyBindingSpec.v. THREE NEW GROUPS: [denv_texts], [folds],
   [parameter_variables]. They change no other group.

   A CONTRACT IS ASSUMED, NOT PROVED. Each field has one line of what
   it says and one line of evidence that begins ASSUMED. The lines of
   the OCaml original are under middle_end/flambda2/ of the tree of
   this commit (stdlib/ is at its root); the lines of the Rocq text of
   Simplify, under its folder.

   THE TEXT. As in SimplifyExprContractsSpec.v: a declared function of
   an environment RUNS AS ITS TEXT through the reading [de_text]
   ([runs_as_text] of that file); what the function does is then proved
   from the text. WHAT WAS CHECKED: the Rocq text of the function of
   [denv_texts], and of [define_variable0] that it calls, was read
   beside its OCaml original, line for line, for this file: they do the
   same. NOT CHECKED: the other functions that those texts call, which
   are declared names with contracts of their own; that the reading
   [de_text] is the compiler's value field for field.

   NO FIELD IS A GENERAL CLAIM THAT A FUNCTION RETURNS. A field that
   says that a declared function runs as its text says that it ends as
   the text ends: so it returns where the text returns, and no more.
   LIMITS: those of SimplifyContractsSpec.v.

   This file follows no file of the compiler: the lines that it names
   as read are named, and none is taken. *)

From Stdlib Require Import ZArith List.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.env.Downwards_env.
From SimplifyPort.decl Require Bound_parameter Bound_parameters
  Downwards_env List.
From SimplifyPortAgainstModel Require Export SimplifyExprContractsSpec
  SimplifyJoinReadingsSpec.
Import ListNotations.

(* ======================================================================== *)
(* 1. A function of the downwards environment, as its text                  *)
(* ======================================================================== *)

Record denv_texts (X : expr_readings) : Prop := {
  (* [DE.define_parameters] runs as its text. *)
  (* ASSUMED. Text: env/Downwards_env.v 1019 to 1029, and 439 to 487
     for [define_variable0], which it calls; the original:
     simplify/env/downwards_env.ml 479 to 486 and 196 to 232.
     MAY FAIL IF the reading of the declared type as the text's record
     is not the compiler's value field for field, or if the text no
     longer follows the original (the Git blob in its head).
     Tested, outside the tree: the compiler's function and the OCaml
     that Rocq extracts from the text answer the same environment,
     word for word. A first run: 224 inputs (8 lists of parameters,
     both values of [extra]), on environments that were few distinct
     values. A second run: 132 inputs, on 11 environments that are
     each another value (6 lists of parameters, both values of
     [extra]); in 5 of them neither returns. One state of OCaml; the
     extraction is trusted. *)
  text_de_define_parameters :
    forall (extra : bool) (denv : SimplifyPort.decl.Downwards_env.t)
      (params : SimplifyPort.decl.Bound_parameters.t),
      runs_as_text
        (SimplifyPort.decl.Downwards_env.define_parameters extra denv params)
        (de_text X)
        (SimplifyPort.env.Downwards_env.define_parameters extra
           (de_text X denv) params)
}.

(* ======================================================================== *)
(* 2. The fold of a list                                                    *)
(* ======================================================================== *)

Record folds : Prop := {
  (* [List.fold_left]: what holds of the start and is kept by each
     call, from the first element on, holds of what is returned. [inv]
     is of the elements gone through and of the value reached. *)
  (* ASSUMED. Read: stdlib/list.ml 126 to 129. Tested, outside the
     tree: on 15 folds (5 lists of up to 100 elements, 3 functions) it
     answers what a fold from the first element on answers, and calls
     the function on the elements in their order; a function that
     raises at its third call stops it there. Not with every fuel and
     from every state. *)
  fold_left_inv :
    forall (Acc A : Type) (f : Acc -> A -> M Acc) (acc : Acc) (l : list A)
      (inv : list A -> Acc -> Prop),
      inv [] acc ->
      (forall (pre rest : list A) (a : A) (acc' : Acc),
         l = pre ++ a :: rest ->
         inv pre acc' ->
         if_returns (f acc' a) (inv (pre ++ [a]))) ->
      if_returns (SimplifyPort.decl.List.fold_left f acc l) (inv l)
}.

(* ======================================================================== *)
(* 3. The variable of a parameter                                           *)
(* ======================================================================== *)

Record parameter_variables (J : join_readings) : Prop := {
  (* [Bound_parameter.var_and_uid] returns the variable of the
     parameter, with its debugging identifier, which is not read. *)
  (* ASSUMED. Read: bound_identifiers/bound_parameter.ml 19 to 23 and
     73 (the two fields of the record). Tested, outside the tree: on
     120 parameters of 6 kinds, the first part is the variable that
     the parameter was made of. *)
  param_var_and_uid :
    forall p : SimplifyPort.decl.Bound_parameter.t,
      if_returns (SimplifyPort.decl.Bound_parameter.var_and_uid p)
        (fun var_and_uid => fst var_and_uid = fst (param_parts J p))
}.
