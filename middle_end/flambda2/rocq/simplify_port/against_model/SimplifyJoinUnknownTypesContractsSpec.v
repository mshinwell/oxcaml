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

(* THE CONTRACTS OF THE PARAMETERS AT THE UNKNOWN TYPES OF THEIR
   SUBKINDS: the claims about the compiler that the theorem about
   [DE.add_parameters_with_unknown_types]
   (SimplifyJoinUnknownTypesSpec.v) takes, beside the groups that the
   theorems of the definition of the parameters and of the environment
   of a use take. TWO NEW GROUPS: [unknown_types_texts], [two_lists].
   They change no other group.

   A CONTRACT IS ASSUMED, NOT PROVED. Each field has one line of what
   it says and one line of evidence that begins ASSUMED. The lines of
   the OCaml original are under middle_end/flambda2/ of the tree of
   this commit (stdlib/ is at its root); the lines of the Rocq text of
   Simplify, under its folder.

   THE TEXT. As in SimplifyExprContractsSpec.v: a declared function of
   an environment RUNS AS ITS TEXT through the reading [de_text]
   ([runs_as_text] of that file); what the function does is then proved
   from the text. WHAT WAS CHECKED: the Rocq text of the function of
   [unknown_types_texts], and of the three functions of that file that
   it calls ([add_parameters], [add_variable0], [define_variable0]),
   was read beside its OCaml original, line for line, for this file:
   they do the same. NOT CHECKED: the other functions that those texts
   call, which are declared names with contracts of their own; that
   the reading [de_text] is the compiler's value field for field.

   NO FIELD IS A GENERAL CLAIM THAT A FUNCTION RETURNS. A field that
   says that a declared function runs as its text says that it ends as
   the text ends: so it returns where the text returns, and no more.
   The two fields of [two_lists] say that their function returns ONLY
   on two lists of one length; they do not say that it returns on
   them. LIMITS: those of SimplifyContractsSpec.v.

   This file follows no file of the compiler: the lines that it names
   as read are named, and none is taken. *)

From Stdlib Require Import ZArith List.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.env.Downwards_env.
From SimplifyPort.decl Require Alloc_mode Bound_parameters Downwards_env
  List ListLabels Name_mode.
From SimplifyPortAgainstModel Require Export SimplifyExprContractsSpec.
Import ListNotations.

(* ======================================================================== *)
(* 1. A function of the downwards environment, as its text                  *)
(* ======================================================================== *)

Record unknown_types_texts (X : expr_readings) : Prop := {
  (* [DE.add_parameters_with_unknown_types] runs as its text, for any
     value of its flag and of its two optional arguments. *)
  (* ASSUMED. Text: env/Downwards_env.v 1069 to 1099, with 1034 to
     1060 ([add_parameters]), 917 to 926 ([add_variable0]) and 439 to
     487 ([define_variable0]), which it calls; the original:
     simplify/env/downwards_env.ml 506 to 524, with 488 to 504, 422 to
     426 and 196 to 232.
     MAY FAIL IF the reading of the declared type as the text's record
     is not the compiler's value field for field, or if the text no
     longer follows the original (the Git blob in its head).
     Tested: by a test outside this tree, test 61, on 27 November
     2026, on inputs built by hand: the compiler's function against
     this text, the same outcome on 600 inputs (what is returned,
     compared as data, or the exception caught on each side, compared
     as strings: on 360 of them an exception is caught on both; the
     state after is not compared); a control (the other value of
     [extra]) differs on 192 of 192. Not a run of Simplify on a
     term. *)
  text_de_add_parameters_with_unknown_types :
    forall (extra : bool)
      (alloc_modes : option (list SimplifyPort.decl.Alloc_mode.For_types.t))
      (name_mode : option SimplifyPort.decl.Name_mode.t)
      (denv : SimplifyPort.decl.Downwards_env.t)
      (params : SimplifyPort.decl.Bound_parameters.t),
      runs_as_text
        (SimplifyPort.decl.Downwards_env.add_parameters_with_unknown_types
           extra alloc_modes name_mode denv params)
        (de_text X)
        (SimplifyPort.env.Downwards_env.add_parameters_with_unknown_types
           extra alloc_modes name_mode (de_text X denv) params)
}.

(* ======================================================================== *)
(* 2. Two lists, gone through together                                      *)
(* ======================================================================== *)

Record two_lists : Prop := {
  (* [ListLabels.map2]: it returns only on two lists of one length,
     and what holds of what each call returns, for the two elements at
     one place, holds of the element returned at that place. *)
  (* ASSUMED. Read: stdlib/list.ml 136 to 146 (stdlib/listLabels.ml
     includes that file). Tested: by a test outside this tree, test
     61, on 27 November 2026, on inputs built by hand: it holds on 36
     pairs of lists (the function returns on the 6 pairs of one
     length and on no pair of two lengths); a control differs on 4 of
     4. Not a run of Simplify on a term. *)
  map2_inv :
    forall (A B C : Type) (f : A -> B -> M C) (la : list A) (lb : list B)
      (holds : A -> B -> C -> Prop),
      (forall (a : A) (b : B),
         In (a, b) (combine la lb) -> if_returns (f a b) (holds a b)) ->
      if_returns (SimplifyPort.decl.ListLabels.map2 f la lb)
        (fun lc =>
           Datatypes.length la = Datatypes.length lb
           /\ Forall2 (fun ab c => holds (fst ab) (snd ab) c)
                (combine la lb) lc);
  (* [List.fold_left2]: it returns only on two lists of one length,
     and what holds of the start and is kept by each call, from the
     first elements on, holds of what is returned. [inv] is of the
     elements gone through (two prefixes of one length) and of the
     value reached. *)
  (* ASSUMED. Read: stdlib/list.ml 164 to 168. Tested: by a test
     outside this tree, test 61, on 27 November 2026, on inputs built
     by hand: it holds on 36 pairs of lists; a control differs on 4
     of 4. Not a run of Simplify on a term. *)
  fold_left2_inv :
    forall (Acc A B : Type) (f : Acc -> A -> B -> M Acc) (acc : Acc)
      (la : list A) (lb : list B) (inv : list A -> list B -> Acc -> Prop),
      inv [] [] acc ->
      (forall (pa ra : list A) (pb rb : list B) (a : A) (b : B)
         (acc' : Acc),
         la = pa ++ a :: ra ->
         lb = pb ++ b :: rb ->
         Datatypes.length pa = Datatypes.length pb ->
         inv pa pb acc' ->
         if_returns (f acc' a b) (inv (pa ++ [a]) (pb ++ [b]))) ->
      if_returns (SimplifyPort.decl.List.fold_left2 f acc la lb)
        (fun acc' =>
           Datatypes.length la = Datatypes.length lb /\ inv la lb acc')
}.
