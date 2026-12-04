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

(* This file declares the contracts that the theorem about
   [DE.add_parameters_with_unknown_types] (SimplifyJoinUnknownTypesSpec.v)
   assumes, in addition to the groups that the theorems about the definition
   of the parameters of a continuation and about the environment of a use
   assume. It adds two groups, [unknown_types_texts] and [two_lists], and
   changes no other group. README.md explains the terms contract and Rocq
   text of Simplify.

   The fields are unproved claims about the compiler. The field of
   [unknown_types_texts] says that a declared function of the downwards
   environment runs as its Rocq text through [de_text], which gives the
   record of the Rocq text for a declared downwards environment
   ([runs_as_text], SimplifyExprContractsSpec.v): with any fuel and from any
   state, the function followed by [de_text] ends as the text ends. The
   theorem then proves what the function does from its text. The texts of
   that function and of the three functions of Downwards_env.v that it
   calls were read beside their OCaml source, line for line. The fields of
   [two_lists] say that [ListLabels.map2] and [List.fold_left2] return only
   on two lists of one length.

   Each field names the lines that were read. Paths of the OCaml source are
   under middle_end/flambda2/, except stdlib/, which is at the root of the
   tree; paths of the Rocq text are under middle_end/flambda2/rocq/simplify/.
   The file transcribes no file of the compiler. *)

From Stdlib Require Import ZArith List.
From Simplify Require Import Port_monad Kit_laws.
Require Simplify.env.Downwards_env.
From Simplify.decl Require Alloc_mode Bound_parameters Downwards_env
  List ListLabels Name_mode.
From SimplifyAgainstModel Require Export SimplifyExprContractsSpec.
Import ListNotations.

(* ======================================================================== *)
(* 1. A function of the downwards environment                               *)
(* ======================================================================== *)

Record unknown_types_texts (X : expr_readings) : Prop := {
  (* [DE.add_parameters_with_unknown_types] runs as its text through
     [de_text], for any value of its flag and of its two optional arguments.
     Text: env/Downwards_env.v lines 1069 to 1099, which call
     [add_parameters] (lines 1034 to 1060); that calls [add_variable0] (917
     to 926), which calls [define_variable0] (439 to 487). Source:
     simplify/env/downwards_env.ml lines 506 to 524, 488 to 504, 422 to 426
     and 196 to 232. *)
  text_de_add_parameters_with_unknown_types :
    forall (extra : bool)
      (alloc_modes : option (list Simplify.decl.Alloc_mode.For_types.t))
      (name_mode : option Simplify.decl.Name_mode.t)
      (denv : Simplify.decl.Downwards_env.t)
      (params : Simplify.decl.Bound_parameters.t),
      runs_as_text
        (Simplify.decl.Downwards_env.add_parameters_with_unknown_types
           extra alloc_modes name_mode denv params)
        (de_text X)
        (Simplify.env.Downwards_env.add_parameters_with_unknown_types
           extra alloc_modes name_mode (de_text X denv) params)
}.

(* ======================================================================== *)
(* 2. Functions of two lists                                                *)
(* ======================================================================== *)

Record two_lists : Prop := {
  (* [ListLabels.map2] returns only on two lists of one length. Suppose
     that, for the elements [a] and [b] at each place of the two lists, every
     result of [f a b] satisfies [holds a b]. Then each result of [map2] has
     one element at each place, and [holds] relates it to the two elements
     there. Read: stdlib/list.ml lines 136 to 146, which stdlib/listLabels.ml
     includes. *)
  map2_inv :
    forall (A B C : Type) (f : A -> B -> M C) (la : list A) (lb : list B)
      (holds : A -> B -> C -> Prop),
      (forall (a : A) (b : B),
         In (a, b) (combine la lb) -> if_returns (f a b) (holds a b)) ->
      if_returns (Simplify.decl.ListLabels.map2 f la lb)
        (fun lc =>
           Datatypes.length la = Datatypes.length lb
           /\ Forall2 (fun ab c => holds (fst ab) (snd ab) c)
                (combine la lb) lc);
  (* [List.fold_left2] returns only on two lists of one length. [inv] is a
     property of two prefixes of one length and of a value. Suppose that it
     holds of the empty prefixes and [acc]. Suppose also that, whenever it
     holds of two prefixes and a value, every result of [f] on that value and
     the next two elements satisfies it for the longer prefixes. Then it
     holds of the two lists and of every value that [fold_left2] returns.
     Read: stdlib/list.ml lines 164 to 168. *)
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
      if_returns (Simplify.decl.List.fold_left2 f acc la lb)
        (fun acc' =>
           Datatypes.length la = Datatypes.length lb /\ inv la lb acc')
}.
