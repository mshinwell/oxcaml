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

(* CR mshinwell: fold_right_text transcribes stdlib/list.ml (131-134,
   the library's fold_right; Git blob
   f99dc3f8e3b8374c6376efb1ca2031565b1d1a06), a file under the
   library's licence (LGPL-2.1 with the special exception on linking,
   the file LICENSE at the root of this repository). The remainder is
   written for these proofs: the reading, the contracts and the
   comments. The head above is the MIT head of this folder. For this
   mixed file, which notice should it carry: the donor's head, this
   one, or both with separately scoped notices? *)


(* THE READINGS AND THE CONTRACTS OF THE SIMPLES OF A TERM: what the two
   theorems of SimplifySimpleSpec.v about [simplify_simple] and
   [simplify_simples] of Simplify take beyond SimplifyReadingsSpec.v,
   SimplifyContractsSpec.v and SimplifyAccumulatorContractsSpec.v,
   which they do not change.

   1. DEFINED: the reading of a name mode of the compiler as the
      model's, constructor for constructor, and the text of the
      library's [List.fold_right].
   2. THE GROUP [simples]: four claims about declared names of the
      compiler. Each field has one line of what it says and one line
      of evidence that begins ASSUMED. A CONTRACT IS ASSUMED, NOT
      PROVED; evidence is not a proof. The lines are of files under
      middle_end/flambda2/ of the tree of this commit; stdlib/ is at
      its root.

   This file follows no file of the compiler, with ONE EXCEPTION: the
   four lines of the library's [fold_right] (stdlib/list.ml 131 to
   134), which [fold_right_text] transcribes in the monad (the CR
   above). The other lines that it names as read are named, and none
   of them is taken. A claim of the group says that the declared
   [List.fold_right] runs as that text. *)

From Stdlib Require Import List.
From OxCamlFlambda2 Require FlambdaModel.
From OxCamlFlambda2Types Require FlambdaTypeGrammar FlambdaBindingTime
  FlambdaTypingEnv.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Simplify_simple.
From SimplifyPort.decl Require Coercion Downwards_acc Flambda2_types
  List Name_mode Simple.
From SimplifyPortAgainstModel Require Export
  SimplifyAccumulatorContractsSpec.
Import ListNotations.

(* ======================================================================== *)
(* 1. What is defined                                                       *)
(* ======================================================================== *)

(* A name mode of the compiler as the model's. *)
Definition name_mode_of (mode : SimplifyPort.decl.Name_mode.t)
    : FlambdaBindingTime.Name_mode.t :=
  match mode with
  | SimplifyPort.decl.Name_mode.Normal => FlambdaBindingTime.Name_mode.Normal
  | SimplifyPort.decl.Name_mode.Phantom =>
    FlambdaBindingTime.Name_mode.Phantom
  | SimplifyPort.decl.Name_mode.In_types =>
    FlambdaBindingTime.Name_mode.In_types
  end.

(* The text of [List.fold_right] (stdlib/list.ml 131 to 134,
   TRANSCRIBED: the CR at the head of this file), in the monad: the call
   on the rest of the list first, then the function on the first
   element and what that call returned. *)
Fixpoint fold_right_text {A Acc : Type} (f : A -> Acc -> M Acc)
    (l : list A) (accu : Acc) {struct l} : M Acc :=
  match l with
  | [] => ret accu
  | a :: l => bind (fold_right_text f l accu) (fun r => f a r)
  end.

(* ======================================================================== *)
(* 2. The group                                                             *)
(* ======================================================================== *)

Record simples (R : readings) : Prop := {
  (* [TE.type_simple_in_term_exn], asked at a name mode of a typing
     environment and a simple that read: where it returns a type and a
     simple, the model's function answers, at that mode, a type and a
     canonical element that they read as. Nothing is asked where it
     raises. It takes for granted that the reading keeps two different
     variables apart, and two different symbols ([simple_of] is a
     function and nothing more). On an environment that is bottom, the
     INNER LOOKUP of the type of the name answers in both the bottom
     type of its kind (types/env/typing_env.ml 472; the model's
     FlambdaTypingEnv.v 598 to 599), but of a symbol that has no
     equation both answer the type of a symbol (typing_env.ml 420 to
     424; FlambdaTypingEnv.v 589 to 593); of either only the kind is
     read. The function as a whole answers in both the alias type of
     the canonical element at that kind (types/env/typing_env.ml 990;
     the model's FlambdaTypingEnv.v 902), not in general the bottom
     type.
     NOT FOR A NAME THAT THE MODEL'S ENVIRONMENT HAS NOT (the premise
     [mem_simple None]). The model has one compilation unit (the head
     of FlambdaTypingEnv.v). Of a symbol of another unit, with no
     equation in the environment, the compiler answers its alias type
     and the symbol (types/env/typing_env.ml 430 to 468; its [mem]
     holds of every symbol of another unit, 548 to 550), and of a
     variable of another unit at the mode [In_types] the same; the
     model answers nothing and its [mem_simple] is false, unless its
     environment defines the symbol or has an equation for it
     (FlambdaTypingEnv.v 582 to 602 and 664). So the field without
     the premise is false there. Under the reading that is meant, the
     tests' replay defines in the model the names that the environment
     defines and those that their types and aliases mention, a symbol
     of another unit among them (provers_of_compilations.ml 49 to 51);
     of a symbol of another unit that only a term names the premise is
     false, and the field says nothing of it. *)
  (* ASSUMED. Tested: on the 275 environments of Simplify replayed in
     the model, the canonical element of each name and whether the
     environment has it are compared at each name mode
     (tests/semantics/types/provers_of_compilations.ml 416 to 470;
     provers_of_compilations.expected 160, 161 and 163: all seen the
     same); the type answered is not compared there. Tested, of names
     of another unit and with the premise: a test outside this tree
     ran the compiler's function on a 64-bit target. Without the
     premise it found the symbol of another unit, at each name mode,
     and the variable of another unit at the mode [In_types]: each case
     that fails has the premise false. With the premise, on 20000
     generated environments, 364034 cases hold and none fails. NOT
     CHECKED: that the field holds of a symbol of another unit that the
     model's environment defines, as one that a type or an alias of the
     environment mentions (the test made no such case); an environment
     whose resolver answers the types of another unit. Read:
     types/env/typing_env.ml 947 to 990 against
     types/env/FlambdaTypingEnv.v 874 to 903 of the model (the alias
     type, at the kind of the type of the simple, of the canonical
     element). COERCIONS: under the reading that is meant (the tests'
     converter and replay), an environment whose canonical element of
     a name has a coercion that is not the identity does not read,
     since its replay is refused (provers_of_compilations.ml 288 to 299
     and 553 to 555; tests/semantics/types/type_converter.ml 437 to
     449), and a simple that reads has none either; for any other
     reading this field is an assumption about it. *)
  type_simple_in_term :
    forall (te : T.Typing_env.t) (tenv : FlambdaTypingEnv.Typing_env.t)
      (s : Simple.t) (arg_m : FlambdaModel.simple)
      (mode : SimplifyPort.decl.Name_mode.t),
      env_reads R te tenv ->
      simple_reads R s arg_m ->
      FlambdaTypingEnv.Typing_env.mem_simple None tenv arg_m = true ->
      if_returns (T.Typing_env.type_simple_in_term_exn te (Some mode) s)
        (fun answer =>
           exists (ty_m : FlambdaTypeGrammar.flambda_type)
             (c_m : FlambdaModel.simple),
             FlambdaTypingEnv.Typing_env.type_simple_in_term_exn tenv
               (Some (name_mode_of mode)) arg_m
             = Some (Some (ty_m, c_m))
             /\ type_reads R (fst answer) ty_m
             /\ simple_reads R (snd answer) c_m);
  (* The coercion of a simple that reads is the identity. *)
  (* ASSUMED. Read: under the reading that is meant (the tests'
     converter), a simple with a coercion that is not the identity is
     refused (tests/semantics/types/type_converter.ml 437 to 449; the
     model has no coercions); identifiers/int_ids.ml 733 and 797 to
     798. For any other reading this field is an assumption about
     it. *)
  coercion_of_reading :
    forall (s : Simple.t) (s_m : FlambdaModel.simple),
      simple_reads R s s_m ->
      if_returns (Simple.coercion s)
        (fun coercion =>
           if_returns (SimplifyPort.decl.Coercion.is_id coercion)
             (fun b => b = true));
  (* [List.fold_right] runs as its text: with every function, list,
     start, fuel and state, the same end, value and state. *)
  (* ASSUMED. Read: stdlib/list.ml 131 to 134. *)
  list_fold_right :
    forall (A Acc : Type) (f : A -> Acc -> M Acc) (l : list A) (accu : Acc)
      (n : nat) (st : ocaml_state),
      run (SimplifyPort.decl.List.fold_right f l accu) n st
      = run (fold_right_text f l accu) n st;
  (* [Name_mode.normal] is the constructor [Normal]. *)
  (* ASSUMED. Read: nominal/name_mode.ml 44. *)
  normal_is_normal :
    SimplifyPort.decl.Name_mode.normal = SimplifyPort.decl.Name_mode.Normal
}.
