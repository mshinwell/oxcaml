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


(* SimplifySimpleSpec.v states what [simplify_simple] and [simplify_simples]
   return. Both statements assume [simples], the four unproved claims here.
   README.md explains readings and contracts. This file also gives the model's
   name mode for each compiler name mode and the monadic text of the library's
   [List.fold_right] (stdlib/list.ml 131 to 134).

   The compiler can look up names of other units (types/env/typing_env.ml
   430 to 468 and 548 to 550). The model checks its own bindings
   ([find_with_binding_time_and_mode'] and [mem], FlambdaTypingEnv.v). Replay
   defines the imported
   symbols among its names (tests/semantics/types/provers_of_compilations.ml
   49 to 51). It needs readings of the canonical elements of the names it
   replays. The converter rejects a simple with a nonidentity coercion
   (provers_of_compilations.ml 288 to 299 and 553 to 555;
   tests/semantics/types/type_converter.ml 437 to 449).

   In a bottom environment a name in the local type map has a bottom type
   of its kind; a defined local symbol without an equation has the default
   symbol type (typing_env.ml 420 to 424 and 472;
   [find_with_binding_time_and_mode'] of FlambdaTypingEnv.v). On success,
   the result type is an alias type at the simple's kind (typing_env.ml 947
   to 990; [type_simple_in_term_exn] of FlambdaTypingEnv.v). *)

From Stdlib Require Import List.
From OxCamlFlambda2 Require FlambdaTermLanguage.
From OxCamlFlambda2Types Require FlambdaTypeGrammar FlambdaBindingTime
  FlambdaTypingEnv.
From Simplify Require Import Port_monad Kit_laws.
Require Simplify.Simplify_simple.
From Simplify.decl Require Coercion Downwards_acc Flambda2_types
  List Name_mode Simple.
From SimplifyAgainstModel Require Export
  SimplifyAccumulatorContractsSpec.
Import ListNotations.

(* ======================================================================== *)
(* 1. What is defined                                                       *)
(* ======================================================================== *)

(* The model's name mode for a name mode of the compiler, constructor for
   constructor. *)
Definition name_mode_of (mode : Simplify.decl.Name_mode.t)
    : FlambdaBindingTime.Name_mode.t :=
  match mode with
  | Simplify.decl.Name_mode.Normal => FlambdaBindingTime.Name_mode.Normal
  | Simplify.decl.Name_mode.Phantom =>
    FlambdaBindingTime.Name_mode.Phantom
  | Simplify.decl.Name_mode.In_types =>
    FlambdaBindingTime.Name_mode.In_types
  end.

(* The text of [List.fold_right] in the monad (stdlib/list.ml 131 to 134;
   see the CR at the top of the file): the call on the rest of the list
   first, then the function on the first element and that call's result. *)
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
  (* Given readings [tenv] of [te] and [arg_m] of [s] with
     [mem_simple None tenv arg_m = true], if the compiler call returns, its
     results have as readings the model's type and canonical element at
     that mode. *)
  (* CR mshinwell: this field is false of the compiler for a reading that covers
     the witness in README.md, section "Claims that do not hold of the
     compiler": at a state whose table of constants gives an identifier the
     naked 0 where the reading gives it the tagged 0, the compiler answers a
     type of the kind of naked immediates and the model a type of the kind of
     values. *)
  type_simple_in_term :
    forall (te : T.Typing_env.t) (tenv : FlambdaTypingEnv.Typing_env.t)
      (s : Simple.t) (arg_m : FlambdaIdentifiers.simple)
      (mode : Simplify.decl.Name_mode.t),
      env_reads R te tenv ->
      simple_reads R s arg_m ->
      FlambdaTypingEnv.Typing_env.mem_simple None tenv arg_m = true ->
      if_returns (T.Typing_env.type_simple_in_term_exn te (Some mode) s)
        (fun answer =>
           exists (ty_m : FlambdaTypeGrammar.flambda_type)
             (c_m : FlambdaIdentifiers.simple),
             FlambdaTypingEnv.Typing_env.type_simple_in_term_exn tenv
               (Some (name_mode_of mode)) arg_m
             = Some (Some (ty_m, c_m))
             /\ type_reads R (fst answer) ty_m
             /\ simple_reads R (snd answer) c_m);
  (* For a simple with a reading, if [Simple.coercion] returns a coercion and
     [Coercion.is_id] returns a boolean for it, that boolean is true
     (identifiers/int_ids.ml 733 and 797 to 798). *)
  coercion_of_reading :
    forall (s : Simple.t) (s_m : FlambdaIdentifiers.simple),
      simple_reads R s s_m ->
      if_returns (Simple.coercion s)
        (fun coercion =>
           if_returns (Simplify.decl.Coercion.is_id coercion)
             (fun b => b = true));
  (* The declared [List.fold_right] runs exactly as [fold_right_text]
     (stdlib/list.ml 131 to 134), for every function, list, initial
     accumulator, fuel and state. *)
  list_fold_right :
    forall (A Acc : Type) (f : A -> Acc -> M Acc) (l : list A) (accu : Acc)
      (n : nat) (st : ocaml_state),
      run (Simplify.decl.List.fold_right f l accu) n st
      = run (fold_right_text f l accu) n st;
  (* [Name_mode.normal] is the constructor [Normal]
     (nominal/name_mode.ml 44). *)
  normal_is_normal :
    Simplify.decl.Name_mode.normal = Simplify.decl.Name_mode.Normal
}.