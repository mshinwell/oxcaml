(**************************************************************************)
(*                                                                        *)
(*                                 OCaml                                  *)
(*                                                                        *)
(*                       Pierre Chambart, OCamlPro                        *)
(*           Mark Shinwell and Leo White, Jane Street Europe              *)
(*                                                                        *)
(*   Copyright 2013--2019 OCamlPro SAS                                    *)
(*   Copyright 2014--2019 Jane Street Group LLC                           *)
(*                                                                        *)
(*   All rights reserved.  This file is distributed under the terms of    *)
(*   the GNU Lesser General Public License version 2.1, with the          *)
(*   special exception on linking described in the file LICENSE.          *)
(*                                                                        *)
(**************************************************************************)

(* The names, the constants and the simples of Flambda 2, with the
   compiler's names, after identifiers/ of the compiler. In this order:
   - [variable], [continuation], [symbol], [code_id], [value_slot] and
     [function_slot]: [Variable.t], [Continuation.t], [Symbol.t],
     [Code_id.t], [Value_slot.t] and [Function_slot.t], each a
     [positive]. Two names of one sort are the same name where they are
     the same number;
   - [const], the compiler's [Reg_width_const.t]: a number of each naked
     number kind, a tagged immediate, the null pointer, or a poison value
     of a given kind; and [kind_of_const], its kind
     ([Reg_width_const.kind]);
   - [simple], the compiler's [Simple.t] without coercions: a variable, a
     symbol or a constant; and [simple_eq_dec], whether two simples are
     the same.
   A simple is what an argument, a field and a scrutinee are written
   with in the terms of FlambdaTermLanguage.v. The finite maps and the
   sets of names are algorithms/FlambdaContainerTypesSpec.v: one map and
   one set serve every sort of name, where the compiler has one for each
   ([Variable.Map] and the like).
   Where its parts come from: PROVENANCE.md of this folder. *)

From Stdlib Require Import ZArith List.
From OxCamlStdlib Require Import OxCamlLogic.
From OxCamlFlambda2 Require Import FlambdaKind.
Import ListNotations.

#[local] Set Warnings "-register-all".

(* [Variable.t], [Continuation.t], [Symbol.t], [Code_id.t], [Value_slot.t]
   and [Function_slot.t]. *)
Definition variable : Type := positive.

Definition continuation : Type := positive.

Definition symbol : Type := positive.

Definition code_id : Type := positive.

Definition value_slot : Type := positive.

Definition function_slot : Type := positive.

(* [Reg_width_const.t]. *)
Inductive const : Type :=
  | Naked_immediate (i : Z)
  | Tagged_immediate (i : Z)
  | Naked_float32 (bits : Z)
  | Naked_float (bits : Z)
  | Naked_int8 (i : Z)
  | Naked_int16 (i : Z)
  | Naked_int32 (i : Z)
  | Naked_int64 (i : Z)
  | Naked_nativeint (i : Z)
  | Naked_vec128 (bits : Z)
  | Naked_vec256 (bits : Z)
  | Naked_vec512 (bits : Z)
  | Naked_mask (bits : Z)
  | Null
  | Poison (kind : flambda_kind).

(* [Reg_width_const.kind]. *)
Definition kind_of_const (c : const) : flambda_kind :=
  match c with
  | Naked_immediate _ => Naked_number Kind_naked_immediate
  | Tagged_immediate _ => Value
  | Naked_float32 _ => Naked_number Kind_naked_float32
  | Naked_float _ => Naked_number Kind_naked_float
  | Naked_int8 _ => Naked_number Kind_naked_int8
  | Naked_int16 _ => Naked_number Kind_naked_int16
  | Naked_int32 _ => Naked_number Kind_naked_int32
  | Naked_int64 _ => Naked_number Kind_naked_int64
  | Naked_nativeint _ => Naked_number Kind_naked_nativeint
  | Naked_vec128 _ => Naked_number Kind_naked_vec128
  | Naked_vec256 _ => Naked_number Kind_naked_vec256
  | Naked_vec512 _ => Naked_number Kind_naked_vec512
  | Naked_mask _ => Naked_number Kind_naked_mask
  | Null => Value
  | Poison kind => kind
  end.

(* [Simple.t], without coercions. *)
Inductive simple : Type :=
  | Var (x : variable)
  | Symbol (s : symbol)
  | Const (c : const).

(* Whether two simples, or two static constants, are the same. *)
Definition simple_eq_dec : forall s s' : simple, {s = s'} + {s <> s'}.
Proof.
  decide equality; try apply Pos.eq_dec.
  decide equality; try apply Z.eq_dec. repeat decide equality.
Defined.
