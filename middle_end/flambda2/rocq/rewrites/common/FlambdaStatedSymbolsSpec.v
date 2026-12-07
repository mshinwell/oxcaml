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

(* What the [Let_static]s above a point of a term make known of symbols.

   This file is to be reviewed: the definitions and the statements at
   the end. The proofs are in FlambdaStatedSymbolsProofs.v, which
   needs no review.

   FlambdaStatedScopeSpec.v knows of a symbol only that it is neither null
   nor poison. Simplify lifts a block of constants to a symbol and gives the
   symbol where the block was given, so a handler or code that states a
   shape of block for a parameter may be given a symbol, which the tests of
   FlambdaStatedScopeSpec.v refuse. This file lets a rewrite take away the
   machine's test of the parameter (decision D25, at parameters) where it
   knows that the symbol is bound to a block of the shape stated.

   Going down the term, [symbols_stated] records what is known of each
   symbol, and [statics_stated] adds the entries of a [Let_static]. The test
   [are_stated_knowing] is FlambdaStatedScopeSpec.are_stated, except that a
   symbol is known as what the list says of it.

   The invariant [symbols_hold] says that each symbol of the list is, in the
   static environment, a value of what the list says. The step of a
   [Let_static] keeps the invariant with the entries of its bindings, and so
   does an extension of the static environment ([statics_extend]). Where
   the invariant and FlambdaStatedScopeSpec.stated_hold both hold, the
   values of the arguments that [are_stated_knowing] accepts pass the
   machine's test. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlOption OxCamlList.
From OxCamlFlambda2 Require Import FlambdaKind FlambdaTermLanguage
  FlambdaContainerTypesSpec FlambdaValueSpec FlambdaSubkindSpec
  FlambdaSubkindOrderSpec FlambdaSemanticsSpec FlambdaWellFormedSpec
  FlambdaStatedScopeSpec.
Import ListNotations.

(* What is known of the symbols, the most recently bound first. A symbol
   with no entry is known as not null ([stated_of_symbol]). *)
Definition symbols_stated : Type := list (symbol * param_subkind).

Definition stated_of_symbol (Y : symbols_stated) (sym : symbol)
    : param_subkind :=
  match lookup sym Y with
  | Some ps => ps
  | None => not_null
  end.

(* What is known of a field of a static block that is a symbol or a tagged
   immediate, and so of kind [Value]. Of any other field nothing is said: the
   machine does not test its kind (FlambdaSemanticsLetSpec.eval_static_const).
   *)
Definition static_field_stated (Y : symbols_stated) (s : simple)
    : option param_subkind :=
  match s with
  | Symbol sym => Some (stated_of_symbol Y sym)
  | Const (Tagged_immediate _) => Some (stated_of_simple [] s)
  | Var _ | Const _ => None
  end.

Fixpoint static_fields_stated (Y : symbols_stated) (fields : list simple)
    : option field_subkinds :=
  match fields with
  | [] => Some Fields_nil
  | s :: fields =>
    let* ps := static_field_stated Y s in
    let* rest := static_fields_stated Y fields in
    Some (Fields_cons (fst ps) (snd ps) rest)
  end.

(* What a symbol bound to a static constant is known to be. For a block of
   symbols and tagged immediates, the shape records its tag and what is known
   of each field; every other static constant gives [not_null]. *)
Definition stated_of_static_const (Y : symbols_stated) (const : static_const)
    : param_subkind :=
  match const with
  | Static_const_block tag fields =>
    match static_fields_stated Y fields with
    | Some fields =>
      (false, Subkind_variant [] (Shape_determined tag fields Shapes_nil))
    | None => not_null
    end
  | Static_const_set_of_closures _ _ | Static_const_closure_of_set _ _ _ _
  | Static_const_boxed_number _ | Static_const_immutable_string _
  | Static_const_immutable_value_array _ =>
    not_null
  end.

(* What a group of bindings adds to what is known of the symbols, the last
   bound first. A field that is a symbol is known by the entries before the
   binding of its block, or as [not_null] if there is none. *)
Fixpoint statics_stated (bindings : list static_binding)
    (Y : symbols_stated) : symbols_stated :=
  match bindings with
  | [] => Y
  | Bind_symbol sym const :: bindings =>
    statics_stated bindings ((sym, stated_of_static_const Y const) :: Y)
  | (Bind_code _ _ | Bind_deleted_code _) :: bindings =>
    statics_stated bindings Y
  end.

(* Whether a [Simple] is known to be of what a binder states, a symbol
   being known as what the list says of it. *)
Definition is_stated_knowing (Y : symbols_stated) (S : stated_in_scope)
    (ps : param_subkind) (s : simple) : bool :=
  match s with
  | Symbol sym => param_says_at_least (stated_of_symbol Y sym) ps
  | Var _ | Const _ => is_stated S ps s
  end.

(* FlambdaStatedScopeSpec.are_stated with that test. *)
Fixpoint are_stated_knowing (Y : symbols_stated) (S : stated_in_scope)
    (args : list simple) (sks : list param_subkind) {struct sks} : bool :=
  match sks, args with
  | ps :: sks, s :: args =>
    is_stated_knowing Y S ps s && are_stated_knowing Y S args sks
  | _, _ => true
  end.

(* ======================================================================== *)
(* The statements                                                           *)
(* ======================================================================== *)

(* What is known of the symbols holds in a static environment: each
   symbol of the list is a value of what the list says of it. Of two
   entries for one symbol the one bound last counts. *)
Definition symbols_hold (statics : static_env) (Y : symbols_stated) : Prop :=
  ∀ (sym : symbol) (ps : param_subkind),
    lookup sym Y = Some ps ->
    value_at statics ps (Value_symbol sym) = true.

Definition symbols_hold_extend_statement : Prop :=
  ∀ (statics statics' : static_env) (Y : symbols_stated),
    statics_extend statics statics' ->
    symbols_hold statics Y ->
    symbols_hold statics' Y.

(* The step of a [Let_static] keeps [symbols_hold], with the entries that
   [statics_stated] adds for its bindings. *)
Definition statics_stated_hold_statement : Prop :=
  ∀ (Y : symbols_stated) (bindings : list static_binding) (body : expr)
    (vars : env) (conts : cont_env) (statics : static_env) (hp : heap)
    (rd : read_record) (s : state),
    symbols_hold statics Y ->
    step (State (Let_static bindings body) vars conts statics hp rd) = Step s ->
    symbols_hold (state_statics s) (statics_stated bindings Y).

Definition is_stated_knowing_sound_statement : Prop :=
  ∀ (statics : static_env) (Y : symbols_stated) (S : stated_in_scope)
    (vars : env) (ps : param_subkind) (s : simple) (v : value),
    symbols_hold statics Y ->
    stated_hold statics S vars ->
    is_stated_knowing Y S ps s = true ->
    eval_simple vars s = Some v ->
    value_at statics ps v = true.

Definition are_stated_knowing_sound_statement : Prop :=
  ∀ (statics : static_env) (Y : symbols_stated) (S : stated_in_scope)
    (vars : env) (args : list simple) (sks : list param_subkind)
    (vs : list value),
    symbols_hold statics Y ->
    stated_hold statics S vars ->
    are_stated_knowing Y S args sks = true ->
    eval_simples vars args = Some vs ->
    values_of_subkinds statics vs sks = true.
