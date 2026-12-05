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



(* This file states that the symbol of a closure of a static set of
   closures has its static closure type.

   A closure is a function with the values that it captures. In a set
   of closures a function slot names a function, and a value slot
   names a captured value, which the closures of the set share. A
   static environment has, for a symbol, a description of the
   statically allocated value of the symbol (FlambdaValueSpec.v).
   [Value_symbol sym] is the symbol [sym] as a value. Suppose that
   the static environment binds [sym] to
   [Static_closure_of_set slot closure_symbols function_decls
   value_slots]. This describes the closure at the function slot
   [slot] of a static set of closures. [closure_symbols] is a list of
   function slots, each with a symbol. [function_decls] is a list of
   function slots, each with a code id. [value_slots] is a list of
   value slots, each with a value. A lookup in one of these lists
   answers the first entry of the slot.

   [static_closure_type slot closure_symbols function_decls
   value_slot_types alloc_mode] (FlambdaStaticClosureTypeSpec.v) is
   the type that Simplify gives the symbol of such a closure;
   [alloc_mode] is the allocation mode of the type. Given the binding
   above, the value [Value_symbol sym] has this type
   ([type_satisfied], FlambdaTypeMeaningSpec.v), at the two lists of
   the binding and at every allocation mode, under three conditions.

   - [function_decls] has an entry for [slot]. Without it
     [closure_in_set] answers [None] for [Value_symbol sym].
   - [value_slot_types] and [value_slots] have the same value slots.
   - At each of these value slots, the value that [value_slots] has
     for the slot has the type that [value_slot_types] has for it.
     The static environment and the valuation are those of the
     conclusion.

   [closure_of_set_typed_statement] (FlambdaSimplifyApplySpec.v) gives
   a type to the value of a term that makes a closure. Here the
   values of the value slots are those of the static binding, and no
   term is evaluated.

   The closure types. For each function slot [g] for which
   [closure_symbols] has a symbol [s], the type has the closure type
   [alias_type_of Value (Symbol s)], whose only value is
   [Value_symbol s]. The meaning of the type asks this of [g]: if the
   projection of [g] from [Value_symbol sym]
   ([project_function_slot]) has a value, that value has the closure
   type. Given the binding of [sym] and the entry of [slot], the
   projection has a value exactly where [g] has an entry in
   [function_decls] and in [closure_symbols], and the value is
   [Value_symbol] of the symbol that [closure_symbols] has for [g].
   The projection does not look that symbol up in the static
   environment. So the statement has no premise on
   [closure_symbols]: the two lists need not have the same function
   slots, and the symbols of [closure_symbols] need not be bound.

   The static code. For each function slot, the meaning of the type
   compares the code id of the function type with the code id that
   [function_decls] has for the slot. It does not look a code up, so
   the statement has no premise on the code of the static
   environment.

   The second statement is the case of a set of one closure with no
   value slot. [closure_symbols] has [sym] for [slot],
   [function_decls] has a code id for [slot], and the list of the
   value slots and the map of their types are empty: they have the
   same value slots, and there is no value to have a type.

   The proofs are in FlambdaStaticClosureSymbolProofs.v. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaMapSpec FlambdaSemanticsSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaStaticClosureTypeSpec.
Import ListNotations.

(* ======================================================================== *)
(* The symbol of a closure of a static set                                  *)
(* ======================================================================== *)

(* The static environment [statics] binds [sym] to
   [Static_closure_of_set slot closure_symbols function_decls
   value_slots], and [function_decls] has an entry for [slot].
   [value_slot_types] and [value_slots] have the same value slots.
   For each of them, the value that [value_slots] has for the slot
   has the type that [value_slot_types] has for it, at [statics] and
   the valuation [vars]. Then, at [statics] and [vars] and at every
   allocation mode [alloc_mode], [Value_symbol sym] has the type
   [static_closure_type slot closure_symbols function_decls
   value_slot_types alloc_mode]. *)
Definition static_closure_symbol_has_type_statement : Prop :=
  ∀ (statics : static_env) (vars : env) (sym : symbol)
    (slot : function_slot)
    (closure_symbols : list (function_slot * symbol))
    (function_decls : list (function_slot * code_id))
    (value_slots : list (value_slot * value))
    (value_slot_types : finite_map flambda_type) (alloc_mode : Alloc_mode.t),
    lookup sym (static_values statics)
    = Some
        (Static_closure_of_set slot closure_symbols function_decls
           value_slots) ->
    is_bound slot function_decls = true ->
    same_names (domain value_slot_types) (domain value_slots) ->
    (∀ (w : value_slot) (ty : flambda_type) (contents : value),
       lookup w value_slot_types = Some ty ->
       lookup w value_slots = Some contents ->
       type_satisfied statics vars contents ty) ->
    type_satisfied statics vars (Value_symbol sym)
      (static_closure_type slot closure_symbols function_decls
         value_slot_types alloc_mode).

(* ======================================================================== *)
(* A set of one closure with no value slot                                  *)
(* ======================================================================== *)

(* The static environment [statics] binds [sym] to
   [Static_closure_of_set slot [(slot, sym)] [(slot, code)] []]: the
   one function slot is [slot], its symbol is [sym], its code id is
   [code], and there is no value slot. Then, at [statics] and every
   valuation [vars] and at every allocation mode [alloc_mode],
   [Value_symbol sym] has the type
   [static_closure_type slot [(slot, sym)] [(slot, code)] []
   alloc_mode], with the empty map of the types of the value
   slots. *)
Definition static_closure_symbol_of_one_has_type_statement : Prop :=
  ∀ (statics : static_env) (vars : env) (sym : symbol)
    (slot : function_slot) (code : code_id) (alloc_mode : Alloc_mode.t),
    lookup sym (static_values statics)
    = Some (Static_closure_of_set slot [(slot, sym)] [(slot, code)] []) ->
    type_satisfied statics vars (Value_symbol sym)
      (static_closure_type slot [(slot, sym)] [(slot, code)] [] alloc_mode).
