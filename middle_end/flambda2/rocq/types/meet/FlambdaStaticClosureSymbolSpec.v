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



(* This file states when a static closure symbol has its static closure type.

   In a set of closures, a function slot names a function and a value slot
   names a captured value. The README.md of middle_end/flambda2/rocq/
   explains the static environment.

   Suppose that the static environment binds the symbol [sym] to
   [Static_closure_of_set slot closure_symbols function_decls
   value_slots] (FlambdaValueSpec.v), the closure at the function slot
   [slot] of a static set. The first statement says that
   [Value_symbol sym] has the type [static_closure_type]
   (FlambdaStaticClosureTypeSpec.v) that Simplify gives such a symbol,
   at every allocation mode. It assumes that [function_decls] has an entry
   for [slot], that [value_slots] and [value_slot_types] name exactly the
   same slots, and that each value has the type given for its slot. The
   second statement treats a set of one closure with no value slots.

   The proofs are in FlambdaStaticClosureSymbolProofs.v. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec FlambdaSemanticsSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaStaticClosureTypeSpec.
Import ListNotations.

(* ======================================================================== *)
(* The symbol of a closure of a static set                                  *)
(* ======================================================================== *)

(* Under the hypotheses below, the symbol has its static closure type at every
   allocation mode. *)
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

(* The second statement specializes the first to one closure at [slot], with
   symbol [sym], code id [code] and no value slots. *)
Definition static_closure_symbol_of_one_has_type_statement : Prop :=
  ∀ (statics : static_env) (vars : env) (sym : symbol)
    (slot : function_slot) (code : code_id) (alloc_mode : Alloc_mode.t),
    lookup sym (static_values statics)
    = Some (Static_closure_of_set slot [(slot, sym)] [(slot, code)] []) ->
    type_satisfied statics vars (Value_symbol sym)
      (static_closure_type slot [(slot, sym)] [(slot, code)] [] alloc_mode).
