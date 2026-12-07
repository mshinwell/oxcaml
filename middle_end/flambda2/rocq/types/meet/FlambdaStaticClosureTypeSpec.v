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



(* This file defines the type that Simplify gives a symbol bound to a closure.
   It states three facts about the type.

   For the closure at a function slot of a set of closures,
   [Simplify_set_of_closures.simplify_set_of_closures0] makes a type with
   [exactly_this_closure] (FlambdaTypeGrammar.v) from the slot, a function
   type for each slot of the set, the alias type of the name bound to the
   closure at each slot, the type of each value slot and an allocation
   mode. [static_closure_type] is that type where the closures are bound
   to symbols, with the allocation mode as an argument. On lifting a set,
   [simplify_and_lift_set_of_closures] uses [Alloc_mode.Heap] for a set
   allocated on the heap and [Alloc_mode.Heap_or_local] for one whose
   allocation is local. For a set that is already a static constant,
   [simplify_lifted_set_of_closures0] uses [Alloc_mode.Heap]. The type
   that Simplify makes for a set that is not lifted, whose variables have
   the normal name mode, uses the alias types of the variables; it is not
   defined here.

   The function type of the model ([Function_type]) has the code only, and
   every function slot of [Static_const_closure_of_set] (FlambdaTermLanguage.v)
   has code, so every function type of [static_closure_type] is known. The
   model has no function slot whose code is deleted; Simplify gives such a
   slot the unknown function type.

   The README.md of middle_end/flambda2/rocq/ explains the term valuation.
   The proofs are in FlambdaStaticClosureTypeProofs.v. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec FlambdaSemanticsSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaBindingTime FlambdaTypingEnv
  FlambdaMeetGrammar FlambdaExpandHead FlambdaMeetEnv FlambdaMeet
  FlambdaMeetSpec.
Import ListNotations.

(* ======================================================================== *)
(* The type                                                                 *)
(* ======================================================================== *)

(* [closure_symbols] pairs function slots with symbols, [function_decls]
   pairs function slots with code ids, and [value_slot_types] gives the
   types of the value slots. *)
Definition static_closure_type (slot : function_slot)
    (closure_symbols : list (function_slot * symbol))
    (function_decls : list (function_slot * code_id))
    (value_slot_types : finite_map flambda_type) (alloc_mode : Alloc_mode.t)
    : flambda_type :=
  exactly_this_closure slot
    (map_values (fun code => Or_unknown.Known (Function_type code))
       function_decls)
    (map_values (fun s => alias_type_of Value (Symbol s)) closure_symbols)
    value_slot_types alloc_mode.

(* ======================================================================== *)
(* A type with no closure type                                              *)
(* ======================================================================== *)

(* A value of a type made by [exactly_this_closure] has that type with no
   closure types and any allocation mode, under the same static
   environment and valuation. *)
Definition exactly_this_closure_without_closure_types_statement : Prop :=
  ∀ (statics : static_env) (vars : env) (v : value) (slot : function_slot)
    (function_types : finite_map (Or_unknown.t function_type))
    (closure_types value_slot_types : finite_map flambda_type)
    (alloc_mode alloc_mode' : Alloc_mode.t),
    type_satisfied statics vars v
      (exactly_this_closure slot function_types closure_types
         value_slot_types alloc_mode) ->
    type_satisfied statics vars v
      (exactly_this_closure slot function_types [] value_slot_types
         alloc_mode').

(* A value of [static_closure_type] has that type with no closure types and
   the allocation mode [Alloc_mode.Heap_or_local]. For [combine slots tys],
   this is [closure_of_set_type slot function_decls slots tys]
   (deprecated/simplify/FlambdaSimplifyApplySpec.v). *)
Definition static_closure_type_less_precise_statement : Prop :=
  ∀ (statics : static_env) (vars : env) (v : value) (slot : function_slot)
    (closure_symbols : list (function_slot * symbol))
    (function_decls : list (function_slot * code_id))
    (value_slot_types : finite_map flambda_type) (alloc_mode : Alloc_mode.t),
    type_satisfied statics vars v
      (static_closure_type slot closure_symbols function_decls
         value_slot_types alloc_mode) ->
    type_satisfied statics vars v
      (exactly_this_closure slot
         (map_values (fun code => Or_unknown.Known (Function_type code))
            function_decls)
         [] value_slot_types Alloc_mode.Heap_or_local).

(* ======================================================================== *)
(* The equation that gives a new symbol the type                            *)
(* ======================================================================== *)

(* Under these premises, adding the equation [ty] for [m] to [defined], the
   environment after the definition of [m], answers [Some] of the
   environment given by [Typing_env.replace_equation]. This is the case of
   [types_add_equation_non_null_head_of_new_symbol_statement]
   (FlambdaMeetEnvEquationOfNewSymbolSpec.v) where the type is
   [static_closure_type], for which [must_be_singleton] answers
   [Some None]. *)
Definition add_equation_static_closure_type_of_new_symbol_statement : Prop :=
  ∀ (join : join_scoped_envs) (choices : meet_choices) (fuel : nat)
    (tenv : Typing_env.t) (m : symbol) (slot : function_slot)
    (closure_symbols : list (function_slot * symbol))
    (function_decls : list (function_slot * code_id))
    (value_slot_types : finite_map flambda_type) (alloc_mode : Alloc_mode.t),
    let defined := Typing_env.add_symbol_definition tenv m in
    let ty :=
      static_closure_type slot closure_symbols function_decls
        value_slot_types alloc_mode
    in
    fuel <> 0%nat ->
    Typing_env.is_bottom tenv = false ->
    Keyed.lookup name_eqb (Name_symbol m) (Typing_env.names_to_types tenv)
    = None ->
    Typing_env.get_canonical_simple_ignoring_name_mode tenv (Symbol m)
    = Symbol m ->
    Flambda2_types.add_equation join choices fuel defined (Name_symbol m) ty
    = Some (Typing_env.replace_equation defined (Name_symbol m) ty).
