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



(* This file defines the type that Simplify gives the symbol of a
   closure of a set of closures, and states three facts of it.

   A closure is a function with the values that it captures. A set of
   closures has a closure for each of its function slots, and the
   closures of a set share the captured values, which are at the
   value slots of the set. For the closure at a function slot,
   Simplify ([Simplify_set_of_closures.simplify_set_of_closures0])
   makes a type with [exactly_this_closure] (FlambdaTypeGrammar.v)
   from five things.

   - The function slot.
   - A function type for each function slot of the set. For a slot
     that has code, it is the known function type of the code that
     Simplify answers for the slot. For a slot whose code is deleted,
     it is the unknown function type.
   - A closure type for each function slot of the set, this slot
     included: the alias type of the name that the closure at the
     slot is bound to.
   - The type of each value slot.
   - An allocation mode.

   [static_closure_type] is that type where the closures are bound
   to symbols. Two callers bind the closures to symbols. Where
   Simplify lifts a set to symbols
   ([simplify_and_lift_set_of_closures]), the allocation mode of the
   type is [Alloc_mode.Heap] for a set that is allocated on the heap,
   and [Alloc_mode.Heap_or_local] for a set whose allocation is
   local. For a set that is a static constant already
   ([simplify_lifted_set_of_closures0]), it is [Alloc_mode.Heap]. So
   the allocation mode is an argument of the definition. Where a set
   is not lifted and its variables have the normal name mode, the
   closures are bound to variables, and the same function makes the
   type with the alias types of the variables; this file does not
   define that type.

   The function type of the model ([Function_type],
   FlambdaTypeGrammar.v) has the code only. Each function slot that
   the static constant of the model lists
   ([Static_const_closure_of_set], FlambdaModel.v) has a code, so
   every function type of [static_closure_type] is known. The model
   has no slot whose code is deleted.

   - A type with no closure type. The meaning of a type made by
     [exactly_this_closure] ([type_satisfied],
     FlambdaTypeMeaningSpec.v) does not depend on the allocation
     mode. Of each closure type it says this: if the projection of
     the value at the function slot of the closure type has a value,
     that value has the closure type. So a value that has such a type
     has the type made from the same function slot, the same function
     types and the same types of the value slots, with the empty map
     of closure types and with any allocation mode. That type is
     still a type of closures.
   - A less precise type. So a value that has [static_closure_type],
     at an allocation mode, has the type of the same closure with the
     empty map of closure types and with the allocation mode
     [Alloc_mode.Heap_or_local].
   - The equation that gives a new symbol the type.
     [Typing_env.add_symbol_definition] defines a symbol [m] that has
     no entry in the map from names to types, and then
     [Flambda2_types.add_equation] (FlambdaMeet.v) gives [m] the type
     [static_closure_type], at any allocation mode. The answer is
     [Some] of what [Typing_env.replace_equation] answers for the
     environment after the definition, [m] and that type. The
     premises are those of
     [types_add_equation_non_null_head_of_new_symbol_statement]
     (FlambdaMeetEnvEquationOfNewSymbolSpec.v), less its premise on
     [must_be_singleton]. This statement is a case of that one:
     [static_closure_type] is [non_null_value] of a head of closures,
     and [must_be_singleton] answers [Some None] for it, which says
     that the test finds no constant that is the only value of the
     type.

   The first two statements are about the values that have the
   types. They do not say that the two types are equal, or that a
   lookup, a prover or the meet answers the same for the two. The
   third statement says what an operation answers, for every argument
   of [static_closure_type]: it does not say that a value has the
   type, and it does not ask that [m] is one of the symbols of the
   type.

   The proofs are in FlambdaStaticClosureTypeProofs.v. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaMapSpec FlambdaSemanticsSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaBindingTime FlambdaTypingEnv
  FlambdaMeetGrammar FlambdaExpandHead FlambdaMeetEnv FlambdaMeet
  FlambdaMeetSpec.
Import ListNotations.

(* ======================================================================== *)
(* The type                                                                 *)
(* ======================================================================== *)

(* The type of the closure at [slot] of a set of closures whose
   closures are bound to symbols. [closure_symbols] is a list of
   function slots, each with the symbol of the closure at the slot.
   [function_decls] is a list of function slots, each with the code
   of the slot. [value_slot_types] has the type of each value slot.
   The type is made by [exactly_this_closure] from [slot], the known
   function type of each code, the alias type of each symbol at the
   kind [Value], [value_slot_types] and [alloc_mode]. The definition
   takes the lists as they are: it does not ask that [slot] is in
   them, or that the two lists have the same function slots. *)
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

(* The value [v] has the type that [exactly_this_closure] makes from
   [slot], [function_types], [closure_types], [value_slot_types] and
   [alloc_mode]. Then [v] has the type that [exactly_this_closure]
   makes from [slot], [function_types], the empty map in the place of
   [closure_types], [value_slot_types] and any allocation mode
   [alloc_mode']. The static environment and the valuation are the
   same on the two sides. *)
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

(* The value [v] has the type
   [static_closure_type slot closure_symbols function_decls
   value_slot_types alloc_mode], at an allocation mode [alloc_mode].
   Then [v] has the type that [exactly_this_closure] makes from
   [slot], the known function type of each code of [function_decls],
   the empty map of closure types, [value_slot_types] and the
   allocation mode [Alloc_mode.Heap_or_local]. The static environment
   and the valuation are the same on the two sides.

   Where [value_slot_types] is [combine slots tys], for a list of
   value slots and a list of types, the type on the right is
   [closure_of_set_type slot function_decls slots tys]
   (FlambdaSimplifyApplySpec.v): that definition has the same
   body. *)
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

(* The bottom flag of [tenv] is false, the map from names to types of
   [tenv] has no entry for the symbol [m], and the canonical element
   of [Symbol m] in [tenv], with the name mode ignored, is
   [Symbol m]. [defined] is [tenv] after the definition of [m]. [ty]
   is [static_closure_type slot closure_symbols function_decls
   value_slot_types alloc_mode], for any allocation mode
   [alloc_mode]. The fuel is not zero. Then, for every join and for
   all choices of the meet,
   [Flambda2_types.add_equation join choices fuel defined
   (Name_symbol m) ty] answers
   [Some (Typing_env.replace_equation defined (Name_symbol m) ty)]. *)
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
