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



(* Proofs of the statements of FlambdaStaticClosureTypeSpec.v. Nothing
   here needs review.

   The first two statements read the meaning of a type of closures
   through [exactly_this_closure_satisfied] and [closures_entry_lookup]
   (FlambdaTypeMeaningSpec.v): the meaning does not read the
   allocation mode, and with no closure type its conjunct on the
   closure types holds. The third is a case of
   [types_add_equation_non_null_head_of_new_symbol]
   (FlambdaMeetEnvEquationOfNewSymbolSpec.v). *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec FlambdaSemanticsSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaTypeMeaningProofs FlambdaBindingTime
  FlambdaTypingEnv FlambdaMeetGrammar FlambdaExpandHead FlambdaMeetEnv
  FlambdaMeet FlambdaMeetSpec FlambdaMeetEnvEquationOfNewSymbolProofs
  FlambdaStaticClosureTypeSpec.
Import ListNotations.

Theorem exactly_this_closure_without_closure_types :
  exactly_this_closure_without_closure_types_statement.
Proof.
  intros statics vars v slot function_types closure_types value_slot_types
    alloc_mode alloc_mode' Hsatisfied.
  apply (proj1 (exactly_this_closure_satisfied statics vars v slot
                  function_types closure_types value_slot_types alloc_mode))
    in Hsatisfied
    as (functions & value_slots & Hin_set & Hfunctions & Hvalue_slots
        & Hentry).
  apply (proj2 (exactly_this_closure_satisfied statics vars v slot
                  function_types [] value_slot_types alloc_mode')).
  exists functions, value_slots.
  split; [ exact Hin_set | ].
  split; [ exact Hfunctions | ].
  split; [ exact Hvalue_slots | ].
  apply (proj1 (closures_entry_lookup statics vars v slot functions
                  value_slots function_types closure_types value_slot_types))
    in Hentry as (Hcodes & _ & Hvalues).
  apply (proj2 (closures_entry_lookup statics vars v slot functions
                  value_slots function_types [] value_slot_types)).
  split; [ exact Hcodes | ].
  split; [ | exact Hvalues ].
  (* No closure type: nothing is asked of the closures. *)
  intros g ty closure Hlookup. discriminate Hlookup.
Qed.

Theorem static_closure_type_less_precise :
  static_closure_type_less_precise_statement.
Proof.
  intros statics vars v slot closure_symbols function_decls value_slot_types
    alloc_mode Hsatisfied.
  exact (exactly_this_closure_without_closure_types statics vars v slot _ _
           value_slot_types alloc_mode Alloc_mode.Heap_or_local Hsatisfied).
Qed.

Theorem add_equation_static_closure_type_of_new_symbol :
  add_equation_static_closure_type_of_new_symbol_statement.
Proof.
  intros join choices fuel tenv m slot closure_symbols function_decls
    value_slot_types alloc_mode defined ty Hfuel Hbottom Hunbound
    Hcanonical.
  (* The type is [non_null_value] of a head of closures, which shows no
     constant. *)
  refine (types_add_equation_non_null_head_of_new_symbol join choices fuel
            tenv m _ Hfuel Hbottom Hunbound Hcanonical _).
  reflexivity.
Qed.
