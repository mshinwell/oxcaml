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



(* Proofs of the statements of FlambdaStaticClosureSymbolSpec.v. Nothing
   here needs review.

   The meaning of the type is read through [exactly_this_closure_satisfied]
   and [closures_entry_lookup] (FlambdaTypeMeaningSpec.v). The symbol is
   read as the closure of the set because its slot has a code; the codes
   of the function types are those of the set; the projection of a
   function slot from the symbol is the symbol that the set names for
   the slot, which has its own alias type ([alias_satisfied]). *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec FlambdaContainerTypesProofs FlambdaSemanticsSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaTypeMeaningProofs
  FlambdaStaticClosureTypeSpec FlambdaStaticClosureSymbolSpec.
Import ListNotations.

(* The names bound by a map are those bound by the map of its values
   through a function. *)
Lemma same_names_domain_map_values {A B : Type} (f : A -> B)
    (bindings : finite_map A) :
  same_names (domain (map_values f bindings)) (domain bindings).
Proof.
  intros name. unfold domain, map_values. rewrite map_map. reflexivity.
Qed.

Theorem static_closure_symbol_has_type
    : static_closure_symbol_has_type_statement.
Proof.
  intros statics vars sym slot closure_symbols function_decls value_slots
    value_slot_types alloc_mode Hstatic Hbound Hsame Hvalues.
  unfold static_closure_type.
  apply (proj2 (exactly_this_closure_satisfied statics vars
                  (Value_symbol sym) slot _ _ value_slot_types alloc_mode)).
  exists function_decls, value_slots.
  split.
  { (* The slot has a code, so the symbol is read as the closure. *)
    unfold closure_in_set. rewrite Hstatic.
    unfold is_bound in Hbound.
    destruct (lookup slot function_decls); [ reflexivity | discriminate ]. }
  split; [ apply same_names_domain_map_values | ].
  split; [ exact Hsame | ].
  apply (proj2 (closures_entry_lookup statics vars (Value_symbol sym) slot
                  function_decls value_slots _ _ value_slot_types)).
  split; [ | split ].
  - (* The function types have the codes of the set. *)
    intros g function_type code Hfunction_type Hcode.
    rewrite lookup_map_values, Hcode in Hfunction_type.
    injection Hfunction_type as <-. reflexivity.
  - (* The projection is the symbol that the set names for the slot. *)
    intros g ty closure Hty Hproject.
    rewrite lookup_map_values in Hty.
    unfold project_function_slot in Hproject. rewrite Hstatic in Hproject.
    rewrite Pos.eqb_refl in Hproject.
    destruct (lookup slot function_decls); [ | discriminate ].
    destruct (lookup g function_decls); [ | discriminate ].
    destruct (lookup g closure_symbols) as [s | ]; [ | discriminate ].
    injection Hproject as <-. injection Hty as <-.
    apply (proj2 (alias_satisfied statics vars (Value_symbol s) Value
                    (Symbol s))).
    split; reflexivity.
  - exact Hvalues.
Qed.

Theorem static_closure_symbol_of_one_has_type
    : static_closure_symbol_of_one_has_type_statement.
Proof.
  intros statics vars sym slot code alloc_mode Hstatic.
  apply (static_closure_symbol_has_type statics vars sym slot _ _ []);
    [ exact Hstatic | | | ].
  - unfold is_bound. cbn. rewrite Pos.eqb_refl. reflexivity.
  - intros name. reflexivity.
  - intros w ty contents Hty. discriminate Hty.
Qed.
