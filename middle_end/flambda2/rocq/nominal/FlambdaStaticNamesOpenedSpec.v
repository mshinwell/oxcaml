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


(* A renaming of symbols and code ids, opened at a name.

   [opened_symbol r n0 m] is the renaming [r] followed by the exchange
   of the two symbols [relabel_symbol r n0] and [m]. It sends [n0] to
   [m]. [opened_code_id r n0 m] is [r] followed by the exchange of the
   two code ids [relabel_code_id r n0] and [m]. An opening holds two
   symbols or two code ids, in order. [opened r step] is [r] opened at
   the two names of an opening, by the definition of their sort, and
   [opened_all r steps] is [r] opened at each opening of a list, in
   the order of the list.

   What is stated, in this order.
   - The renaming opened at [n0] and [m] sends [n0] to [m].
   - The renaming opened at two symbols moves each code id as [r]
     moves it, and the renaming opened at two code ids moves each
     symbol as [r] moves it.
   - Agreement on a list. Where [n0] is not in a list of symbols and
     [m] is not in that list relabelled by [r], [opened_symbol r n0 m]
     and [r] move each member of the list alike. Where [n0] is not in
     a list of code ids and [m] is not in that list relabelled by [r],
     [opened_code_id r n0 m] and [r] move each member of the list
     alike.
   - What [r] fixes. Where [r] fixes each member of a list of symbols
     and neither [n0] nor [m] is in the list, [opened_symbol r n0 m]
     fixes each member of the list. Where [r] fixes each member of a
     list of code ids and neither [n0] nor [m] is in the list,
     [opened_code_id r n0 m] fixes each member of the list.
   - A list of openings, with a list of symbols and a list of code
     ids. Where each opening is apart from the two lists at [r]
     ([opening_apart]: its first name is not in the list of its sort
     and its second name is not in that list relabelled by [r]),
     [opened_all r steps] and [r] move each member of the two lists
     alike. Where [r] fixes each member of the two lists and each
     opening is outside the two lists ([opening_outside]: neither of
     its names is in the list of its sort), [opened_all r steps] fixes
     each member of the two lists.
   - A term. Where each opening is apart, at [r], from the list of
     the symbols and the list of the code ids of a term
     (FlambdaExprStaticNamesSpec.v), [opened_all r steps] and [r]
     relabel the term alike.
   The proofs are in FlambdaStaticNamesOpenedProofs.v. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaMapSpec
  FlambdaNominalSpec FlambdaStaticNamesSpec FlambdaExprStaticNamesSpec.
Import ListNotations.

(* ======================================================================== *)
(* A renaming opened                                                        *)
(* ======================================================================== *)

(* The renaming [r], then the exchange of the symbols
   [relabel_symbol r n0] and [m]. It sends each code id to the code id
   that [r] sends it to. *)
Definition opened_symbol (r : static_renaming) (n0 m : symbol)
    : static_renaming :=
  compose_static_renaming (Static_renaming [(relabel_symbol r n0, m)] []) r.

(* The renaming [r], then the exchange of the code ids
   [relabel_code_id r n0] and [m]. It sends each symbol to the symbol
   that [r] sends it to. *)
Definition opened_code_id (r : static_renaming) (n0 m : code_id)
    : static_renaming :=
  compose_static_renaming (Static_renaming [] [(relabel_code_id r n0, m)]) r.

(* An opening: two symbols, or two code ids, in order. *)
Inductive static_opening : Type :=
  | Opening_symbol (n0 m : symbol)
  | Opening_code_id (n0 m : code_id).

(* The renaming [r] opened at one opening. *)
Definition opened (r : static_renaming) (step : static_opening)
    : static_renaming :=
  match step with
  | Opening_symbol n0 m => opened_symbol r n0 m
  | Opening_code_id n0 m => opened_code_id r n0 m
  end.

(* The renaming [r] opened at each opening of a list, the first of the
   list first: each opening is of the renaming that the openings
   before it give. *)
Fixpoint opened_all (r : static_renaming) (steps : list static_opening)
    : static_renaming :=
  match steps with
  | [] => r
  | step :: steps => opened_all (opened r step) steps
  end.

(* An opening is apart from a list of symbols and a list of code ids,
   at [r]: its first name is not in the list of its sort, and its
   second name is not in that list relabelled by [r]. *)
Definition opening_apart (r : static_renaming) (symbols : list symbol)
    (code_ids : list code_id) (step : static_opening) : Prop :=
  match step with
  | Opening_symbol n0 m =>
    n0 ∉ symbols ∧ m ∉ map (relabel_symbol r) symbols
  | Opening_code_id n0 m =>
    n0 ∉ code_ids ∧ m ∉ map (relabel_code_id r) code_ids
  end.

(* An opening is outside a list of symbols and a list of code ids:
   neither of its two names is in the list of its sort. *)
Definition opening_outside (symbols : list symbol) (code_ids : list code_id)
    (step : static_opening) : Prop :=
  match step with
  | Opening_symbol n0 m => n0 ∉ symbols ∧ m ∉ symbols
  | Opening_code_id n0 m => n0 ∉ code_ids ∧ m ∉ code_ids
  end.

(* ======================================================================== *)
(* One opening                                                              *)
(* ======================================================================== *)

(* [opened_symbol r n0 m] sends the symbol [n0] to [m], and
   [opened_code_id r n0 m] sends the code id [n0] to [m]. *)
Definition opened_symbol_sends_statement : Prop :=
  ∀ (r : static_renaming) (n0 m : symbol),
    relabel_symbol (opened_symbol r n0 m) n0 = m.

Definition opened_code_id_sends_statement : Prop :=
  ∀ (r : static_renaming) (n0 m : code_id),
    relabel_code_id (opened_code_id r n0 m) n0 = m.

(* The renaming opened at two symbols moves each code id as [r] moves
   it. *)
Definition opened_symbol_code_id_statement : Prop :=
  ∀ (r : static_renaming) (n0 m : symbol) (id : code_id),
    relabel_code_id (opened_symbol r n0 m) id = relabel_code_id r id.

(* The renaming opened at two code ids moves each symbol as [r] moves
   it. *)
Definition opened_code_id_symbol_statement : Prop :=
  ∀ (r : static_renaming) (n0 m : code_id) (s : symbol),
    relabel_symbol (opened_code_id r n0 m) s = relabel_symbol r s.

(* Where [n0] is not in a list of symbols and [m] is not in that list
   relabelled by [r], the renaming opened at [n0] and [m] moves each
   member of the list as [r] moves it. *)
Definition opened_symbol_agrees_statement : Prop :=
  ∀ (r : static_renaming) (n0 m : symbol) (symbols : list symbol),
    n0 ∉ symbols ->
    m ∉ map (relabel_symbol r) symbols ->
    ∀ s : symbol,
      s ∈ symbols ->
      relabel_symbol (opened_symbol r n0 m) s = relabel_symbol r s.

(* Where [n0] is not in a list of code ids and [m] is not in that list
   relabelled by [r], the renaming opened at [n0] and [m] moves each
   member of the list as [r] moves it. *)
Definition opened_code_id_agrees_statement : Prop :=
  ∀ (r : static_renaming) (n0 m : code_id) (code_ids : list code_id),
    n0 ∉ code_ids ->
    m ∉ map (relabel_code_id r) code_ids ->
    ∀ id : code_id,
      id ∈ code_ids ->
      relabel_code_id (opened_code_id r n0 m) id = relabel_code_id r id.

(* Where [r] fixes each member of a list of symbols, and neither [n0]
   nor [m] is in the list, the renaming opened at [n0] and [m] fixes
   each member of the list. *)
Definition opened_symbol_fixes_statement : Prop :=
  ∀ (r : static_renaming) (n0 m : symbol) (symbols : list symbol),
    (∀ s : symbol, s ∈ symbols -> relabel_symbol r s = s) ->
    n0 ∉ symbols ->
    m ∉ symbols ->
    ∀ s : symbol,
      s ∈ symbols -> relabel_symbol (opened_symbol r n0 m) s = s.

(* Where [r] fixes each member of a list of code ids, and neither [n0]
   nor [m] is in the list, the renaming opened at [n0] and [m] fixes
   each member of the list. *)
Definition opened_code_id_fixes_statement : Prop :=
  ∀ (r : static_renaming) (n0 m : code_id) (code_ids : list code_id),
    (∀ id : code_id, id ∈ code_ids -> relabel_code_id r id = id) ->
    n0 ∉ code_ids ->
    m ∉ code_ids ->
    ∀ id : code_id,
      id ∈ code_ids -> relabel_code_id (opened_code_id r n0 m) id = id.

(* ======================================================================== *)
(* A list of openings                                                       *)
(* ======================================================================== *)

(* Where each opening of a list is apart, at [r], from a list of
   symbols and a list of code ids, [opened_all r steps] moves each
   member of the two lists as [r] moves it. The premise is at [r] for
   every opening of the list. *)
Definition opened_all_agrees_statement : Prop :=
  ∀ (r : static_renaming) (symbols : list symbol) (code_ids : list code_id)
    (steps : list static_opening),
    (∀ step : static_opening,
      step ∈ steps -> opening_apart r symbols code_ids step) ->
    (∀ s : symbol,
      s ∈ symbols ->
      relabel_symbol (opened_all r steps) s = relabel_symbol r s)
    ∧ (∀ id : code_id,
        id ∈ code_ids ->
        relabel_code_id (opened_all r steps) id = relabel_code_id r id).

(* Where [r] fixes each member of a list of symbols and of a list of
   code ids, and each opening of a list is outside the two lists,
   [opened_all r steps] fixes each member of the two lists. *)
Definition opened_all_fixes_statement : Prop :=
  ∀ (r : static_renaming) (symbols : list symbol) (code_ids : list code_id)
    (steps : list static_opening),
    (∀ s : symbol, s ∈ symbols -> relabel_symbol r s = s) ->
    (∀ id : code_id, id ∈ code_ids -> relabel_code_id r id = id) ->
    (∀ step : static_opening,
      step ∈ steps -> opening_outside symbols code_ids step) ->
    (∀ s : symbol,
      s ∈ symbols -> relabel_symbol (opened_all r steps) s = s)
    ∧ (∀ id : code_id,
        id ∈ code_ids -> relabel_code_id (opened_all r steps) id = id).

(* ======================================================================== *)
(* A term                                                                   *)
(* ======================================================================== *)

(* Where each opening of a list is apart, at [r], from the list of the
   symbols and the list of the code ids of a term, [opened_all r steps]
   and [r] relabel the term alike. *)
Definition relabel_expr_opened_all_statement : Prop :=
  ∀ (r : static_renaming) (steps : list static_opening) (e : expr),
    (∀ step : static_opening,
      step ∈ steps ->
      opening_apart r (symbols_of_expr e) (code_ids_of_expr e) step) ->
    relabel_expr (opened_all r steps) e = relabel_expr r e.
