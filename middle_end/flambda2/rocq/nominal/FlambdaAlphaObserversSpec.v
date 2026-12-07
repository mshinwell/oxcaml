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

(* Replacing a unit by an alpha-equivalent term keeps the observer relations.
   The README.md of middle_end/flambda2/rocq/ explains observers and
   alpha-equivalence.

   The first two statements are about [refines_world] at [worlds_observed],
   with the units run with no variable and no continuation bound. They
   assume that the code that the static environment binds and the code of
   one unit are closed ([static_code_closed], [code_closed]). The other four
   are about [refines_under_observers] and [refines_observed_by], which run
   the units from every continuation environment of observers, or of members
   of a class [O].

   The proofs are in FlambdaAlphaObserversProofs.v. *)

From Stdlib Require Import List.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaValueSpec
  FlambdaSemanticsSpec FlambdaBindersSpec FlambdaExitWorldSpec
  FlambdaRunUnderSpec FlambdaObserversSpec FlambdaAlphaSpec.
Import ListNotations.

(* The relation of the observers at [slots] is kept when the second unit
   [e'] is replaced by an alpha-equivalent term [e'']. The theorem assumes
   that the code of [e'] and the code that [statics] binds are closed. *)
Definition observed_variant_statement : Prop :=
  forall (slots : list value_slot) (statics : static_env) (hp : heap)
    (rd : read_record) (e e' e'' : expr),
    (* CR-someday mshinwell: These two statements leave out runs where the
       initial static environment binds code that is not closed, or where
       the code of [e'] here or [e] in [observed_from_variant_statement]
       is not closed. *)
    code_closed e' = true ->
    static_code_closed statics ->
    alpha_equivalent e' e'' ->
    refines_world (worlds_observed slots) (State e [] [] statics hp rd)
      (State e' [] [] statics hp rd) ->
    refines_world (worlds_observed slots) (State e [] [] statics hp rd)
      (State e'' [] [] statics hp rd).

(* If the relation holds of [variant] and [e'], and [e] is alpha-equivalent
   to [variant], it holds of [e] and [e']. The theorem assumes that the code
   of [e] and the code that [statics] binds are closed. *)
Definition observed_from_variant_statement : Prop :=
  forall (slots : list value_slot) (statics : static_env) (hp : heap)
    (rd : read_record) (e variant e' : expr),
    code_closed e = true ->
    static_code_closed statics ->
    alpha_equivalent e variant ->
    refines_world (worlds_observed slots)
      (State variant [] [] statics hp rd) (State e' [] [] statics hp rd) ->
    refines_world (worlds_observed slots) (State e [] [] statics hp rd)
      (State e' [] [] statics hp rd).

(* If [refines_under_observers] holds of [variant] and [target], and
   [source] is alpha-equivalent to [variant], it holds of [source] and
   [target]. *)
Definition refines_under_observers_from_variant_statement : Prop :=
  forall (slots : list value_slot) (statics : static_env) (hp : heap)
    (rd : read_record) (source variant target : expr),
    alpha_equivalent source variant ->
    refines_under_observers slots statics hp rd variant target ->
    refines_under_observers slots statics hp rd source target.

(* [refines_under_observers] holds of [source] and [target] if it holds of
   [source] and [variant], and [target] is alpha-equivalent to [variant]. *)
Definition refines_under_observers_from_target_variant_statement : Prop :=
  forall (slots : list value_slot) (statics : static_env) (hp : heap)
    (rd : read_record) (source target variant : expr),
    alpha_equivalent target variant ->
    refines_under_observers slots statics hp rd source variant ->
    refines_under_observers slots statics hp rd source target.

(* Both statements also hold for [refines_observed_by], at every class [O]. *)
Definition refines_observed_by_from_variant_statement : Prop :=
  forall (O : cont_value -> Prop) (statics : static_env) (hp : heap)
    (rd : read_record) (source variant target : expr),
    alpha_equivalent source variant ->
    refines_observed_by O statics hp rd variant target ->
    refines_observed_by O statics hp rd source target.

Definition refines_observed_by_from_target_variant_statement : Prop :=
  forall (O : cont_value -> Prop) (statics : static_env) (hp : heap)
    (rd : read_record) (source target variant : expr),
    alpha_equivalent target variant ->
    refines_observed_by O statics hp rd source variant ->
    refines_observed_by O statics hp rd source target.
