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

(* The relation of the observers is kept when the second of two units
   is replaced by a term that is the same up to bound names.

   The relation is FlambdaExitWorldSpec.refines_world at
   FlambdaObserversSpec.worlds_observed, for a list of value slots. It
   has a direction, from the first unit to the second. An exit of the
   first unit is answered by an exit of the second by the same
   continuation, and every observer of those slots
   (FlambdaObserversSpec.observer), applied to the first exit and to the
   second, comes to two results that
   FlambdaObserversSpec.observed_refines relates, the first to the
   second. The second unit ends only if the first exits or goes wrong.
   The observers are those that the model admits: a way out, or a
   handler with no environment of its own, with no static binding in it,
   which names no symbol and no code id and projects none of the value
   slots.

   Two terms are the same up to bound names when
   FlambdaAlphaSpec.alpha_equivalent relates them: they differ only in
   the variables and the continuations that they bind.
   [observed_variant_statement] says that the relation of the first unit
   and the second holds of the first unit and of every term that is the
   same as the second up to bound names, where the code of the second
   unit and the code that the static environment binds is closed
   (FlambdaBindersSpec.code_closed,
   FlambdaRunUnderSpec.static_code_closed).
   [observed_from_variant_statement] is of the first unit: where the
   relation holds of a term that is the same as the first unit up to
   bound names and of the second unit, it holds of the first unit and
   of the second, where the code of the first unit and the code that
   the static environment binds is closed. Neither statement asks
   anything of the code of the unit that is not replaced.
   FlambdaObserversSpec.refines_under_observers runs two units from
   every continuation environment whose entries are observers of the
   slots, and FlambdaObserversSpec.refines_observed_by from every
   continuation environment whose entries are in a class [O]. In each
   of the two, either unit may be replaced so, with no premise on code
   and none on [O].

   This file is to be reviewed: the statements.

   The proofs are in FlambdaAlphaObserversProofs.v, which needs no
   review. *)

From Stdlib Require Import List.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaValueSpec
  FlambdaSemanticsSpec FlambdaBindersSpec FlambdaExitWorldSpec
  FlambdaRunUnderSpec FlambdaObserversSpec FlambdaAlphaSpec.
Import ListNotations.

(* The relation of the observers at the value slots [slots], from the
   static environment [statics], the heap [hp] and the read record [rd],
   is kept when the second unit is replaced by a term that is the same
   up to bound names. The code of the second unit [e'] and the code
   that [statics] binds is closed. Nothing is asked of the code of the
   first unit. *)
Definition observed_variant_statement : Prop :=
  forall (slots : list value_slot) (statics : static_env) (hp : heap)
    (rd : read_record) (e e' e'' : expr),
    code_closed e' = true ->
    static_code_closed statics ->
    alpha_equivalent e' e'' ->
    refines_world (worlds_observed slots) (State e [] [] statics hp rd)
      (State e' [] [] statics hp rd) ->
    refines_world (worlds_observed slots) (State e [] [] statics hp rd)
      (State e'' [] [] statics hp rd).

(* The same of the first unit. Where [e] and [variant] are the same up
   to bound names and the relation of the observers holds of [variant]
   and [e'], it holds of [e] and [e']. The code of [e] and the code
   that [statics] binds is closed. Nothing is asked of the code of
   [e']. *)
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

(* FlambdaObserversSpec.refines_under_observers runs the two units from
   every continuation environment of observers. Where [source] and
   [variant] are the same up to bound names and that relation holds of
   [variant] and [target], it holds of [source] and [target]. Nothing
   is asked of code. *)
Definition refines_under_observers_from_variant_statement : Prop :=
  forall (slots : list value_slot) (statics : static_env) (hp : heap)
    (rd : read_record) (source variant target : expr),
    alpha_equivalent source variant ->
    refines_under_observers slots statics hp rd variant target ->
    refines_under_observers slots statics hp rd source target.

(* Where [target] and [variant] are the same up to bound names and the
   relation holds of [source] and [variant], it holds of [source] and
   [target]. *)
Definition refines_under_observers_from_target_variant_statement : Prop :=
  forall (slots : list value_slot) (statics : static_env) (hp : heap)
    (rd : read_record) (source target variant : expr),
    alpha_equivalent target variant ->
    refines_under_observers slots statics hp rd source variant ->
    refines_under_observers slots statics hp rd source target.

(* The same two statements of FlambdaObserversSpec.refines_observed_by,
   which runs the two units from every continuation environment whose
   entries are in the class [O]. Nothing is asked of [O]. *)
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
