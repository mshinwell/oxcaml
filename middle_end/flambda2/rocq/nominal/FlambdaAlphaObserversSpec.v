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
   same as the second up to bound names, where the code of the two units
   and the code that the static environment binds is closed
   (FlambdaBindersSpec.code_closed,
   FlambdaRunUnderSpec.static_code_closed).

   This file is to be reviewed: the statement.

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
   up to bound names. The code of the first two units and the code that
   [statics] binds is closed. *)
Definition observed_variant_statement : Prop :=
  forall (slots : list value_slot) (statics : static_env) (hp : heap)
    (rd : read_record) (e e' e'' : expr),
    code_closed e = true ->
    code_closed e' = true ->
    static_code_closed statics ->
    alpha_equivalent e' e'' ->
    refines_world (worlds_observed slots) (State e [] [] statics hp rd)
      (State e' [] [] statics hp rd) ->
    refines_world (worlds_observed slots) (State e [] [] statics hp rd)
      (State e'' [] [] statics hp rd).
