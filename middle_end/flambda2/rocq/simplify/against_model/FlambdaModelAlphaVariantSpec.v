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


(* Three statements of the model that carry a refinement from a variant of a
   term to the term. A variant of a term is a term [alpha_equivalent] to it
   (nominal/FlambdaAlphaSpec.v): the same term up to the names that it binds.
   Simplify opens a binder at a fresh name: the variable of a [Let], the
   parameters of a handler. So what is shown of its run is shown of the term
   with those names, and not of the term that it was given. The model says
   that alpha-equivalent terms are equivalent under all environments
   ([alpha_equivalent_sound_statement]) and have their code closed together
   ([alpha_equivalent_code_closed_statement]). This file adds:
   - [alpha_numbers_in_range_statement], by which a state is in range
     ([state_in_range], wellformed/FlambdaRangeSpec.v) with a term exactly
     when it is with a variant of it;
   - [refines_from_variant_statement]: in every state, what refines a variant
     refines the term;
   - [unit_refines_from_variant_statement]: the same for whole units
     ([unit_refines], semantics/FlambdaImportsSpec.v).
   README.md explains what the model is. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaSemanticsSpec
  FlambdaNominalSpec FlambdaAlphaSpec FlambdaWellFormedSpec
  FlambdaImportsSpec.
Import ListNotations.

(* Alpha-equivalent terms have their numbers in range together
   ([numbers_in_range], wellformed/FlambdaWellFormedSpec.v). *)
Definition alpha_numbers_in_range_statement : Prop :=
  ∀ e e' : expr,
    alpha_equivalent e e' -> numbers_in_range e = numbers_in_range e'.

(* In every state, a term that refines a variant of the source refines
   the source. *)
Definition refines_from_variant_statement : Prop :=
  ∀ (source variant target : expr) (vars : env) (conts : cont_env)
    (statics : static_env) (hp : heap) (rd : read_record),
    alpha_equivalent source variant ->
    refines (State variant vars conts statics hp rd)
      (State target vars conts statics hp rd) ->
    refines (State source vars conts statics hp rd)
      (State target vars conts statics hp rd).

(* A unit that refines a variant of the source unit refines the source
   unit, each run on its own from the same imports. *)
Definition unit_refines_from_variant_statement : Prop :=
  ∀ (imports : list (symbol * import_class)) (source variant target : expr),
    alpha_equivalent source variant ->
    unit_refines imports variant target ->
    unit_refines imports source target.
