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


(* A variant of a term, up to the names that it binds: what carries a
   refinement from the variant to the term.

   Simplify opens a binder at a fresh name: the variable of a [Let],
   the parameters of a handler. So what is shown of its run is shown
   of the term with those names, and not of the term that it was
   given. Once the term with those names is shown to be
   [alpha_equivalent] to the term given (the model's
   nominal/FlambdaAlphaSpec.v), WHICH NOTHING HERE DOES, it is a
   variant of it. The model says that alpha-equivalent terms are
   equivalent under all environments
   ([alpha_equivalent_sound_statement]) and have their code closed
   together ([alpha_equivalent_code_closed_statement]). Three
   statements were lacking to carry a conclusion from a variant to the
   term that was given.
   - [alpha_numbers_in_range_statement]: alpha-equivalent terms have
     their numbers in range together
     (wellformed/FlambdaWellFormedSpec.v, [numbers_in_range]). The
     model has it of a term and its renaming
     ([numbers_in_range_renamed_statement],
     wellformed/FlambdaRangeSpec.v). A state is in range by five
     conditions ([state_in_range], in the same file), and the numbers
     of its term are the one that reads the term; so a state is in
     range with a term exactly when it is with a variant of it.
   - [refines_from_variant_statement]: in every state, what refines
     the variant refines the term.
   - [unit_refines_from_variant_statement]: the same of two units, each
     run on its own from the same imports
     (semantics/FlambdaImportsSpec.v, [unit_refines]). This is the
     form of the conclusion about a whole unit.

   Not here. That a term which Simplify builds at fresh names IS
   alpha-equivalent to the term that it was given: that is for the
   proofs about Simplify, by the rules of [alpha_equivalent]. Of
   those rules, the six that rename a bound name ([Alpha_rename],
   [Alpha_let], [Alpha_let_set], [Alpha_let_cont], [Alpha_handler],
   [Alpha_recursive_handler]) each ask that the code of the term
   renamed is closed and that the renaming fixes its other free
   names; [Alpha_code] asks only that the code is closed; and
   [Alpha_refl], [Alpha_sym], [Alpha_trans] and [Alpha_context] ask
   neither. Nothing is said of a variant of the term that refines
   (the target); the relation is symmetric and the same proof would
   give it. Nothing is said of the static environment at an exit,
   which [refines] does not compare.

   This file names the model only, and it moves to the model with its
   Proofs file. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaSemanticsSpec
  FlambdaNominalSpec FlambdaAlphaSpec FlambdaWellFormedSpec
  FlambdaImportsSpec.
Import ListNotations.

(* Alpha-equivalent terms have their numbers in range together. *)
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

(* So a unit that refines a variant of the source unit refines the
   source unit, each run on its own from the same imports. *)
Definition unit_refines_from_variant_statement : Prop :=
  ∀ (imports : list (symbol * import_class)) (source variant target : expr),
    alpha_equivalent source variant ->
    unit_refines imports variant target ->
    unit_refines imports source target.
