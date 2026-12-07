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

(* This file states the judgement of the way up, [rebuilt_under]
   (FlambdaModelExitsSpec.v), at answers that compare two exits by a
   comparison [E] of their values and heaps ([exit_comparison],
   FlambdaRefinesModuloSpec.v). The file is about the model only. README.md
   explains the terms model and way up.

   At [answers_modulo E], the rebuilt term may only leave by the
   continuation of the exit of the term, and [E] must relate the values and
   heap of the exit of the term to those of the exit of the rebuilt term.
   The statements are:
   - these answers have the three properties that the rules of
     FlambdaModelExitsSpec.v ask of answers, for every [E];
   - where [E] is reflexive, a judgement at [answers_same], at which the
     rebuilt term leaves the same world as the term, is one at
     [answers_modulo E];
   - where [E] is reflexive, a judgement at [answers_modulo E] gives the
     refinement modulo [E] of the two terms from the starts of
     [alone_refines_modulo_from], and that of two units under premises on
     the start of the units and the numbers of the source;
   - two terms show that the first of these refinements does not hold from
     every continuation environment.

   The proofs are in FlambdaModelExitsModuloProofs.v. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaValueSpec
  FlambdaHeapSpec FlambdaSemanticsSpec FlambdaExitWorldSpec FlambdaImportsSpec
  FlambdaBindersSpec FlambdaWellFormedSpec FlambdaRangeSpec
  FlambdaRunUnderSpec FlambdaRefinesModuloRenamingSpec
  FlambdaRefinesModuloSpec.
From OxCamlFlambda2Types Require Import FlambdaTypingEnv.
From SimplifyAgainstModel Require Import FlambdaModelExitsSpec.
Import ListNotations.

(* ======================================================================== *)
(* The answers modulo a comparison                                          *)
(* ======================================================================== *)

(* At an exit of the term that leaves the world [w], the rebuilt term may
   only leave by the same continuation, and [E] must relate the values and
   heap of [w] to those of the world that it leaves ([worlds_modulo]). *)
Definition answers_modulo (E : exit_comparison) : answers :=
  fun (_ : env) (w : exit_world) (o : ending) =>
    ∃ w' : exit_world, o = Leaves w' ∧ worlds_modulo E w w'.

(* For every [E], the answers have the three properties that the rules ask
   of answers: [answers_avoid], [answers_stable] and [answers_fail_any]. *)
Definition answers_modulo_avoid_statement : Prop :=
  ∀ (E : exit_comparison) (k : continuation),
    answers_avoid k (answers_modulo E).

Definition answers_modulo_stable_statement : Prop :=
  ∀ (E : exit_comparison) (params : list variable),
    answers_stable params (answers_modulo E).

Definition answers_modulo_fail_any_statement : Prop :=
  ∀ E : exit_comparison, answers_fail_any (answers_modulo E).

(* Where [E] is reflexive, the answers permit the ending that
   [answers_same] permits. *)
Definition answers_same_modulo_statement : Prop :=
  ∀ (E : exit_comparison) (vars : env) (w : exit_world) (o : ending),
    comparison_reflexive E ->
    answers_same vars w o -> answers_modulo E vars w o.

(* Hence, where [E] is reflexive, a judgement at [answers_same] is one at
   [answers_modulo E]. *)
Definition rebuilt_same_modulo_statement : Prop :=
  ∀ (good : Typing_env.t -> static_env -> env -> Prop) (tenv : Typing_env.t)
    (E : exit_comparison) (e e' : expr),
    comparison_reflexive E ->
    rebuilt_under good tenv answers_same e e' ->
    rebuilt_under good tenv (answers_modulo E) e e'.

(* ======================================================================== *)
(* At the answers modulo a comparison: a refinement                         *)
(* ======================================================================== *)

(* [target] refines [source] modulo [E] ([refines_modulo]), each run with
   no continuation bound ([alone]) and the same variables, static
   environment, heap and read record. It is asked from the starts of
   [rebuilt_under]: a start under [tenv] ([starts]), with closed static code
   and in range for [source]. *)
Definition alone_refines_modulo_from
    (good : Typing_env.t -> static_env -> env -> Prop) (tenv : Typing_env.t)
    (E : exit_comparison) (source target : expr) : Prop :=
  ∀ (vars : env) (statics : static_env) (hp : heap) (rd : read_record)
    (valuation : env),
    starts good tenv statics vars valuation ->
    static_code_closed statics ->
    start_in_range source vars statics hp ->
    refines_modulo E (alone source vars statics hp rd)
      (alone target vars statics hp rd).

(* Where [E] is reflexive, a judgement at [answers_modulo E] gives
   [alone_refines_modulo_from]. *)
Definition rebuilt_modulo_refines_alone_statement : Prop :=
  ∀ (good : Typing_env.t -> static_env -> env -> Prop) (tenv : Typing_env.t)
    (E : exit_comparison) (e e' : expr),
    comparison_reflexive E ->
    rebuilt_under good tenv (answers_modulo E) e e' ->
    alone_refines_modulo_from good tenv E e e'.

(* The refinement of [alone_refines_modulo_from] does not hold from every
   continuation environment, even where the code of both terms is closed
   ([code_closed]). The statement gives two terms, the second a rebuilding
   of the first at [answers_modulo E] for every reflexive [E], and a
   continuation environment from which the second refines the first
   neither modulo [exits_equal] nor modulo [exits_modulo_renaming].
   In the proof, each term binds a symbol to a static block with no field,
   of tag 0 in the first term and 1 in the second, and applies a
   continuation to the symbol; the handler applies [Get_tag] to it. *)
(* CR-someday mshinwell: a refinement from every continuation
   environment, which [rebuilt_same_refines_statement] gives at
   [answers_same], is not stated at answers that compare two exits by a
   comparison. It needs answers that also compare the static
   environments of the two exits, and a comparison that the handlers of
   the continuation environment keep. *)
Definition rebuilt_modulo_not_from_conts_statement : Prop :=
  ∃ (e e' : expr) (conts : cont_env) (valuation : env),
    code_closed e = true
    ∧ code_closed e' = true
    ∧ (∀ E : exit_comparison,
        comparison_reflexive E ->
        rebuilt_under good_always Typing_env.create (answers_modulo E) e e')
    ∧ starts good_always Typing_env.create (imports_statics []) [] valuation
    ∧ static_code_closed (imports_statics [])
    ∧ start_in_range e [] (imports_statics []) empty_heap
    ∧ ~ refines_modulo exits_equal
          (State e [] conts (imports_statics []) empty_heap no_reads)
          (State e' [] conts (imports_statics []) empty_heap no_reads)
    ∧ ~ refines_modulo exits_modulo_renaming
          (State e [] conts (imports_statics []) empty_heap no_reads)
          (State e' [] conts (imports_statics []) empty_heap no_reads).

(* ======================================================================== *)
(* Two units                                                                *)
(* ======================================================================== *)

(* Where [E] is reflexive, a judgement at [answers_modulo E] gives the
   refinement modulo [E] of two units with the same imports
   ([unit_refines_modulo]). The statement assumes that the static
   environment of the imports, with no variable bound, is a start under
   [tenv] for some valuation, and that the numbers of the source are in
   range. *)
Definition rebuilt_modulo_unit_statement : Prop :=
  ∀ (good : Typing_env.t -> static_env -> env -> Prop)
    (imports : list (symbol * import_class)) (tenv : Typing_env.t)
    (E : exit_comparison) (source target : expr) (valuation : env),
    comparison_reflexive E ->
    starts good tenv (imports_statics imports) [] valuation ->
    numbers_in_range source = true ->
    rebuilt_under good tenv (answers_modulo E) source target ->
    unit_refines_modulo E imports source target.
