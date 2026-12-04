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

(* The judgement of Simplify on a rebuilt term, at answers that compare
   two exits by a comparison.

   This file names the model only; it moves to the model's folder
   later. It is to be reviewed: [answers_modulo],
   [alone_refines_modulo_from], and the statements.

   FlambdaModelExitsSpec.rebuilt_under compares a term with its rebuilt
   term. Its answers say, for an exit of the term, how the rebuilt term
   may end. At [answers_same] the rebuilt term may only leave the world
   that the term leaves. At [answers_modulo E] of this file it may only
   leave by the same continuation, with values and a heap to which the
   comparison [E] relates those of the term
   (FlambdaRefinesModuloSpec.exit_comparison). In this order:
   - the answers have the three properties that the rules of
     FlambdaModelExitsSpec.v ask of answers, for every [E];
   - where [E] is reflexive, a judgement at [answers_same] is one at
     [answers_modulo E];
   - where [E] is reflexive, a judgement at [answers_modulo E] gives the
     refinement modulo [E] of the two terms run with no continuation
     bound, from the starts of the judgement, and of two units;
   - two terms show that this refinement does not hold from every
     continuation environment.

   The proofs are in FlambdaModelExitsModuloProofs.v. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaValueSpec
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

(* For an exit of the term that leaves the world [w], these answers
   permit the rebuilt term to leave a world [w'] with the same
   continuation, where [E] relates the values and the heap of [w] to
   those of [w'] (FlambdaRefinesModuloSpec.worlds_modulo). They permit
   no other ending: they never permit [Fails], and where [E] relates
   nothing to the exit of the term they permit no ending. The static
   environments and the read records of the two worlds may differ,
   including at FlambdaRefinesModuloSpec.exits_equal; [answers_same]
   permits neither difference. *)
Definition answers_modulo (E : exit_comparison) : answers :=
  fun (_ : env) (w : exit_world) (o : ending) =>
    ∃ w' : exit_world, o = Leaves w' ∧ worlds_modulo E w w'.

(* The answers have the three properties that the rules ask of
   answers, for every [E]. An ending that they permit is an exit by the
   continuation of the exit of the term, so they never answer an exit
   by another continuation with an exit by [k]
   (FlambdaModelExitsSpec.answers_avoid). They do not depend on the
   variables ([answers_stable]). They never permit [Fails]
   ([answers_fail_any]). *)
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

(* So, where [E] is reflexive, a judgement at [answers_same] is a
   judgement at [answers_modulo E], of the same two terms under the same
   environment. *)
Definition rebuilt_same_modulo_statement : Prop :=
  ∀ (good : Typing_env.t -> static_env -> env -> Prop) (tenv : Typing_env.t)
    (E : exit_comparison) (e e' : expr),
    comparison_reflexive E ->
    rebuilt_under good tenv answers_same e e' ->
    rebuilt_under good tenv (answers_modulo E) e e'.

(* ======================================================================== *)
(* At the answers modulo a comparison: a refinement                         *)
(* ======================================================================== *)

(* The target refines the source modulo [E]
   (FlambdaRefinesModuloSpec.refines_modulo), each run with the same
   variables, static environment, heap and read record, and with no
   continuation bound, so that an application of a continuation that
   the term does not bind is an exit. The definition asks this from the
   starts of [rebuilt_under]: the machine binds the variables that may
   occur in terms, a valuation that is [good] satisfies [tenv] strictly
   and gives those variables the values that the machine has for them
   (FlambdaModelExitsSpec.starts), the static code is closed, and the
   start is in range for the source ([start_in_range]). *)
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

(* Where [E] is reflexive and [e'] is a rebuilding of [e] at
   [answers_modulo E], [e'] refines [e] modulo [E] from the starts of
   [alone_refines_modulo_from]. *)
Definition rebuilt_modulo_refines_alone_statement : Prop :=
  ∀ (good : Typing_env.t -> static_env -> env -> Prop) (tenv : Typing_env.t)
    (E : exit_comparison) (e e' : expr),
    comparison_reflexive E ->
    rebuilt_under good tenv (answers_modulo E) e e' ->
    alone_refines_modulo_from good tenv E e e'.

(* That refinement does not hold from every continuation environment,
   including where the code of both terms is closed
   (FlambdaBindersSpec.code_closed). There are two terms, the second a
   rebuilding of the first at [answers_modulo E] for every reflexive
   [E], a continuation environment, and a start of the judgement, such
   that the second term does not refine the first from that
   continuation environment: neither modulo [exits_equal] nor modulo a
   renaming of locations. In the proof, each term binds one symbol to
   a static block with no field and applies a continuation to the
   symbol; the block of the first term has the tag 0 and that of the
   second the tag 1. Run with no continuation bound, the two terms
   leave the same continuation, values and heap. The continuation
   environment binds the continuation to a handler that applies
   [Get_tag] to its parameter and leaves with the result, which is 0
   for the first term and 1 for the second. *)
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

(* Take the static environment of the imports of a unit, with no
   variable bound, and suppose that some valuation makes them a start
   under [tenv] ([starts]; the valuation need not be the variables of
   the machine, which are none). Suppose that the numbers of the source
   unit are in range. Where [E] is reflexive and the target is a
   rebuilding of the source under [tenv] at [answers_modulo E], the
   target unit refines the source unit modulo [E]
   (FlambdaRefinesModuloSpec.unit_refines_modulo). *)
Definition rebuilt_modulo_unit_statement : Prop :=
  ∀ (good : Typing_env.t -> static_env -> env -> Prop)
    (imports : list (symbol * import_class)) (tenv : Typing_env.t)
    (E : exit_comparison) (source target : expr) (valuation : env),
    comparison_reflexive E ->
    starts good tenv (imports_statics imports) [] valuation ->
    numbers_in_range source = true ->
    rebuilt_under good tenv (answers_modulo E) source target ->
    unit_refines_modulo E imports source target.
