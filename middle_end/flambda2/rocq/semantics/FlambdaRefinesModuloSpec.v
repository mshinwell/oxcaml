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

(* This file defines refinement and equivalence modulo a comparison of
   exits, and states their laws.

   This file is to be reviewed: the three properties of a relation
   between worlds, [expr_refines_world], [equivalent_world],
   [expr_equivalent_world], [exit_comparison] and its three properties,
   [exits_equal], [worlds_modulo], the four relations modulo a
   comparison, [unit_refines_modulo], and the statements.

   A world is what a run leaves at an exit, and [refines_world R] is
   refinement with the worlds of two exits related by [R]
   (FlambdaExitWorldSpec.v). In this order, this file has:
   - the equivalence at [R], and both relations for two expressions;
   - a comparison of the values and the heaps of two exits, the relation
     between worlds that it gives ([worlds_modulo]), and the refinement
     and the equivalence at that relation;
   - statements that FlambdaSemanticsSpec.refines, the relations of
     FlambdaRefinesModuloRenamingSpec.v and the refinements of
     FlambdaUpToLocationsSpec.v are the relations at three comparisons;
   - the laws of the refinement, of the equivalence and of one step, for
     every [R], with the properties of [R] that a law needs as premises;
   - the refinement of two units modulo a comparison.

   FlambdaContextModuloSpec.v states that a context keeps the refinement
   modulo a comparison. The proofs are in FlambdaRefinesModuloProofs.v. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlOption OxCamlList.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaMapSpec
  FlambdaValueSpec FlambdaSemanticsSpec FlambdaHeapSpec FlambdaNominalSpec
  FlambdaLocationsSpec FlambdaLocationsPrimitiveSpec
  FlambdaLocationsMachineSpec FlambdaExitWorldSpec FlambdaImportsSpec
  FlambdaUpToLocationsSpec FlambdaRefinesModuloRenamingSpec.
Import ListNotations.

(* ======================================================================== *)
(* The relations, with the worlds of two exits related                      *)
(* ======================================================================== *)

(* The next three definitions are three properties that a relation [R]
   between worlds may have. [R] is reflexive when it relates every world
   to itself. *)
Definition worlds_reflexive (R : exit_world -> exit_world -> Prop) : Prop :=
  ∀ w : exit_world, R w w.

(* [R] is symmetric when two worlds that it relates are related in the
   other order too. *)
Definition worlds_symmetric (R : exit_world -> exit_world -> Prop) : Prop :=
  ∀ w w' : exit_world, R w w' -> R w' w.

(* [R] is transitive when it relates a first world to a third where it
   relates the first to a second and the second to the third. *)
Definition worlds_transitive (R : exit_world -> exit_world -> Prop) : Prop :=
  ∀ w1 w2 w3 : exit_world, R w1 w2 -> R w2 w3 -> R w1 w3.

(* The target expression refines the source expression, with the worlds
   of two exits related by [R]. The two expressions run from the same
   environments, static environment, heap and read record, and the state
   of the target refines the state of the source
   (FlambdaExitWorldSpec.refines_world). The definition asks this from
   every such state whose heap binds every location that the state holds
   (FlambdaLocationsMachineSpec.state_locations_bound). That condition
   does not depend on the expression. *)
Definition expr_refines_world (R : exit_world -> exit_world -> Prop)
    (source target : expr) : Prop :=
  ∀ (vars : env) (conts : cont_env) (statics : static_env) (hp : heap)
    (rd : read_record),
    state_locations_bound (State source vars conts statics hp rd) ->
    refines_world R (State source vars conts statics hp rd)
      (State target vars conts statics hp rd).

(* Two states are equivalent, with the worlds of two exits related by
   [R]. This is FlambdaSemanticsSpec.equivalent with [R] where that
   definition asks for the same exit. The first state goes wrong exactly
   when the second does, and diverges exactly when the second does. For
   every world that the first state leaves at an exit, the second state
   leaves a world that [R] relates to it. For every world that the
   second state leaves, the first state leaves a world that [R] relates
   to it. In both, the world of the first state is the first argument
   of [R]. *)
Definition equivalent_world (R : exit_world -> exit_world -> Prop)
    (s s' : state) : Prop :=
  (behaves s Goes_wrong <-> behaves s' Goes_wrong)
  ∧ (behaves s Diverges <-> behaves s' Diverges)
  ∧ (∀ w : exit_world,
      exits_world s w -> ∃ w' : exit_world, exits_world s' w' ∧ R w w')
  ∧ (∀ w' : exit_world,
      exits_world s' w' -> ∃ w : exit_world, exits_world s w ∧ R w w').

(* Two expressions are equivalent, with the worlds of two exits related
   by [R]. Their two states are equivalent from the same environments,
   static environment, heap and read record, where the heap binds every
   location that the state holds. *)
Definition expr_equivalent_world (R : exit_world -> exit_world -> Prop)
    (e e' : expr) : Prop :=
  ∀ (vars : env) (conts : cont_env) (statics : static_env) (hp : heap)
    (rd : read_record),
    state_locations_bound (State e vars conts statics hp rd) ->
    equivalent_world R (State e vars conts statics hp rd)
      (State e' vars conts statics hp rd).

(* ======================================================================== *)
(* Modulo a comparison of exits                                             *)
(* ======================================================================== *)

(* A comparison of two exits is a relation between the values and the
   heap of the first exit and the values and the heap of the second. *)
Definition exit_comparison : Type :=
      list value -> heap -> list value -> heap -> Prop.

(* The next three definitions are the same three properties for a
   comparison [E]: reflexive, symmetric and transitive. *)
Definition comparison_reflexive (E : exit_comparison) : Prop :=
  ∀ (vs : list value) (hp : heap), E vs hp vs hp.

Definition comparison_symmetric (E : exit_comparison) : Prop :=
  ∀ (vs : list value) (hp : heap) (vs' : list value) (hp' : heap),
    E vs hp vs' hp' -> E vs' hp' vs hp.

Definition comparison_transitive (E : exit_comparison) : Prop :=
  ∀ (vs1 : list value) (hp1 : heap) (vs2 : list value) (hp2 : heap)
    (vs3 : list value) (hp3 : heap),
    E vs1 hp1 vs2 hp2 -> E vs2 hp2 vs3 hp3 -> E vs1 hp1 vs3 hp3.

(* This comparison asks for the same values and the same heap. With the
   same continuation, which [worlds_modulo] asks for, it is the
   comparison that [refines] makes of two exits. *)
Definition exits_equal : exit_comparison :=
  fun (vs : list value) (hp : heap) (vs' : list value) (hp' : heap) =>
    vs = vs' ∧ hp = hp'.

(* This is the relation between worlds that a comparison [E] gives. The
   two worlds have the same continuation, and [E] relates the values and
   the heap of the first to the values and the heap of the second. The
   static environments and the read records are not compared. *)
Definition worlds_modulo (E : exit_comparison) (w w' : exit_world) : Prop :=
  exit_cont w = exit_cont w'
  ∧ E (exit_values w) (exit_heap w) (exit_values w') (exit_heap w').

(* The next four definitions are the refinement and the equivalence, of
   two states and of two expressions, at the relation between worlds
   that [E] gives. *)
Definition refines_modulo (E : exit_comparison) : state -> state -> Prop :=
  refines_world (worlds_modulo E).

Definition expr_refines_modulo (E : exit_comparison) : expr -> expr -> Prop :=
  expr_refines_world (worlds_modulo E).

Definition equivalent_modulo (E : exit_comparison) : state -> state -> Prop :=
  equivalent_world (worlds_modulo E).

Definition expr_equivalent_modulo (E : exit_comparison)
    : expr -> expr -> Prop :=
  expr_equivalent_world (worlds_modulo E).

(* [worlds_modulo E] is reflexive where [E] is, symmetric where [E] is,
   and transitive where [E] is. Where [E] is reflexive, [worlds_modulo E]
   relates every two worlds that have the same continuation, values and
   heap (FlambdaExitWorldSpec.same_exit). *)
Definition worlds_modulo_properties_statement : Prop :=
  ∀ E : exit_comparison,
    (comparison_reflexive E -> worlds_reflexive (worlds_modulo E))
    ∧ (comparison_symmetric E -> worlds_symmetric (worlds_modulo E))
    ∧ (comparison_transitive E -> worlds_transitive (worlds_modulo E))
    ∧ (comparison_reflexive E ->
       ∀ w w' : exit_world, same_exit w w' -> worlds_modulo E w w').

(* ======================================================================== *)
(* Three comparisons, and the relations that they give                      *)
(* ======================================================================== *)

(* At [exits_equal], the refinement of two states holds exactly when
   [refines] does, and their equivalence holds exactly when
   FlambdaSemanticsSpec.equivalent does. *)
Definition refines_modulo_equal_statement : Prop :=
  ∀ source target : state,
    refines_modulo exits_equal source target <-> refines source target.

Definition equivalent_modulo_equal_statement : Prop :=
  ∀ s s' : state, equivalent_modulo exits_equal s s' <-> equivalent s s'.

(* At FlambdaRefinesModuloRenamingSpec.exits_modulo_renaming, each of
   the four relations holds exactly when the relation of that file
   does. *)
Definition refines_modulo_renaming_modulo_statement : Prop :=
  ∀ source target : state,
    refines_modulo exits_modulo_renaming source target
    <-> refines_modulo_renaming source target.

Definition expr_refines_modulo_renaming_modulo_statement : Prop :=
  ∀ source target : expr,
    expr_refines_modulo exits_modulo_renaming source target
    <-> expr_refines_modulo_renaming source target.

Definition equivalent_modulo_renaming_modulo_statement : Prop :=
  ∀ s s' : state,
    equivalent_modulo exits_modulo_renaming s s'
    <-> equivalent_modulo_renaming s s'.

Definition expr_equivalent_modulo_renaming_modulo_statement : Prop :=
  ∀ e e' : expr,
    expr_equivalent_modulo exits_modulo_renaming e e'
    <-> expr_equivalent_modulo_renaming e e'.

(* At FlambdaUpToLocationsSpec.exits_up_to_locations, each of the two
   refinements holds exactly when the refinement of that file does. *)
Definition refines_up_to_locations_modulo_statement : Prop :=
  ∀ source target : state,
    refines_modulo exits_up_to_locations source target
    <-> refines_up_to_locations source target.

Definition expr_refines_up_to_locations_modulo_statement : Prop :=
  ∀ source target : expr,
    expr_refines_modulo exits_up_to_locations source target
    <-> expr_refines_up_to_locations source target.

(* Each of the three comparisons is reflexive, symmetric and
   transitive. *)
Definition comparisons_are_equivalences_statement : Prop :=
  (comparison_reflexive exits_equal
   ∧ comparison_symmetric exits_equal
   ∧ comparison_transitive exits_equal)
  ∧ (comparison_reflexive exits_modulo_renaming
     ∧ comparison_symmetric exits_modulo_renaming
     ∧ comparison_transitive exits_modulo_renaming)
  ∧ (comparison_reflexive exits_up_to_locations
     ∧ comparison_symmetric exits_up_to_locations
     ∧ comparison_transitive exits_up_to_locations).

(* ======================================================================== *)
(* The laws of the refinement                                               *)
(* ======================================================================== *)

(* Where [R] is reflexive, every state refines itself at [R]. *)
Definition refines_world_refl_statement : Prop :=
  ∀ (R : exit_world -> exit_world -> Prop) (s : state),
    worlds_reflexive R -> refines_world R s s.

(* Where [R] is transitive, two refinements at [R] compose to a
   refinement at [R]. FlambdaExitWorldSpec.refines_world_trans_statement
   composes two refinements at two relations, to a refinement at the
   composite of the two. *)
Definition refines_world_transitive_statement : Prop :=
  ∀ (R : exit_world -> exit_world -> Prop) (s1 s2 s3 : state),
    worlds_transitive R ->
    refines_world R s1 s2 -> refines_world R s2 s3 -> refines_world R s1 s3.

(* The next two statements are the same two laws for expressions. *)
Definition expr_refines_world_refl_statement : Prop :=
  ∀ (R : exit_world -> exit_world -> Prop) (e : expr),
    worlds_reflexive R -> expr_refines_world R e e.

Definition expr_refines_world_trans_statement : Prop :=
  ∀ (R : exit_world -> exit_world -> Prop) (e1 e2 e3 : expr),
    worlds_transitive R ->
    expr_refines_world R e1 e2 ->
    expr_refines_world R e2 e3 ->
    expr_refines_world R e1 e3.

(* Take a relation [R] that relates every two worlds with the same
   continuation, values and heap ([same_exit]). Where the target refines
   the source by [refines], it refines it at [R]. The second statement
   is the same for two expressions. Its premise is
   FlambdaSemanticsSpec.expr_refines, which is asked from every state.
   Its conclusion is asked from the states whose heaps bind every
   location that they hold. *)
Definition refines_world_of_refines_statement : Prop :=
  ∀ (R : exit_world -> exit_world -> Prop) (source target : state),
    (∀ w w' : exit_world, same_exit w w' -> R w w') ->
    refines source target -> refines_world R source target.

Definition expr_refines_world_of_expr_refines_statement : Prop :=
  ∀ (R : exit_world -> exit_world -> Prop) (source target : expr),
    (∀ w w' : exit_world, same_exit w w' -> R w w') ->
    expr_refines source target -> expr_refines_world R source target.

(* ======================================================================== *)
(* The laws of the equivalence                                              *)
(* ======================================================================== *)

(* The equivalence at [R] is reflexive where [R] is, symmetric where [R]
   is, and transitive where [R] is. *)
Definition equivalent_world_refl_statement : Prop :=
  ∀ (R : exit_world -> exit_world -> Prop) (s : state),
    worlds_reflexive R -> equivalent_world R s s.

Definition equivalent_world_sym_statement : Prop :=
  ∀ (R : exit_world -> exit_world -> Prop) (s s' : state),
    worlds_symmetric R -> equivalent_world R s s' -> equivalent_world R s' s.

Definition equivalent_world_trans_statement : Prop :=
  ∀ (R : exit_world -> exit_world -> Prop) (s1 s2 s3 : state),
    worlds_transitive R ->
    equivalent_world R s1 s2 ->
    equivalent_world R s2 s3 ->
    equivalent_world R s1 s3.

(* Where [R] relates every two worlds with the same continuation, values
   and heap, two states that are equivalent by
   FlambdaSemanticsSpec.equivalent are equivalent at [R]. *)
Definition equivalent_world_of_equivalent_statement : Prop :=
  ∀ (R : exit_world -> exit_world -> Prop) (s s' : state),
    (∀ w w' : exit_world, same_exit w w' -> R w w') ->
    equivalent s s' -> equivalent_world R s s'.

(* Take two states that are equivalent at [R]. The second refines the
   first at [R]. Where [R] is symmetric, the first refines the second at
   [R] as well. *)
Definition equivalent_world_refines_statement : Prop :=
  ∀ (R : exit_world -> exit_world -> Prop) (s s' : state),
    equivalent_world R s s' ->
    refines_world R s s' ∧ (worlds_symmetric R -> refines_world R s' s).

(* Where the second of two states refines the first at [R], and the
   first refines the second at [R], the two states are equivalent at
   [R]. This holds for every [R]. *)
Definition refines_world_antisymmetric_statement : Prop :=
  ∀ (R : exit_world -> exit_world -> Prop) (s s' : state),
    refines_world R s s' -> refines_world R s' s -> equivalent_world R s s'.

(* ======================================================================== *)
(* One step                                                                 *)
(* ======================================================================== *)

(* Where [R] is reflexive, a state and the state that it steps to are
   equivalent at [R]. *)
Definition step_equivalent_world_statement : Prop :=
  ∀ (R : exit_world -> exit_world -> Prop) (s s' : state),
    worlds_reflexive R -> step s = Step s' -> equivalent_world R s s'.

(* Where the source steps to a state, the target refines the source
   exactly when it refines that state. Where the target steps to a
   state, the target refines the source exactly when that state does.
   Both statements hold for every [R]. *)
Definition refines_world_source_steps_statement : Prop :=
  ∀ (R : exit_world -> exit_world -> Prop) (source source' target : state),
    step source = Step source' ->
    (refines_world R source target <-> refines_world R source' target).

Definition refines_world_target_steps_statement : Prop :=
  ∀ (R : exit_world -> exit_world -> Prop) (source target target' : state),
    step target = Step target' ->
    (refines_world R source target <-> refines_world R source target').

(* Where the source goes wrong, every target refines it, at every
   [R]. *)
Definition goes_wrong_refines_world_statement : Prop :=
  ∀ (R : exit_world -> exit_world -> Prop) (source target : state),
    behaves source Goes_wrong -> refines_world R source target.

(* ======================================================================== *)
(* Two units                                                                *)
(* ======================================================================== *)

(* This is FlambdaImportsSpec.unit_refines with the refinement modulo
   [E]. The source and the target are each run on their own, from the
   static environment of one list of imported symbols with their
   classes, with no variable and no continuation bound, the empty heap
   and no reads. The target refines the source modulo [E] from these
   two states. As [unit_refines], the definition compares the
   continuations, the values and the heaps of two exits. Where a value
   of an exit is a symbol, it does not compare what the two static
   environments bind the symbol to. *)
(* CR-someday mshinwell: What a statement of a whole unit is to conclude
   where a pass deletes cells that nothing reaches is not decided
   (decision D40). *)
Definition unit_refines_modulo (E : exit_comparison)
    (imports : list (symbol * import_class)) (source target : expr) : Prop :=
  refines_modulo E
    (State source [] [] (imports_statics imports) empty_heap no_reads)
    (State target [] [] (imports_statics imports) empty_heap no_reads).

(* Where [E] is reflexive and the target refines the source by
   [unit_refines] for some imports, the target refines the source
   modulo [E] for the same imports. *)
Definition unit_refines_modulo_of_unit_refines_statement : Prop :=
  ∀ (E : exit_comparison) (imports : list (symbol * import_class))
    (source target : expr),
    comparison_reflexive E ->
    unit_refines imports source target ->
    unit_refines_modulo E imports source target.

(* At [exits_equal], the refinement of two units holds exactly when
   [unit_refines] does. *)
Definition unit_refines_modulo_equal_statement : Prop :=
  ∀ (imports : list (symbol * import_class)) (source target : expr),
    unit_refines_modulo exits_equal imports source target
    <-> unit_refines imports source target.

(* At FlambdaRefinesModuloRenamingSpec.exits_modulo_renaming, the
   refinement of two units holds exactly when the second unit refines
   the first modulo a renaming of locations, each run on its own. *)
Definition unit_refines_modulo_renaming_statement : Prop :=
  ∀ (imports : list (symbol * import_class)) (source target : expr),
    unit_refines_modulo exits_modulo_renaming imports source target
    <-> refines_modulo_renaming
          (State source [] [] (imports_statics imports) empty_heap no_reads)
          (State target [] [] (imports_statics imports) empty_heap no_reads).
