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


(* In a refinement that compares the worlds of two exits, a term may be
   replaced by a term that is the same up to bound names.

   This file is to be reviewed: [kept_by_match_of_first],
   [kept_by_match_of_second], and the statements.

   From one start, an exit of one of two terms that
   FlambdaAlphaSpec.alpha_equivalent relates is answered by an exit of
   the other in a world that matches
   (FlambdaAlphaExitsSpec.exits_world_match_statement). The static
   environments of two worlds that match need not bind equal code. So:
   - FlambdaExitWorldSpec.refines_world at a relation [R] between two
     worlds is kept where [R] does not tell a world from a world that
     matches it, in the place of the term that is replaced. This is the
     one premise for every relation that reads the world of an exit. At
     the relation that asks for equal worlds it does not hold, and a
     statement gives two terms for which the refinement is not kept;
   - FlambdaRefinesModuloSpec.worlds_modulo of a comparison [E] has the
     premise, for every [E]. So the relations modulo [E] are kept with
     no premise on [E], and so are those modulo a renaming of locations.
   But for those two statements, the statements come in the pairs of
   FlambdaAlphaRefinesSpec.v: [..._from_variant] and
   [..._from_target_variant].
   The proofs are in FlambdaAlphaRefinesModuloProofs.v. *)

From Stdlib Require Import ZArith List.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaValueSpec
  FlambdaSemanticsSpec FlambdaHeapSpec FlambdaImportsSpec
  FlambdaExitWorldSpec FlambdaLocationsSpec FlambdaLocationsMachineSpec
  FlambdaNominalSpec FlambdaAlphaSpec FlambdaAlphaExitsSpec
  FlambdaRefinesModuloRenamingSpec FlambdaRefinesModuloSpec
  FlambdaRefinesModuloRenamingFixingSpec FlambdaContextModuloSpec
  FlambdaAlphaRefinesSpec.
Import ListNotations.

(* ======================================================================== *)
(* At a relation between two worlds                                         *)
(* ======================================================================== *)

(* Where [world_match w v] holds and [R] relates [w] to [w'], [R]
   relates [v] to [w']. FlambdaAlphaExitsSpec.world_match asks that the
   two worlds have equal continuations, values, heaps, read records and
   statically allocated values, and that the code of their static
   environments is paired in order, with equal code ids, each pair
   accepted by FlambdaCompareSpec.code_eqb. *)
Definition kept_by_match_of_first (R : exit_world -> exit_world -> Prop)
    : Prop :=
  ∀ w v w' : exit_world, world_match w v -> R w w' -> R v w'.

(* Where [world_match w' v'] holds and [R] relates [w] to [w'], [R]
   relates [w] to [v']. *)
Definition kept_by_match_of_second (R : exit_world -> exit_world -> Prop)
    : Prop :=
  ∀ w w' v' : exit_world, world_match w' v' -> R w w' -> R w v'.

(* The two states have the same environments, static environment, heap
   and read record. Where [R] has [kept_by_match_of_first], [source]
   and [variant] are the same up to bound names, and the state of
   [target] refines the state of [variant] with the worlds of two exits
   related by [R], the state of [target] refines the state of [source]
   so. *)
Definition refines_world_from_variant_statement : Prop :=
  ∀ (R : exit_world -> exit_world -> Prop) (source variant target : expr)
    (vars : env) (conts : cont_env) (statics : static_env) (hp : heap)
    (rd : read_record),
    kept_by_match_of_first R ->
    alpha_equivalent source variant ->
    refines_world R (State variant vars conts statics hp rd)
      (State target vars conts statics hp rd) ->
    refines_world R (State source vars conts statics hp rd)
      (State target vars conts statics hp rd).

(* Where [R] has [kept_by_match_of_second], [target] and [variant] are
   the same up to bound names, and the state of [variant] refines the
   state of [source] with the worlds of two exits related by [R], the
   state of [target] refines the state of [source] so. *)
Definition refines_world_from_target_variant_statement : Prop :=
  ∀ (R : exit_world -> exit_world -> Prop) (source target variant : expr)
    (vars : env) (conts : cont_env) (statics : static_env) (hp : heap)
    (rd : read_record),
    kept_by_match_of_second R ->
    alpha_equivalent target variant ->
    refines_world R (State source vars conts statics hp rd)
      (State variant vars conts statics hp rd) ->
    refines_world R (State source vars conts statics hp rd)
      (State target vars conts statics hp rd).

(* The premise on [R] cannot be left out. At the relation that asks for
   equal worlds, there are two terms that are the same up to bound
   names, such that the second, run on its own from the empty static
   environment and the empty heap, refines itself, and does not refine
   the first. *)
Definition refines_world_same_world_not_from_variant_statement : Prop :=
  ∃ source variant : expr,
    alpha_equivalent source variant
    ∧ refines_world eq
        (State variant [] [] empty_static_env empty_heap no_reads)
        (State variant [] [] empty_static_env empty_heap no_reads)
    ∧ ~ refines_world eq
          (State source [] [] empty_static_env empty_heap no_reads)
          (State variant [] [] empty_static_env empty_heap no_reads).

(* The same two statements of
   FlambdaRefinesModuloSpec.equivalent_world. Both clauses of that
   definition about exits give [R] the world of the first state first,
   so each statement has one premise on [R]. Where [R] has
   [kept_by_match_of_first], [e] and [variant] are the same up to bound
   names, and the states of [variant] and [e'] are equivalent with the
   worlds of two exits related by [R], the states of [e] and [e'] are
   equivalent so. *)
Definition equivalent_world_from_variant_statement : Prop :=
  ∀ (R : exit_world -> exit_world -> Prop) (e variant e' : expr)
    (vars : env) (conts : cont_env) (statics : static_env) (hp : heap)
    (rd : read_record),
    kept_by_match_of_first R ->
    alpha_equivalent e variant ->
    equivalent_world R (State variant vars conts statics hp rd)
      (State e' vars conts statics hp rd) ->
    equivalent_world R (State e vars conts statics hp rd)
      (State e' vars conts statics hp rd).

(* Where [R] has [kept_by_match_of_second], [e'] and [variant] are the
   same up to bound names, and the states of [e] and [variant] are
   equivalent with the worlds of two exits related by [R], the states
   of [e] and [e'] are equivalent so. *)
Definition equivalent_world_from_target_variant_statement : Prop :=
  ∀ (R : exit_world -> exit_world -> Prop) (e e' variant : expr)
    (vars : env) (conts : cont_env) (statics : static_env) (hp : heap)
    (rd : read_record),
    kept_by_match_of_second R ->
    alpha_equivalent e' variant ->
    equivalent_world R (State e vars conts statics hp rd)
      (State variant vars conts statics hp rd) ->
    equivalent_world R (State e vars conts statics hp rd)
      (State e' vars conts statics hp rd).

(* The same four statements of two expressions
   (FlambdaRefinesModuloSpec.expr_refines_world and
   expr_equivalent_world), each with the premise on [R] of its
   statement of two states. The two definitions ask the relation from
   every state whose heap binds every location that the state holds.
   That condition does not read the term of the state. *)
Definition expr_refines_world_from_variant_statement : Prop :=
  ∀ (R : exit_world -> exit_world -> Prop) (source variant target : expr),
    kept_by_match_of_first R ->
    alpha_equivalent source variant ->
    expr_refines_world R variant target ->
    expr_refines_world R source target.

Definition expr_refines_world_from_target_variant_statement : Prop :=
  ∀ (R : exit_world -> exit_world -> Prop) (source target variant : expr),
    kept_by_match_of_second R ->
    alpha_equivalent target variant ->
    expr_refines_world R source variant ->
    expr_refines_world R source target.

Definition expr_equivalent_world_from_variant_statement : Prop :=
  ∀ (R : exit_world -> exit_world -> Prop) (e variant e' : expr),
    kept_by_match_of_first R ->
    alpha_equivalent e variant ->
    expr_equivalent_world R variant e' ->
    expr_equivalent_world R e e'.

Definition expr_equivalent_world_from_target_variant_statement : Prop :=
  ∀ (R : exit_world -> exit_world -> Prop) (e e' variant : expr),
    kept_by_match_of_second R ->
    alpha_equivalent e' variant ->
    expr_equivalent_world R e variant ->
    expr_equivalent_world R e e'.

(* ======================================================================== *)
(* Modulo a comparison of exits                                             *)
(* ======================================================================== *)

(* FlambdaRefinesModuloSpec.worlds_modulo of a comparison [E] asks
   that the two worlds have equal continuations, and gives [E] the
   values and the heaps of the two. Two worlds that match have equal
   continuations, values and heaps. So, for every [E], the relation has
   [kept_by_match_of_first] and [kept_by_match_of_second]. *)
Definition worlds_modulo_kept_by_match_statement : Prop :=
  ∀ E : exit_comparison,
    kept_by_match_of_first (worlds_modulo E)
    ∧ kept_by_match_of_second (worlds_modulo E).

(* The next eight statements are of the refinement and the equivalence
   modulo [E], of two states and of two expressions. Each is the
   statement of the part above for the same relation, at
   [worlds_modulo E], and it has no premise on [E]. *)
Definition refines_modulo_from_variant_statement : Prop :=
  ∀ (E : exit_comparison) (source variant target : expr) (vars : env)
    (conts : cont_env) (statics : static_env) (hp : heap) (rd : read_record),
    alpha_equivalent source variant ->
    refines_modulo E (State variant vars conts statics hp rd)
      (State target vars conts statics hp rd) ->
    refines_modulo E (State source vars conts statics hp rd)
      (State target vars conts statics hp rd).

Definition refines_modulo_from_target_variant_statement : Prop :=
  ∀ (E : exit_comparison) (source target variant : expr) (vars : env)
    (conts : cont_env) (statics : static_env) (hp : heap) (rd : read_record),
    alpha_equivalent target variant ->
    refines_modulo E (State source vars conts statics hp rd)
      (State variant vars conts statics hp rd) ->
    refines_modulo E (State source vars conts statics hp rd)
      (State target vars conts statics hp rd).

Definition equivalent_modulo_from_variant_statement : Prop :=
  ∀ (E : exit_comparison) (e variant e' : expr) (vars : env)
    (conts : cont_env) (statics : static_env) (hp : heap) (rd : read_record),
    alpha_equivalent e variant ->
    equivalent_modulo E (State variant vars conts statics hp rd)
      (State e' vars conts statics hp rd) ->
    equivalent_modulo E (State e vars conts statics hp rd)
      (State e' vars conts statics hp rd).

Definition equivalent_modulo_from_target_variant_statement : Prop :=
  ∀ (E : exit_comparison) (e e' variant : expr) (vars : env)
    (conts : cont_env) (statics : static_env) (hp : heap) (rd : read_record),
    alpha_equivalent e' variant ->
    equivalent_modulo E (State e vars conts statics hp rd)
      (State variant vars conts statics hp rd) ->
    equivalent_modulo E (State e vars conts statics hp rd)
      (State e' vars conts statics hp rd).

Definition expr_refines_modulo_from_variant_statement : Prop :=
  ∀ (E : exit_comparison) (source variant target : expr),
    alpha_equivalent source variant ->
    expr_refines_modulo E variant target ->
    expr_refines_modulo E source target.

Definition expr_refines_modulo_from_target_variant_statement : Prop :=
  ∀ (E : exit_comparison) (source target variant : expr),
    alpha_equivalent target variant ->
    expr_refines_modulo E source variant ->
    expr_refines_modulo E source target.

Definition expr_equivalent_modulo_from_variant_statement : Prop :=
  ∀ (E : exit_comparison) (e variant e' : expr),
    alpha_equivalent e variant ->
    expr_equivalent_modulo E variant e' ->
    expr_equivalent_modulo E e e'.

Definition expr_equivalent_modulo_from_target_variant_statement : Prop :=
  ∀ (E : exit_comparison) (e e' variant : expr),
    alpha_equivalent e' variant ->
    expr_equivalent_modulo E e variant ->
    expr_equivalent_modulo E e e'.

(* FlambdaRefinesModuloSpec.unit_refines_modulo takes one list of
   imported symbols with their classes, and runs each term on its own
   from the static environment made of that list. Where [source] and
   [variant] are the same up to bound names and [target] refines
   [variant] so modulo [E] for the list [imports], [target] refines
   [source] so modulo [E] for the same list. *)
Definition unit_refines_modulo_from_variant_statement : Prop :=
  ∀ (E : exit_comparison) (imports : list (symbol * import_class))
    (source variant target : expr),
    alpha_equivalent source variant ->
    unit_refines_modulo E imports variant target ->
    unit_refines_modulo E imports source target.

(* Where [target] and [variant] are the same up to bound names and
   [variant] refines [source] so modulo [E] for the list [imports],
   [target] refines [source] so modulo [E] for the same list. *)
Definition unit_refines_modulo_from_target_variant_statement : Prop :=
  ∀ (E : exit_comparison) (imports : list (symbol * import_class))
    (source target variant : expr),
    alpha_equivalent target variant ->
    unit_refines_modulo E imports source variant ->
    unit_refines_modulo E imports source target.

(* ======================================================================== *)
(* Modulo a renaming of locations                                           *)
(* ======================================================================== *)

(* The relations of two expressions modulo a renaming of locations
   (FlambdaRefinesModuloRenamingSpec.expr_refines_modulo_renaming and
   expr_equivalent_modulo_renaming) are the relations modulo the
   comparison [exits_modulo_renaming] of that file
   ([expr_refines_modulo_renaming_modulo_statement] of
   FlambdaRefinesModuloSpec.v, and the statement of the equivalence
   beside it). Where [source] and [variant] are the same up to bound
   names and [target] refines [variant] modulo a renaming, [target]
   refines [source] modulo a renaming. *)
Definition expr_refines_modulo_renaming_from_variant_statement : Prop :=
  ∀ source variant target : expr,
    alpha_equivalent source variant ->
    expr_refines_modulo_renaming variant target ->
    expr_refines_modulo_renaming source target.

(* Where [target] and [variant] are the same up to bound names and
   [variant] refines [source] modulo a renaming, [target] refines
   [source] modulo a renaming. *)
Definition expr_refines_modulo_renaming_from_target_variant_statement : Prop :=
  ∀ source target variant : expr,
    alpha_equivalent target variant ->
    expr_refines_modulo_renaming source variant ->
    expr_refines_modulo_renaming source target.

(* Where [e] and [variant] are the same up to bound names and [variant]
   and [e'] are equivalent modulo a renaming, [e] and [e'] are
   equivalent modulo a renaming. *)
Definition expr_equivalent_modulo_renaming_from_variant_statement : Prop :=
  ∀ e variant e' : expr,
    alpha_equivalent e variant ->
    expr_equivalent_modulo_renaming variant e' ->
    expr_equivalent_modulo_renaming e e'.

(* Where [e'] and [variant] are the same up to bound names and [e] and
   [variant] are equivalent modulo a renaming, [e] and [e'] are
   equivalent modulo a renaming. *)
Definition expr_equivalent_modulo_renaming_from_target_variant_statement : Prop
  :=
  ∀ e e' variant : expr,
    alpha_equivalent e' variant ->
    expr_equivalent_modulo_renaming e variant ->
    expr_equivalent_modulo_renaming e e'.

(* The same two statements of the refinement of two expressions modulo
   a renaming that fixes the locations of the start
   ([expr_refines_modulo_renaming_fixing] of
   FlambdaRefinesModuloRenamingFixingSpec.v). At each start the
   comparison is [exits_modulo_renaming_fixing] at the list of the
   locations that the state at the start holds. That list does not read
   the term of the state. *)
Definition expr_refines_renaming_fixing_from_variant_statement : Prop :=
  ∀ source variant target : expr,
    alpha_equivalent source variant ->
    expr_refines_modulo_renaming_fixing variant target ->
    expr_refines_modulo_renaming_fixing source target.

Definition expr_refines_renaming_fixing_from_target_variant_statement : Prop :=
  ∀ source target variant : expr,
    alpha_equivalent target variant ->
    expr_refines_modulo_renaming_fixing source variant ->
    expr_refines_modulo_renaming_fixing source target.

(* ======================================================================== *)
(* From the states that have a predicate                                    *)
(* ======================================================================== *)

(* FlambdaContextModuloSpec.handler_refines_modulo_from speaks of every
   state in which the variables are [def_vars] with the parameters
   [params] bound to values of the kinds [kinds]. In each such state,
   [inv] holds of the state with the first term exactly when it holds
   of the state with the second; and where it holds, the second refines
   the first modulo [E]. Where [source] and [variant] are the same up
   to bound names, [inv] holds of the two alike in every state
   (FlambdaAlphaRefinesSpec.holds_alike), and that relation holds of
   [variant] and [target], it holds of [source] and [target]. *)
Definition handler_refines_modulo_from_from_variant_statement : Prop :=
  ∀ (E : exit_comparison) (inv : state -> Prop) (params : list variable)
    (kinds : list flambda_kind) (def_vars : env)
    (source variant target : expr),
    alpha_equivalent source variant ->
    holds_alike inv source variant ->
    handler_refines_modulo_from E inv params kinds def_vars variant target ->
    handler_refines_modulo_from E inv params kinds def_vars source target.

(* Where [target] and [variant] are the same up to bound names, [inv]
   holds of the two alike in every state, and that relation holds of
   [source] and [variant], it holds of [source] and [target]. *)
Definition handler_refines_modulo_from_from_target_variant_statement : Prop :=
  ∀ (E : exit_comparison) (inv : state -> Prop) (params : list variable)
    (kinds : list flambda_kind) (def_vars : env)
    (source target variant : expr),
    alpha_equivalent target variant ->
    holds_alike inv target variant ->
    handler_refines_modulo_from E inv params kinds def_vars source variant ->
    handler_refines_modulo_from E inv params kinds def_vars source target.

(* The same two statements of
   FlambdaContextModuloSpec.code_refines_modulo_from. That relation
   speaks of every state of this form: the parameters are bound to
   arguments of the kinds of the arity of the code, the closure
   variable is bound as the metadata says, and the return and exception
   continuations are bound to any two continuation values. It does not
   ask that a call reaches the state. *)
Definition code_refines_modulo_from_from_variant_statement : Prop :=
  ∀ (E : exit_comparison) (inv : state -> Prop) (params : list variable)
    (my_closure : variable) (ret exn : continuation)
    (metadata : code_metadata) (source variant target : expr),
    alpha_equivalent source variant ->
    holds_alike inv source variant ->
    code_refines_modulo_from E inv params my_closure ret exn metadata
      variant target ->
    code_refines_modulo_from E inv params my_closure ret exn metadata
      source target.

Definition code_refines_modulo_from_from_target_variant_statement : Prop :=
  ∀ (E : exit_comparison) (inv : state -> Prop) (params : list variable)
    (my_closure : variable) (ret exn : continuation)
    (metadata : code_metadata) (source target variant : expr),
    alpha_equivalent target variant ->
    holds_alike inv target variant ->
    code_refines_modulo_from E inv params my_closure ret exn metadata
      source variant ->
    code_refines_modulo_from E inv params my_closure ret exn metadata
      source target.
