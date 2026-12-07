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


(* An alpha-equivalent term may replace a term in [refines_world] at some [R].

   In a [..._from_variant] statement, an alpha-equivalent variant stands
   in for the first term of the relation. In a [..._from_target_variant]
   statement, it stands in for the second.

   From one start, an exit of one of two alpha-equivalent terms is matched
   by an exit of the other in a world that [world_match] relates to it
   ([exits_world_match_statement]). [world_match] asks for the same
   continuation, values, heap and read record, but compares code by
   [code_eqb], so the two static environments may bind different code. Hence:
   - [refines_world R] and [equivalent_world R] are kept where [R] does not
     tell a world from a world that matches it, on the side of the term
     replaced ([kept_by_match_of_first], [kept_by_match_of_second]). At the
     relation that asks for equal worlds this fails.
   - [worlds_modulo E] has both properties for every [E], so the relations
     modulo a comparison of exits, and those modulo a renaming of
     locations, are kept with no premise on [E].
   - The refinements of handlers and of code from the states that have a
     predicate are kept where the predicate holds of the two terms alike.
   The proofs are in FlambdaAlphaRefinesModuloProofs.v. The README.md of
   middle_end/flambda2/rocq/ explains the terms refinement, alpha-equivalent
   and world of an exit. *)

From Stdlib Require Import ZArith List.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaValueSpec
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

(* [R] still relates a pair of worlds when the first is replaced by a
   world that matches it ([world_match]). *)
Definition kept_by_match_of_first (R : exit_world -> exit_world -> Prop)
    : Prop :=
  ∀ w v w' : exit_world, world_match w v -> R w w' -> R v w'.

(* [R] still relates a pair of worlds when the second is replaced by a
   world that matches it. *)
Definition kept_by_match_of_second (R : exit_world -> exit_world -> Prop)
    : Prop :=
  ∀ w w' v' : exit_world, world_match w' v' -> R w w' -> R w v'.

(* Where [R] has [kept_by_match_of_first] and [source] is alpha-equivalent
   to [variant], if the state of [target] refines that of [variant] by
   [refines_world R], it refines that of [source] by the same relation. *)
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

(* This is the same with the target replaced, where [R] has
   [kept_by_match_of_second]. *)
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

(* At equality of worlds there are two alpha-equivalent terms such that,
   when run on their own from the empty static environment and heap,
   the second refines itself but does not refine the first. *)
Definition refines_world_same_world_not_from_variant_statement : Prop :=
  ∃ source variant : expr,
    alpha_equivalent source variant
    ∧ refines_world eq
        (State variant [] [] empty_static_env empty_heap no_reads)
        (State variant [] [] empty_static_env empty_heap no_reads)
    ∧ ~ refines_world eq
          (State source [] [] empty_static_env empty_heap no_reads)
          (State variant [] [] empty_static_env empty_heap no_reads).

(* Where [R] has [kept_by_match_of_first], [e] is alpha-equivalent to
   [variant], and the states of [variant] and [e'] are equivalent by
   [equivalent_world R], so are the states of [e] and [e']. *)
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

(* This is the same with the second term replaced, where [R] has
   [kept_by_match_of_second]. *)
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

(* These are the same four statements for two expressions
   ([expr_refines_world] and [expr_equivalent_world]), each with the premise
   on [R] of its statement for two states. *)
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

(* [worlds_modulo E] asks that the two worlds have the same continuation
   and gives [E] their values and heaps, which two worlds that match share.
   So it has both properties for every [E]. *)
Definition worlds_modulo_kept_by_match_statement : Prop :=
  ∀ E : exit_comparison,
    kept_by_match_of_first (worlds_modulo E)
    ∧ kept_by_match_of_second (worlds_modulo E).

(* The next eight statements are those of the first section at
   [worlds_modulo E]: the refinement and the equivalence modulo [E], of two
   states and of two expressions. *)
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

(* Where [source] is alpha-equivalent to [variant] and [target] refines
   [variant] by [unit_refines_modulo E imports], [target] refines [source]
   by the same relation. *)
Definition unit_refines_modulo_from_variant_statement : Prop :=
  ∀ (E : exit_comparison) (imports : list (symbol * import_class))
    (source variant target : expr),
    alpha_equivalent source variant ->
    unit_refines_modulo E imports variant target ->
    unit_refines_modulo E imports source target.

(* This is the same statement with the target replaced. *)
Definition unit_refines_modulo_from_target_variant_statement : Prop :=
  ∀ (E : exit_comparison) (imports : list (symbol * import_class))
    (source target variant : expr),
    alpha_equivalent target variant ->
    unit_refines_modulo E imports source variant ->
    unit_refines_modulo E imports source target.

(* ======================================================================== *)
(* Modulo a renaming of locations                                           *)
(* ======================================================================== *)

(* Either term may be replaced in [expr_refines_modulo_renaming], the
   refinement modulo the comparison [exits_modulo_renaming]
   ([expr_refines_modulo_renaming_modulo_statement]). *)
Definition expr_refines_modulo_renaming_from_variant_statement : Prop :=
  ∀ source variant target : expr,
    alpha_equivalent source variant ->
    expr_refines_modulo_renaming variant target ->
    expr_refines_modulo_renaming source target.

(* This is the same statement with the target replaced. *)
Definition expr_refines_modulo_renaming_from_target_variant_statement : Prop :=
  ∀ source target variant : expr,
    alpha_equivalent target variant ->
    expr_refines_modulo_renaming source variant ->
    expr_refines_modulo_renaming source target.

(* These are the same two statements for [expr_equivalent_modulo_renaming]
   ([expr_equivalent_modulo_renaming_modulo_statement]). *)
Definition expr_equivalent_modulo_renaming_from_variant_statement : Prop :=
  ∀ e variant e' : expr,
    alpha_equivalent e variant ->
    expr_equivalent_modulo_renaming variant e' ->
    expr_equivalent_modulo_renaming e e'.

(* This is the same statement with the second term replaced. *)
Definition expr_equivalent_modulo_renaming_from_target_variant_statement : Prop
  :=
  ∀ e e' variant : expr,
    alpha_equivalent e' variant ->
    expr_equivalent_modulo_renaming e variant ->
    expr_equivalent_modulo_renaming e e'.

(* Either term may be replaced in [expr_refines_modulo_renaming_fixing].
   From a start whose heap binds all the locations the state holds, the
   renaming must fix each of those locations. *)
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

(* Where [source] is alpha-equivalent to [variant], [inv] holds of the two
   alike in every state ([holds_alike]), and [handler_refines_modulo_from]
   holds of [variant] and [target], it holds of [source] and [target]. *)
Definition handler_refines_modulo_from_from_variant_statement : Prop :=
  ∀ (E : exit_comparison) (inv : state -> Prop) (params : list variable)
    (kinds : list flambda_kind) (def_vars : env)
    (source variant target : expr),
    alpha_equivalent source variant ->
    holds_alike inv source variant ->
    handler_refines_modulo_from E inv params kinds def_vars variant target ->
    handler_refines_modulo_from E inv params kinds def_vars source target.

(* This is the same statement with the target replaced. *)
Definition handler_refines_modulo_from_from_target_variant_statement : Prop :=
  ∀ (E : exit_comparison) (inv : state -> Prop) (params : list variable)
    (kinds : list flambda_kind) (def_vars : env)
    (source target variant : expr),
    alpha_equivalent target variant ->
    holds_alike inv target variant ->
    handler_refines_modulo_from E inv params kinds def_vars source variant ->
    handler_refines_modulo_from E inv params kinds def_vars source target.

(* These are the same two statements for [code_refines_modulo_from]. *)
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
