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


(* In a refinement or an equivalence of the model, a term may be
   replaced by a term that is the same up to bound names.

   This file is to be reviewed: [holds_alike] and the statements.

   Two terms are the same up to bound names when
   FlambdaAlphaSpec.alpha_equivalent relates them: they differ only in
   the variables and the continuations that they bind. Such terms are
   equivalent under all environments
   (FlambdaAlphaSpec.alpha_equivalent_sound_statement). In every
   statement the terms run from the same environments, static
   environment, heap and read record. Each relation has two statements.
   In [..._from_variant] the hypothesis has a variant of the first term
   in the first place. In [..._from_target_variant] it has a variant of
   the second term in the second place. Both conclude the relation of
   the two terms. In this order, the relations are:
   - [refines] and [equivalent] of two states that differ only in the
     term, [expr_refines] and [expr_equivalent];
   - [unit_refines] and [program_refines], of two terms, each run on its own;
   - [expr_refines_up_to_locations];
   - the three relations of two handlers and of two bodies of code that
     take a predicate of states. These statements ask that the
     predicate holds of a term and of its variant alike.
   The proofs are in FlambdaAlphaRefinesProofs.v. *)

From Stdlib Require Import ZArith List.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaValueSpec
  FlambdaSemanticsSpec FlambdaImportsSpec FlambdaUnusedStaticsSpec
  FlambdaContextWhereSpec FlambdaUpToLocationsSpec FlambdaNominalSpec
  FlambdaAlphaSpec.
Import ListNotations.

(* ======================================================================== *)
(* Two states that differ only in the term                                  *)
(* ======================================================================== *)

(* The two states have the same environments, static environment, heap
   and read record. Where [source] and [variant] are the same up to
   bound names and the state of [target] refines the state of
   [variant], the state of [target] refines the state of [source]. *)
Definition refines_from_variant_statement : Prop :=
  ∀ (source variant target : expr) (vars : env) (conts : cont_env)
    (statics : static_env) (hp : heap) (rd : read_record),
    alpha_equivalent source variant ->
    refines (State variant vars conts statics hp rd)
      (State target vars conts statics hp rd) ->
    refines (State source vars conts statics hp rd)
      (State target vars conts statics hp rd).

(* Where [target] and [variant] are the same up to bound names and the
   state of [variant] refines the state of [source], the state of
   [target] refines the state of [source]. *)
Definition refines_from_target_variant_statement : Prop :=
  ∀ (source target variant : expr) (vars : env) (conts : cont_env)
    (statics : static_env) (hp : heap) (rd : read_record),
    alpha_equivalent target variant ->
    refines (State source vars conts statics hp rd)
      (State variant vars conts statics hp rd) ->
    refines (State source vars conts statics hp rd)
      (State target vars conts statics hp rd).

(* The same two statements of [equivalent]: where [e] and [variant] are
   the same up to bound names and the states of [variant] and [e'] are
   equivalent, the states of [e] and [e'] are equivalent. *)
Definition equivalent_from_variant_statement : Prop :=
  ∀ (e variant e' : expr) (vars : env) (conts : cont_env)
    (statics : static_env) (hp : heap) (rd : read_record),
    alpha_equivalent e variant ->
    equivalent (State variant vars conts statics hp rd)
      (State e' vars conts statics hp rd) ->
    equivalent (State e vars conts statics hp rd)
      (State e' vars conts statics hp rd).

(* Where [e'] and [variant] are the same up to bound names and the
   states of [e] and [variant] are equivalent, the states of [e] and
   [e'] are equivalent. *)
Definition equivalent_from_target_variant_statement : Prop :=
  ∀ (e e' variant : expr) (vars : env) (conts : cont_env)
    (statics : static_env) (hp : heap) (rd : read_record),
    alpha_equivalent e' variant ->
    equivalent (State e vars conts statics hp rd)
      (State variant vars conts statics hp rd) ->
    equivalent (State e vars conts statics hp rd)
      (State e' vars conts statics hp rd).

(* ======================================================================== *)
(* Two terms under all environments                                         *)
(* ======================================================================== *)

(* Where [source] and [variant] are the same up to bound names and
   [target] refines [variant] under all environments, [target] refines
   [source] under all environments. *)
Definition expr_refines_from_variant_statement : Prop :=
  ∀ source variant target : expr,
    alpha_equivalent source variant ->
    expr_refines variant target ->
    expr_refines source target.

(* Where [target] and [variant] are the same up to bound names and
   [variant] refines [source] under all environments, [target] refines
   [source] under all environments. *)
Definition expr_refines_from_target_variant_statement : Prop :=
  ∀ source target variant : expr,
    alpha_equivalent target variant ->
    expr_refines source variant ->
    expr_refines source target.

(* Where [e] and [variant] are the same up to bound names and [variant]
   and [e'] are equivalent under all environments, [e] and [e'] are
   equivalent under all environments. *)
Definition expr_equivalent_from_variant_statement : Prop :=
  ∀ e variant e' : expr,
    alpha_equivalent e variant ->
    expr_equivalent variant e' ->
    expr_equivalent e e'.

(* Where [e'] and [variant] are the same up to bound names and [e] and
   [variant] are equivalent under all environments, [e] and [e'] are
   equivalent under all environments. *)
Definition expr_equivalent_from_target_variant_statement : Prop :=
  ∀ e e' variant : expr,
    alpha_equivalent e' variant ->
    expr_equivalent e variant ->
    expr_equivalent e e'.

(* ======================================================================== *)
(* Two terms, each run on its own                                           *)
(* ======================================================================== *)

(* FlambdaImportsSpec.unit_refines takes one list of imported symbols
   with their classes. It runs each term on its own from the static
   environment made of that list, with no variable and no continuation
   bound, the empty heap and no reads. Where [source] and [variant] are
   the same up to bound names and [target] refines [variant] so for the
   list [imports], [target] refines [source] so for the same list. *)
Definition unit_refines_from_variant_statement : Prop :=
  ∀ (imports : list (symbol * import_class)) (source variant target : expr),
    alpha_equivalent source variant ->
    unit_refines imports variant target ->
    unit_refines imports source target.

(* Where [target] and [variant] are the same up to bound names and
   [variant] refines [source] so for the list [imports], [target]
   refines [source] so for the same list. *)
Definition unit_refines_from_target_variant_statement : Prop :=
  ∀ (imports : list (symbol * import_class)) (source target variant : expr),
    alpha_equivalent target variant ->
    unit_refines imports source variant ->
    unit_refines imports source target.

(* Two terms run on their own from the empty static environment
   (FlambdaUnusedStaticsSpec.program_refines). Where [source] and
   [variant] are the same up to bound names and [target] refines
   [variant] so, [target] refines [source] so. *)
Definition program_refines_from_variant_statement : Prop :=
  ∀ source variant target : expr,
    alpha_equivalent source variant ->
    program_refines variant target ->
    program_refines source target.

(* Where [target] and [variant] are the same up to bound names and
   [variant] refines [source] so, [target] refines [source] so. *)
Definition program_refines_from_target_variant_statement : Prop :=
  ∀ source target variant : expr,
    alpha_equivalent target variant ->
    program_refines source variant ->
    program_refines source target.

(* ======================================================================== *)
(* Up to locations                                                          *)
(* ======================================================================== *)

(* FlambdaUpToLocationsSpec.expr_refines_up_to_locations asks the
   refinement up to locations from every state whose heap binds every
   location that the state holds. A term holds no location, so that
   condition is the same of a state with a term and of the state with a
   variant of the term. Where [source] and [variant] are the same up to
   bound names and [target] refines [variant] up to locations, [target]
   refines [source] up to locations. *)
Definition expr_refines_up_to_locations_from_variant_statement : Prop :=
  ∀ source variant target : expr,
    alpha_equivalent source variant ->
    expr_refines_up_to_locations variant target ->
    expr_refines_up_to_locations source target.

(* Where [target] and [variant] are the same up to bound names and
   [variant] refines [source] up to locations, [target] refines
   [source] up to locations. *)
Definition expr_refines_up_to_locations_from_target_variant_statement : Prop :=
  ∀ source target variant : expr,
    alpha_equivalent target variant ->
    expr_refines_up_to_locations source variant ->
    expr_refines_up_to_locations source target.

(* ======================================================================== *)
(* From the states that have a predicate                                    *)
(* ======================================================================== *)

(* The predicate [inv] holds of a state with the term [e] exactly when
   it holds of the same state with the term [e']. *)
Definition holds_alike (inv : state -> Prop) (e e' : expr) : Prop :=
  ∀ (vars : env) (conts : cont_env) (statics : static_env) (hp : heap)
    (rd : read_record),
    inv (State e vars conts statics hp rd)
    <-> inv (State e' vars conts statics hp rd).

(* FlambdaContextWhereSpec.handler_refines_from speaks of every state
   in which the variables are [def_vars] with the parameters [params]
   bound to values of the kinds [kinds]. In each such state, [inv]
   holds of the state with the first term exactly when it holds of the
   state with the second; and where it holds, the second refines the
   first. Where [source] and [variant] are the same up to bound names,
   [inv] holds of the two alike in every state, and that relation holds
   of [variant] and [target], it holds of [source] and [target].
   Without the premise on [inv] the statement is false: [inv] may hold
   of the states of one term only. *)
Definition handler_refines_from_from_variant_statement : Prop :=
  ∀ (inv : state -> Prop) (params : list variable)
    (kinds : list flambda_kind) (def_vars : env)
    (source variant target : expr),
    alpha_equivalent source variant ->
    holds_alike inv source variant ->
    handler_refines_from inv params kinds def_vars variant target ->
    handler_refines_from inv params kinds def_vars source target.

(* Where [target] and [variant] are the same up to bound names, [inv]
   holds of the two alike in every state, and that relation holds of
   [source] and [variant], it holds of [source] and [target]. *)
Definition handler_refines_from_from_target_variant_statement : Prop :=
  ∀ (inv : state -> Prop) (params : list variable)
    (kinds : list flambda_kind) (def_vars : env)
    (source target variant : expr),
    alpha_equivalent target variant ->
    holds_alike inv target variant ->
    handler_refines_from inv params kinds def_vars source variant ->
    handler_refines_from inv params kinds def_vars source target.

(* The same two statements of FlambdaContextWhereSpec.code_refines_from.
   That relation speaks of every state of this form: the parameters are
   bound to arguments of the kinds of the arity of the code, the
   closure variable is bound as the metadata says, and the return and
   exception continuations are bound to any two continuation values. It
   does not ask that a call reaches the state. *)
Definition code_refines_from_from_variant_statement : Prop :=
  ∀ (inv : state -> Prop) (params : list variable) (my_closure : variable)
    (ret exn : continuation) (metadata : code_metadata)
    (source variant target : expr),
    alpha_equivalent source variant ->
    holds_alike inv source variant ->
    code_refines_from inv params my_closure ret exn metadata variant target ->
    code_refines_from inv params my_closure ret exn metadata source target.

Definition code_refines_from_from_target_variant_statement : Prop :=
  ∀ (inv : state -> Prop) (params : list variable) (my_closure : variable)
    (ret exn : continuation) (metadata : code_metadata)
    (source target variant : expr),
    alpha_equivalent target variant ->
    holds_alike inv target variant ->
    code_refines_from inv params my_closure ret exn metadata source variant ->
    code_refines_from inv params my_closure ret exn metadata source target.

(* The same two statements of
   FlambdaContextWhereSpec.code_refines_from_called. Where the metadata
   says that [my_closure] is used, that relation speaks only of the
   states of [code_refines_from] in which [closure_of statics callee]
   gives the code id [id] with some value slots. Where the metadata
   says that it is not used, it speaks of every state of
   [code_refines_from]. *)
Definition code_refines_from_called_from_variant_statement : Prop :=
  ∀ (inv : state -> Prop) (id : code_id) (params : list variable)
    (my_closure : variable) (ret exn : continuation)
    (metadata : code_metadata) (source variant target : expr),
    alpha_equivalent source variant ->
    holds_alike inv source variant ->
    code_refines_from_called inv id params my_closure ret exn metadata
      variant target ->
    code_refines_from_called inv id params my_closure ret exn metadata
      source target.

Definition code_refines_from_called_from_target_variant_statement : Prop :=
  ∀ (inv : state -> Prop) (id : code_id) (params : list variable)
    (my_closure : variable) (ret exn : continuation)
    (metadata : code_metadata) (source target variant : expr),
    alpha_equivalent target variant ->
    holds_alike inv target variant ->
    code_refines_from_called inv id params my_closure ret exn metadata
      source variant ->
    code_refines_from_called inv id params my_closure ret exn metadata
      source target.
