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


(* These statements allow bound names to change on either side of a relation.
   A variant of a term is a term that is the same up to bound names. The
   README.md of middle_end/flambda2/rocq/ explains the terms up to bound
   names, refinement, equivalence, under all environments, run on its own and
   up to locations.

   Terms that are the same up to bound names are equivalent under all
   environments ([alpha_equivalent_sound_statement]). Each relation has two
   statements, and both conclude the relation of the two terms. In each
   pair, one statement uses a variant of the first term in its hypothesis;
   the other uses a variant of the second. In every statement the terms run
   from the same environments, static environment, heap and read record. The
   relations are:
   - [refines] and [equivalent] of two states that differ only in the term,
     [expr_refines] and [expr_equivalent];
   - [unit_refines] and [program_refines];
   - [expr_refines_up_to_locations];
   - [handler_refines_from], [code_refines_from] and
     [code_refines_from_called], which take a predicate of states. Their
     statements assume that the predicate holds of a term and of its variant
     alike ([holds_alike]).
   The proofs are in FlambdaAlphaRefinesProofs.v. *)

From Stdlib Require Import ZArith List.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaValueSpec
  FlambdaSemanticsSpec FlambdaImportsSpec FlambdaUnusedStaticsSpec
  FlambdaContextWhereSpec FlambdaUpToLocationsSpec FlambdaNominalSpec
  FlambdaAlphaSpec.
Import ListNotations.

(* ======================================================================== *)
(* Two states that differ only in the term                                  *)
(* ======================================================================== *)

(* If the state of [target] refines that of [variant], a variant of
   [source], it refines that of [source]. *)
Definition refines_from_variant_statement : Prop :=
  ∀ (source variant target : expr) (vars : env) (conts : cont_env)
    (statics : static_env) (hp : heap) (rd : read_record),
    alpha_equivalent source variant ->
    refines (State variant vars conts statics hp rd)
      (State target vars conts statics hp rd) ->
    refines (State source vars conts statics hp rd)
      (State target vars conts statics hp rd).

(* If the state of [variant], a variant of [target], refines that of
   [source], so does the state of [target]. *)
Definition refines_from_target_variant_statement : Prop :=
  ∀ (source target variant : expr) (vars : env) (conts : cont_env)
    (statics : static_env) (hp : heap) (rd : read_record),
    alpha_equivalent target variant ->
    refines (State source vars conts statics hp rd)
      (State variant vars conts statics hp rd) ->
    refines (State source vars conts statics hp rd)
      (State target vars conts statics hp rd).

(* If [variant] is a variant of [e] and the states of [variant] and [e']
   are equivalent, so are the states of [e] and [e']. *)
Definition equivalent_from_variant_statement : Prop :=
  ∀ (e variant e' : expr) (vars : env) (conts : cont_env)
    (statics : static_env) (hp : heap) (rd : read_record),
    alpha_equivalent e variant ->
    equivalent (State variant vars conts statics hp rd)
      (State e' vars conts statics hp rd) ->
    equivalent (State e vars conts statics hp rd)
      (State e' vars conts statics hp rd).

(* If the states of [e] and of [variant], a variant of [e'], are
   equivalent, so are the states of [e] and [e']. *)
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

(* If [target] refines [variant], a variant of [source], under all
   environments, it refines [source] under all environments. *)
Definition expr_refines_from_variant_statement : Prop :=
  ∀ source variant target : expr,
    alpha_equivalent source variant ->
    expr_refines variant target ->
    expr_refines source target.

(* If [variant], a variant of [target], refines [source] under all
   environments, so does [target]. *)
Definition expr_refines_from_target_variant_statement : Prop :=
  ∀ source target variant : expr,
    alpha_equivalent target variant ->
    expr_refines source variant ->
    expr_refines source target.

(* If [variant], a variant of [e], and [e'] are equivalent under all
   environments, so are [e] and [e']. *)
Definition expr_equivalent_from_variant_statement : Prop :=
  ∀ e variant e' : expr,
    alpha_equivalent e variant ->
    expr_equivalent variant e' ->
    expr_equivalent e e'.

(* If [e] and [variant], a variant of [e'], are equivalent under all
   environments, so are [e] and [e']. *)
Definition expr_equivalent_from_target_variant_statement : Prop :=
  ∀ e e' variant : expr,
    alpha_equivalent e' variant ->
    expr_equivalent e variant ->
    expr_equivalent e e'.

(* ======================================================================== *)
(* Two terms, each run on its own                                           *)
(* ======================================================================== *)

(* If [target] refines [variant], a variant of [source], when each is run
   on its own from the imported symbols [imports] ([unit_refines]), it
   refines [source] in the same way. *)
Definition unit_refines_from_variant_statement : Prop :=
  ∀ (imports : list (symbol * import_class)) (source variant target : expr),
    alpha_equivalent source variant ->
    unit_refines imports variant target ->
    unit_refines imports source target.

(* If [variant], a variant of [target], refines [source] in that way, so
   does [target]. *)
Definition unit_refines_from_target_variant_statement : Prop :=
  ∀ (imports : list (symbol * import_class)) (source target variant : expr),
    alpha_equivalent target variant ->
    unit_refines imports source variant ->
    unit_refines imports source target.

(* If [target] refines [variant], a variant of [source], when each is run
   on its own from the empty static environment ([program_refines]), it
   refines [source] in the same way. *)
Definition program_refines_from_variant_statement : Prop :=
  ∀ source variant target : expr,
    alpha_equivalent source variant ->
    program_refines variant target ->
    program_refines source target.

(* If [variant], a variant of [target], refines [source] in that way, so
   does [target]. *)
Definition program_refines_from_target_variant_statement : Prop :=
  ∀ source target variant : expr,
    alpha_equivalent target variant ->
    program_refines source variant ->
    program_refines source target.

(* ======================================================================== *)
(* Up to locations                                                          *)
(* ======================================================================== *)

(* If [target] refines [variant], a variant of [source], in the sense of
   [expr_refines_up_to_locations], it refines [source] in that sense. *)
Definition expr_refines_up_to_locations_from_variant_statement : Prop :=
  ∀ source variant target : expr,
    alpha_equivalent source variant ->
    expr_refines_up_to_locations variant target ->
    expr_refines_up_to_locations source target.

(* If [variant], a variant of [target], refines [source] in that sense, so
   does [target]. *)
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

(* If [target] refines [variant], a variant of [source], in the sense of
   [handler_refines_from], and [inv] holds alike of [source] and [variant],
   [target] refines [source] in that sense. Without [holds_alike] the
   statement is false: [inv] may hold of the states of one term only. *)
Definition handler_refines_from_from_variant_statement : Prop :=
  ∀ (inv : state -> Prop) (params : list variable)
    (kinds : list flambda_kind) (def_vars : env)
    (source variant target : expr),
    alpha_equivalent source variant ->
    holds_alike inv source variant ->
    handler_refines_from inv params kinds def_vars variant target ->
    handler_refines_from inv params kinds def_vars source target.

(* If [variant], a variant of [target], refines [source] in that sense, and
   [inv] holds alike of [target] and [variant], [target] refines [source]
   in that sense. *)
Definition handler_refines_from_from_target_variant_statement : Prop :=
  ∀ (inv : state -> Prop) (params : list variable)
    (kinds : list flambda_kind) (def_vars : env)
    (source target variant : expr),
    alpha_equivalent target variant ->
    holds_alike inv target variant ->
    handler_refines_from inv params kinds def_vars source variant ->
    handler_refines_from inv params kinds def_vars source target.

(* The next two statements say the same of [code_refines_from], the
   refinement of two bodies of code from the states in which the parameters
   and both continuations are bound as at a call. *)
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

(* The last two statements say the same of [code_refines_from_called]. *)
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
