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


(* Reification on runs: what a [Let] gets when the type of its variable
   has only the value of a [Simple], or no value. Lemmas of the model.

   THIS FILE IMPORTS THE MODEL ONLY, and two files that move to the
   model with it (FlambdaModelTagsSpec.v and FlambdaModelExitsSpec.v,
   for [tags_of_blocks], [starts], [let_starts] and [named_as]). It
   imports no file of Simplify in Rocq, and its statements are about
   the model alone; where a comment names a function of Simplify, it
   says where the fact is used. It is in this folder with the theorem
   that applies it.

   This file is to be reviewed: the three definitions and the six
   statements.

   WHAT SIMPLIFY DOES. After the primitive of a [Let] is simplified,
   Simplify may ask what the type of the variable says of its value
   (reification; the function [try_to_reify] of
   simplify/lifting/reification.ml, as the head of
   types/provers/FlambdaReifySpec.v of the model says it). Where the
   answer is a [Simple] that is not the variable itself, the defining
   expression becomes that [Simple], and the variable is made an
   alias of it by one more equation. Where the answer is that the
   type has no value, the defining expression becomes invalid.

   WHAT IS HERE. The environment [tenv1] is the one after the binding
   of the variable [x]: the [Let] starts its body under it
   ([let_starts], FlambdaModelExitsSpec.v).
   - [only_value_of tenv1 t s] and [no_value_of tenv1 t]: in every
     valuation that satisfies [tenv1] strictly, every value of the
     type [t] is the value of [s]; no value has the type [t]. They
     are what the model's statement of reification
     (FlambdaReifySpec.reify_sound_statement) says of an answer
     [Simple] and of an answer [Invalid].
   - [found_type_holds_statement]: in a valuation that satisfies an
     environment strictly, the value of a variable has the type that
     the environment finds for it ([Typing_env.find]).
   - [found_type_well_formed_statement]: that type is an input that
     reification may be asked about, in an environment whose types
     are well formed.
   - [reified_simple_does_as_statement]: THE [Simple] DOES AS THE
     DEFINING EXPRESSION DOES ([named_as]), where the type that
     [tenv1] finds for the variable has only the value of the
     [Simple], the [Simple] is not the variable and may occur in
     terms under [tenv1], and THE DEFINING EXPRESSION IS NO PRIMITIVE
     OF THE HEAP ([named_changes_heap], FlambdaHeapLawsSpec.v). The last
     is asked so that the heap after is the heap before: [named_as]
     is of the heap after, and a [Simple] leaves the heap as it
     came. That test is conservative (its comment in
     FlambdaHeapLawsSpec.v): it is not said that the statement is false
     of every primitive of the heap.
   - [reified_invalid_no_value_statement]: where that type has no
     value: from a start under the environment of the [Let]
     ([starts good]), no run of the defining expression that is in
     range ([named_run_in_range]: of the variables, the static
     environment, the heap before, the value and the heap after)
     gives a value of the kind. It is the premise of the model's
     rule for a [Let] that goes wrong ([let_wrong_statement]).
   - [equation_keeps_start_statement]: a start under [tenv1] is one
     under an environment [tenv2] in which the same simples may occur
     in terms, with a valuation that keeps what the first knew
     ([extended_from], FlambdaMeetSpec.v) and satisfies [tenv2]
     strictly, if the property of the valuation holds of it.
   - [let_starts_after_alias_statement]: THE ENVIRONMENT AFTER THE
     EQUATION THAT MAKES THE VARIABLE AN ALIAS OF THE [Simple]
     FOLLOWS THE [Let]. What is asked of the equation is in the form
     of the claims about [Typing_env.add_equation] of the compiler
     (SimplifyTypingEnvContractsSpec.v, [equation_ok] and
     [equation_terms]): it loses no valuation in which the variable
     has a value of the type added, and the same simples may occur
     in terms. The type added is the alias type of the [Simple], at
     the kind of the type found. And what is asked of the property
     of the valuation: it says that the static environment is valid
     and that no name under a [Get_tag] relation holds an immediate,
     and it is kept by such an equation ([good_kept_by_equation]).

   WHAT IS NOT SAID. That reification answers so: the two premises
   [only_value_of] and [no_value_of] are of the type, whoever says
   them. Nothing of an answer [Lift]. THE STATEMENT OF THE [Simple]
   ([reified_simple_does_as_statement]) SHUTS OUT A DEFINING
   EXPRESSION THAT IS A PRIMITIVE OF THE HEAP: the model has four (a
   block or an array that is made mutable, a block made unique, and
   the two stores). The statement of a type with no value and the
   statements of the environment after the equation keep such a
   defining expression, under their own premises. WHERE SATISFACTION
   IS ASKED IT IS STRICT: no statement here weakens it to the
   relation that exempts the names that hold poison.

   The proofs are in FlambdaModelReifyRunsProofs.v. This file follows
   no file of the compiler. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaMapSpec FlambdaValueSpec FlambdaHeapSpec FlambdaSemanticsSpec
  FlambdaClosuresSpec.
From OxCamlFlambda2 Require Import FlambdaHeapLawsSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeWellFormedSpec FlambdaTypeMeaningSpec FlambdaBindingTime
  FlambdaTypingEnv FlambdaTypingEnvSpec FlambdaTypingEnvInvariantSpec
  FlambdaProversSpec FlambdaMeetSpec.
From SimplifyPortAgainstModel Require Import FlambdaModelTagsSpec
  FlambdaModelExitsSpec.
Import ListNotations.

(* ======================================================================== *)
(* 1. A type that has only the value of a simple, or no value               *)
(* ======================================================================== *)

(* In every valuation that satisfies [tenv] strictly, every value of
   the type [t] is the value of [s]. *)
Definition only_value_of (tenv : Typing_env.t) (t : flambda_type)
    (s : simple) : Prop :=
  ∀ (statics : static_env) (valuation : env) (v : value),
    typing_env_satisfied_strictly statics valuation tenv ->
    type_satisfied statics valuation v t ->
    eval_simple valuation s = Some v.

(* In every valuation that satisfies [tenv] strictly, no value has the
   type [t]. *)
Definition no_value_of (tenv : Typing_env.t) (t : flambda_type) : Prop :=
  ∀ (statics : static_env) (valuation : env) (v : value),
    typing_env_satisfied_strictly statics valuation tenv ->
    ~ type_satisfied statics valuation v t.

(* The value of a variable has the type that the environment finds
   for it. *)
Definition found_type_holds_statement : Prop :=
  ∀ (statics : static_env) (valuation : env) (tenv : Typing_env.t)
    (x : variable) (kind : option flambda_kind) (t : flambda_type)
    (v : value),
    typing_env_satisfied_strictly statics valuation tenv ->
    Typing_env.find tenv (Name_var x) kind = Some t ->
    lookup x valuation = Some v ->
    type_satisfied statics valuation v t.

(* The type found is well formed, in an environment whose types are
   (FlambdaTypingEnvInvariantSpec.types_well_formed): so it is an
   input that reification may be asked about
   (FlambdaProversSpec.well_formed_input). *)
Definition found_type_well_formed_statement : Prop :=
  ∀ (tenv : Typing_env.t) (x : variable) (kind : option flambda_kind)
    (t : flambda_type),
    types_well_formed tenv ->
    Typing_env.find tenv (Name_var x) kind = Some t ->
    well_formed_input tenv t.

(* ======================================================================== *)
(* 2. The defining expression                                               *)
(* ======================================================================== *)

(* The [Simple] does as the defining expression does. *)
Definition reified_simple_does_as_statement : Prop :=
  ∀ (good good' : Typing_env.t -> static_env -> env -> Prop)
    (tenv tenv1 : Typing_env.t) (x : variable) (kind : flambda_kind)
    (d : named) (found_at : option flambda_kind) (t : flambda_type)
    (s : simple),
    let_starts good good' tenv x kind d tenv1 ->
    in_scope_in_terms tenv1 x ->
    Typing_env.find tenv1 (Name_var x) found_at = Some t ->
    only_value_of tenv1 t s ->
    s <> Var x ->
    Typing_env.mem_simple (Some Name_mode.normal) tenv1 s = true ->
    named_changes_heap d = false ->
    named_as good tenv kind d (Simple s).

(* From a start under [tenv] ([starts good]), no run of the defining
   expression that is in range ([named_run_in_range]) gives a value of
   the kind. *)
Definition reified_invalid_no_value_statement : Prop :=
  ∀ (good good' : Typing_env.t -> static_env -> env -> Prop)
    (tenv tenv1 : Typing_env.t) (x : variable) (kind : flambda_kind)
    (d : named) (found_at : option flambda_kind) (t : flambda_type),
    let_starts good good' tenv x kind d tenv1 ->
    in_scope_in_terms tenv1 x ->
    Typing_env.find tenv1 (Name_var x) found_at = Some t ->
    no_value_of tenv1 t ->
    ∀ (statics : static_env) (hp hp' : heap) (rd rd' : read_record)
      (vars valuation : env) (v : value),
      starts good tenv statics vars valuation ->
      named_run_in_range vars statics hp v hp' ->
      exec_named statics hp rd vars d = Some (v, hp', rd') ->
      kind_of_value v <> kind.

(* ======================================================================== *)
(* 3. The environment after the equation                                    *)
(* ======================================================================== *)

(* A start under [tenv1] is a start under [tenv2]. *)
Definition equation_keeps_start_statement : Prop :=
  ∀ (good' : Typing_env.t -> static_env -> env -> Prop)
    (tenv1 tenv2 : Typing_env.t) (statics : static_env)
    (vars valuation1 valuation2 : env),
    starts good' tenv1 statics vars valuation1 ->
    (∀ s : simple,
      Typing_env.mem_simple (Some Name_mode.normal) tenv2 s
      = Typing_env.mem_simple (Some Name_mode.normal) tenv1 s) ->
    extended_from tenv1 valuation1 valuation2 ->
    typing_env_satisfied_strictly statics valuation2 tenv2 ->
    good' tenv2 statics valuation2 ->
    starts good' tenv2 statics vars valuation2.

(* THE PROPERTY OF THE VALUATION IS KEPT BY AN EQUATION THAT LOSES NO
   VALUATION: it holds of a valuation that keeps what one that had it
   knew, satisfies the environment [tenv2] strictly, and in which no
   name under a [Get_tag] relation of [tenv2] holds an immediate. IT
   GIVES THE PROPERTY ONLY, as [good_kept_by_binding] of
   SimplifyBindingSpec.v does for the binding. *)
Definition good_kept_by_equation
    (good' : Typing_env.t -> static_env -> env -> Prop)
    (tenv1 : Typing_env.t) : Prop :=
  ∀ (tenv2 : Typing_env.t) (statics : static_env)
    (valuation1 valuation2 : env),
    good' tenv1 statics valuation1 ->
    extended_from tenv1 valuation1 valuation2 ->
    typing_env_satisfied_strictly statics valuation2 tenv2 ->
    tags_of_blocks valuation2 tenv2 ->
    good' tenv2 statics valuation2.

(* The environment [tenv2] follows the [Let]. *)
Definition let_starts_after_alias_statement : Prop :=
  ∀ (good good' : Typing_env.t -> static_env -> env -> Prop)
    (tenv tenv1 tenv2 : Typing_env.t) (x : variable) (kind : flambda_kind)
    (d : named) (found_at : option flambda_kind) (t : flambda_type)
    (s : simple),
    let_starts good good' tenv x kind d tenv1 ->
    in_scope_in_terms tenv1 x ->
    Typing_env.find tenv1 (Name_var x) found_at = Some t ->
    only_value_of tenv1 t s ->
    (∀ (tenv' : Typing_env.t) (statics : static_env) (valuation : env),
      good' tenv' statics valuation ->
      statics_valid statics ∧ tags_of_blocks valuation tenv') ->
    good_kept_by_equation good' tenv1 ->
    (∀ s' : simple,
      Typing_env.mem_simple (Some Name_mode.normal) tenv2 s'
      = Typing_env.mem_simple (Some Name_mode.normal) tenv1 s') ->
    (∀ (statics : static_env) (valuation : env) (v : value),
      statics_valid statics ->
      typing_env_satisfied_strictly statics valuation tenv1 ->
      tags_of_blocks valuation tenv1 ->
      type_tags_of_blocks valuation
        (alias_type_of (FlambdaTypeGrammar.kind t) s) ->
      value_of_name valuation (Name_var x) = Some v ->
      type_satisfied statics valuation v
        (alias_type_of (FlambdaTypeGrammar.kind t) s) ->
      ∃ valuation' : env,
        extended_from tenv1 valuation valuation'
        ∧ typing_env_satisfied_strictly statics valuation' tenv2
        ∧ tags_of_blocks valuation' tenv2) ->
    let_starts good good' tenv x kind d tenv2.
