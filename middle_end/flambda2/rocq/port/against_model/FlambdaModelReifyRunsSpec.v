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


(* Six lemmas of the model about reification on the runs of a [Let]: what
   the [Let] gets when the type of its variable has only the value of a
   simple, or no value. The theorem [try_to_reify_binds_statement]
   (SimplifyReifyBindsSpec.v) applies them; the proofs are in
   FlambdaModelReifyRunsProofs.v. README.md explains the terms model,
   strictly satisfies, starts and in range.

   After the primitive of a [Let] is simplified, Simplify may ask what the
   type of the variable says of its value ([try_to_reify] of
   simplify/lifting/reification.ml, as the head of
   types/provers/FlambdaReifySpec.v says). If the answer is a simple other
   than the variable, the defining expression becomes that simple, and an
   equation makes the variable an alias of it. If the answer is Invalid,
   the defining expression becomes invalid.

   [tenv1] is the environment after the binding of the variable [x]. It
   follows the [Let] ([let_starts], FlambdaModelExitsSpec.v) when, wherever
   the defining expression [d] runs in range from a start under [tenv] to a
   value of the [Let]'s kind, a start under [tenv1] exists with [x] bound to
   that value. Two lemmas are about the type that an environment finds for
   a variable. Three assume that [tenv1] follows the [Let] and that [x] may
   occur in terms under it: [reified_simple_does_as_statement],
   [reified_invalid_no_value_statement] and
   [let_starts_after_alias_statement]. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec FlambdaValueSpec FlambdaHeapSpec FlambdaSemanticsSpec
  FlambdaClosuresSpec.
From OxCamlFlambda2 Require Import FlambdaHeapLawsSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeWellFormedSpec FlambdaTypeMeaningSpec FlambdaBindingTime
  FlambdaTypingEnv FlambdaTypingEnvSpec FlambdaTypingEnvInvariantSpec
  FlambdaProversSpec FlambdaMeetSpec.
From SimplifyAgainstModel Require Import FlambdaModelTagsSpec
  FlambdaModelExitsSpec.
Import ListNotations.

(* ======================================================================== *)
(* 1. A type that has only the value of a simple, or no value               *)
(* ======================================================================== *)

(* In every valuation that satisfies [tenv] strictly, every value of the
   type [t] is the value of [s]: what [reify_sound_statement]
   (FlambdaReifySpec.v) says of an answer that is a simple. *)
Definition only_value_of (tenv : Typing_env.t) (t : flambda_type)
    (s : simple) : Prop :=
  ∀ (statics : static_env) (valuation : env) (v : value),
    typing_env_satisfied_strictly statics valuation tenv ->
    type_satisfied statics valuation v t ->
    eval_simple valuation s = Some v.

(* In every valuation that satisfies [tenv] strictly, no value has the
   type [t]: what [reify_sound_statement] says of the answer Invalid. *)
Definition no_value_of (tenv : Typing_env.t) (t : flambda_type) : Prop :=
  ∀ (statics : static_env) (valuation : env) (v : value),
    typing_env_satisfied_strictly statics valuation tenv ->
    ~ type_satisfied statics valuation v t.

(* In a valuation that satisfies [tenv] strictly, the value of a variable
   has the type that [tenv] finds for it. *)
Definition found_type_holds_statement : Prop :=
  ∀ (statics : static_env) (valuation : env) (tenv : Typing_env.t)
    (x : variable) (kind : option flambda_kind) (t : flambda_type)
    (v : value),
    typing_env_satisfied_strictly statics valuation tenv ->
    Typing_env.find tenv (Name_var x) kind = Some t ->
    lookup x valuation = Some v ->
    type_satisfied statics valuation v t.

(* If the types of [tenv] are well formed ([types_well_formed]), the type
   that [tenv] finds for a variable is an input that reification may be
   asked about ([well_formed_input]). *)
Definition found_type_well_formed_statement : Prop :=
  ∀ (tenv : Typing_env.t) (x : variable) (kind : option flambda_kind)
    (t : flambda_type),
    types_well_formed tenv ->
    Typing_env.find tenv (Name_var x) kind = Some t ->
    well_formed_input tenv t.

(* ======================================================================== *)
(* 2. The defining expression                                               *)
(* ======================================================================== *)

(* If [d] is not a primitive of the heap and the type that [tenv1] finds
   for [x] has only the value of a simple [s] other than [x] that may occur
   in terms, [s] does as [d] does ([named_as]): wherever [d] runs in range
   from a start under [tenv] to a value of the kind, [s] gives the same
   value, heap and record. *)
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
    (* CR-someday mshinwell: This premise leaves out a defining expression
       that is a primitive of the heap, so that the heap after is the heap
       before. The model has four: a block or an array made mutable, a
       block made unique, and the two stores. *)
    named_changes_heap d = false ->
    named_as good tenv kind d (Simple s).

(* If the type that [tenv1] finds for [x] has no value, no run of [d] in
   range ([named_run_in_range]) from a start under [tenv] gives a value of
   the kind. This is the premise of the model's rule for a [Let] that goes
   wrong ([let_wrong_statement], FlambdaModelExitsSpec.v). *)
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

(* A start under [tenv1] is a start under [tenv2] if the same simples may
   occur in terms under both, and its valuation is replaced by one that
   agrees with it on the variables of [tenv1] ([extended_from]), satisfies
   [tenv2] strictly and is [good']. *)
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

(* For every [tenv2], [good'] holds of a valuation that agrees with a
   [good'] one on the variables of [tenv1], satisfies [tenv2] strictly, and
   in which no name under a [Get_tag] relation of [tenv2] holds an
   immediate ([tags_of_blocks]). It has the form of [good_kept_by_binding]
   (SimplifyBindingSpec.v). *)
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

(* If [tenv1] follows the [Let] and the type that it finds for [x] has
   only the value of [s], then [tenv2], the environment after the equation
   that makes [x] an alias of [s], also follows the [Let]. The premises on
   [tenv2] have the form of the claims [equation_ok] and [equation_terms]
   (SimplifyTypingEnvContractsSpec.v); [good'] must give [statics_valid]
   and [tags_of_blocks], and satisfy [good_kept_by_equation]. *)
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
