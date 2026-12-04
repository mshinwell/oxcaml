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


(* The proofs of the two statements of
   SimplifyBlockAccessWitnessSpec.v. Nothing here needs review but
   that each theorem has the statement of its name. Nothing is
   assumed. Every statement is about the model alone. This file
   follows no file of the compiler.

   Where the proof of the start comes from. The lemma of the start
   under the environment that knows nothing ([start_at_create]) is
   the lemma of that name of the Proofs file of the witness of the
   premises on the binding (SimplifyBindsWitnessProofs.v), line for
   line, with the empty static environment in the place of its static
   environment of no import; that lemma goes the way of the model's
   [refines_from_always_unit] (FlambdaModelExitsProofs.v). The lemma
   of the start with the variable bound goes the way of the end of
   that file's proof for one variable, by the model's
   [starts_defined] and [tags_defined]. *)

From Stdlib Require Import ZArith Bool List.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaValueSpec FlambdaPrimitiveModel FlambdaHeapSpec
  FlambdaSemanticsSpec FlambdaClosuresSpec FlambdaRangeSpec.
From OxCamlFlambda2Types Require Import FlambdaBindingTime
  FlambdaTypeGrammar FlambdaTypingEnv FlambdaTypingEnvSpec
  FlambdaTypingEnvProofs.
From SimplifyPortAgainstModel Require Import FlambdaModelTagsSpec
  FlambdaModelExitsProofs SimplifyBlockAccessWitnessSpec.
Import ListNotations.

Local Open Scope Z_scope.

(* The property of the instance says what a property of a start has
   to say. *)
Lemma property_valid : good_valid valid_and_tagged.
Proof. intros tenv statics valuation H. exact H. Qed.

Lemma no_statics_valid : statics_valid empty_static_env.
Proof. cbv. constructor. Qed.

(* A start under the environment that knows nothing. *)
Lemma start_at_create :
  exists valuation : env,
    starts valid_and_tagged Typing_env.create empty_static_env [] valuation.
Proof.
  destruct
    (proj2 (starts_always Typing_env.create empty_static_env [])
       (create_satisfied _ _))
    as [valuation Hstart].
  unfold starts in Hstart. destruct Hstart as (Hbound & Hsat & Hagrees & _).
  exists valuation. split; [exact Hbound | ]. split; [exact Hsat | ].
  split; [exact Hagrees | ].
  exact (conj no_statics_valid (tags_create valuation)).
Qed.

(* A start under the environment of the instance, with the variable
   bound to the location. *)
Lemma start_at_the_block :
  exists valuation : env,
    starts valid_and_tagged block_bound_env empty_static_env
      block_bound_vars valuation.
Proof.
  destruct start_at_create as [valuation Hstart].
  exists ((block_variable, Value_location 1%positive) :: valuation).
  apply
    (starts_defined valid_and_tagged valid_and_tagged Typing_env.create
       empty_static_env [] valuation block_variable Value
       (Value_location 1%positive) eq_refl eq_refl eq_refl Hstart).
  split; [exact no_statics_valid | ].
  exact
    (tags_defined valuation Typing_env.create block_variable Value
       FlambdaBindingTime.Name_mode.normal (Value_location 1%positive)
       eq_refl eq_refl
       (tags_create valuation)).
Qed.

Lemma the_state_satisfies :
  env_satisfies_strictly block_bound_env empty_static_env block_bound_vars.
Proof.
  destruct start_at_the_block as [valuation Hstart].
  apply (proj1 (starts_always block_bound_env empty_static_env
                  block_bound_vars)).
  exists valuation.
  exact
    (starts_weaker valid_and_tagged good_always block_bound_env
       empty_static_env block_bound_vars valuation (fun _ => I) Hstart).
Qed.

Lemma the_vars_in_range : env_in_range block_bound_vars.
Proof.
  intros x v [H | []]. injection H as _ <-. reflexivity.
Qed.

Lemma no_statics_in_range : statics_in_range empty_static_env.
Proof. split; intros a b []. Qed.

Lemma cells_in_range (h : heap) :
  forallb (fun binding => cell_in_range (snd binding)) h = true ->
  heap_in_range h.
Proof.
  intros Hall l c Hin.
  exact (proj1 (forallb_forall _ h) Hall (l, c) Hin).
Qed.

Theorem load_runs_from_a_start : load_runs_from_a_start_statement.
Proof.
  cbv zeta.
  split; [exact property_valid | ].
  split; [exact start_at_the_block | ].
  split; [exact the_state_satisfies | ].
  split; [reflexivity | ].
  split; [ | reflexivity].
  split; [exact the_vars_in_range | ].
  split; [exact no_statics_in_range | ].
  split; [exact (cells_in_range one_cell_heap eq_refl) | ].
  split; [reflexivity | exact (cells_in_range one_cell_heap eq_refl)].
Qed.

Theorem store_runs_from_a_start : store_runs_from_a_start_statement.
Proof.
  cbv zeta.
  split; [exact property_valid | ].
  split; [exact start_at_the_block | ].
  split; [exact the_state_satisfies | ].
  split; [reflexivity | ].
  split; [ | reflexivity].
  split; [exact the_vars_in_range | ].
  split; [exact no_statics_in_range | ].
  split; [exact (cells_in_range [cell_with_field 7] eq_refl) | ].
  split; [reflexivity | ].
  exact (cells_in_range [cell_with_field 9; cell_with_field 7] eq_refl).
Qed.
