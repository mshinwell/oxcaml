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


(* The slices of the simplification of a [Switch], as rewrites of a [Switch].

   A slice is a part of Simplify's work on a [Switch]: the first removes the
   arms that the meet excludes (FlambdaSimplifySwitchSpec.v), the second also
   rewrites the arms that are kept (FlambdaSimplifySwitchArmsSpec.v), and the
   third can also merge arms that all apply one continuation
   (FlambdaSimplifySwitchMergeSpec.v). The function that simplifies a whole
   term by types, [simplify_by_types_pruning], takes a rewrite of a [Switch]
   as a parameter.

   This file is to be reviewed: the statements. The functions are those of
   the second and the third slice; what is asked of a rewrite of a [Switch]
   is in FlambdaSimplifyPruningSpec.v ([switch_rewrite],
   [switch_rewrite_sound]).

   The second slice, and the third with nothing known of the primitives, have
   [switch_rewrite_sound]. The second slice has [switch_rewrite_equivariant]
   (FlambdaSimplifyPruningRenamingSpec.v), so that, given it, the function
   over whole terms commutes with renaming. The third, given names for the
   variables that it binds, commutes with the renamings that fix them.

   The statements about [switch_rewrite_sound] assume [meet_sound] and
   [meet_keeps_terms] of the meet, or for the transcribed meet the contract of
   a join, and [apply_cont_rewrite_sound] of the rewrite of [Apply_cont]s. The
   renaming statements assume that the rewrite commutes with renaming, as does
   the meet or, for the transcribed meet, the join. The README.md of
   middle_end/flambda2/rocq/ explains the terms commutes with renaming and
   transcribed meet. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaContainerTypesSpec
  FlambdaSemanticsSpec FlambdaNominalSpec FlambdaCseSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeRenameSpec FlambdaTypingEnv FlambdaEnvRenameSpec FlambdaMeet
  FlambdaMeetSpec FlambdaMeetTermsSpec FlambdaMeetRenameSpec
  FlambdaSimplifySwitchSpec FlambdaSimplifySwitchArmsSpec
  FlambdaSimplifySwitchMergeSpec FlambdaSimplifyPruningSpec
  FlambdaSimplifyPruningRenamingSpec.
From OxCamlFlambda2 Require FlambdaValidatorEquivarianceSpec.
Import ListNotations.

(* ======================================================================== *)
(* The slices have what is asked of a rewrite of a [Switch]                 *)
(* ======================================================================== *)

Definition simplify_switch_arms_rewrite_sound_statement : Prop :=
  ∀ (meet : meet_function) (rewrite : apply_cont_rewrite),
    meet_sound meet ->
    meet_keeps_terms meet ->
    apply_cont_rewrite_sound rewrite ->
    switch_rewrite_sound (simplify_switch_arms meet rewrite).

(* CR-someday mshinwell: The rewrite of a [Switch] is given no record of
   the primitives computed before, so the statements here take the third
   slice with nothing known. To use a record that is not empty, the function
   over whole terms would have to pass it to the rewrite and show that its
   entries hold in the current state ([all_computed], FlambdaCseSpec.v). *)
Definition simplify_switch_merging_rewrite_sound_statement : Prop :=
  ∀ (meet : meet_function) (rewrite : apply_cont_rewrite)
    (fresh : list variable),
    meet_sound meet ->
    meet_keeps_terms meet ->
    apply_cont_rewrite_sound rewrite ->
    switch_rewrite_sound (simplify_switch_merging meet rewrite [] fresh).

(* At the transcribed meet that the contract is proved of. *)
Definition switch_arms_of_meet_to_prove_rewrite_sound_statement : Prop :=
  ∀ (join : join_scoped_envs) (fuel : nat) (rewrite : apply_cont_rewrite),
    join_scoped_envs_sound join ->
    apply_cont_rewrite_sound rewrite ->
    switch_rewrite_sound
      (simplify_switch_arms (meet_to_prove join fuel) rewrite).

Definition switch_merging_of_meet_to_prove_rewrite_sound_statement : Prop :=
  ∀ (join : join_scoped_envs) (fuel : nat) (rewrite : apply_cont_rewrite)
    (fresh : list variable),
    join_scoped_envs_sound join ->
    apply_cont_rewrite_sound rewrite ->
    switch_rewrite_sound
      (simplify_switch_merging (meet_to_prove join fuel) rewrite [] fresh).

(* ======================================================================== *)
(* Renaming: the second slice                                               *)
(* ======================================================================== *)

(* The second slice has [switch_rewrite_equivariant], for a meet and a
   rewrite of [Apply_cont]s that commute with renaming. *)
Definition simplify_switch_arms_rewrite_equivariant_statement : Prop :=
  ∀ (meet : meet_function) (rewrite : apply_cont_rewrite),
    meet_function_equivariant meet ->
    apply_cont_rewrite_equivariant rewrite ->
    switch_rewrite_equivariant (simplify_switch_arms meet rewrite).

(* At the transcribed meet that the contract is proved of, with a join
   that commutes with renaming. *)
Definition switch_arms_of_meet_to_prove_rewrite_equivariant_statement : Prop :=
  ∀ (join : join_scoped_envs) (fuel : nat) (rewrite : apply_cont_rewrite),
    join_scoped_envs_equivariant join ->
    apply_cont_rewrite_equivariant rewrite ->
    switch_rewrite_equivariant
      (simplify_switch_arms (meet_to_prove join fuel) rewrite).

(* Hence, given the second slice, the function that simplifies a whole
   term by types from the environment that knows nothing commutes with
   renaming. *)
Definition simplify_by_types_with_switch_arms_equivariant_statement : Prop :=
  ∀ (meet : meet_function) (rewrite : apply_cont_rewrite),
    meet_function_equivariant meet ->
    apply_cont_rewrite_equivariant rewrite ->
    FlambdaValidatorEquivarianceSpec.rewrite_equivariant
      (simplify_by_types_pruning (simplify_switch_arms meet rewrite)).

(* ======================================================================== *)
(* Renaming, with names that are fixed                                      *)
(* ======================================================================== *)

(* The third slice with given names and nothing known commutes with a
   renaming that fixes the names. *)
Definition simplify_switch_merging_fixed_names_rename_statement : Prop :=
  ∀ (meet : meet_function) (rewrite : apply_cont_rewrite) (r : renaming)
    (fresh : list variable) (tenv : Typing_env.t) (scrutinee : simple)
    (arms : list (Z * apply_cont)),
    meet_function_equivariant meet ->
    apply_cont_rewrite_equivariant rewrite ->
    (* CR-someday mshinwell: This premise leaves out the renamings that move
       a name in [fresh]. Where what is answered binds that name, renaming
       the result moves the binder, but the rewrite of the renamed [Switch]
       still takes its names from [fresh] unchanged. *)
    (∀ x : variable, x ∈ fresh -> rename_variable r x = x) ->
    simplify_switch_merging meet rewrite [] fresh (rename_typing_env r tenv)
      (rename_simple r scrutinee) (rename_arms r arms)
    = option_map (rename_expr r)
        (simplify_switch_merging meet rewrite [] fresh tenv scrutinee arms).
