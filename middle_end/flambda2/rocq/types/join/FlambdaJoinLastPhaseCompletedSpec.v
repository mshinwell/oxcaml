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

(* THE LAST PHASE OF THE TRANSCRIBED JOIN, WHERE THE VALUATION OF THE
   TARGET IS COMPLETED. Version 3; versions 1 and 2, which are not in
   this tree, were refuted and are withdrawn.
   This version states no new statement of the meet: it is proved with
   [meet_env_add_env_extension_sound] (FlambdaMeetEnvSpec.v) as it is,
   in FlambdaJoinLastPhaseCompletedProofs.v.

   THIS FILE NAMES THE MODEL ONLY. It is beside
   [last_phase_satisfied_statement] (join/FlambdaJoinMeetSpec.v); no
   definition of the model is changed; one is added
   ([valuation_completed]).

   WHY. The last premise of [last_phase_satisfied_statement] asks that
   every name of an equation that the last phase adds have a value in
   the valuation of the target that the state gives
   ([target_valuation], FlambdaJoinStateSpec.v). That fails where the
   join makes or brings in a variable that has no value at the
   environment of a use.

   WHAT CHANGES, AGAINST [last_phase_satisfied_statement]:
   - THE LAST PREMISE GOES. In its place one premise: there is a
     valuation [tv'] such that [valuation_completed] holds of the
     valuation of the target [tv] and [tv'], with the variables that
     the last phase defines (brought in and kept), and both extensions
     are true at [tv'] ([env_extension_satisfied], of the equations
     and of the relation equations: the effective map of each, and each
     of its names with a value).
   - [valuation_completed] asks, in full: [tv'] has what [tv] has for
     each variable that has a value in [tv]; [tv'] has what [tv] has
     (a value, or none) for each variable that the use or the source
     knows ([known_to]); and each value that [tv'] gives a variable that
     the last phase defines and that has no value in [tv] is of the kind
     of that variable.
   - THE CONCLUSION LOSES [keeps_equations_valued] (FlambdaMeetSpec.v);
     the rest is as it was: a valuation that has what the valuation
     given has for each variable that the use knows and for each that
     the source knows ([extended_from], both), satisfies the target
     strictly, and in which the definitions that the last phase answers
     hold ([definitions_hold]).
   The other premises are those of [last_phase_satisfied_statement],
   the same words.

   WHAT IT LEAVES TO THE CALLER: that such a [tv'] exists, for a join of
   the compiler's uses; nothing here shows that.

   THE CASE WHERE IT IS [tv] ITSELF
   ([last_phase_satisfied_valued_statement], the second statement):
   the premises of [last_phase_satisfied_statement] in the same words,
   its last premise among them (every name of an equation that the last
   phase adds has a value in [tv]), and the conclusion above. It is
   proved from the first statement with [tv'] = [tv]. A test outside
   this tree counted, at the joins of the n-way sets, the uses at which
   that last premise holds; the count is in the head of the file that
   takes this case to the join. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaMapSpec
  FlambdaSemanticsSpec FlambdaClosuresSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaTypeWellFormedSpec FlambdaBindingTime
  FlambdaTypingEnv FlambdaTypingEnvSpec
  FlambdaTypingEnvInvariantSpec FlambdaTypingEnvKindedSpec FlambdaJoinEnv
  FlambdaJoinSpec FlambdaJoinEnvSpec FlambdaJoinStateSpec
  FlambdaJoinDefineSpec FlambdaJoinFitsSpec FlambdaJoinAddsSpec
  FlambdaJoinKindsSpec FlambdaJoinNamesSpec FlambdaTypeAliasKindsSpec
  FlambdaMeetGrammar FlambdaMeetEnv FlambdaMeet FlambdaMeetSpec
  FlambdaMeetEnvSpec FlambdaJoinMeet FlambdaJoinMeetSpec.
Import ListNotations.

(* ======================================================================== *)
(* A valuation of the target, completed                                     *)
(* ======================================================================== *)

(* [completed] is [tv] completed at the variables [defined]: it has
   what [tv] has where [tv] has a value, and what [tv] has, a value or
   none, at each variable that the use or the source knows; a value
   that it gives a variable of [defined] that has none in [tv] is of
   the kind of that variable. *)
Definition valuation_completed (s : Join_env.t) (use : Typing_env.t)
    (defined : list (variable * flambda_kind)) (tv completed : env) : Prop :=
  (∀ (x : variable) (v : value),
     lookup x tv = Some v -> lookup x completed = Some v)
  ∧ (∀ x : variable,
       known_to s use x = true -> lookup x completed = lookup x tv)
  ∧ (∀ (x : variable) (k : flambda_kind) (v : value),
       (x, k) ∈ defined ->
       lookup x tv = None ->
       lookup x completed = Some v ->
       kind_of_value v = k).

(* ======================================================================== *)
(* The last phase, at a completed valuation                                 *)
(* ======================================================================== *)

(* [last_phase_satisfied_statement] (FlambdaJoinMeetSpec.v) with its
   last premise replaced by a completed valuation at which both
   extensions are true, and without [keeps_equations_valued] in its
   conclusion. *)
Definition last_phase_satisfied_completed_statement : Prop :=
  ∀ (tenv : Typing_env.t) (fuel : nat) (source : Typing_env.t)
    (s : Join_env.t) (relations : Join_env.inverse_relations)
    (mh : meet_expanded_head) (menv menv1 target : Meet_env.t)
    (kept : list (variable * flambda_kind))
    (equations relation_equations : list (name * flambda_type))
    (definitions : finite_map (Simples_in_joined_envs.t * flambda_kind))
    (index : Index.t) (use : Typing_env.t) (statics : static_env)
    (valuation : env),
    state_true source s ->
    relations_hold s relations ->
    relations_nonempty relations ->
    state_scoped s ->
    state_kinded s ->
    joined_envs_are typing_env_invariant s ->
    joined_envs_are typing_env_kinded s ->
    symbols_of_joined_envs_in_source source s ->
    equations_kinded s ->
    relations_kinded s relations ->
    Meet_env.typing_env menv = source ->
    typing_env_fits (Meet_env.typing_env menv) ->
    (∀ x : variable,
       x ∈ names_to_avoid s ->
       among x (Meet_env.names_to_avoid menv) = true) ->
    last_phase_adds tenv fuel s relations kept equations relation_equations
      definitions ->
    let defined :=
      Bindings_in_target_env.imported_variables_in_order
        (Join_env.bindings s)
      ++ kept
    in
    let menv0 := variables_defined meet_env_functions menv defined in
    types_fit_otherwise (Meet_env.typing_env menv0)
      (equations ++ relation_equations) ->
    meet_expanded_head_keeps mh ->
    meet_expanded_head_sound mh ->
    Meet_env.add_env_extension menv0 (Env_extension equations) mh
    = Some menv1 ->
    Meet_env.add_env_extension menv1 (Env_extension relation_equations) mh
    = Some target ->
    Join_env.joined_env s index = Some use ->
    statics_valid statics ->
    typing_env_satisfied_strictly statics valuation source ->
    typing_env_satisfied_strictly statics valuation use ->
    tags_at s use statics valuation ->
    aliases_have_values s index use valuation ->
    relation_scrutinees_have_values s relations index use valuation ->
    let tv := target_valuation s index use valuation in
    (∃ tv' : env,
       valuation_completed s use defined tv tv'
       ∧ env_extension_satisfied statics tv' (Env_extension equations)
       ∧ env_extension_satisfied statics tv'
           (Env_extension relation_equations)) ->
    ∃ valuation' : env,
      extended_from use valuation valuation'
      ∧ typing_env_satisfied_strictly statics valuation'
          (Meet_env.typing_env target)
      ∧ extended_from source valuation valuation'
      ∧ definitions_hold definitions index valuation valuation'.

(* ======================================================================== *)
(* The case where every name of an equation added has a value              *)
(* ======================================================================== *)

(* [last_phase_satisfied_statement] (FlambdaJoinMeetSpec.v), all its
   premises the same words, its last premise among them (every name of
   an equation that the last phase adds has a value in the valuation of
   the target), and without [keeps_equations_valued] in its conclusion:
   the case in which the valuation of the target is its own completion
   ([valuation_completed] of [tv] and [tv]). *)
Definition last_phase_satisfied_valued_statement : Prop :=
  ∀ (tenv : Typing_env.t) (fuel : nat) (source : Typing_env.t)
    (s : Join_env.t) (relations : Join_env.inverse_relations)
    (mh : meet_expanded_head) (menv menv1 target : Meet_env.t)
    (kept : list (variable * flambda_kind))
    (equations relation_equations : list (name * flambda_type))
    (definitions : finite_map (Simples_in_joined_envs.t * flambda_kind))
    (index : Index.t) (use : Typing_env.t) (statics : static_env)
    (valuation : env),
    state_true source s ->
    relations_hold s relations ->
    relations_nonempty relations ->
    state_scoped s ->
    state_kinded s ->
    joined_envs_are typing_env_invariant s ->
    joined_envs_are typing_env_kinded s ->
    symbols_of_joined_envs_in_source source s ->
    equations_kinded s ->
    relations_kinded s relations ->
    Meet_env.typing_env menv = source ->
    typing_env_fits (Meet_env.typing_env menv) ->
    (∀ x : variable,
       x ∈ names_to_avoid s ->
       among x (Meet_env.names_to_avoid menv) = true) ->
    last_phase_adds tenv fuel s relations kept equations relation_equations
      definitions ->
    let defined :=
      Bindings_in_target_env.imported_variables_in_order
        (Join_env.bindings s)
      ++ kept
    in
    let menv0 := variables_defined meet_env_functions menv defined in
    types_fit_otherwise (Meet_env.typing_env menv0)
      (equations ++ relation_equations) ->
    meet_expanded_head_keeps mh ->
    meet_expanded_head_sound mh ->
    Meet_env.add_env_extension menv0 (Env_extension equations) mh
    = Some menv1 ->
    Meet_env.add_env_extension menv1 (Env_extension relation_equations) mh
    = Some target ->
    Join_env.joined_env s index = Some use ->
    statics_valid statics ->
    typing_env_satisfied_strictly statics valuation source ->
    typing_env_satisfied_strictly statics valuation use ->
    tags_at s use statics valuation ->
    aliases_have_values s index use valuation ->
    relation_scrutinees_have_values s relations index use valuation ->
    let tv := target_valuation s index use valuation in
    (∀ (n : name) (ty : flambda_type),
       (n, ty) ∈ equations ++ relation_equations ->
       ∃ v : value, value_of_name tv n = Some v) ->
    ∃ valuation' : env,
      extended_from use valuation valuation'
      ∧ typing_env_satisfied_strictly statics valuation'
          (Meet_env.typing_env target)
      ∧ extended_from source valuation valuation'
      ∧ definitions_hold definitions index valuation valuation'.
