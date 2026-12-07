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

(* The contracts of a meet and of its join on the runs that have a predicate.

   This file is to be reviewed: the definitions and the statements.
   The proofs are in FlambdaMeetRunsProofs.v, which needs no review.

   The contracts of FlambdaMeetSpec.v of a meet of expanded types and of
   its join are for every valuation that satisfies the environment
   strictly; the model's n-way join does not have its contract on all of
   them (discrepancies T5-5 and T5-10, FlambdaJoinRepairSpec.v). Here
   each contract of FlambdaMeetSpec.v or FlambdaMeetEnvSpec.v takes
   satisfaction as a parameter, set to strict satisfaction and a
   predicate [good] on the static environment, the valuation and the
   typing environment of a run. [handed_on good] says that the five ways
   in which the meet makes an environment keep [good].
   FlambdaJoinMeetCheckedSpec.v gives a predicate and a join.

   At strict satisfaction the definitions with a parameter are those of
   the two files. When [good] holds of every run, the contract on runs
   of a meet of expanded types holds exactly when
   [meet_expanded_head_sound] does. If [handed_on good] holds and a join
   has the contract on its runs, the meet of expanded types with
   [repaired_choices] has [meet_expanded_head_keeps] and the contract on
   its runs at every fuel. Given [handed_on good], a meet with both of
   these, and their other premises, [Meet_env.add_equation] and
   [Meet_env.add_env_extension] have [meet_env_added_on] when they answer.

   middle_end/flambda2/rocq/README.md explains valuation and contract. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaContainerTypesSpec
  FlambdaSemanticsSpec FlambdaClosuresSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaBindingTime FlambdaEnvAliases
  FlambdaEnvAliasesSpec FlambdaTypingEnv FlambdaTypingEnvSpec
  FlambdaTypingEnvInvariantSpec FlambdaTypingEnvKindedSpec
  FlambdaMeetGrammar FlambdaExpandHead FlambdaMeetEnv FlambdaMeet
  FlambdaMeetSpec FlambdaMeetEnvSpec FlambdaMeetExamplesSpec.
Import ListNotations.

(* ======================================================================== *)
(* A predicate on runs                                                      *)
(* ======================================================================== *)

(* A predicate on a run: on its static environment, its valuation and
   its typing environment. *)
Definition run_predicate : Type :=
  static_env -> env -> Typing_env.t -> Prop.

(* The valuation satisfies the environment strictly, and the run has
   [good]. *)
Definition satisfied_on (good : run_predicate) : run_predicate :=
  fun statics valuation tenv =>
    typing_env_satisfied_strictly statics valuation tenv
    ∧ good statics valuation tenv.

(* ======================================================================== *)
(* The contracts, with satisfaction as a parameter                          *)
(* ======================================================================== *)

(* [meet_expanded_head_sound] (FlambdaMeetSpec.v), with [satisfied] in
   the place of [typing_env_satisfied_strictly]. *)
Definition meet_expanded_head_sound_under (satisfied : run_predicate)
    (meet_head : meet_expanded_head) : Prop :=
  ∀ (statics : static_env) (valuation : env) (menv : Meet_env.t)
    (expanded1 expanded2 : Expanded_type.t) (v : value)
    (result : Meet_result.t Expanded_type.t),
    let tenv := Meet_env.typing_env menv in
    meet_inputs_well_formed tenv (Expanded_type.to_type expanded1)
      (Expanded_type.to_type expanded2) ->
    statics_valid statics ->
    satisfied statics valuation tenv ->
    type_satisfied statics valuation v (Expanded_type.to_type expanded1) ->
    type_satisfied statics valuation v (Expanded_type.to_type expanded2) ->
    meet_head menv expanded1 expanded2 = Some result ->
    ∃ (r : meet_return_value Expanded_type.t) (menv' : Meet_env.t)
      (valuation' : env),
      result = Meet_result.Ok r menv'
      ∧ extended_from tenv valuation valuation'
      ∧ satisfied statics valuation' (Meet_env.typing_env menv')
      ∧ type_satisfied statics valuation' v
          (Expanded_type.to_type (extract_value r expanded1 expanded2))
      ∧ keeps_equations_valued tenv (Meet_env.typing_env menv') valuation
          valuation'.

(* [join_scoped_envs_sound] (FlambdaMeetSpec.v), with [satisfied] in
   the place of [typing_env_satisfied_strictly], and the definition
   above in the place of [meet_expanded_head_sound]. *)
Definition join_scoped_envs_sound_under (satisfied : run_predicate)
    (join : join_scoped_envs) : Prop :=
  ∀ (meet_head : meet_expanded_head) (initial_env result : Meet_env.t)
    (scoped_envs : list Typing_env.t),
    let initial_tenv := Meet_env.typing_env initial_env in
    meet_expanded_head_sound_under satisfied meet_head ->
    meet_expanded_head_keeps meet_head ->
    typing_env_fits initial_tenv ->
    (∀ scoped_env : Typing_env.t,
      scoped_env ∈ scoped_envs -> scoped_env_of initial_tenv scoped_env) ->
    scoped_envs_agree scoped_envs ->
    join meet_head (Typing_env.current_scope initial_tenv) initial_env
      initial_tenv scoped_envs
    = Some result ->
    (∀ (scoped_env : Typing_env.t) (statics : static_env) (valuation : env),
      scoped_env ∈ scoped_envs ->
      statics_valid statics ->
      satisfied statics valuation initial_tenv ->
      satisfied statics valuation scoped_env ->
      equations_valued scoped_env (Typing_env.current_scope initial_tenv)
        valuation ->
      ∃ valuation' : env,
        extended_from scoped_env valuation valuation'
        ∧ satisfied statics valuation' (Meet_env.typing_env result)
        ∧ keeps_equations_valued initial_tenv (Meet_env.typing_env result)
            valuation valuation')
    ∧ meet_env_extends initial_env result
    ∧ typing_env_fits (Meet_env.typing_env result)
    ∧ (∀ x : variable,
        Typing_env.mem None (Meet_env.typing_env result) (Name_var x)
        = true ->
        Typing_env.mem None initial_tenv (Name_var x) = false ->
        (∀ scoped_env : Typing_env.t,
          scoped_env ∈ scoped_envs ->
          Typing_env.mem None scoped_env (Name_var x) = false) ->
        among x (Meet_env.names_to_avoid initial_env) = false
        ∧ among x (Meet_env.names_to_avoid result) = true)
    ∧ (∀ x : variable,
        Typing_env.mem None (Meet_env.typing_env result) (Name_var x)
        = true ->
        Typing_env.mem None initial_tenv (Name_var x) = false ->
        Typing_env.mem (Some Name_mode.normal) (Meet_env.typing_env result)
          (Name_var x)
        = false)
    ∧ ∀ (scoped_env : Typing_env.t) (s : simple) (kind : flambda_kind),
        scoped_env ∈ scoped_envs ->
        Typing_env.mem_simple None (Meet_env.typing_env result) s = true ->
        simple_of_kind scoped_env s kind ->
        simple_of_kind (Meet_env.typing_env result) s kind.

(* [meet_env_added] (FlambdaMeetEnvSpec.v), with [satisfied] in the
   place of [typing_env_satisfied_strictly]. *)
Definition meet_env_added_under (satisfied : run_predicate)
    (statics : static_env) (valuation : env) (menv menv' : Meet_env.t)
    : Prop :=
  let tenv := Meet_env.typing_env menv in
  let tenv' := Meet_env.typing_env menv' in
  ∃ valuation' : env,
    extended_from tenv valuation valuation'
    ∧ satisfied statics valuation' tenv'
    ∧ keeps_equations_valued tenv tenv' valuation valuation'.

(* At [typing_env_satisfied_strictly], the three definitions above are
   those of FlambdaMeetSpec.v and FlambdaMeetEnvSpec.v. *)
Definition sound_under_strictly_is_sound_statement : Prop :=
  ∀ meet_head : meet_expanded_head,
    meet_expanded_head_sound_under typing_env_satisfied_strictly meet_head
    = meet_expanded_head_sound meet_head.

Definition join_under_strictly_is_sound_statement : Prop :=
  ∀ join : join_scoped_envs,
    join_scoped_envs_sound_under typing_env_satisfied_strictly join
    = join_scoped_envs_sound join.

Definition added_under_strictly_is_added_statement : Prop :=
  ∀ (statics : static_env) (valuation : env) (menv menv' : Meet_env.t),
    meet_env_added_under typing_env_satisfied_strictly statics valuation menv
      menv'
    = meet_env_added statics valuation menv menv'.

(* ======================================================================== *)
(* The contracts on the runs that have a predicate                          *)
(* ======================================================================== *)

Definition meet_expanded_head_sound_on (good : run_predicate)
    (meet_head : meet_expanded_head) : Prop :=
  meet_expanded_head_sound_under (satisfied_on good) meet_head.

Definition join_scoped_envs_sound_on (good : run_predicate)
    (join : join_scoped_envs) : Prop :=
  join_scoped_envs_sound_under (satisfied_on good) join.

Definition meet_env_added_on (good : run_predicate) (statics : static_env)
    (valuation : env) (menv menv' : Meet_env.t) : Prop :=
  meet_env_added_under (satisfied_on good) statics valuation menv menv'.

(* At the predicate that every run has, the contract on runs of a meet
   of expanded types holds exactly when [meet_expanded_head_sound] does. *)
Definition sound_on_every_run_statement : Prop :=
  ∀ meet_head : meet_expanded_head,
    meet_expanded_head_sound_on (fun _ _ _ => True) meet_head
    <-> meet_expanded_head_sound meet_head.

(* ======================================================================== *)
(* What is asked of the predicate                                           *)
(* ======================================================================== *)

(* What is asked of [good]: each of the five ways below in which the
   functions of the meet make an environment keeps [good] of a run that
   satisfies its environment strictly. *)
Definition handed_on (good : run_predicate) : Prop :=
  (* The same environment, under a valuation that agrees with the first
     on the variables that the environment knows ([extended_from]). *)
  (∀ (statics : static_env) (tenv : Typing_env.t) (valuation valuation' : env),
     typing_env_well_formed tenv = true ->
     extended_from tenv valuation valuation' ->
     satisfied_on good statics valuation tenv ->
     good statics valuation' tenv)
  (* A name is given a type that its value has, if it has a value. *)
  ∧ (∀ (statics : static_env) (valuation : env) (tenv : Typing_env.t)
       (n : name) (ty : flambda_type),
       satisfied_on good statics valuation tenv ->
       (∀ v : value,
          value_of_name valuation n = Some v ->
          type_satisfied statics valuation v ty) ->
       good statics valuation (Typing_env.replace_equation tenv n ty))
  (* Two simples that evaluate to the same value, or both to none, are
     made aliases. *)
  ∧ (∀ (statics : static_env) (valuation : env) (tenv : Typing_env.t)
       (canonical_element1 canonical_element2 : simple)
       (result : Typing_env.add_alias_result),
       satisfied_on good statics valuation tenv ->
       Typing_env.add_alias tenv canonical_element1 canonical_element2
       = Some (Ok result) ->
       eval_simple valuation canonical_element1
       = eval_simple valuation canonical_element2 ->
       good statics valuation (Typing_env.add_alias_result_t result))
  (* A scope is entered. *)
  ∧ (∀ (statics : static_env) (valuation : env) (tenv : Typing_env.t),
       satisfied_on good statics valuation tenv ->
       good statics valuation (Typing_env.increment_scope tenv))
  (* A variable is defined for types only. If it has a value, the value
     is of kind [k], and some environment [tenv0] that the valuation
     satisfies strictly, with [good], knows the variable. *)
  ∧ ∀ (statics : static_env) (valuation : env) (tenv : Typing_env.t)
      (x : variable) (k : flambda_kind),
      satisfied_on good statics valuation tenv ->
      (∀ v : value,
         lookup x valuation = Some v ->
         kind_of_value v = k
         ∧ ∃ tenv0 : Typing_env.t,
             satisfied_on good statics valuation tenv0
             ∧ Typing_env.mem None tenv0 (Name_var x) = true) ->
      good statics valuation
        (Typing_env.add_variable_definition tenv x k Name_mode.in_types).

(* ======================================================================== *)
(* The meet, on the runs of a predicate                                     *)
(* ======================================================================== *)

(* If [handed_on good] holds and the join has the contract on the runs
   with [good], the meet of expanded types with [repaired_choices] has
   [meet_expanded_head_keeps] and the contract on those runs, at any fuel. *)
(* CR-someday mshinwell: [Meet.meet], [Flambda2_types.add_equation],
   [Flambda2_types.add_env_extension] and
   [Flambda2_types.add_equations_on_params] (FlambdaMeet.v) have no contract
   here that preserves a predicate on runs. *)
Definition meet_to_prove_sound_on_statement : Prop :=
  ∀ (good : run_predicate) (join : join_scoped_envs) (fuel : nat),
    handed_on good ->
    join_scoped_envs_sound_on good join ->
    meet_expanded_head_keeps
      (Meet.meet_expanded_head join repaired_choices fuel)
    ∧ meet_expanded_head_sound_on good
        (Meet.meet_expanded_head join repaired_choices fuel).

(* [meet_env_add_equation_sound_statement] (FlambdaMeetEnvSpec.v), on
   the runs of a predicate that is handed on, with the contract on those
   runs of the meet of expanded types as a premise. *)
Definition add_equation_on_statement : Prop :=
  ∀ (good : run_predicate) (mh : meet_expanded_head) (statics : static_env)
    (valuation : env) (menv menv' : Meet_env.t) (n : name)
    (ty : flambda_type) (v : value),
    handed_on good ->
    meet_expanded_head_keeps mh ->
    meet_expanded_head_sound_on good mh ->
    typing_env_fits (Meet_env.typing_env menv) ->
    type_fits (Meet_env.typing_env menv) ty ->
    simple_of_kind (Meet_env.typing_env menv) (simple_of_name n) (kind ty) ->
    statics_valid statics ->
    satisfied_on good statics valuation (Meet_env.typing_env menv) ->
    value_of_name valuation n = Some v ->
    type_satisfied statics valuation v ty ->
    Meet_env.add_equation menv n ty mh = Some menv' ->
    meet_env_added_on good statics valuation menv menv'.

(* [meet_env_add_env_extension_sound_statement] (FlambdaMeetEnvSpec.v),
   in the same way. *)
Definition add_env_extension_on_statement : Prop :=
  ∀ (good : run_predicate) (mh : meet_expanded_head) (statics : static_env)
    (valuation : env) (menv menv' : Meet_env.t) (extension : env_extension),
    handed_on good ->
    meet_expanded_head_keeps mh ->
    meet_expanded_head_sound_on good mh ->
    typing_env_fits (Meet_env.typing_env menv) ->
    env_extension_fits (Meet_env.typing_env menv) extension ->
    env_extension_kinded (Meet_env.typing_env menv) extension ->
    statics_valid statics ->
    satisfied_on good statics valuation (Meet_env.typing_env menv) ->
    env_extension_satisfied statics valuation extension ->
    Meet_env.add_env_extension menv extension mh = Some menv' ->
    meet_env_added_on good statics valuation menv menv'.
