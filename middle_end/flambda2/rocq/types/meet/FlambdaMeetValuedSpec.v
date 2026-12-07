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

(* A precise form of what the contract of the meet says of equations.

   This file is to be reviewed: the definitions and the statements.
   The proofs are in FlambdaMeetValuedProofs.v, which needs no review;
   the laws that they use are proved in FlambdaMeetValuedLaws.v.

   Of the equations, the contract of the meet (FlambdaMeetSpec.v) asks
   only [keeps_equations_valued]: for every scope, if every equation after
   it was on a name that has a value, the same holds afterwards. If the
   input has such an equation on a name without a value after the chosen
   scope, the clause asks nothing at that scope. The n-way join can
   introduce such an equation (T5-5, T5-10).
   [keeps_precisely] asks, whatever the environment given, that each
   equation after a scope be on a name that had one there before or that
   has a value, and it implies [keeps_equations_valued].

   The contracts of the meet of expanded types ([meet_expanded_head]), of
   the join and of [Meet_env] take the relation as a parameter: at
   [keeps_equations_valued] they are those of FlambdaMeetSpec.v and
   FlambdaMeetEnvSpec.v, at [keeps_precisely] the precise contracts. The
   file states that:
   - the precise contract of a meet of expanded types implies the contract;
   - with a join that has the precise contract, so has the meet of expanded
     types of the transcribed meet with [repaired_choices], at every fuel;
   - the join that forgets has the precise contract, and so has the meet of
     expanded types made with it;
   - [Meet_env.add_equation] and [Meet_env.add_env_extension], given a meet
     with [meet_expanded_head_keeps] and the precise contract, conclude
     [meet_env_added_precisely].
   The README.md of middle_end/flambda2/rocq/ explains the terms used. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaContainerTypesSpec
  FlambdaSemanticsSpec FlambdaClosuresSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaBindingTime FlambdaEnvAliases
  FlambdaEnvAliasesSpec FlambdaTypingEnv FlambdaTypingEnvSpec
  FlambdaTypingEnvKindedSpec FlambdaMeetGrammar FlambdaExpandHead
  FlambdaMeetEnv FlambdaMeet FlambdaMeetSpec FlambdaMeetEnvSpec
  FlambdaMeetExamplesSpec.
Import ListNotations.

(* ======================================================================== *)
(* The relation                                                             *)
(* ======================================================================== *)

(* The variable is canonical, and its type is the unknown type of kind
   [k]. No statement here shows that a variable newly defined in an
   environment with [typing_env_invariant] (FlambdaTypingEnvInvariantSpec.v)
   is [untouched]. *)
Definition untouched (tenv : Typing_env.t) (x : variable) (k : flambda_kind)
    : Prop :=
  is_canonical (Typing_env.aliases tenv) (Var x)
  ∧ ∃ binding_time_and_mode : Binding_time.With_name_mode.t,
      Keyed.lookup name_eqb (Name_var x) (Typing_env.names_to_types tenv)
      = Some (unknown k, binding_time_and_mode).

(* The name has an equation in a level after the scope. *)
Definition equated_after (tenv : Typing_env.t) (cut_after : Scope.t)
    (n : name) : Prop :=
  ∃ (one_level : Typing_env.One_level.t) (ty : flambda_type),
    one_level ∈ Typing_env.current_level tenv :: Typing_env.prev_levels tenv
    ∧ (cut_after < Typing_env.One_level.scope one_level)%Z
    ∧ (n, ty)
      ∈ Typing_env_level.equations (Typing_env.One_level.level one_level).

(* For every scope, an equation that [tenv'] has after it is on a name that
   had an equation after it in [tenv], or on a name that has a value in
   [valuation']. In the first case, if the name had a value in [valuation],
   it has one in [valuation']; the two equations may differ in type and in
   level. *)
Definition equations_added_valued (tenv tenv' : Typing_env.t)
    (valuation valuation' : env) : Prop :=
  ∀ (cut_after : Scope.t) (one_level : Typing_env.One_level.t) (n : name)
    (ty : flambda_type),
    one_level ∈ Typing_env.current_level tenv' :: Typing_env.prev_levels tenv'
    ->
    (cut_after < Typing_env.One_level.scope one_level)%Z ->
    (n, ty)
    ∈ Typing_env_level.equations (Typing_env.One_level.level one_level) ->
    (equated_after tenv cut_after n
     ∧ ((∃ v : value, value_of_name valuation n = Some v) ->
        ∃ v' : value, value_of_name valuation' n = Some v'))
    ∨ ∃ v : value, value_of_name valuation' n = Some v.

(* A variable that is [untouched] and has no value stays so. *)
Definition untouched_stay (tenv tenv' : Typing_env.t)
    (valuation valuation' : env) : Prop :=
  ∀ (x : variable) (k : flambda_kind),
    untouched tenv x k ->
    lookup x valuation = None ->
    untouched tenv' x k ∧ lookup x valuation' = None.

Definition keeps_precisely (tenv tenv' : Typing_env.t)
    (valuation valuation' : env) : Prop :=
  equations_added_valued tenv tenv' valuation valuation'
  ∧ untouched_stay tenv tenv' valuation valuation'.

(* The relation implies what the contract of a meet says of equations. *)
Definition keeps_precisely_gives_statement : Prop :=
  ∀ (tenv tenv' : Typing_env.t) (valuation valuation' : env),
    keeps_precisely tenv tenv' valuation valuation' ->
    keeps_equations_valued tenv tenv' valuation valuation'.

(* ======================================================================== *)
(* The contracts, with the relation as a parameter                          *)
(* ======================================================================== *)

(* [meet_expanded_head_sound] (FlambdaMeetSpec.v), with [keeps] in the
   place of [keeps_equations_valued]. *)
Definition meet_expanded_head_sound_with
    (keeps : Typing_env.t -> Typing_env.t -> env -> env -> Prop)
    (meet_head : meet_expanded_head) : Prop :=
  ∀ (statics : static_env) (valuation : env) (menv : Meet_env.t)
    (expanded1 expanded2 : Expanded_type.t) (v : value)
    (result : Meet_result.t Expanded_type.t),
    let tenv := Meet_env.typing_env menv in
    meet_inputs_well_formed tenv (Expanded_type.to_type expanded1)
      (Expanded_type.to_type expanded2) ->
    statics_valid statics ->
    typing_env_satisfied_strictly statics valuation tenv ->
    type_satisfied statics valuation v (Expanded_type.to_type expanded1) ->
    type_satisfied statics valuation v (Expanded_type.to_type expanded2) ->
    meet_head menv expanded1 expanded2 = Some result ->
    ∃ (r : meet_return_value Expanded_type.t) (menv' : Meet_env.t)
      (valuation' : env),
      result = Meet_result.Ok r menv'
      ∧ extended_from tenv valuation valuation'
      ∧ typing_env_satisfied_strictly statics valuation'
          (Meet_env.typing_env menv')
      ∧ type_satisfied statics valuation' v
          (Expanded_type.to_type (extract_value r expanded1 expanded2))
      ∧ keeps tenv (Meet_env.typing_env menv') valuation valuation'.

(* [join_scoped_envs_sound] (FlambdaMeetSpec.v), with [keeps] in the place
   of [keeps_equations_valued] and the definition above in the place of
   [meet_expanded_head_sound]. *)
Definition join_scoped_envs_sound_with
    (keeps : Typing_env.t -> Typing_env.t -> env -> env -> Prop)
    (join : join_scoped_envs) : Prop :=
  ∀ (meet_head : meet_expanded_head) (initial_env result : Meet_env.t)
    (scoped_envs : list Typing_env.t),
    let initial_tenv := Meet_env.typing_env initial_env in
    meet_expanded_head_sound_with keeps meet_head ->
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
      typing_env_satisfied_strictly statics valuation initial_tenv ->
      typing_env_satisfied_strictly statics valuation scoped_env ->
      equations_valued scoped_env (Typing_env.current_scope initial_tenv)
        valuation ->
      ∃ valuation' : env,
        extended_from scoped_env valuation valuation'
        ∧ typing_env_satisfied_strictly statics valuation'
            (Meet_env.typing_env result)
        ∧ keeps initial_tenv (Meet_env.typing_env result) valuation
            valuation')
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

(* [meet_env_added] (FlambdaMeetEnvSpec.v), with [keeps] in the place of
   [keeps_equations_valued]. *)
Definition meet_env_added_with
    (keeps : Typing_env.t -> Typing_env.t -> env -> env -> Prop)
    (statics : static_env) (valuation : env) (menv menv' : Meet_env.t)
    : Prop :=
  let tenv := Meet_env.typing_env menv in
  let tenv' := Meet_env.typing_env menv' in
  ∃ valuation' : env,
    extended_from tenv valuation valuation'
    ∧ typing_env_satisfied_strictly statics valuation' tenv'
    ∧ keeps tenv tenv' valuation valuation'.

(* At [keeps_equations_valued], the three definitions above are those of
   FlambdaMeetSpec.v and FlambdaMeetEnvSpec.v. *)
Definition sound_with_valued_is_sound_statement : Prop :=
  ∀ meet_head : meet_expanded_head,
    meet_expanded_head_sound_with keeps_equations_valued meet_head
    = meet_expanded_head_sound meet_head.

Definition join_with_valued_is_sound_statement : Prop :=
  ∀ join : join_scoped_envs,
    join_scoped_envs_sound_with keeps_equations_valued join
    = join_scoped_envs_sound join.

Definition added_with_valued_is_added_statement : Prop :=
  ∀ (statics : static_env) (valuation : env) (menv menv' : Meet_env.t),
    meet_env_added_with keeps_equations_valued statics valuation menv menv'
    = meet_env_added statics valuation menv menv'.

(* ======================================================================== *)
(* The precise contracts                                                    *)
(* ======================================================================== *)

Definition meet_expanded_head_precise (meet_head : meet_expanded_head)
    : Prop :=
  meet_expanded_head_sound_with keeps_precisely meet_head.

(* Only the join that forgets is shown to have this contract
   ([forgetful_join_precise_statement]). *)
Definition join_scoped_envs_precise (join : join_scoped_envs) : Prop :=
  join_scoped_envs_sound_with keeps_precisely join.

Definition meet_env_added_precisely (statics : static_env) (valuation : env)
    (menv menv' : Meet_env.t) : Prop :=
  meet_env_added_with keeps_precisely statics valuation menv menv'.

(* The precise contract of a meet of expanded types implies the
   contract. *)
Definition meet_precise_gives_sound_statement : Prop :=
  ∀ meet_head : meet_expanded_head,
    meet_expanded_head_precise meet_head ->
    meet_expanded_head_sound meet_head.

(* With a join that has the precise contract, the meet of expanded types
   of the transcribed meet with [repaired_choices] has, at every fuel,
   [meet_expanded_head_keeps] and the precise contract. The first conjunct
   is also concluded by [meet_to_prove_expanded_heads_statement]
   (FlambdaMeetClosuresSpec.v), which assumes the contract of the join. *)
(* CR-someday mshinwell: [Meet.meet], [Flambda2_types.add_equation],
   [Flambda2_types.add_env_extension] and
   [Flambda2_types.add_equations_on_params] (FlambdaMeet.v) have no precise
   contract here. *)
Definition meet_to_prove_precise_statement : Prop :=
  ∀ (join : join_scoped_envs) (fuel : nat),
    join_scoped_envs_precise join ->
    meet_expanded_head_keeps
      (Meet.meet_expanded_head join repaired_choices fuel)
    ∧ meet_expanded_head_precise
        (Meet.meet_expanded_head join repaired_choices fuel).

(* The join that forgets has the precise contract: it answers the
   environment that it is given. *)
Definition forgetful_join_precise_statement : Prop :=
  join_scoped_envs_precise forgetful_join.

(* The meet of expanded types made with the join that forgets has the
   precise contract at every fuel. *)
Definition meet_with_forgetful_precise_statement : Prop :=
  ∀ fuel : nat,
    meet_expanded_head_precise
      (Meet.meet_expanded_head forgetful_join repaired_choices fuel).

(* [meet_env_add_equation_sound_statement] (FlambdaMeetEnvSpec.v) for
   [Meet_env.add_equation], with the precise contract of the meet of
   expanded types as a premise and the precise form of what is added as
   the conclusion. *)
Definition add_equation_precise_statement : Prop :=
  ∀ (mh : meet_expanded_head) (statics : static_env) (valuation : env)
    (menv menv' : Meet_env.t) (n : name) (ty : flambda_type) (v : value),
    meet_expanded_head_keeps mh ->
    meet_expanded_head_precise mh ->
    typing_env_fits (Meet_env.typing_env menv) ->
    type_fits (Meet_env.typing_env menv) ty ->
    simple_of_kind (Meet_env.typing_env menv) (simple_of_name n) (kind ty) ->
    statics_valid statics ->
    typing_env_satisfied_strictly statics valuation (Meet_env.typing_env menv)
    ->
    (* CR-someday mshinwell: This premise leaves out calls that add an
       equation on a name that has no value in the run, such as a variable
       that the n-way join brings in from another environment joined. *)
    value_of_name valuation n = Some v ->
    type_satisfied statics valuation v ty ->
    Meet_env.add_equation menv n ty mh = Some menv' ->
    meet_env_added_precisely statics valuation menv menv'.

(* [meet_env_add_env_extension_sound_statement] (FlambdaMeetEnvSpec.v) for
   [Meet_env.add_env_extension], in the same way. *)
Definition add_env_extension_precise_statement : Prop :=
  ∀ (mh : meet_expanded_head) (statics : static_env) (valuation : env)
    (menv menv' : Meet_env.t) (extension : env_extension),
    meet_expanded_head_keeps mh ->
    meet_expanded_head_precise mh ->
    typing_env_fits (Meet_env.typing_env menv) ->
    env_extension_fits (Meet_env.typing_env menv) extension ->
    env_extension_kinded (Meet_env.typing_env menv) extension ->
    statics_valid statics ->
    typing_env_satisfied_strictly statics valuation (Meet_env.typing_env menv)
    ->
    env_extension_satisfied statics valuation extension ->
    Meet_env.add_env_extension menv extension mh = Some menv' ->
    meet_env_added_precisely statics valuation menv menv'.
