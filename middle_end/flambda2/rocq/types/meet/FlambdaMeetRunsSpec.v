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

(* The contracts of a meet and of its join, on the runs that have a
   predicate.

   This file is to be reviewed: the definitions and the statements.
   The proofs are in FlambdaMeetRunsProofs.v, which needs no review.

   What it is for. The contract of a meet of expanded types and the
   contract that the meet has for its join (FlambdaMeetSpec.v) are
   for every valuation that satisfies the environment strictly. The
   model's n-way join does not have its contract on every such valuation
   (discrepancies T5-5 and T5-10; FlambdaJoinRepairSpec.v): what is
   stated of it is for the runs that have conditions. So a meet can
   be given a contract on the runs of some predicate only.
   Here the two contracts are written with a predicate on runs
   ([good]): each supposes it of the valuation and the environment
   given, beside strict satisfaction, and says it of the valuation
   and the environment answered.

   The contracts with what "satisfied" is as a parameter. Three
   definitions of the signed files speak of strict satisfaction:
   [meet_expanded_head_sound] and [join_scoped_envs_sound]
   (FlambdaMeetSpec.v) and [meet_env_added] (FlambdaMeetEnvSpec.v).
   Each is written again here with a parameter where it has
   [typing_env_satisfied_strictly] ([meet_expanded_head_sound_under],
   [join_scoped_envs_sound_under], [meet_env_added_under]); nothing
   else differs, and the comments of the signed text are not
   repeated. With [typing_env_satisfied_strictly] for the parameter
   each is the signed definition, by computation (three statements,
   [..._strictly_is_..._statement]). These equalities check the
   definitions at strict satisfaction only. How the parameter is used
   at another predicate is to be read in the definitions themselves.
   With strict satisfaction and [good] together ([satisfied_on]) they
   are the contracts on the runs that have [good]
   ([meet_expanded_head_sound_on], [join_scoped_envs_sound_on],
   [meet_env_added_on]).

   What is asked of the predicate ([handed_on]). The functions of the
   meet make an environment that a valuation satisfies in five ways:
   the same environment under a valuation that has the same values
   for the variables that it knows; a name given a type that its
   value has, if the name has a value; two [Simple]s made aliases
   that evaluate alike (both to one value, or neither to a value); a
   scope entered; and a variable defined for types only.
   [handed_on good] says that each of the five keeps [good], where
   the valuation satisfied the environment strictly and had [good]
   before. In the fifth, if the variable has a value, the value is
   of the kind of the variable and some environment that the
   valuation satisfies strictly and with [good] knows the variable;
   nothing else is known of the value there.

   What is stated.
   - With the predicate that every run has, the contract on runs of a
     meet of expanded types is the signed one
     ([sound_on_every_run_statement]).
   - For a predicate that is handed on, and a join that has the
     contract on its runs, the meet of expanded types that the meet
     to be proved is made of has the contract on its runs, at every
     fuel ([meet_to_prove_sound_on_statement]).
   - [Meet_env.add_equation] and [Meet_env.add_env_extension], with a
     meet of expanded types that has the contract on the runs of a
     predicate that is handed on, add on those runs
     ([add_equation_on_statement], [add_env_extension_on_statement]).

   What is NOT here.
   - No predicate is defined here and no join is shown to have the
     contract on the runs of a predicate. So this file says nothing
     of a meet until a predicate and a join are given.
     FlambdaJoinMeetCheckedSpec.v gives a predicate and a join.
   - The contract on runs of a join is not the signed one with a
     premise more. Of the meet that the join is given it supposes
     the contract on runs, which asks the predicate of the run given
     and says it of the valuation and the environment answered. Of a
     valuation it asks the predicate with the environment before the
     join and with the environment joined, and it says the predicate
     of the valuation that it answers, with the environment that the
     join answers. So what is supposed and what is concluded both
     change. No implication between the two contracts of a join is
     stated here, in either way.
   - Every premise of a signed contract that is not strict
     satisfaction, and not the contract of a meet or of a join, is
     kept as it is: that the environments and the types fit, that the
     static environment is valid, that a value has both types. Where
     a signed contract has strict satisfaction, the contract on runs
     has strict satisfaction and the predicate. Where it supposes
     the contract of a meet or of a join, the contract on runs
     supposes the contract on runs. The last three statements
     suppose moreover that the predicate is handed on. What is said
     of the equations is the signed [keeps_equations_valued], not
     the precise form of FlambdaMeetValuedSpec.v.
   - The functions of [Flambda2_types] (the meet of types,
     [add_equation], [add_env_extension], [add_equations_on_params])
     are not stated on runs: only the meet of expanded types and the
     two functions of [Meet_env] are.
   - As in the signed files: nothing is said of a meet that does not
     answer, and the meet is the one with the choices that are to be
     proved ([repaired_choices]), not the compiler's. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaMapSpec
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

(* What is said of a static environment, a valuation and a typing
   environment. *)
Definition run_predicate : Type :=
  static_env -> env -> Typing_env.t -> Prop.

(* The valuation satisfies the environment strictly, and the run has
   the predicate. *)
Definition satisfied_on (good : run_predicate) : run_predicate :=
  fun statics valuation tenv =>
    typing_env_satisfied_strictly statics valuation tenv
    ∧ good statics valuation tenv.

(* ======================================================================== *)
(* The contracts, with what "satisfied" is as a parameter                   *)
(* ======================================================================== *)

(* [meet_expanded_head_sound] (FlambdaMeetSpec.v), with [satisfied]
   where it has [typing_env_satisfied_strictly]. *)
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

(* [join_scoped_envs_sound] (FlambdaMeetSpec.v), with [satisfied]
   where it has [typing_env_satisfied_strictly], and with the
   definition above where it has [meet_expanded_head_sound]. *)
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

(* [meet_env_added] (FlambdaMeetEnvSpec.v), with [satisfied] where it
   has [typing_env_satisfied_strictly]. *)
Definition meet_env_added_under (satisfied : run_predicate)
    (statics : static_env) (valuation : env) (menv menv' : Meet_env.t)
    : Prop :=
  let tenv := Meet_env.typing_env menv in
  let tenv' := Meet_env.typing_env menv' in
  ∃ valuation' : env,
    extended_from tenv valuation valuation'
    ∧ satisfied statics valuation' tenv'
    ∧ keeps_equations_valued tenv tenv' valuation valuation'.

(* With strict satisfaction, the three are the signed definitions. *)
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

(* With the predicate that every run has, the contract on runs of a
   meet of expanded types is the signed one. *)
Definition sound_on_every_run_statement : Prop :=
  ∀ meet_head : meet_expanded_head,
    meet_expanded_head_sound_on (fun _ _ _ => True) meet_head
    <-> meet_expanded_head_sound meet_head.

(* ======================================================================== *)
(* What is asked of the predicate                                           *)
(* ======================================================================== *)

(* The five ways in which the functions of the meet make a satisfied
   environment keep the predicate. *)
Definition handed_on (good : run_predicate) : Prop :=
  (* The same environment, under a valuation extended from the
     first. *)
  (∀ (statics : static_env) (tenv : Typing_env.t) (valuation valuation' : env),
     typing_env_well_formed tenv = true ->
     extended_from tenv valuation valuation' ->
     satisfied_on good statics valuation tenv ->
     good statics valuation' tenv)
  (* A name is given a type that its value, if it has one, has. *)
  ∧ (∀ (statics : static_env) (valuation : env) (tenv : Typing_env.t)
       (n : name) (ty : flambda_type),
       satisfied_on good statics valuation tenv ->
       (∀ v : value,
          value_of_name valuation n = Some v ->
          type_satisfied statics valuation v ty) ->
       good statics valuation (Typing_env.replace_equation tenv n ty))
  (* Two [Simple]s that have the same value, or none, are made
     aliases. *)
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
  (* A variable is defined for types only. Its value, if it has one,
     is of the kind, and some environment that the valuation
     satisfies, with the predicate, knows the variable. *)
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

(* For a predicate that is handed on, and a join that has the
   contract on its runs, the meet of expanded types that the meet to
   be proved is made of has the contract on its runs, whatever the
   fuel. The first part is the "keeps" part of what
   [meet_to_prove_expanded_heads_statement] (FlambdaMeetClosuresSpec.v)
   concludes; the premise on the join here is the contract on runs,
   not the signed contract. *)
Definition meet_to_prove_sound_on_statement : Prop :=
  ∀ (good : run_predicate) (join : join_scoped_envs) (fuel : nat),
    handed_on good ->
    join_scoped_envs_sound_on good join ->
    meet_expanded_head_keeps
      (Meet.meet_expanded_head join repaired_choices fuel)
    ∧ meet_expanded_head_sound_on good
        (Meet.meet_expanded_head join repaired_choices fuel).

(* [Meet_env.add_equation]: [meet_env_add_equation_sound_statement]
   (FlambdaMeetEnvSpec.v), on the runs of a predicate that is handed
   on, with the contract on those runs of the meet of expanded types
   for a premise. *)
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

(* [Meet_env.add_env_extension]:
   [meet_env_add_env_extension_sound_statement] (FlambdaMeetEnvSpec.v),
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
