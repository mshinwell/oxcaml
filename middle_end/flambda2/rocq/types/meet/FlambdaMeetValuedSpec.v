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

(* What a meet adds, said of the equations themselves; and the variables
   of which nothing is said.

   This file is to be reviewed: the definitions and the statements.
   The proofs are in FlambdaMeetValuedProofs.v, which needs no review;
   the laws that they use are proved in FlambdaMeetValuedLaws.v.

   What it is for. The contract of a meet (FlambdaMeetSpec.v) says of
   the equations only this: whatever the scope, if every equation
   after it was on a name that has a value, the same is true
   afterwards ([keeps_equations_valued]). For a scope after which the
   environment given has an equation on a name without a value, that
   says nothing of the equations that the environment answered has
   after that scope. For another scope it may still say something.
   A join makes such environments: it gives an equation to a variable
   that only some of the environments joined define, and that variable
   has no value on a run through another (discrepancy T5-5). After
   that equation, and for such a scope, this clause of the contract
   does not by itself keep a meet from giving an equation to another
   variable that has no value.

   Here the same is said in a form that does not suppose it of the
   environment given ([keeps_precisely]). It has two parts.
   - [equations_added_valued]: an equation that the environment
     answered has after a scope is on a name that had an equation
     after that scope in the environment given, or on a name that has
     a value. In the first case, if the name had a value in the first
     valuation, it has a value in the second.
   - [untouched_stay]: a variable that is canonical, has the unknown
     type ([untouched]) and has no value is so afterwards.
   It implies [keeps_equations_valued], which stays as it is
   ([keeps_precisely_gives_statement]).

   The contracts with the relation as a parameter. Three definitions
   of the signed files speak of the equations:
   [meet_expanded_head_sound] and [join_scoped_envs_sound]
   (FlambdaMeetSpec.v) and [meet_env_added] (FlambdaMeetEnvSpec.v).
   Each is written again here with a relation where it has
   [keeps_equations_valued] ([meet_expanded_head_sound_with],
   [join_scoped_envs_sound_with], [meet_env_added_with]); nothing
   else differs, and the comments of the signed text are not
   repeated. With [keeps_equations_valued] for the relation each is
   the signed definition, by computation (three statements,
   [..._is_sound_statement] and [added_with_valued_is_added_statement]).
   These equalities check the definitions at the relation of the
   contract only. How the parameter is used at another relation is to
   be read in the definitions themselves. With [keeps_precisely]
   they are the precise contracts ([meet_expanded_head_precise],
   [join_scoped_envs_precise], [meet_env_added_precisely]).

   What is stated.
   - The precise contract of a meet of expanded types implies the
     signed one ([meet_precise_gives_sound_statement]).
   - With a join that has the precise contract, the meet of expanded
     types that the meet to be proved is made of has the precise
     contract at every fuel ([meet_to_prove_precise_statement]).
   - The join that forgets (FlambdaMeetExamplesSpec.v) has the precise
     contract ([forgetful_join_precise_statement]); so the meet of
     expanded types made with it has, with no premise
     ([meet_with_forgetful_precise_statement]).
   - [Meet_env.add_equation] and [Meet_env.add_env_extension], with a
     meet of expanded types that has the precise contract, add in the
     precise form ([add_equation_precise_statement],
     [add_env_extension_precise_statement]).

   What is NOT here.
   - Nothing is said of a meet whose join does not have the precise
     contract. The precise contract of a join is not the signed one
     with one clause more: it supposes more of the meet that the join
     is given (the precise contract) and answers more (the precise
     relation). So it does not follow from the signed one, and
     nothing here shows that the signed one follows from it. The only
     join shown to have it is the join that forgets. The model's own
     n-way join (FlambdaJoinEnv.v) has not even the signed contract
     on every run: it gives an equation to a variable that has no
     value (discrepancies T5-5 and T5-10; the comment of
     [keeps_equations_valued], FlambdaMeetSpec.v). So nothing here is
     about the compiler's meet with the compiler's join.
   - The premises about environments, types, static environments and
     values are the signed ones. The premise about the meet of
     expanded types that the join and the two functions of
     [Meet_env] are given is stronger: it is the precise contract. A
     meet is still given two types and a value that has both, and an
     equation is still added only with a value of its type in hand.
     What a meet does to a name that has no value and is given a type
     is not said here.
   - The relation is about names, and only about what its two parts
     list. It does not say that an equation of the environment given
     is kept, nor that the type of an equation is the same. So a
     variable that had an equation, has no value and is not
     untouched may have its equation replaced by one of another type,
     at the same scope, and still have no value: the first case of
     [equations_added_valued] allows it. "Precise" is said of the
     form of the first part, which supposes nothing of the equations
     of the environment given. It is not a statement that nothing
     changes for a name without a value.
   - [untouched_stay] is not an invariant of environments. It says,
     of every variable that is untouched and has no value, that it
     is so afterwards. It is not shown that a meet keeps "every
     variable that has no equation in any level is untouched": of a
     variable that has a value and no equation nothing is said.
   - The functions of [Flambda2_types] (the meet of types,
     [add_equation], [add_env_extension], [add_equations_on_params])
     are not stated in the precise form: only the meet of expanded
     types and the two functions of [Meet_env] are.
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
  FlambdaTypingEnvKindedSpec FlambdaMeetGrammar FlambdaExpandHead
  FlambdaMeetEnv FlambdaMeet FlambdaMeetSpec FlambdaMeetEnvSpec
  FlambdaMeetExamplesSpec.
Import ListNotations.

(* ======================================================================== *)
(* The relation                                                             *)
(* ======================================================================== *)

(* The variable is canonical, and its type is the unknown type of the
   kind. (What is meant is a variable that the environment did not
   know, just after it is defined in an environment that has its
   invariant; that such a variable is so is not stated in this file.)
   Nothing is said of the equations of the levels, of the binding
   time or of the name mode. *)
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

(* Whatever the scope, an equation that the second environment has
   after it is on a name that had an equation after it in the first,
   or on a name that has a value in the second valuation. In the
   first case, if the name had a value in the first valuation, it has
   one in the second. The equation that the first environment had may
   be of another type and in another level. *)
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

(* Every variable that was untouched and had no value is untouched
   and has no value. *)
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

(* It implies what the contract of a meet says of the equations. *)
Definition keeps_precisely_gives_statement : Prop :=
  ∀ (tenv tenv' : Typing_env.t) (valuation valuation' : env),
    keeps_precisely tenv tenv' valuation valuation' ->
    keeps_equations_valued tenv tenv' valuation valuation'.

(* ======================================================================== *)
(* The contracts, with the relation as a parameter                          *)
(* ======================================================================== *)

(* [meet_expanded_head_sound] (FlambdaMeetSpec.v), with [keeps] where
   it has [keeps_equations_valued]. *)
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

(* [join_scoped_envs_sound] (FlambdaMeetSpec.v), with [keeps] where it
   has [keeps_equations_valued], and with the definition above where
   it has [meet_expanded_head_sound]. *)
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

(* [meet_env_added] (FlambdaMeetEnvSpec.v), with [keeps] where it has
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

(* With the relation of the contract, the three are the signed
   definitions. *)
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

Definition join_scoped_envs_precise (join : join_scoped_envs) : Prop :=
  join_scoped_envs_sound_with keeps_precisely join.

Definition meet_env_added_precisely (statics : static_env) (valuation : env)
    (menv menv' : Meet_env.t) : Prop :=
  meet_env_added_with keeps_precisely statics valuation menv menv'.

(* The precise contract of a meet of expanded types implies the signed
   one. *)
Definition meet_precise_gives_sound_statement : Prop :=
  ∀ meet_head : meet_expanded_head,
    meet_expanded_head_precise meet_head ->
    meet_expanded_head_sound meet_head.

(* With a join that has the precise contract, the meet of expanded
   types that the meet to be proved is made of has the precise
   contract, whatever the fuel. The first part is the "keeps" part of
   what [meet_to_prove_expanded_heads_statement]
   (FlambdaMeetClosuresSpec.v) concludes; the premise on the join
   here is [join_scoped_envs_precise], not the signed contract. *)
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

(* So the meet of expanded types made with it has the precise
   contract, with no premise. *)
Definition meet_with_forgetful_precise_statement : Prop :=
  ∀ fuel : nat,
    meet_expanded_head_precise
      (Meet.meet_expanded_head forgetful_join repaired_choices fuel).

(* [Meet_env.add_equation]: [meet_env_add_equation_sound_statement]
   (FlambdaMeetEnvSpec.v), with the precise contract of the meet of
   expanded types for a premise and the precise form for what is
   added. *)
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
    value_of_name valuation n = Some v ->
    type_satisfied statics valuation v ty ->
    Meet_env.add_equation menv n ty mh = Some menv' ->
    meet_env_added_precisely statics valuation menv menv'.

(* [Meet_env.add_env_extension]:
   [meet_env_add_env_extension_sound_statement] (FlambdaMeetEnvSpec.v),
   in the same way. *)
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
