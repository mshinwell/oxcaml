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



(* What the meet of two Flambda types guarantees: its contract.

   This file is to be reviewed: what is asked of the inputs of a meet
   ([meet_inputs_well_formed]), the contracts [meet_sound],
   [add_equation_sound], [meet_expanded_head_sound],
   [meet_expanded_head_keeps] and [join_scoped_envs_sound], and the
   statements at the end.

   The OCaml to check them against, in middle_end/flambda2/types/:
   meet_and_n_way_join.ml (from [meet] to [meet_function_type], and the
   helpers before them), meet.ml, env/meet_env.ml, expand_head.ml, and
   flambda2_types.ml for [Typing_env.add_equation]. The compiler runs
   meet_and_join.ml by default, which differs only in the join that it
   calls and in [meet_disjunction] and [meet_row_like].

   The meet is transcribed in FlambdaMeet.v, FlambdaMeetEnv.v and
   FlambdaExpandHead.v, with the join as a parameter, and
   FlambdaMeetClosuresSpec.v states [transcription_sound] of
   [meet_to_prove] ([meet_to_prove_sound_statement]). Termination: the
   meet recurses on its fuel and answers [None] where the fuel runs out.
   The README.md of middle_end/flambda2/rocq/ explains the terms
   contract, valuation, satisfies, the transcribed meet and fuel.

   What the contracts say of values is about answers on inputs that fit,
   under a valid static environment. They assume strict satisfaction,
   names that hold poison included: a meet that reads the type of such a
   name could otherwise answer bottom (decision D26, T4-2). [Is_int] and
   [Get_tag] are never true of poison, though unboxing gives such
   relations to parameters that hold poison (discrepancy T4-5). The
   meaning of types ignores allocation modes and uniqueness.

   The compiler's n-way join does not have the first clause of
   [join_scoped_envs_sound] (discrepancy T5-10); FlambdaJoinSpec.v
   states what it has. A function type of the model means exactly the
   code that it names, and not also a newer version of it (T4-4). *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaContainerTypesSpec
  FlambdaSemanticsSpec FlambdaClosuresSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaTypeWellFormedSpec FlambdaBindingTime
  FlambdaEnvAliases FlambdaEnvAliasesSpec FlambdaTypingEnv
  FlambdaTypingEnvSpec FlambdaTypingEnvInvariantSpec
  FlambdaTypingEnvKindedSpec FlambdaMeetGrammar FlambdaExpandHead
  FlambdaMeetEnv FlambdaMeet.
Import ListNotations.

(* ======================================================================== *)
(* What a meet may change of a valuation                                    *)
(* ======================================================================== *)

(* What a meet or a join may change of a valuation: nothing on the
   variables that [tenv] knows, so a variable that had no value still
   has none. The new variables may have any value, or none. *)
Definition extended_from (tenv : Typing_env.t) (valuation valuation' : env)
    : Prop :=
  ∀ x : variable,
    Typing_env.mem None tenv (Name_var x) = true ->
    lookup x valuation' = lookup x valuation.

(* Every equation of the levels of [tenv] after the scope [cut_after] is
   on a name that has a value. These are the equations of the level that
   [Typing_env.cut] answers for that scope. *)
Definition equations_valued (tenv : Typing_env.t) (cut_after : Scope.t)
    (valuation : env) : Prop :=
  ∀ (one_level : Typing_env.One_level.t) (n : name) (ty : flambda_type),
    one_level ∈ Typing_env.current_level tenv :: Typing_env.prev_levels tenv ->
    (cut_after < Typing_env.One_level.scope one_level)%Z ->
    (n, ty)
    ∈ Typing_env_level.equations (Typing_env.One_level.level one_level) ->
    ∃ v : value, value_of_name valuation n = Some v.

(* An equation is added only on a name that has a value: whatever the
   scope, if the equations after it were on names that had a value,
   they are still. *)
(* CR mshinwell: this is what the compiler relies on wherever it makes
   an extension of the level of an environment and later adds that
   extension to another environment (the cases of a row-like structure,
   the two sides of a variant, the join of the environments of a
   continuation): the equation of a name that has no value in a run is
   then added in that run, and its meet with what is known of the name
   may be bottom. Meet keeps it, as far as its own equations go. The
   compiler's n-way join does not: it gives an equation to a variable
   that it makes for the simples that a type has in the environments
   joined, which has no value on a run through an environment where
   there is no such simple or the simple has none; and to a variable
   that it brings in from some of the environments joined, which has
   none on the runs through the others. That every variable with an
   equation in the level that the join adds has a value at the
   environment of the run is a fourth condition on the runs of the
   compiler's join, beside the three of FlambdaJoinSpec.v
   (discrepancies T5-5 and T5-10). *)
Definition keeps_equations_valued (tenv tenv' : Typing_env.t)
    (valuation valuation' : env) : Prop :=
  ∀ cut_after : Scope.t,
    equations_valued tenv cut_after valuation ->
    equations_valued tenv' cut_after valuation'.

(* ======================================================================== *)
(* The functions                                                            *)
(* ======================================================================== *)

(* The type of [Meet.meet] (meet.ml) and of [Meet_and_n_way_join.meet]:
   bottom, or a type and the extended environment. [None] is a fatal
   error of the compiler, a meet out of fuel, or the state at which the
   model stops and the compiler does not (FlambdaMeetEnv.v; T4-10). *)
Definition meet_function : Type :=
  Typing_env.t -> flambda_type -> flambda_type ->
  option (Or_bottom.t (flambda_type * Typing_env.t)).

(* The type of [Typing_env.add_equation] (flambda2_types.ml): it adds an
   equation on a name to an environment, and may answer the bottom
   environment ([Typing_env.make_bottom]). *)
Definition add_equation_function : Type :=
  Typing_env.t -> name -> flambda_type -> option Typing_env.t.

(* The types of [Typing_env.add_env_extension] and of
   [Typing_env.add_equations_on_params] of flambda2_types.ml. *)
Definition add_env_extension_function : Type :=
  Typing_env.t -> env_extension -> option Typing_env.t.

Definition add_equations_on_params_function : Type :=
  Typing_env.t -> list (variable * flambda_kind) -> list flambda_type ->
  option Typing_env.t.

(* The type of the join that meet is given:
   [Join_env.cut_and_n_way_join ~n_way_join_type ~meet_expanded_head
   ~cut_after initial_env initial_tenv scoped_envs]. *)
Definition join_scoped_envs : Type :=
  meet_expanded_head -> Scope.t -> Meet_env.t -> Typing_env.t ->
  list Typing_env.t -> option Meet_env.t.

(* ======================================================================== *)
(* Kinds                                                                    *)
(* ======================================================================== *)

(* [simple_of_kind], [type_kinded], [typing_env_kinded],
   [type_equations_kinded] and [types_equations_kinded], which say that
   names are used at the kinds that the environment gives them, are in
   FlambdaTypingEnvKindedSpec.v. *)

(* In an environment that is not bottom, no name has a type that is
   obviously bottom. The model is stricter than the compiler here
   (decision D32): [Meet_env.add_env_extension_maybe_bottom], which the
   binary join calls (types/join_levels_old.ml), makes such
   environments, but the meet and the n-way join do not call it. *)
(* CR mshinwell: this is asked of every environment that a meet is
   made in, because the n-way join that the meet calls is not sound
   without it: the join of types passes over an obviously bottom type,
   and the join of environments can then give the name what it is in
   the other environments joined, where it has no value in this one.
   It is not enough for the compiler's join to be sound, which passes
   in the same way over a type that is not obviously bottom and has
   no value (the header, "The compiler's n-way join"). It is not known
   that every environment that Simplify builds with the n-way join has
   it. Discrepancy T5-10. *)
Definition no_bottom_types (tenv : Typing_env.t) : Prop :=
  Typing_env.is_bottom tenv = false ->
  ∀ (n : name) (ty : flambda_type)
    (binding_time_and_mode : Binding_time.With_name_mode.t),
    Keyed.lookup name_eqb n (Typing_env.names_to_types tenv)
    = Some (ty, binding_time_and_mode) ->
    is_obviously_bottom ty = false.

(* ======================================================================== *)
(* What is asked of the inputs                                              *)
(* ======================================================================== *)

(* A type fits [tenv], and may be met in it, if it is well formed, [tenv]
   knows its variables, the variables that hold the results of its
   relations are naked immediates there, and its aliases and the names
   of its equations are at the kinds at which it uses them.
   [type_well_formed] (FlambdaTypeWellFormedSpec.v) is stricter than the
   compiler's checks (decision D32, discrepancy T1-5); among other things
   it rules out function types of slots that the index does not have
   (T4-3, T1-4). *)
(* CR mshinwell: that the type is kinded is a premise of the
   contracts, and it is about kinds, on which the model may not ask
   more than the compiler (decisions D10, D12 and D32). It is not
   claimed that the environments of the compiler have it. A type does
   not say at which kind the target of an alias is bound, and
   ill-kinded code, which Simplify must accept, may give a name an
   alias at another kind. The compiler does not check it where a type
   is made. It stops with a fatal error where it follows such an alias
   ([Typing_env.find] with a kind; "Kind mismatch upon meet"), so a
   meet answers nothing on one, and soundness does not need the
   premise. The n-way join needs it of the environments that it is
   given (it makes a variable of the kind of the types joined for the
   [Simple]s that they are aliases to, and does not look at their
   kinds), so the meet that calls it needs it of its own inputs.
   Whether an environment that is not kinded can reach a meet is not
   known. Discrepancy T5-9. The kinds of the names of equations the
   meet needs itself: [Meet_env.add_equation] does not check the kind
   of a name where the type is an alias or the canonical element of
   the name is a constant (FlambdaMeetEnvSpec.v). *)
Definition type_fits (tenv : Typing_env.t) (t : flambda_type) : Prop :=
  type_well_formed t = true
  ∧ (∀ x : variable,
      x ∈ free_variables t -> Typing_env.mem None tenv (Name_var x) = true)
  ∧ type_kinded tenv t
  ∧ type_equations_kinded tenv t.

(* An environment in which a meet may be made. Each of its types then
   passes [type_fits] in it ([fits_types_statement]). *)
Definition typing_env_fits (tenv : Typing_env.t) : Prop :=
  typing_env_invariant tenv
  ∧ types_well_formed tenv
  ∧ typing_env_kinded tenv
  ∧ types_equations_kinded tenv
  ∧ no_bottom_types tenv.

(* What a meet asks of its inputs. In an environment that is not bottom,
   a meet of types of two kinds is a fatal error of the compiler
   ([meet_kinds]). *)
Definition meet_inputs_well_formed (tenv : Typing_env.t)
    (t1 t2 : flambda_type) : Prop :=
  typing_env_fits tenv
  ∧ type_fits tenv t1
  ∧ type_fits tenv t2
  ∧ kind t1 = kind t2.

(* An environment extension that may be added to an environment: the
   environment knows the names it has equations on, and their types
   fit. *)
Definition env_extension_fits (tenv : Typing_env.t)
    (extension : env_extension) : Prop :=
  match extension with
  | Env_extension equations =>
    ∀ (n : name) (ty : flambda_type),
      Keyed.lookup name_eqb n equations = Some ty ->
      Typing_env.mem None tenv n = true ∧ type_fits tenv ty
  end.

(* ======================================================================== *)
(* The contract of meet                                                     *)
(* ======================================================================== *)

(* A meet loses no value, and what it adds is true. If a valuation
   satisfies [tenv] strictly and gives [v] both types, the meet does not
   answer bottom, and a valuation extended from the first satisfies the
   environment answered and gives [v] the type answered. *)
(* CR mshinwell: that the static environment is valid is a premise of
   every statement here that says that no value is lost, and of what
   is asked of the join. It was added after review: without it the
   statements are false of the model, though of no run of a
   well-formed unit (a term of the model can allocate a static set
   that is not valid; that a run keeps the static environment valid
   is proved of well-formed units). The reviewer's case is a symbol
   bound to a closure of a static set that has the function slots
   [f] and [g] and names a symbol for [f] only: the projection of
   [g] from it has no value, a closures type asks nothing of the
   closure at [g] then, and two such types whose closure types at
   [g] do not meet are met to bottom ([meet_closures_entry]). The
   other repair is in the meaning of a closures type: that a closure
   type at [g] asks that the projection have a value. The meaning was
   left as it is: a product says something of the components that
   exist, and what exists is for the index to say in a static
   environment that is valid; the index alone does not give the
   symbol. *)
(* CR-someday mshinwell: [Meet.meet] can return a type with values that one
   input excludes. In [meet_row_like] (FlambdaMeet.v), a tag case whose meet
   is bottom can fall under the surviving case for other tags. *)
Definition meet_sound (meet : meet_function) : Prop :=
  ∀ (statics : static_env) (valuation : env) (tenv : Typing_env.t)
    (t1 t2 : flambda_type) (v : value)
    (result : Or_bottom.t (flambda_type * Typing_env.t)),
    meet_inputs_well_formed tenv t1 t2 ->
    statics_valid statics ->
    typing_env_satisfied_strictly statics valuation tenv ->
    type_satisfied statics valuation v t1 ->
    type_satisfied statics valuation v t2 ->
    meet tenv t1 t2 = Some result ->
    ∃ (t : flambda_type) (tenv' : Typing_env.t) (valuation' : env),
      result = Or_bottom.Ok (t, tenv')
      ∧ extended_from tenv valuation valuation'
      ∧ typing_env_satisfied_strictly statics valuation' tenv'
      ∧ type_satisfied statics valuation' v t
      ∧ keeps_equations_valued tenv tenv' valuation valuation'.

(* Where a meet answers bottom, no value has both types under a
   valuation that satisfies the environment strictly. It follows from
   [meet_sound] ([meet_answers_bottom_statement]). *)
Definition meet_bottom_sound (meet : meet_function) : Prop :=
  ∀ (statics : static_env) (valuation : env) (tenv : Typing_env.t)
    (t1 t2 : flambda_type) (v : value),
    meet_inputs_well_formed tenv t1 t2 ->
    statics_valid statics ->
    typing_env_satisfied_strictly statics valuation tenv ->
    meet tenv t1 t2 = Some Or_bottom.Bottom ->
    ~ (type_satisfied statics valuation v t1
       ∧ type_satisfied statics valuation v t2).

(* What a meet answers may be met again: the environment answered and
   the type answered fit, the type is of the kind of the inputs, and the
   environment knows every name that the first knew. *)
Definition meet_keeps_well_formed (meet : meet_function) : Prop :=
  ∀ (tenv tenv' : Typing_env.t) (t1 t2 t : flambda_type),
    meet_inputs_well_formed tenv t1 t2 ->
    meet tenv t1 t2 = Some (Or_bottom.Ok (t, tenv')) ->
    typing_env_fits tenv'
    ∧ type_fits tenv' t
    ∧ kind t = kind t1
    ∧ ∀ n : name,
        Typing_env.mem None tenv n = true ->
        Typing_env.mem None tenv' n = true.

(* In an environment that is not bottom, a meet of types of two kinds is
   a fatal error: it answers neither bottom nor a type. *)
Definition meet_kinds (meet : meet_function) : Prop :=
  ∀ (tenv : Typing_env.t) (t1 t2 : flambda_type),
    Typing_env.is_bottom tenv = false ->
    kind t1 <> kind t2 ->
    meet tenv t1 t2 = None.

(* In an environment that is bottom every meet is bottom, and the kinds
   are not looked at. *)
Definition meet_bottom_env (meet : meet_function) : Prop :=
  ∀ (tenv : Typing_env.t) (t1 t2 : flambda_type),
    Typing_env.is_bottom tenv = true ->
    meet tenv t1 t2 = Some Or_bottom.Bottom.

Definition meet_contract (meet : meet_function) : Prop :=
  meet_sound meet
  ∧ meet_keeps_well_formed meet
  ∧ meet_kinds meet
  ∧ meet_bottom_env meet.

(* ======================================================================== *)
(* Adding to an environment                                                 *)
(* ======================================================================== *)

(* [Typing_env.add_equation]. If a valuation satisfies the environment
   strictly and gives the name a value of the type given, a valuation
   extended from it satisfies the environment answered, which is
   therefore not bottom. *)
(* CR mshinwell: the premise is that the environment is satisfied
   strictly: the name, if it holds poison, has a type that is true of
   poison, and so has every name whose type the meet reads. That is an
   assumption of the compiler that nothing checks. Unboxing gives types
   to parameters that hold poison on some paths; an equation added on
   such a parameter where it holds poison, whose meet with its type is
   bottom, would make the environment of a point that is reached
   bottom. Decision D26. *)
Definition add_equation_sound (add_equation : add_equation_function)
    : Prop :=
  ∀ (statics : static_env) (valuation : env) (tenv tenv' : Typing_env.t)
    (n : name) (ty : flambda_type) (v : value),
    typing_env_fits tenv ->
    type_fits tenv ty ->
    statics_valid statics ->
    typing_env_satisfied_strictly statics valuation tenv ->
    value_of_name valuation n = Some v ->
    type_satisfied statics valuation v ty ->
    add_equation tenv n ty = Some tenv' ->
    ∃ valuation' : env,
      extended_from tenv valuation valuation'
      ∧ typing_env_satisfied_strictly statics valuation' tenv'
      ∧ keeps_equations_valued tenv tenv' valuation valuation'.

(* The same for [typing_env_satisfied], under a valuation in which no
   name holds poison. It follows from [add_equation_sound]
   ([add_equation_no_poison_statement]). *)
Definition add_equation_sound_no_poison
    (add_equation : add_equation_function) : Prop :=
  ∀ (statics : static_env) (valuation : env) (tenv tenv' : Typing_env.t)
    (n : name) (ty : flambda_type) (v : value),
    typing_env_fits tenv ->
    type_fits tenv ty ->
    statics_valid statics ->
    typing_env_satisfied statics valuation tenv ->
    (* CR-someday mshinwell: this premise leaves out the valuations in
       which some name holds poison: there, satisfaction with the poison
       exemption need not give strict satisfaction. *)
    (∀ n : name, ~ holds_poison valuation n) ->
    value_of_name valuation n = Some v ->
    type_satisfied statics valuation v ty ->
    add_equation tenv n ty = Some tenv' ->
    ∃ valuation' : env,
      extended_from tenv valuation valuation'
      ∧ typing_env_satisfied_strictly statics valuation' tenv'
      ∧ keeps_equations_valued tenv tenv' valuation valuation'.

(* [Typing_env.add_env_extension]: the same for the equations of an
   extension. That the extension is satisfied says that each of its
   names has a value, of the type of its equation
   (FlambdaTypeMeaningSpec.v). *)
Definition add_env_extension_sound
    (add_env_extension : add_env_extension_function) : Prop :=
  ∀ (statics : static_env) (valuation : env) (tenv tenv' : Typing_env.t)
    (extension : env_extension),
    typing_env_fits tenv ->
    env_extension_fits tenv extension ->
    statics_valid statics ->
    typing_env_satisfied_strictly statics valuation tenv ->
    env_extension_satisfied statics valuation extension ->
    add_env_extension tenv extension = Some tenv' ->
    ∃ valuation' : env,
      extended_from tenv valuation valuation'
      ∧ typing_env_satisfied_strictly statics valuation' tenv'
      ∧ keeps_equations_valued tenv tenv' valuation valuation'.

(* [Typing_env.add_equations_on_params]: the same for the parameters of
   a continuation and the types of its arguments, assuming that each
   parameter has a value of the type given for it. *)
Definition add_equations_on_params_sound
    (add_equations_on_params : add_equations_on_params_function) : Prop :=
  ∀ (statics : static_env) (valuation : env) (tenv tenv' : Typing_env.t)
    (params : list (variable * flambda_kind))
    (param_types : list flambda_type),
    typing_env_fits tenv ->
    (∀ ty : flambda_type, ty ∈ param_types -> type_fits tenv ty) ->
    statics_valid statics ->
    typing_env_satisfied_strictly statics valuation tenv ->
    Forall2
      (fun (param : variable * flambda_kind) (ty : flambda_type) =>
         ∃ v : value,
           lookup (fst param) valuation = Some v
           ∧ type_satisfied statics valuation v ty)
      params param_types ->
    add_equations_on_params tenv params param_types = Some tenv' ->
    ∃ valuation' : env,
      extended_from tenv valuation valuation'
      ∧ typing_env_satisfied_strictly statics valuation' tenv'
      ∧ keeps_equations_valued tenv tenv' valuation valuation'.

(* ======================================================================== *)
(* The meet of expanded types, and the join that meet is given              *)
(* ======================================================================== *)

(* The second environment has every name that the first has a type
   for, with its binding time and name mode and a type of the same
   kind. *)
Definition keeps_names (tenv tenv' : Typing_env.t) : Prop :=
  ∀ (n : name) (ty : flambda_type)
    (binding_time_and_mode : Binding_time.With_name_mode.t),
    Keyed.lookup name_eqb n (Typing_env.names_to_types tenv)
    = Some (ty, binding_time_and_mode) ->
    ∃ ty' : flambda_type,
      Keyed.lookup name_eqb n (Typing_env.names_to_types tenv')
      = Some (ty', binding_time_and_mode)
      ∧ kind ty' = kind ty.

(* [menv'] is [menv] after part of a meet: its typing environment has
   the same scope, earlier levels, least binding time and defined
   symbols, and keeps the kinds of simples and the names that it had;
   the names being given equations are the same, and no name to avoid
   is forgotten. *)
Definition meet_env_extends (menv menv' : Meet_env.t) : Prop :=
  let tenv := Meet_env.typing_env menv in
  let tenv' := Meet_env.typing_env menv' in
  Typing_env.current_scope tenv' = Typing_env.current_scope tenv
  ∧ Typing_env.prev_levels tenv' = Typing_env.prev_levels tenv
  ∧ Typing_env.min_binding_time tenv' = Typing_env.min_binding_time tenv
  ∧ Typing_env.defined_symbols tenv' = Typing_env.defined_symbols tenv
  ∧ (∀ (s : simple) (kind : flambda_kind),
      simple_of_kind tenv s kind -> simple_of_kind tenv' s kind)
  ∧ Meet_env.adding_equations_for_names menv'
    = Meet_env.adding_equations_for_names menv
  ∧ (∀ x : variable,
      among x (Meet_env.names_to_avoid menv) = true ->
      among x (Meet_env.names_to_avoid menv') = true)
  ∧ keeps_names tenv tenv'.

(* [meet_sound] for [Meet_env.meet_expanded_head], the meet of two types
   that are not aliases. It is about the type answered, which
   [extract_value] takes from the result; the model ignores physical
   equality (decision D30). With [meet_expanded_head_keeps] it is what
   the contract of the join assumes of the meet that it is given. *)
Definition meet_expanded_head_sound (meet_head : meet_expanded_head) : Prop :=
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
      ∧ keeps_equations_valued tenv (Meet_env.typing_env menv') valuation
          valuation'.

(* The variables that a meet defines are new: a variable that [menv']
   knows and [menv] does not was not among the names to avoid of [menv],
   is among those of [menv'], and is not known at the normal name mode,
   so it may not occur in terms. *)
Definition new_names_avoided (menv menv' : Meet_env.t) : Prop :=
  ∀ x : variable,
    Typing_env.mem None (Meet_env.typing_env menv') (Name_var x) = true ->
    Typing_env.mem None (Meet_env.typing_env menv) (Name_var x) = false ->
    among x (Meet_env.names_to_avoid menv) = false
    ∧ among x (Meet_env.names_to_avoid menv') = true
    ∧ Typing_env.mem (Some Name_mode.normal) (Meet_env.typing_env menv')
        (Name_var x)
      = false.

(* [meet_keeps_well_formed] for the meet of expanded types, with no value
   and no valuation. The type answered is not obviously bottom, and if it
   is obviously unknown the result is [Right_input] or [Both_inputs]:
   otherwise [Meet_env] may give it to a name. *)
Definition meet_expanded_head_keeps (meet_head : meet_expanded_head) : Prop :=
  ∀ (menv menv' : Meet_env.t) (expanded1 expanded2 : Expanded_type.t)
    (r : meet_return_value Expanded_type.t),
    let tenv := Meet_env.typing_env menv in
    let answered :=
      Expanded_type.to_type (extract_value r expanded1 expanded2)
    in
    meet_inputs_well_formed tenv (Expanded_type.to_type expanded1)
      (Expanded_type.to_type expanded2) ->
    meet_head menv expanded1 expanded2 = Some (Meet_result.Ok r menv') ->
    meet_env_extends menv menv'
    ∧ typing_env_fits (Meet_env.typing_env menv')
    ∧ type_fits (Meet_env.typing_env menv') answered
    ∧ kind answered = kind (Expanded_type.to_type expanded1)
    ∧ is_obviously_bottom answered = false
    ∧ (is_obviously_unknown answered = true ->
       r = Right_input ∨ r = Both_inputs)
    ∧ new_names_avoided menv menv'.

(* What meet gives the join: an environment made from [initial_tenv] by
   adding definitions and equations. It fits, keeps the names of
   [initial_tenv] with their binding times, name modes and kinds, knows
   every name that [initial_tenv] knows, and knows no symbol that
   [initial_tenv] does not, since the n-way join may copy an alias to a
   symbol into a type of its result. *)
Definition scoped_env_of (initial_tenv scoped_env : Typing_env.t) : Prop :=
  typing_env_fits scoped_env
  ∧ (∀ n : name,
      Typing_env.mem None initial_tenv n = true ->
      Typing_env.mem None scoped_env n = true)
  ∧ keeps_names initial_tenv scoped_env
  ∧ ∀ sym : symbol,
      Typing_env.mem None scoped_env (Name_symbol sym) = true ->
      Typing_env.mem None initial_tenv (Name_symbol sym) = true.

(* No two of the environments that are joined have one [Simple] at
   two kinds. *)
Definition scoped_envs_agree (scoped_envs : list Typing_env.t) : Prop :=
  ∀ (scoped_env scoped_env' : Typing_env.t) (s : simple)
    (kind kind' : flambda_kind),
    scoped_env ∈ scoped_envs ->
    scoped_env' ∈ scoped_envs ->
    simple_of_kind scoped_env s kind ->
    simple_of_kind scoped_env' s kind' ->
    kind = kind'.

(* The contract of the join that meet is given. Meet calls it on the
   environments of the alternatives of a disjunction or of the cases of
   a row-like structure, with the typing environment of [initial_env]
   for [initial_tenv] and its scope for [cut_after]. *)
Definition join_scoped_envs_sound (join : join_scoped_envs) : Prop :=
  ∀ (meet_head : meet_expanded_head) (initial_env result : Meet_env.t)
    (scoped_envs : list Typing_env.t),
    let initial_tenv := Meet_env.typing_env initial_env in
    meet_expanded_head_sound meet_head ->
    meet_expanded_head_keeps meet_head ->
    typing_env_fits initial_tenv ->
    (∀ scoped_env : Typing_env.t,
      scoped_env ∈ scoped_envs -> scoped_env_of initial_tenv scoped_env) ->
    scoped_envs_agree scoped_envs ->
    join meet_head (Typing_env.current_scope initial_tenv) initial_env
      initial_tenv scoped_envs
    = Some result ->
    (* A valuation that satisfies the first environment and one of the
       environments joined extends to one that satisfies the result. The
       join is given that the equations of the environment joined after
       the scope of the first are on names that have a value, and the
       result keeps [equations_valued] of the first environment at every
       scope ([keeps_equations_valued]). *)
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
        ∧ keeps_equations_valued initial_tenv (Meet_env.typing_env result)
            valuation valuation')
    (* The result is the first environment, extended. *)
    ∧ meet_env_extends initial_env result
    ∧ typing_env_fits (Meet_env.typing_env result)
    (* A variable of the result that no environment given knows is new,
       and is to be avoided from now on. *)
    ∧ (∀ x : variable,
        Typing_env.mem None (Meet_env.typing_env result) (Name_var x)
        = true ->
        Typing_env.mem None initial_tenv (Name_var x) = false ->
        (∀ scoped_env : Typing_env.t,
          scoped_env ∈ scoped_envs ->
          Typing_env.mem None scoped_env (Name_var x) = false) ->
        among x (Meet_env.names_to_avoid initial_env) = false
        ∧ among x (Meet_env.names_to_avoid result) = true)
    (* A variable of the result that the first environment does not
       know may not occur in terms, whether or not an environment
       joined knows it. *)
    (* CR mshinwell: this clause was added on 2026-11-12, after the
       contract was signed, for the rewrite of the [Switch]: Simplify
       goes on, in the environment that a meet answers, with the
       terms that it had; a meet gives the machine no binding, and
       what satisfied the environment given is known to bind the
       variables that could occur in terms under it, not one that
       newly could ([meet_to_prove_keeps_terms_statement],
       FlambdaMeetTermsSpec.v). It asks one thing more of the join.
       The join that forgets has it, since it makes no variable. The
       compiler's join defines the variables of its target with the
       name mode of the variables that exist only in types
       ([define_or_eliminate_variables_and_add_equations] of
       types/env/join_env.ml, the two calls of
       [ME.add_variable_definition]), and so does the meet where it
       defines variables after a join ([add_defined_vars] and the
       fold over the extra variables in
       types/meet_and_n_way_join.ml). No place was found in types/
       where a meet or a join defines a variable with the normal name
       mode. *)
    ∧ (∀ x : variable,
        Typing_env.mem None (Meet_env.typing_env result) (Name_var x)
        = true ->
        Typing_env.mem None initial_tenv (Name_var x) = false ->
        Typing_env.mem (Some Name_mode.normal) (Meet_env.typing_env result)
          (Name_var x)
        = false)
    (* A [Simple] that the result knows is of the kind that an
       environment joined has it at. *)
    ∧ ∀ (scoped_env : Typing_env.t) (s : simple) (kind : flambda_kind),
        scoped_env ∈ scoped_envs ->
        Typing_env.mem_simple None (Meet_env.typing_env result) s = true ->
        simple_of_kind scoped_env s kind ->
        simple_of_kind (Meet_env.typing_env result) s kind.

(* What is to hold of the transcribed meet, which takes a join and fuel:
   with any join that has its contract, it has its own, for every fuel. *)
Definition transcription_sound
    (meet_of : join_scoped_envs -> nat -> meet_function) : Prop :=
  ∀ (join : join_scoped_envs) (fuel : nat),
    join_scoped_envs_sound join -> meet_contract (meet_of join fuel).

(* ======================================================================== *)
(* The transcribed meet                                                     *)
(* ======================================================================== *)

(* The meet with the compiler's choices ([compiler_choices],
   FlambdaMeet.v): the step for [Get_tag] adds [blocks_with_these_tags],
   a variable that the environment knows is not defined again after a
   join, and the variables of a single case of a row-like structure are
   lifted.
   At fuel 3 it does not have [meet_sound], whatever the join
   (FlambdaMeetChoicesSpec.v). Where the meet in between demotes the name
   being given an equation and answers a type whose only value is one
   constant, it stops where the compiler goes on (FlambdaMeetEnv.v;
   discrepancy T4-10). *)
Definition compiler_meet (join : join_scoped_envs) (fuel : nat)
    : meet_function :=
  Meet.meet join compiler_choices fuel.

(* The meet that the contract is proved of ([repaired_choices]): the step
   for [Get_tag] adds [immediate_or_blocks_with_these_tags], a variable
   that the environment knows is not defined again, and the variables of
   a single case are lifted. FlambdaMeetClosuresSpec.v states
   [transcription_sound] of it ([meet_to_prove_sound_statement]). *)
Definition meet_to_prove (join : join_scoped_envs) (fuel : nat)
    : meet_function :=
  Meet.meet join repaired_choices fuel.

(* ======================================================================== *)
(* The step of the compiler's meet that is not sound                        *)
(* ======================================================================== *)

(* The compiler's step for [Get_tag] in [reduce_inverse_relations] is not
   sound: a value that is not poison is related by [Get_tag] to a number
   and does not have the type [blocks_with_these_tags] that the step
   adds. The value is an immediate: unboxing records the relation of a
   parameter that may be one (discrepancies T1-1 and R3-2). *)
Definition get_tag_reduction_unsound_statement : Prop :=
  ∃ (statics : static_env) (vars : env) (w : value) (n : Z),
    relation_holds statics Relation.Get_tag w n
    ∧ ~ is_poison w
    ∧ ~ type_satisfied statics vars w
          (blocks_with_these_tags [n] Alloc_mode.Heap_or_local).

(* If [Get_tag] relates a value to a number in [numbers], the value has
   the type [immediate_or_blocks_with_these_tags] of the numbers of that
   list that are tags, from 0 to 255 ([is_tag], FlambdaMeet.v;
   discrepancy T4-6). The relation is never true of poison, and relates
   a block to its tag only if the tag is from 0 to 255 (decision D23). *)
Definition get_tag_reduction_repaired_statement : Prop :=
  ∀ (statics : static_env) (vars : env) (w : value) (n : Z) (numbers : list Z)
    (alloc_mode : Alloc_mode.t),
    relation_holds statics Relation.Get_tag w n ->
    n ∈ numbers ->
    type_satisfied statics vars w
      (immediate_or_blocks_with_these_tags
         (Keyed.dedup Z.eqb (filter is_tag numbers)) alloc_mode).

(* ======================================================================== *)
(* What the definitions give                                                *)
(* ======================================================================== *)

(* A meet that has its contract answers bottom only where no value has
   both types. *)
Definition meet_answers_bottom_statement : Prop :=
  ∀ meet : meet_function, meet_sound meet -> meet_bottom_sound meet.

(* [add_equation_sound] gives the statement for
   [typing_env_satisfied] where no name holds poison. *)
Definition add_equation_no_poison_statement : Prop :=
  ∀ add_equation : add_equation_function,
    add_equation_sound add_equation ->
    add_equation_sound_no_poison add_equation.

(* Each type of an environment that passes [typing_env_fits] passes
   [type_fits] in it. *)
Definition fits_types_statement : Prop :=
  ∀ (tenv : Typing_env.t) (n : name) (ty : flambda_type)
    (binding_time_and_mode : Binding_time.With_name_mode.t),
    typing_env_fits tenv ->
    Keyed.lookup name_eqb n (Typing_env.names_to_types tenv)
    = Some (ty, binding_time_and_mode) ->
    type_fits tenv ty.
