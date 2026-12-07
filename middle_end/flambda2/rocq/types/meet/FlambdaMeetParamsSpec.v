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


(* Adding equations on parameters that the typing environment does not bind.

   This file is to be reviewed: three definitions, an example and
   eight statements. The proofs are in FlambdaMeetParamsProofs.v, which
   needs no review.

   README.md of middle_end/flambda2/rocq/ explains contract and valuation.

   The contract [add_equations_on_params_sound] (FlambdaMeetSpec.v) does
   not require the typing environment to bind the parameters, and the
   model's function does not have it with the join [naming_join]
   ([add_equations_on_params_not_sound_statement]): the meet for one
   parameter calls the join, which defines a later parameter that the
   environment does not bind, with a type that its value does not have.

   This is of the model and not of the compiler, whose join makes
   variables with [Variable.create] that differ from every variable that
   exists. The model's join avoids only the variables that the
   environments bind and the names to avoid ([Meet_env.names_to_avoid]),
   and the function starts with no name to avoid.

   [meet_env_add_equations_on_params_avoided_statement] assumes that every
   parameter that the environment does not bind is among the names to
   avoid. [add_equations_on_params_avoiding] starts with every parameter
   among the names to avoid; with [repaired_choices] it has the contract
   for every join that has the contract of a join. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaContainerTypesSpec
  FlambdaSemanticsSpec FlambdaClosuresSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaBindingTime FlambdaTypingEnv
  FlambdaTypingEnvSpec FlambdaTypingEnvKindedSpec FlambdaMeetGrammar
  FlambdaExpandHead FlambdaMeetEnv FlambdaMeet FlambdaMeetSpec
  FlambdaMeetEnvSpec FlambdaMeetImmediateSpec FlambdaMeetFuelSpec.
Import ListNotations.

Local Open Scope Z_scope.

(* ======================================================================== *)
(* A join that makes a variable of a given name                             *)
(* ======================================================================== *)

(* The type that [naming_join] gives its variable: the naked immediates
   5 and 6. *)
Definition naming_join_type : flambda_type := these_naked_immediates [5; 6].

(* Like [forgetful_join] (FlambdaMeetExamplesSpec.v), this join answers
   the environment of the meet. It defines [q] with the type
   [naming_join_type] unless the typing environment of [initial_env] or
   one of [scoped_envs] binds [q], or [q] is among the names to avoid. *)
Definition naming_join (q : variable) : join_scoped_envs :=
  fun _meet_expanded_head _cut_after initial_env _initial_tenv scoped_envs =>
    let tenv := Meet_env.typing_env initial_env in
    if Typing_env.mem None tenv (Name_var q)
       || existsb
            (fun scoped_env => Typing_env.mem None scoped_env (Name_var q))
            scoped_envs
       || among q (Meet_env.names_to_avoid initial_env)
    then Some initial_env
    else
      let tenv :=
        Typing_env.add_variable_definition tenv q
          (Naked_number Kind_naked_immediate) Name_mode.in_types
      in
      let tenv :=
        Typing_env.replace_equation tenv (Name_var q) naming_join_type
      in
      Some
        (Meet_env.with_names_to_avoid
           (Meet_env.with_typing_env initial_env tenv)
           (q :: Meet_env.names_to_avoid initial_env)).

(* [naming_join] has the contract of a join, whatever [q]. *)
Definition naming_join_sound_statement : Prop :=
  ∀ q : variable, join_scoped_envs_sound (naming_join q).

(* ======================================================================== *)
(* The example                                                              *)
(* ======================================================================== *)

Definition example_known_param : variable := 1%positive.
Definition example_unknown_param : variable := 2%positive.

(* A value that is not null: an immediate or a block, of which nothing
   more is known. *)
Definition example_any_variant : flambda_type :=
  Type_value
    (Ok
       (No_alias
          (Head_of_kind_value
             (Ok
                (Variant None Or_unknown.Unknown None Or_unknown.Unknown
                   No_extensions false))
             Not_null))).

(* The environment binds the first parameter, with the type
   [example_any_variant], and does not bind the second. *)
Definition example_params_env : Typing_env.t :=
  Typing_env.replace_equation
    (Typing_env.add_variable_definition Typing_env.create example_known_param
       Value Name_mode.normal)
    (Name_var example_known_param) example_any_variant.

Definition example_params : list (variable * flambda_kind) :=
  [(example_known_param, Value);
   (example_unknown_param, Naked_number Kind_naked_immediate)].

(* The types given for the parameters: an immediate or a block of tag 0,
   and the naked immediates 7 and 8. The meet of the first with its type
   in the environment calls the join once, on the two alternatives of the
   variant, and what the join adds goes into the environment answered. *)
Definition example_param_types : list flambda_type :=
  [immediate_or_blocks_with_these_tags [0] Alloc_mode.Heap;
   these_naked_immediates [7; 8]].

(* A valuation in which the first parameter is the tagged immediate 3
   and the second the naked immediate 7. *)
Definition example_params_valuation : env :=
  [(example_known_param, Value_const (Tagged_immediate 3));
   (example_unknown_param, Value_const (Naked_immediate 7))].

(* The model's function, with the join that makes the second parameter. *)
Definition example_add_equations_on_params
    : add_equations_on_params_function :=
  Flambda2_types.add_equations_on_params (naming_join example_unknown_param)
    repaired_choices 3.

(* Every premise of [add_equations_on_params_sound] holds of the
   example. *)
Definition example_params_premises_statement : Prop :=
  typing_env_fits example_params_env
  ∧ (∀ ty : flambda_type,
      ty ∈ example_param_types -> type_fits example_params_env ty)
  ∧ statics_valid empty_static_env
  ∧ typing_env_satisfied_strictly empty_static_env example_params_valuation
      example_params_env
  ∧ Forall2
      (fun (param : variable * flambda_kind) (ty : flambda_type) =>
         ∃ v : value,
           lookup (fst param) example_params_valuation = Some v
           ∧ type_satisfied empty_static_env example_params_valuation v ty)
      example_params example_param_types.

(* The function answers the bottom environment, which no valuation
   satisfies. *)
Definition example_params_answer_statement : Prop :=
  ∃ tenv' : Typing_env.t,
    example_add_equations_on_params example_params_env example_params
      example_param_types
    = Some tenv'
    ∧ Typing_env.is_bottom tenv' = true.

(* So the function does not have the contract, although its join has the
   contract of a join. *)
Definition add_equations_on_params_not_sound_statement : Prop :=
  join_scoped_envs_sound (naming_join example_unknown_param)
  ∧ ~ add_equations_on_params_sound example_add_equations_on_params.

(* ======================================================================== *)
(* The premise under which the contract is true                             *)
(* ======================================================================== *)

(* An equation on a variable that the environment does not bind adds
   nothing: where [Meet_env.add_equation] answers, it answers the
   environment it is given. The statement assumes that no equation is
   being added. *)
Definition add_equation_on_unknown_statement : Prop :=
  ∀ (mh : meet_expanded_head) (menv menv' : Meet_env.t) (x : variable)
    (ty : flambda_type),
    meet_expanded_head_other_kinds mh ->
    typing_env_fits (Meet_env.typing_env menv) ->
    type_fits (Meet_env.typing_env menv) ty ->
    (* CR-someday mshinwell: This statement and the next leave out calls
       made while an equation is being added. *)
    Meet_env.adding_equations_for_names menv = [] ->
    Typing_env.mem None (Meet_env.typing_env menv) (Name_var x) = false ->
    Meet_env.add_equation menv (Name_var x) ty mh = Some menv' ->
    menv' = menv.

(* Where [Meet_env.add_equations_on_params] answers, some valuation that
   agrees with [valuation] on the variables of the environment satisfies
   the environment answered strictly ([meet_env_added]). *)
Definition meet_env_add_equations_on_params_avoided_statement : Prop :=
  ∀ (mh : meet_expanded_head) (statics : static_env) (valuation : env)
    (menv menv' : Meet_env.t) (params : list (variable * flambda_kind))
    (param_types : list flambda_type),
    meet_expanded_head_keeps mh ->
    meet_expanded_head_sound mh ->
    meet_expanded_head_other_kinds mh ->
    typing_env_fits (Meet_env.typing_env menv) ->
    Meet_env.adding_equations_for_names menv = [] ->
    (∀ ty : flambda_type,
       ty ∈ param_types -> type_fits (Meet_env.typing_env menv) ty) ->
    (* CR-someday mshinwell: This premise leaves out calls in which a
       parameter that the environment does not bind is not among the names
       to avoid; [add_equations_on_params_not_sound_statement] shows that
       the conclusion can fail there. *)
    (∀ param : variable * flambda_kind,
       param ∈ params ->
       Typing_env.mem None (Meet_env.typing_env menv) (Name_var (fst param))
       = false ->
       among (fst param) (Meet_env.names_to_avoid menv) = true) ->
    statics_valid statics ->
    typing_env_satisfied_strictly statics valuation (Meet_env.typing_env menv)
    ->
    Forall2
      (fun (param : variable * flambda_kind) (ty : flambda_type) =>
         ∃ v : value,
           lookup (fst param) valuation = Some v
           ∧ type_satisfied statics valuation v ty)
      params param_types ->
    Meet_env.add_equations_on_params menv params param_types mh = Some menv' ->
    meet_env_added statics valuation menv menv'.

(* [Flambda2_types.add_equations_on_params] (FlambdaMeet.v), except that
   the meet is given the parameters as names to avoid. It does not
   transcribe a function of the compiler. *)
Definition add_equations_on_params_avoiding (join : join_scoped_envs)
    (choices : meet_choices) (fuel : nat)
    : add_equations_on_params_function :=
  fun tenv params param_types =>
    option_map Meet_env.final_typing_env
      (Meet_env.add_equations_on_params
         (Meet_env.with_names_to_avoid (Meet_env.create tenv)
            (map fst params))
         params param_types (Meet.meet_expanded_head join choices fuel)).

(* With [repaired_choices], at any fuel, it has the contract for every
   join that has the contract of a join. *)
Definition add_equations_on_params_avoiding_sound_statement : Prop :=
  ∀ (join : join_scoped_envs) (fuel : nat),
    join_scoped_envs_sound join ->
    add_equations_on_params_sound
      (add_equations_on_params_avoiding join repaired_choices fuel).

(* On the example, with [naming_join] of the second parameter, it does
   not answer: the join may not define the second parameter, which is
   among the names to avoid, and that parameter is not bound when its
   equation is added. *)
Definition example_params_avoiding_answer_statement : Prop :=
  add_equations_on_params_avoiding (naming_join example_unknown_param)
    repaired_choices 3 example_params_env example_params example_param_types
  = None.
