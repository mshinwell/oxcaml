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

(* This file states [call_use_typed_statement], about the model alone: the
   exits of a call by a continuation [k], with values of given types, are
   among the uses ([exits_shown]) for one use at an environment that binds
   the parameters at those types, and that environment keeps the
   environment of the call. It discharges the premise
   [typed_call_use_statement] of SimplifyApplyCorrectSpec.v. The proofs are
   in FlambdaModelCallUseTypedProofs.v. README.md explains the terms model,
   Rocq text of Simplify and [exits_shown]. Each of the six definitions
   before the statements has the body of one in a file that names the Rocq
   text of Simplify, which a file about the model alone cannot require; its
   comment names that definition.

   The statement assumes [typing_env_fits] of [tenv]; distinct parameters,
   not bound by [tenv], of the kinds of the handler's parameters; types that
   satisfy [use_types_fit] and are not obviously bottom;
   [good_declares_at_types]; and [call_exits_typed]. For the one use at
   [typed_use_env], with the parameters as arguments, it concludes
   [use_envs_keep] and [exits_shown_all], which is [exits_shown] with any
   list of outer places that [outers_known] admits.

   The premise on bottom types is needed: with the environment that binds
   nothing, one parameter of kind [Value] at the bottom type and a [k] that
   is not a continuation of the call, no exit is by [k], but the environment
   of the use gives a variable an obviously bottom type and is not bottom,
   so [typing_env_fits], which [typing_env_kept] requires, fails of it. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec FlambdaValueSpec FlambdaPrimitiveSpec FlambdaHeapSpec
  FlambdaSemanticsSpec FlambdaSubkindSpec FlambdaExitWorldSpec
  FlambdaRunUnderSpec.
From OxCamlFlambda2 Require Import FlambdaPrimitiveLawsSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaTypeWellFormedSpec FlambdaBindingTime
  FlambdaTypingEnv FlambdaTypingEnvSpec FlambdaMeetSpec FlambdaMeetKeepsSpec.
From SimplifyAgainstModel Require Import FlambdaModelTagsSpec
  FlambdaModelExitsSpec.
Import ListNotations.

(* No variable, relation or equation of an extension occurs in [t], and each
   alias in [t] is of a constant of the kind at which it stands. This is
   [names_nothing] (SimplifyTypingEnvContractsSpec.v), with [relations_in]
   inlined. *)
Definition type_names_nothing (t : flambda_type) : Prop :=
  free_variables t = []
  ∧ names_in (map snd) t = []
  ∧ tag_names t = []
  ∧ equation_names_with_kinds t = []
  ∧ ∀ (s : simple) (k : flambda_kind),
      (s, k) ∈ aliases_with_kinds t ->
      ∃ c : const, s = Const c ∧ kind (type_for_const c) = k.

(* The lists have one length; each type of [ts] has the kind at its place in
   [kinds], is not an alias, names nothing and is well formed. This is
   [types_fit] (SimplifyApplyClausesSpec.v). *)
Definition use_types_fit (ts : list flambda_type) (kinds : list flambda_kind)
    : Prop :=
  Forall2
    (fun (t : flambda_type) (k : flambda_kind) =>
       kind t = k
       ∧ get_alias_opt t = None
       (* CR-someday mshinwell: This conjunct leaves out the types that name a
          variable, so [call_use_typed_statement] does not cover a use at
          such types. *)
       ∧ type_names_nothing t
       ∧ type_well_formed t = true)
    ts kinds.

(* The environment of the use: [tenv] with every parameter defined at its
   kind, then each parameter that has a type at its place in [ts] given that
   type, in order. This is [typed_params_env] (SimplifyApplyClausesSpec.v). *)
Definition typed_use_env (tenv : Typing_env.t)
    (params : list (variable * flambda_kind)) (ts : list flambda_type)
    : Typing_env.t :=
  List.fold_left
    (fun (te : Typing_env.t) (pt : variable * flambda_kind * flambda_type) =>
       Typing_env.replace_equation te (Name_var (fst (fst pt))) (snd pt))
    (combine params ts) (Typing_env.add_definitions_of_params tenv params).

(* From any start under [tenv], the valuation that binds the parameters, as
   the machine binds parameters, to values in range of their kinds that have
   the types satisfies [good] at the environment of the use. This is
   [good_declares_typed] (SimplifyApplyCorrectSpec.v). *)
Definition good_declares_at_types
    (good : Typing_env.t -> static_env -> env -> Prop) (tenv : Typing_env.t)
    (params : list (variable * flambda_kind)) (ts : list flambda_type)
    : Prop :=
  ∀ (statics : static_env) (vars valuation valuation' : env)
    (vs : list value),
    starts good tenv statics vars valuation ->
    map kind_of_value vs = map snd params ->
    Forall2
      (fun (v : value) (t : flambda_type) =>
         type_satisfied statics valuation v t)
      vs ts ->
    forallb value_in_range vs = true ->
    bind_params (map fst params) vs valuation = Some valuation' ->
    good (typed_use_env tenv params ts) statics valuation'.

(* From every start under [tenv] in range and with closed static code, at each
   exit of the call alone by [k] whose values have the kinds and subkinds of
   [metadata], the values have the types, in the exit's static environment
   and the starting valuation. This is [exits_satisfy]
   (SimplifyApplyCorrectSpec.v). *)
Definition call_exits_typed (tenv : Typing_env.t) (ap : apply_expr)
    (k : continuation) (metadata : handler_metadata) (ts : list flambda_type)
    : Prop :=
  ∀ (good' : Typing_env.t -> static_env -> env -> Prop) (vars : env)
    (statics : static_env) (hp : heap) (rd : read_record) (w : exit_world)
    (valuation : env),
    starts good' tenv statics vars valuation ->
    static_code_closed statics ->
    start_in_range (Apply ap) vars statics hp ->
    exits_world (alone (Apply ap) vars statics hp rd) w ->
    exit_cont w = k ->
    map kind_of_value (exit_values w) = hm_params_kinds metadata ->
    values_of_subkinds (exit_statics w) (exit_values w)
      (hm_params_subkinds metadata)
    = true ->
    Forall2
      (fun (v : value) (t : flambda_type) =>
         type_satisfied (exit_statics w) valuation v t)
      (exit_values w) ts.

(* The environment of each use keeps [tenv], and every simple that may occur
   in terms under [tenv] may occur in terms under it. This is [uses_know]
   (SimplifyExprFormsSpec.v). *)
Definition use_envs_keep (tenv : Typing_env.t)
    (uses : list (Typing_env.t * list simple)) : Prop :=
  Forall
    (fun use : Typing_env.t * list simple =>
       typing_env_kept tenv (fst use)
       ∧ ∀ s : simple,
           Typing_env.mem_simple (Some Name_mode.normal) tenv s = true ->
           Typing_env.mem_simple (Some Name_mode.normal) (fst use) s = true)
    uses.

(* A type that names nothing and is well formed fits every environment. *)
Definition names_nothing_fits_statement : Prop :=
  ∀ (tenv : Typing_env.t) (t : flambda_type),
    type_names_nothing t -> type_well_formed t = true -> type_fits tenv t.

(* The use of a call at types, as the head comment states it. *)
Definition call_use_typed_statement : Prop :=
  ∀ (good : Typing_env.t -> static_env -> env -> Prop) (tenv : Typing_env.t)
    (ap : apply_expr) (k : continuation) (metadata : handler_metadata)
    (params : list (variable * flambda_kind)) (ts : list flambda_type),
    typing_env_fits tenv ->
    distinct (map fst params) = true ->
    (∀ x : variable,
      x ∈ map fst params -> Typing_env.mem None tenv (Name_var x) = false) ->
    map snd params = hm_params_kinds metadata ->
    use_types_fit ts (map snd params) ->
    Forall (fun t : flambda_type => is_obviously_bottom t = false) ts ->
    good_declares_at_types good tenv params ts ->
    call_exits_typed tenv ap k metadata ts ->
    exits_shown_all good tenv (Apply ap) k metadata
      [(typed_use_env tenv params ts, map Var (map fst params))]
    ∧ use_envs_keep tenv
        [(typed_use_env tenv params ts, map Var (map fst params))].
