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

(* The environment of a use of a continuation whose parameters are
   declared: what it keeps of the environment at the call. Three steps
   of the model's typing environment.

   The environment here is made from one that is given, which the
   comments call the one at the call: parameters are defined
   ([Typing_env.add_definitions_of_params]) and each is then given a
   type ([Typing_env.replace_equation], the first parameter first:
   [with_equations]). No statement of this file says where such an
   environment is used. The statements here say that
   this environment keeps the one at the call ([typing_env_kept],
   types/meet/FlambdaMeetKeepsSpec.v: it fits, and what fitted the
   first, was of a kind in it or was bound in it is so in the second),
   and that every [Simple] that may occur in terms under the first may
   occur in terms under it ([simples_in_terms_kept]), which
   [typing_env_kept] does not say: it speaks of names at any name mode.
   - [declared_kept_statement]: the parameters are defined.
   - [equation_kept_statement]: one variable is given a type.
   - [use_env_kept_statement]: the two together, for the whole
     environment of a use.

   What the premises are, and why.
   - The environment given fits ([typing_env_fits],
     types/meet/FlambdaMeetSpec.v). The model's invariant alone would
     not do: the first part of [typing_env_kept] is that the second
     environment fits.
   - The parameters are different variables, and the environment given
     binds none of them: the premises of the model's
     [add_definitions_of_params_invariant_statement]
     (types/env/FlambdaTypingEnvInvariantSpec.v).
   - A type given fits the environment ([type_fits]); the variable is
     of the kind of the type; the type is not an alias unless the
     variable is not canonical; and the type is not obviously bottom
     (the fifth part of [typing_env_fits] is that no name has an
     obviously bottom type unless the environment is bottom).
   - THE TYPE MAY BE OBVIOUSLY UNKNOWN, which
     FlambdaModelFitsKeptSpec.replaced_equation_fits_statement
     excludes. A level drops an equation whose type is obviously
     unknown, and an equation of an earlier level on the same name
     would then be the latest one, against the type that the
     environment has for the name; the model's
     [replace_equation_invariant_statement] asks that the type is not
     obviously unknown OR that no level before the current one has an
     equation on the name. [no_earlier_equation] is that second half,
     for a variable. It holds of a parameter that has just been
     defined: the first statement concludes it of each parameter, and
     the second concludes that an equation keeps it of every variable.
     So the third statement has no premise of it.

   Not here. That an environment which the compiler makes for a use is
   this one, or that the types which the compiler gives the parameters
   have these properties: no statement here names Simplify, in Rocq or
   in the compiler. Nothing about values: what a state satisfies after
   these steps is not said here. An alias type for a parameter: a
   parameter that has just been defined is canonical.

   This file names the model only. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaMapSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar FlambdaBindingTime
  FlambdaEnvAliases FlambdaEnvAliasesSpec FlambdaTypingEnv
  FlambdaTypingEnvInvariantSpec FlambdaTypingEnvKindedSpec FlambdaMeetSpec
  FlambdaMeetKeepsSpec.
Import ListNotations.

(* Every [Simple] that may occur in terms under the first environment
   may occur in terms under the second. *)
Definition simples_in_terms_kept (tenv tenv' : Typing_env.t) : Prop :=
  ∀ s : simple,
    Typing_env.mem_simple (Some Name_mode.normal) tenv s = true ->
    Typing_env.mem_simple (Some Name_mode.normal) tenv' s = true.

(* No level before the current one has an equation on the variable:
   the second half of the last premise of the model's
   [replace_equation_invariant_statement], for a variable. *)
Definition no_earlier_equation (tenv : Typing_env.t) (x : variable) : Prop :=
  Keyed.lookup name_eqb (Name_var x)
    (flat_map Typing_env_level.equations
       (map Typing_env.One_level.level (Typing_env.prev_levels tenv)))
  = None.

(* Each variable is given its type, the first first. Where one list is
   longer than the other, what is over is left. *)
Fixpoint with_equations (tenv : Typing_env.t) (xs : list variable)
    (tys : list flambda_type) : Typing_env.t :=
  match xs, tys with
  | x :: xs', ty :: tys' =>
    with_equations (Typing_env.replace_equation tenv (Name_var x) ty) xs' tys'
  | _, _ => tenv
  end.

(* Parameters are defined: they are different variables, and the
   environment binds none of them. The environment with them defined
   keeps the one given; a [Simple] that may occur in terms still may;
   each parameter is of its kind in it; and no level before the
   current one has an equation on a parameter. *)
Definition declared_kept_statement : Prop :=
  ∀ (tenv : Typing_env.t) (params : list (variable * flambda_kind)),
    typing_env_fits tenv ->
    distinct (map fst params) = true ->
    (∀ x : variable,
      x ∈ map fst params -> Typing_env.mem None tenv (Name_var x) = false) ->
    let tenv' := Typing_env.add_definitions_of_params tenv params in
    typing_env_kept tenv tenv'
    ∧ simples_in_terms_kept tenv tenv'
    ∧ ∀ (x : variable) (kind : flambda_kind),
        (x, kind) ∈ params ->
        simple_of_kind tenv' (Var x) kind ∧ no_earlier_equation tenv' x.

(* A variable is given a type that fits, of the kind that the variable
   is of, that is not an alias unless the variable is not canonical,
   that is not obviously bottom, and that is not obviously unknown
   unless no level before the current one has an equation on the
   variable. The environment with the equation keeps the one given; a
   [Simple] that may occur in terms still may; and a variable on which
   no earlier level has an equation is still such a variable. *)
Definition equation_kept_statement : Prop :=
  ∀ (tenv : Typing_env.t) (x : variable) (ty : flambda_type),
    typing_env_fits tenv ->
    type_fits tenv ty ->
    simple_of_kind tenv (Var x) (kind ty) ->
    (∀ alias : simple,
       get_alias_opt ty = Some alias ->
       ~ is_canonical (Typing_env.aliases tenv) (Var x)) ->
    is_obviously_bottom ty = false ->
    is_obviously_unknown ty = false ∨ no_earlier_equation tenv x ->
    let tenv' := Typing_env.replace_equation tenv (Name_var x) ty in
    typing_env_kept tenv tenv'
    ∧ simples_in_terms_kept tenv tenv'
    ∧ ∀ y : variable,
        no_earlier_equation tenv y -> no_earlier_equation tenv' y.

(* The environment of a use: the parameters are defined, and each is
   then given a type of its kind that fits the environment given, is
   no alias and is not obviously bottom. It keeps the environment
   given, and a [Simple] that may occur in terms still may. *)
Definition use_env_kept_statement : Prop :=
  ∀ (tenv : Typing_env.t) (params : list (variable * flambda_kind))
    (tys : list flambda_type),
    typing_env_fits tenv ->
    distinct (map fst params) = true ->
    (∀ x : variable,
      x ∈ map fst params -> Typing_env.mem None tenv (Name_var x) = false) ->
    map snd params = map kind tys ->
    Forall
      (fun ty : flambda_type =>
         type_fits tenv ty
         ∧ get_alias_opt ty = None
         ∧ is_obviously_bottom ty = false)
      tys ->
    let tenv' :=
      with_equations (Typing_env.add_definitions_of_params tenv params)
        (map fst params) tys
    in
    typing_env_kept tenv tenv' ∧ simples_in_terms_kept tenv tenv'.
