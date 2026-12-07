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



(* What the functions of [Meet_env] keep, and that what they add is true.

   This file is to be reviewed: the statements, which are about the
   functions of FlambdaMeetEnv.v ([Meet_env], types/env/meet_env.ml):
   the functions through which a meet, and the join that it calls,
   change a typing environment. The proofs are in
   FlambdaMeetEnvProofs.v, which needs no review.

   A statement of the first form, whose name ends in _keeps_statement,
   says that any environment the function returns extends its input
   ([meet_env_extends], FlambdaMeetSpec.v) and is one in which a meet
   may be made ([typing_env_fits]). For a function that runs the meet
   of expanded types, it says too that the variables the function
   defines are new ([meet_env_kept_by_meet]). A statement of the second
   form, whose name begins with meet_env_ and ends in _sound_statement,
   assumes a valid static environment, a valuation that strictly
   satisfies the environment given, and that what is added holds under
   it. It says that if the function answers, it does not answer bottom
   and its result has [meet_env_added]. The meet of expanded types, of
   two types that are not aliases, is an argument of the functions that
   run it; their statements assume [meet_expanded_head_keeps] of it, and
   those of the second form [meet_expanded_head_sound].
   [Meet_env.make_bottom] and [Meet_env.add_variable_definition] have
   statements of the first form only.

   The statements about an equation assume that its name, or its
   [Simple], is of the kind of its type ([simple_of_kind],
   FlambdaTypingEnvKindedSpec.v; [env_extension_kinded] for an
   extension). The functions check the kind only where the type is not
   an alias and the canonical element of the name, the representative
   of its class of aliases, is a name; the join that the meet calls
   needs a kinded environment.

   The README.md of rocq/ explains the terms valuation and satisfies. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaContainerTypesSpec
  FlambdaSemanticsSpec FlambdaClosuresSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaBindingTime FlambdaEnvAliases
  FlambdaEnvAliasesSpec FlambdaTypingEnv FlambdaTypingEnvSpec
  FlambdaTypingEnvInvariantSpec FlambdaTypingEnvKindedSpec
  FlambdaMeetGrammar FlambdaExpandHead FlambdaMeetEnv FlambdaMeet
  FlambdaMeetSpec FlambdaMeetStepsSpec.
Import ListNotations.

(* What a function of [Meet_env] keeps: the environment that it
   answers is the one that it was given, extended, and a meet may be
   made in it. *)
Definition meet_env_kept (menv menv' : Meet_env.t) : Prop :=
  meet_env_extends menv menv' ∧ typing_env_fits (Meet_env.typing_env menv').

(* [meet_env_kept], and the variables that the second environment knows
   and the first does not are new ([new_names_avoided]). *)
Definition meet_env_kept_by_meet (menv menv' : Meet_env.t) : Prop :=
  meet_env_kept menv menv' ∧ new_names_avoided menv menv'.

(* [Meet_env.make_bottom]. *)
Definition make_bottom_keeps_statement : Prop :=
  ∀ menv : Meet_env.t,
    typing_env_fits (Meet_env.typing_env menv) ->
    meet_env_kept menv (Meet_env.make_bottom menv).

(* [Meet_env.add_variable_definition], of a variable that the
   environment does not bind. *)
Definition add_variable_definition_keeps_statement : Prop :=
  ∀ (menv : Meet_env.t) (var : variable) (kind : flambda_kind)
    (name_mode : Name_mode.t),
    typing_env_fits (Meet_env.typing_env menv) ->
    (* CR-someday mshinwell: This premise leaves out a variable that the
       environment binds already. The compiler refuses such a variable
       only when its invariant checks are on. *)
    Typing_env.mem None (Meet_env.typing_env menv) (Name_var var) = false ->
    meet_env_kept menv
      (Meet_env.add_variable_definition menv var kind name_mode).

(* ======================================================================== *)
(* The functions that add an equation                                       *)
(* ======================================================================== *)

(* Each name that the extension has an equation on is of the kind of
   the type of that equation. *)
(* CR mshinwell: this is a premise about kinds, on which the model may
   not ask more than the compiler checks (decisions D10, D12 and
   D32). The compiler checks the kind of the name of an equation only
   where the type is not an alias and the canonical element of the
   name is a name. It is not known whether an extension that does not have
   this can reach [Meet_env.add_env_extension] in the middle of a
   meet. Discrepancy T5-9. *)
Definition env_extension_kinded (tenv : Typing_env.t)
    (extension : env_extension) : Prop :=
  match extension with
  | Env_extension equations =>
    ∀ (n : name) (ty : flambda_type),
      Keyed.lookup name_eqb n equations = Some ty ->
      simple_of_kind tenv (simple_of_name n) (kind ty)
  end.

(* [Meet_env.add_equation_on_simple]. *)
Definition add_equation_on_simple_keeps_statement : Prop :=
  ∀ (mh : meet_expanded_head) (menv menv' : Meet_env.t) (s : simple)
    (ty : flambda_type),
    meet_expanded_head_keeps mh ->
    typing_env_fits (Meet_env.typing_env menv) ->
    type_fits (Meet_env.typing_env menv) ty ->
    simple_of_kind (Meet_env.typing_env menv) s (kind ty) ->
    Meet_env.add_equation_on_simple menv s ty mh = Some menv' ->
    meet_env_kept_by_meet menv menv'.

(* [Meet_env.add_equation]. *)
Definition add_equation_keeps_statement : Prop :=
  ∀ (mh : meet_expanded_head) (menv menv' : Meet_env.t) (n : name)
    (ty : flambda_type),
    meet_expanded_head_keeps mh ->
    typing_env_fits (Meet_env.typing_env menv) ->
    type_fits (Meet_env.typing_env menv) ty ->
    simple_of_kind (Meet_env.typing_env menv) (simple_of_name n) (kind ty) ->
    Meet_env.add_equation menv n ty mh = Some menv' ->
    meet_env_kept_by_meet menv menv'.

(* [Meet_env.add_equation_strict]. *)
Definition add_equation_strict_keeps_statement : Prop :=
  ∀ (mh : meet_expanded_head) (menv menv' : Meet_env.t) (n : name)
    (ty : flambda_type),
    meet_expanded_head_keeps mh ->
    typing_env_fits (Meet_env.typing_env menv) ->
    type_fits (Meet_env.typing_env menv) ty ->
    simple_of_kind (Meet_env.typing_env menv) (simple_of_name n) (kind ty) ->
    Meet_env.add_equation_strict menv n ty mh = Some (Or_bottom.Ok menv') ->
    meet_env_kept_by_meet menv menv'.

(* [Meet_env.add_env_extension]. *)
Definition add_env_extension_keeps_statement : Prop :=
  ∀ (mh : meet_expanded_head) (menv menv' : Meet_env.t)
    (extension : env_extension),
    meet_expanded_head_keeps mh ->
    typing_env_fits (Meet_env.typing_env menv) ->
    env_extension_fits (Meet_env.typing_env menv) extension ->
    env_extension_kinded (Meet_env.typing_env menv) extension ->
    Meet_env.add_env_extension menv extension mh = Some menv' ->
    meet_env_kept_by_meet menv menv'.

(* [Meet_env.add_env_extension_strict]. *)
Definition add_env_extension_strict_keeps_statement : Prop :=
  ∀ (mh : meet_expanded_head) (menv menv' : Meet_env.t)
    (extension : env_extension),
    meet_expanded_head_keeps mh ->
    typing_env_fits (Meet_env.typing_env menv) ->
    env_extension_fits (Meet_env.typing_env menv) extension ->
    env_extension_kinded (Meet_env.typing_env menv) extension ->
    Meet_env.add_env_extension_strict menv extension mh
    = Some (Or_bottom.Ok menv') ->
    meet_env_kept_by_meet menv menv'.

(* [Meet_env.add_alias], of two [Simple]s of one kind. It takes the kind
   of the first canonical element from [kind_of_simple]
   (FlambdaMeetGrammar.v), which gives a symbol the kind of values. *)
Definition add_alias_keeps_statement : Prop :=
  ∀ (mh : meet_expanded_head) (menv menv' : Meet_env.t) (s1 s2 : simple)
    (kind : flambda_kind),
    meet_expanded_head_keeps mh ->
    typing_env_fits (Meet_env.typing_env menv) ->
    simple_of_kind (Meet_env.typing_env menv) s1 kind ->
    simple_of_kind (Meet_env.typing_env menv) s2 kind ->
    Meet_env.add_alias menv s1 s2 mh = Some (Or_bottom.Ok menv') ->
    meet_env_kept_by_meet menv menv'.

(* [Meet_env.add_equations_on_params]. *)
Definition add_equations_on_params_keeps_statement : Prop :=
  ∀ (mh : meet_expanded_head) (menv menv' : Meet_env.t)
    (params : list (variable * flambda_kind))
    (param_types : list flambda_type),
    meet_expanded_head_keeps mh ->
    typing_env_fits (Meet_env.typing_env menv) ->
    Forall2
      (fun (param : variable * flambda_kind) (ty : flambda_type) =>
         type_fits (Meet_env.typing_env menv) ty
         ∧ simple_of_kind (Meet_env.typing_env menv) (Var (fst param))
             (kind ty))
      params param_types ->
    Meet_env.add_equations_on_params menv params param_types mh = Some menv' ->
    meet_env_kept_by_meet menv menv'.

(* ======================================================================== *)
(* The meet of two types                                                    *)
(* ======================================================================== *)

(* [Meet_env.meet_type], the meet of two types, either of which may be
   an alias. The type answered fits the environment answered and is of
   the kind of the inputs; types of two kinds are a fatal error. *)
Definition meet_type_keeps_statement : Prop :=
  ∀ (mh : meet_expanded_head) (menv menv' : Meet_env.t)
    (t1 t2 : flambda_type) (r : meet_return_value flambda_type),
    meet_expanded_head_keeps mh ->
    typing_env_fits (Meet_env.typing_env menv) ->
    type_fits (Meet_env.typing_env menv) t1 ->
    type_fits (Meet_env.typing_env menv) t2 ->
    Meet_env.meet_type menv t1 t2 mh = Some (Meet_result.Ok r menv') ->
    meet_env_kept_by_meet menv menv'
    ∧ type_fits (Meet_env.typing_env menv') (extract_value r t1 t2)
    ∧ kind (extract_value r t1 t2) = kind t1.

(* ======================================================================== *)
(* What the functions add is true                                           *)
(* ======================================================================== *)

(* Some valuation agrees with [valuation] on the variables that [menv] knows
   and strictly satisfies [menv']. At each scope cut after which every
   equation of [menv] is on a name with a value, so is every one of [menv']. *)
Definition meet_env_added (statics : static_env) (valuation : env)
    (menv menv' : Meet_env.t) : Prop :=
  let tenv := Meet_env.typing_env menv in
  let tenv' := Meet_env.typing_env menv' in
  ∃ valuation' : env,
    extended_from tenv valuation valuation'
    ∧ typing_env_satisfied_strictly statics valuation' tenv'
    ∧ keeps_equations_valued tenv tenv' valuation valuation'.

(* [meet_env_added], for a function that may answer bottom: the result
   is not bottom. *)
Definition meet_env_sound (statics : static_env) (valuation : env)
    (menv : Meet_env.t) (result : Or_bottom.t Meet_env.t) : Prop :=
  ∃ menv' : Meet_env.t,
    result = Or_bottom.Ok menv' ∧ meet_env_added statics valuation menv menv'.

(* [Meet_env.add_equation_on_simple]. *)
Definition meet_env_add_equation_on_simple_sound_statement : Prop :=
  ∀ (mh : meet_expanded_head) (statics : static_env) (valuation : env)
    (menv menv' : Meet_env.t) (s : simple) (ty : flambda_type) (v : value),
    meet_expanded_head_keeps mh ->
    meet_expanded_head_sound mh ->
    typing_env_fits (Meet_env.typing_env menv) ->
    type_fits (Meet_env.typing_env menv) ty ->
    simple_of_kind (Meet_env.typing_env menv) s (kind ty) ->
    statics_valid statics ->
    typing_env_satisfied_strictly statics valuation (Meet_env.typing_env menv)
    ->
    eval_simple valuation s = Some v ->
    type_satisfied statics valuation v ty ->
    Meet_env.add_equation_on_simple menv s ty mh = Some menv' ->
    meet_env_added statics valuation menv menv'.

(* [Meet_env.add_equation]. *)
Definition meet_env_add_equation_sound_statement : Prop :=
  ∀ (mh : meet_expanded_head) (statics : static_env) (valuation : env)
    (menv menv' : Meet_env.t) (n : name) (ty : flambda_type) (v : value),
    meet_expanded_head_keeps mh ->
    meet_expanded_head_sound mh ->
    typing_env_fits (Meet_env.typing_env menv) ->
    type_fits (Meet_env.typing_env menv) ty ->
    simple_of_kind (Meet_env.typing_env menv) (simple_of_name n) (kind ty) ->
    statics_valid statics ->
    typing_env_satisfied_strictly statics valuation (Meet_env.typing_env menv)
    ->
    value_of_name valuation n = Some v ->
    type_satisfied statics valuation v ty ->
    Meet_env.add_equation menv n ty mh = Some menv' ->
    meet_env_added statics valuation menv menv'.

(* [Meet_env.add_equation_strict]. *)
Definition meet_env_add_equation_strict_sound_statement : Prop :=
  ∀ (mh : meet_expanded_head) (statics : static_env) (valuation : env)
    (menv : Meet_env.t) (n : name) (ty : flambda_type) (v : value)
    (result : Or_bottom.t Meet_env.t),
    meet_expanded_head_keeps mh ->
    meet_expanded_head_sound mh ->
    typing_env_fits (Meet_env.typing_env menv) ->
    type_fits (Meet_env.typing_env menv) ty ->
    simple_of_kind (Meet_env.typing_env menv) (simple_of_name n) (kind ty) ->
    statics_valid statics ->
    typing_env_satisfied_strictly statics valuation (Meet_env.typing_env menv)
    ->
    value_of_name valuation n = Some v ->
    type_satisfied statics valuation v ty ->
    Meet_env.add_equation_strict menv n ty mh = Some result ->
    meet_env_sound statics valuation menv result.

(* [Meet_env.add_env_extension]. [env_extension_satisfied]
   (FlambdaTypeMeaningSpec.v) says that each name of the extension has
   a value of the type of its equation. *)
Definition meet_env_add_env_extension_sound_statement : Prop :=
  ∀ (mh : meet_expanded_head) (statics : static_env) (valuation : env)
    (menv menv' : Meet_env.t) (extension : env_extension),
    meet_expanded_head_keeps mh ->
    meet_expanded_head_sound mh ->
    typing_env_fits (Meet_env.typing_env menv) ->
    env_extension_fits (Meet_env.typing_env menv) extension ->
    env_extension_kinded (Meet_env.typing_env menv) extension ->
    statics_valid statics ->
    typing_env_satisfied_strictly statics valuation (Meet_env.typing_env menv)
    ->
    env_extension_satisfied statics valuation extension ->
    Meet_env.add_env_extension menv extension mh = Some menv' ->
    meet_env_added statics valuation menv menv'.

(* [Meet_env.add_env_extension_strict]. *)
Definition meet_env_add_env_extension_strict_sound_statement : Prop :=
  ∀ (mh : meet_expanded_head) (statics : static_env) (valuation : env)
    (menv : Meet_env.t) (extension : env_extension)
    (result : Or_bottom.t Meet_env.t),
    meet_expanded_head_keeps mh ->
    meet_expanded_head_sound mh ->
    typing_env_fits (Meet_env.typing_env menv) ->
    env_extension_fits (Meet_env.typing_env menv) extension ->
    env_extension_kinded (Meet_env.typing_env menv) extension ->
    statics_valid statics ->
    typing_env_satisfied_strictly statics valuation (Meet_env.typing_env menv)
    ->
    env_extension_satisfied statics valuation extension ->
    Meet_env.add_env_extension_strict menv extension mh = Some result ->
    meet_env_sound statics valuation menv result.

(* [Meet_env.add_alias]. *)
Definition meet_env_add_alias_sound_statement : Prop :=
  ∀ (mh : meet_expanded_head) (statics : static_env) (valuation : env)
    (menv : Meet_env.t) (s1 s2 : simple) (kind : flambda_kind) (v : value)
    (result : Or_bottom.t Meet_env.t),
    meet_expanded_head_keeps mh ->
    meet_expanded_head_sound mh ->
    typing_env_fits (Meet_env.typing_env menv) ->
    simple_of_kind (Meet_env.typing_env menv) s1 kind ->
    simple_of_kind (Meet_env.typing_env menv) s2 kind ->
    statics_valid statics ->
    typing_env_satisfied_strictly statics valuation (Meet_env.typing_env menv)
    ->
    eval_simple valuation s1 = Some v ->
    eval_simple valuation s2 = Some v ->
    Meet_env.add_alias menv s1 s2 mh = Some result ->
    meet_env_sound statics valuation menv result.

(* [Meet_env.add_equations_on_params]. *)
Definition meet_env_add_equations_on_params_sound_statement : Prop :=
  ∀ (mh : meet_expanded_head) (statics : static_env) (valuation : env)
    (menv menv' : Meet_env.t) (params : list (variable * flambda_kind))
    (param_types : list flambda_type),
    meet_expanded_head_keeps mh ->
    meet_expanded_head_sound mh ->
    typing_env_fits (Meet_env.typing_env menv) ->
    Forall2
      (fun (param : variable * flambda_kind) (ty : flambda_type) =>
         type_fits (Meet_env.typing_env menv) ty
         ∧ simple_of_kind (Meet_env.typing_env menv) (Var (fst param))
             (kind ty))
      params param_types ->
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

(* [Meet_env.meet_type] has [part_meet_ok] (FlambdaMeetStepsSpec.v),
   with types as the parts: a type fits as [type_fits] says, and holds
   when the value [v] satisfies it. *)
Definition meet_type_ok_statement : Prop :=
  ∀ (mh : meet_expanded_head) (v : value),
    meet_expanded_head_keeps mh ->
    meet_expanded_head_sound mh ->
    part_meet_ok type_fits
      (fun (statics : static_env) (valuation : env) (ty : flambda_type) =>
         type_satisfied statics valuation v ty)
      (fun (menv : Meet_env.t) (t1 t2 : flambda_type) =>
         Meet_env.meet_type menv t1 t2 mh).
