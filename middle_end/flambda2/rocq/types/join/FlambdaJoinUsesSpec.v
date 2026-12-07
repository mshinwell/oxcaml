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


(* Uses of a join made from its source, and the join's premises on inputs.

   This file is to be reviewed: the definitions and the statements.
   The proofs are in FlambdaJoinUsesProofs.v, which needs no review.

   The statements of FlambdaJoinInTermsSpec.v about the join that
   Simplify calls have premises about its inputs: those of
   [model_join_with_guarantees_on_inputs_statement],
   [uses_know_the_source] and [terms_in_scope_at_uses]
   (FlambdaJoinSpec.v). This file makes uses of which they all hold.

   A use is made from the source ([made_from]) by going one scope
   further and then by steps, each with side conditions: a variable is
   made equal to a [Simple] ([alias_with_equation]), or given a type
   that is not an alias. No step defines a variable, so a caller whose
   types mention variables that the source does not know removes them
   first ([project_variables_out], FlambdaTypeProject.v, is one way).

   [uses_made_from_source_statement]: if a meet may be made in the
   source ([typing_env_fits], FlambdaMeetSpec.v) and the variables to
   avoid include those that it knows, then inputs whose uses are made
   from it, cut after its scope, have those premises.
   [arms_made_from_source_statement]: the uses with equations of the
   examples of FlambdaJoinInTermsSpec.v are made from their source.

   Nothing is assumed beyond the premises of each statement. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaContainerTypesSpec
  FlambdaSemanticsSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaEnvAliasesSpec FlambdaTypingEnv FlambdaTypingEnvSpec
  FlambdaTypingEnvInvariantSpec FlambdaTypingEnvKindedSpec FlambdaJoinEnv
  FlambdaJoinSpec FlambdaMeetSpec FlambdaJoinMeetFitsSpec
  FlambdaJoinInTermsSpec.
Import ListNotations.

Local Open Scope Z_scope.

(* ======================================================================== *)
(* The uses                                                                 *)
(* ======================================================================== *)

(* A variable is made equal to a [Simple] by [Typing_env.add_alias], then
   the name that is no longer canonical is given the alias type of the
   canonical one, as [Meet_env.record_demotion] does (FlambdaMeetEnv.v).
   The answer is [None] unless [Typing_env.add_alias] answers [Ok]. *)
Definition alias_with_equation (kind : flambda_kind) (tenv : Typing_env.t)
    (x : variable) (simple : simple) : option Typing_env.t :=
  let* result := Typing_env.add_alias tenv (Var x) simple in
  match result with
  | Ok result =>
    Some
      (Typing_env.replace_equation (Typing_env.add_alias_result_t result)
         (Typing_env.demoted_name result)
         (alias_type_of kind (Typing_env.canonical_element result)))
  | Unknown | Bottom => None
  end.

(* [Arms.alias] of FlambdaJoinInTermsSpec.v with the equation is
   [alias_with_equation]. Without the equations, the join of two uses of
   the examples gives both parameters the type [unknown Value]
   ([arms_without_equations_statement]). *)
Definition alias_with_equation_is_arms_alias_statement : Prop :=
  ∀ (kind : flambda_kind) (tenv : Typing_env.t) (x : variable)
    (simple : simple),
    Arms.alias true kind tenv x simple
    = alias_with_equation kind tenv x simple.

(* A use is made from the source by going one scope further, then by
   steps that make a variable equal to a [Simple] or give one a type that
   is not an alias and fits the environment ([type_fits],
   FlambdaMeetSpec.v: it is well formed and kinded there, and the
   environment knows its variables). *)
Inductive made_from (source : Typing_env.t) : Typing_env.t -> Prop :=
  | Made_one_scope_further :
      made_from source (Typing_env.increment_scope source)
  | Made_equal (tenv tenv' : Typing_env.t) (kind : flambda_kind)
      (x : variable) (simple : simple) :
      made_from source tenv ->
      is_canonical (Typing_env.aliases tenv) (Var x) ->
      is_canonical (Typing_env.aliases tenv) simple ->
      Var x <> simple ->
      simple_of_kind tenv (Var x) kind ->
      simple_of_kind tenv simple kind ->
      alias_with_equation kind tenv x simple = Some tenv' ->
      made_from source tenv'
  | Made_typed (tenv : Typing_env.t) (x : variable) (ty : flambda_type) :
      made_from source tenv ->
      simple_of_kind tenv (Var x) (kind ty) ->
      type_fits tenv ty ->
      get_alias_opt ty = None ->
      is_obviously_unknown ty = false ->
      is_obviously_bottom ty = false ->
      made_from source
        (Typing_env.replace_equation tenv (Name_var x) ty).

(* ======================================================================== *)
(* The premises on the inputs                                               *)
(* ======================================================================== *)

(* Inputs whose uses are made from the source, cut after its scope, have
   the premises about inputs of FlambdaJoinInTermsSpec.v, and a use is
   bottom exactly when the source is. The statement assumes that a meet
   may be made in the source and that the variables to avoid include
   those it knows. *)
Definition uses_made_from_source_statement : Prop :=
  ∀ (A : Type) (avoid : list variable) (source : Typing_env.t)
    (uses : list (A * Typing_env.t)),
    typing_env_fits source ->
    (∀ x : variable, knows source x -> among x avoid = true) ->
    (∀ (id : A) (use : Typing_env.t),
       (id, use) ∈ uses -> made_from source use) ->
    let inputs :=
      {| source := source;
         cut_after := Typing_env.current_scope source;
         uses := uses |}
    in
    join_inputs_well_formed typing_env_invariant avoid inputs
    ∧ uses_kinded inputs
    ∧ uses_agree_with_source_on_kinds inputs
    ∧ uses_fit_otherwise inputs
    ∧ uses_know_the_source inputs
    ∧ terms_in_scope_at_uses inputs
    ∧ ∀ (id : A) (use : Typing_env.t),
        (id, use) ∈ uses ->
        Typing_env.is_bottom use = Typing_env.is_bottom source.

(* ======================================================================== *)
(* The examples                                                             *)
(* ======================================================================== *)

(* The uses with equations of the examples of
   FlambdaJoinInTermsSpec.v. *)
Definition arms_uses : list (option Typing_env.t) :=
  [Arms.use true 0 (Var Arms.y1) (Var Arms.z1);
   Arms.use true 1 (Const (Tagged_immediate 0)) (Var Arms.z1);
   Arms.use true 1 (Var Arms.y2) (Var Arms.z2);
   Arms.use true 2 (Const (Tagged_immediate 0))
     (Const (Tagged_immediate 0))].

(* A meet may be made in their source, and each is made from it. *)
Definition arms_made_from_source_statement : Prop :=
  typing_env_fits Arms.source_env
  ∧ ∀ use : option Typing_env.t,
      use ∈ arms_uses ->
      ∃ tenv : Typing_env.t,
        use = Some tenv ∧ made_from Arms.source_env tenv.
