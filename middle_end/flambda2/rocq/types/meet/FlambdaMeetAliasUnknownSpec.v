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



(* The meet of an alias with [unknown_with_subkind] of a kind.

   When Simplify records a use of a continuation, it meets the type of
   each argument with [unknown_with_subkind] of the matching kind of the
   arity ([add_continuation_use], simplify/env/continuation_uses_env.ml).

   The statements describe a type and an environment answered by
   [compiler_meet] (FlambdaMeetSpec.v), the transcribed n-way meet with the
   compiler's choices, for an alias and [unknown_with_subkind k]. The
   compiler's other meet, types/meet_and_join.ml, is not transcribed. The
   model's [unknown_with_subkind] (FlambdaTypeGrammar.v) takes a kind only:
   it is the compiler's function at the subkind that excludes no value.

   - [subkind_meet_of_alias_answer_statement]: where the aliases of the
     environment given are consistent, the type is the alias, and the
     environment is the one given or that one with a new equation for the
     canonical name of the alias.
   - [subkind_meet_gives_back_statement]: where the alias never expands to
     [Unknown], they are the alias and the environment given.
   - [subkind_meet_gives_back_at_the_model_join_statement]: the same at the
     join of the model, at a fuel for environments that is not zero.
   The first two assume that the join has [join_of_nothing]
   (FlambdaMeetDepthSpec.v): given copies of the typing environment of the
   meet one scope further on, it answers one with that typing environment.
   The README.md of middle_end/flambda2/rocq/ explains the transcribed meet
   and fuel. The proofs are in FlambdaMeetAliasUnknownProofs.v. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaBindingTime FlambdaEnvAliases FlambdaEnvAliasesSpec FlambdaTypingEnv
  FlambdaMeetGrammar FlambdaExpandHead FlambdaJoinEnv FlambdaMeetSpec
  FlambdaMeetDepthSpec FlambdaJoinMeet.
Import ListNotations.

(* ======================================================================== *)
(* What the meet answers                                                    *)
(* ======================================================================== *)

(* [ty] is the alias [t1] and [tenv] is not bottom. [tenv'] is [tenv], or
   [tenv] with the equation [unknown_with_subkind k] for the canonical name
   [n] of [t1], where [tenv] gives [n] a type described as [Unknown]. The
   aliases of [tenv] are assumed consistent ([aliases_consistent],
   FlambdaEnvAliasesSpec.v), so that [n] is canonical: the meet adds the
   equation to the canonical element that [n] has after the meet of the
   heads ([Meet_env.record_result], FlambdaMeetEnv.v). No statement of this
   folder gives that the meet answers a type and an environment here. *)
Definition subkind_meet_of_alias_answer_statement : Prop :=
  ∀ (join : join_scoped_envs) (fuel : nat) (k : flambda_kind)
    (tenv : Typing_env.t) (t1 : flambda_type) (c : simple)
    (ty : flambda_type) (tenv' : Typing_env.t),
    join_of_nothing join ->
    aliases_consistent (Typing_env.aliases tenv) ->
    get_alias_opt t1 = Some c ->
    compiler_meet join fuel tenv t1 (unknown_with_subkind k)
    = Some (Or_bottom.Ok (ty, tenv')) ->
    ty = t1
    ∧ Typing_env.is_bottom tenv = false
    ∧ (tenv' = tenv
       ∨ ∃ (n : name) (existing : flambda_type) (e : Expanded_type.t),
           Typing_env.get_alias_then_canonical_simple_exn tenv
             (Some Name_mode.in_types) None t1
           = Some (Some (simple_of_name n))
           ∧ Typing_env.find tenv n (Some k) = Some existing
           ∧ Expanded_type.of_non_alias_type existing = Some e
           ∧ Expanded_type.descr e = Unknown
           ∧ tenv'
             = Typing_env.replace_equation tenv n (unknown_with_subkind k)).

(* ======================================================================== *)
(* Where the alias never expands to the unknown type                        *)
(* ======================================================================== *)

(* [t1] never expands to [Unknown] in [tenv]: no expanded type that
   [expand_head] answers for it has the description [Unknown]. A head
   with unknown parts is not [Unknown]. *)
Definition head_not_unknown (tenv : Typing_env.t) (t1 : flambda_type)
    : Prop :=
  ∀ e : Expanded_type.t,
    expand_head tenv t1 = Some e -> Expanded_type.descr e <> Unknown.

(* If the alias [t1] never expands to [Unknown], a type and an environment
   that the meet answers are [t1] and the environment given. *)
Definition subkind_meet_gives_back_statement : Prop :=
  ∀ (join : join_scoped_envs) (fuel : nat) (k : flambda_kind)
    (tenv : Typing_env.t) (t1 : flambda_type) (c : simple)
    (ty : flambda_type) (tenv' : Typing_env.t),
    join_of_nothing join ->
    get_alias_opt t1 = Some c ->
    head_not_unknown tenv t1 ->
    compiler_meet join fuel tenv t1 (unknown_with_subkind k)
    = Some (Or_bottom.Ok (ty, tenv')) ->
    ty = t1 ∧ tenv' = tenv.

(* [subkind_meet_gives_back_statement] at the join of the model with the
   compiler's choices for the join. Its fuel for environments is not
   zero, so that it has [join_of_nothing]. *)
Definition subkind_meet_gives_back_at_the_model_join_statement : Prop :=
  ∀ (join_depth : nat) (join_fuel : fuels) (fuel : nat) (k : flambda_kind)
    (tenv : Typing_env.t) (t1 : flambda_type) (c : simple)
    (ty : flambda_type) (tenv' : Typing_env.t),
    (* CR-someday mshinwell: The fuel premise leaves out the join of the
       model at zero fuel for the join of environments. *)
    fuel_of_env join_fuel <> 0%nat ->
    get_alias_opt t1 = Some c ->
    head_not_unknown tenv t1 ->
    compiler_meet
      (model_join_scoped_envs Join_env.compiler_choices join_depth join_fuel)
      fuel tenv t1 (unknown_with_subkind k)
    = Some (Or_bottom.Ok (ty, tenv')) ->
    ty = t1 ∧ tenv' = tenv.
