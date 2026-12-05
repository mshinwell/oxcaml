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
   each argument with the type that [unknown_with_subkind] makes for
   the matching part of the arity of the continuation
   (simplify/env/continuation_uses_env.ml, [add_continuation_use]).
   Where the meet answers a type and an environment, Simplify records
   that type for the argument and goes on to the next argument in
   that environment. Where the meet answers [Bottom], it keeps the
   type and the environment that it had.

   This file describes, for the model's text of the n-way meet, a
   meet that answers a type and an environment, where the first type
   is an alias and the second is [unknown_with_subkind k].

   What the statements are of.
   - The meet is [compiler_meet] (FlambdaMeetSpec.v): the model's text
     of the n-way meet with the choices of the compiler. The compiler
     has a second meet, of which the model has no text.
   - The second type is the model's [unknown_with_subkind] at a kind
     [k] (FlambdaTypeGrammar.v). At the kind [Value] it is a head that
     allows null and asks nothing of a value that is not null; it has
     the values of [unknown Value] and is another type. At every other
     kind it is [unknown k]. The compiler's function takes a subkind
     too, which can exclude values of the kind. The model's function
     takes the kind only.
   - The meet takes its join as a parameter. The statements are for a
     join that has [join_of_nothing] (FlambdaMeetDepthSpec.v). Let E
     be the typing environment of the environment of the meet. Such a
     join is given E, the current scope of E, and one copy or more of
     E one scope further on with nothing added. It answers one
     environment of the meet, the same whatever meet of expanded types
     it is given, and that answer has the typing environment E. This
     is another property than the contract of a sound join
     ([join_scoped_envs_sound], FlambdaMeetSpec.v), which the
     statements do not use. The join of the model
     ([model_join_scoped_envs], FlambdaJoinMeet.v) has
     [join_of_nothing] where its fuel for the join of environments is
     not zero ([model_join_of_nothing_statement],
     FlambdaMeetDepthSpec.v).
   - Each statement has the premise that the meet answers
     [Some (Or_bottom.Ok (ty, tenv'))]. No statement says that the
     meet answers so.
   - No statement has a premise that the inputs are well formed.

   What is stated.
   - [subkind_meet_of_alias_answer_statement]: the type answered is
     the alias, and the environment given is not bottom. The
     environment answered is the environment given, or it is
     [Typing_env.replace_equation] of the environment given, of one
     name and of [unknown_with_subkind k]. In the second case the name
     is what the lookup of the canonical element of the alias answers,
     at the least name mode [In_types]; and the lookup of that name at
     the kind [k] answers a type that is not an alias and whose
     description is [Unknown].
   - [subkind_meet_gives_back_statement]: in that second case
     [expand_head] (FlambdaExpandHead.v) answers, for the alias, an
     expanded type whose description is [Unknown]. So where the alias
     never expands to [Unknown] ([head_not_unknown]), the type and the
     environment answered are the alias and the environment given.
   - [subkind_meet_gives_back_at_the_model_join_statement]: the second
     statement at the join of the model with the choices of the
     compiler for the join, at every depth of the join and every fuel
     of the meet, where the fuel of the join for the join of
     environments is not zero.
   The proofs are in FlambdaMeetAliasUnknownProofs.v. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaMapSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaBindingTime FlambdaTypingEnv FlambdaMeetGrammar FlambdaExpandHead
  FlambdaJoinEnv FlambdaMeetSpec FlambdaMeetDepthSpec FlambdaJoinMeet.
Import ListNotations.

(* ======================================================================== *)
(* What the meet answers                                                    *)
(* ======================================================================== *)

(* The join has [join_of_nothing] and [t1] is an alias. The meet of
   [t1] with [unknown_with_subkind k] answers the type [ty] and the
   environment [tenv']. Then [ty] is [t1], the environment given is
   not bottom, and [tenv'] is the environment given or this one.
   [Typing_env.get_alias_then_canonical_simple_exn], asked for the
   canonical element of [t1] at the least name mode [In_types],
   answers a name [n]. [Typing_env.find], asked for [n] at the kind
   [k], answers a type that is not an alias and whose description is
   [Unknown]. And [tenv'] is
   [Typing_env.replace_equation tenv n (unknown_with_subkind k)]. *)
Definition subkind_meet_of_alias_answer_statement : Prop :=
  ∀ (join : join_scoped_envs) (fuel : nat) (k : flambda_kind)
    (tenv : Typing_env.t) (t1 : flambda_type) (c : simple)
    (ty : flambda_type) (tenv' : Typing_env.t),
    join_of_nothing join ->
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

(* The type [t1] never expands to [Unknown] in [tenv]: where
   [expand_head] answers an expanded type, its description is not
   [Unknown]. This holds where [expand_head] has no answer, and where
   the description is [Bottom] or [Ok] of a head, even a head of
   which a part is unknown. So it does not say that [expand_head]
   answers, or that the type has a value. *)
Definition head_not_unknown (tenv : Typing_env.t) (t1 : flambda_type)
    : Prop :=
  ∀ e : Expanded_type.t,
    expand_head tenv t1 = Some e -> Expanded_type.descr e <> Unknown.

(* The join has [join_of_nothing], [t1] is an alias, and [t1] never
   expands to [Unknown] in the environment given. Where the meet of
   [t1] with [unknown_with_subkind k] answers a type and an
   environment, they are [t1] and the environment given. *)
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

(* The statement above at the join of the model with the choices of
   the compiler for the join. It is for every depth of the join and
   every fuel of the meet, and for a fuel of the join whose part for
   the join of environments is not zero: the join of the model then
   has [join_of_nothing]. *)
Definition subkind_meet_gives_back_at_the_model_join_statement : Prop :=
  ∀ (join_depth : nat) (join_fuel : fuels) (fuel : nat) (k : flambda_kind)
    (tenv : Typing_env.t) (t1 : flambda_type) (c : simple)
    (ty : flambda_type) (tenv' : Typing_env.t),
    fuel_of_env join_fuel <> 0%nat ->
    get_alias_opt t1 = Some c ->
    head_not_unknown tenv t1 ->
    compiler_meet
      (model_join_scoped_envs Join_env.compiler_choices join_depth join_fuel)
      fuel tenv t1 (unknown_with_subkind k)
    = Some (Or_bottom.Ok (ty, tenv')) ->
    ty = t1 ∧ tenv' = tenv.
