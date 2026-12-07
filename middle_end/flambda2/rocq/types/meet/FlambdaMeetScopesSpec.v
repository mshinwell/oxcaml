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


(* The meet of two disjunctions uses a separate scope for each alternative.

   This file is to be reviewed: the statements, which are about
   [meet_disjunction] of FlambdaMeet.v and the functions that it is
   made of. The proofs are in FlambdaMeetScopesProofs.v, which needs no
   review.

   [meet_disjunction] meets the two sides of a variant (an immediate or
   a block) or of a value that may be null (not null, or null). Each
   input has a part for each side and, for a variant, may have an
   extension for each side: equations that hold where the value is of
   that side. The function enters a scope ([Meet_env.enter_scope]) and,
   for each side, adds the extensions of the two inputs and meets the two
   parts. If one side is bottom, the level of the scope of the other is
   cut ([Typing_env.cut]) and added to the environment of the meet. If
   neither is, the two environments are joined, and the equations of the
   two levels become the extensions of the answer.

   Each side has its own predicates for fitting an environment and for
   satisfaction. They must have [part_stable], and each fit predicate
   must have [fits_by_kinds]. Under these conditions and those below,
   [meet_disjunction_ok_statement] gives [part_meet_ok] for the whole
   meet if both side meets have it (FlambdaMeetStepsSpec.v).
   The sides must exclude each other, and their bottom parts must fit
   every environment. The join must have its contract and the meet of
   expanded types must have [meet_expanded_head_keeps] and
   [meet_expanded_head_sound]. Unlike [compiler_choices], the choices
   must set [define_again] to false. The README.md of
   middle_end/flambda2/rocq/ explains the term contract. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaContainerTypesSpec
  FlambdaSemanticsSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaTypeWellFormedSpec FlambdaBindingTime
  FlambdaEnvAliases FlambdaEnvAliasesSpec FlambdaTypingEnv
  FlambdaTypingEnvSpec FlambdaTypingEnvInvariantSpec
  FlambdaTypingEnvKindedSpec FlambdaMeetGrammar FlambdaExpandHead
  FlambdaMeetEnv FlambdaMeet FlambdaMeetSpec FlambdaMeetStepsSpec
  FlambdaMeetEnvSpec.
Import ListNotations.

(* ======================================================================== *)
(* What it is to fit, by names and kinds                                    *)
(* ======================================================================== *)

(* The second environment knows every name that the first knows, and
   gives every simple the kinds that the first gives it. *)
Definition knows_at_kinds (tenv tenv' : Typing_env.t) : Prop :=
  (∀ n : name,
     Typing_env.mem None tenv n = true -> Typing_env.mem None tenv' n = true)
  ∧ (∀ (s : simple) (kind : flambda_kind),
       simple_of_kind tenv s kind -> simple_of_kind tenv' s kind).

(* If a part fits [tenv], it fits every [tenv'] such that
   [knows_at_kinds tenv tenv']. This lets the parts fit the result
   after the meet adds the variables of both levels to the join. *)
Definition fits_by_kinds {A : Type} (fits : Typing_env.t -> A -> Prop)
    : Prop :=
  ∀ (tenv tenv' : Typing_env.t) (a : A),
    knows_at_kinds tenv tenv' -> fits tenv a -> fits tenv' a.

(* ======================================================================== *)
(* A thing with two sides                                                   *)
(* ======================================================================== *)

(* An extension inside a type fits an environment: it is well formed,
   the environment knows its names, the types of its equations fit,
   and each name is of the kind of the type of its equation. *)
Definition extension_fits (tenv : Typing_env.t) (extension : env_extension)
    : Prop :=
  env_extension_well_formed extension = true
  ∧ env_extension_fits tenv extension
  ∧ env_extension_kinded tenv extension.

(* The extensions that a thing with two sides has for its first side
   and for its second, if it has extensions. *)
Definition extension_when_a (extensions : variant_extensions)
    : option env_extension :=
  match extensions with
  | No_extensions => None
  | Ext when_a _ => Some when_a
  end.

Definition extension_when_b (extensions : variant_extensions)
    : option env_extension :=
  match extensions with
  | No_extensions => None
  | Ext _ when_b => Some when_b
  end.

Definition optional_extension_fits (tenv : Typing_env.t)
    (extension : option env_extension) : Prop :=
  match extension with
  | None => True
  | Some extension => extension_fits tenv extension
  end.

Definition optional_extension_satisfied (statics : static_env)
    (valuation : env) (extension : option env_extension) : Prop :=
  match extension with
  | None => True
  | Some extension => env_extension_satisfied statics valuation extension
  end.

Section Disjunction.

Context {A B : Type}.

Variable fits_a : Typing_env.t -> A -> Prop.
Variable satisfied_a : static_env -> env -> A -> Prop.
Variable fits_b : Typing_env.t -> B -> Prop.
Variable satisfied_b : static_env -> env -> B -> Prop.

(* A thing with two sides fits an environment: its two parts do, and
   so do its extensions. *)
Definition disjunction_fits (tenv : Typing_env.t)
    (x : A * B * variant_extensions) : Prop :=
  let '(a, b, extensions) := x in
  fits_a tenv a
  ∧ fits_b tenv b
  ∧ optional_extension_fits tenv (extension_when_a extensions)
  ∧ optional_extension_fits tenv (extension_when_b extensions).

(* A thing with two sides is true under a valuation when one of its
   parts is, with the extension for that side if there is one. The
   meaning of a variant (FlambdaTypeMeaningSpec.v) has this form. *)
Definition disjunction_satisfied (statics : static_env) (valuation : env)
    (x : A * B * variant_extensions) : Prop :=
  let '(a, b, extensions) := x in
  (satisfied_a statics valuation a
   ∧ optional_extension_satisfied statics valuation
       (extension_when_a extensions))
  ∨ (satisfied_b statics valuation b
     ∧ optional_extension_satisfied statics valuation
         (extension_when_b extensions)).

End Disjunction.

(* [meet_disjunction] on two things with two sides, each a triple of
   its two parts and its extensions. *)
Definition meet_disjunction_of {A B : Type} (join : join_scoped_envs)
    (choices : meet_choices) (mh : meet_expanded_head)
    (meet_a : Meet_env.t -> A -> A -> option (Meet_result.t A))
    (meet_b : Meet_env.t -> B -> B -> option (Meet_result.t B))
    (bottom_a : unit -> A) (bottom_b : unit -> B) (menv : Meet_env.t)
    (x1 x2 : A * B * variant_extensions)
    : option (Meet_result.t (A * B * variant_extensions)) :=
  let '(a1, b1, extensions1) := x1 in
  let '(a2, b2, extensions2) := x2 in
  meet_disjunction join choices mh meet_a meet_b bottom_a bottom_b menv a1 b1
    extensions1 a2 b2 extensions2.

(* The meet of two things with two sides has [part_meet_ok] if the
   meets of the two sides have it. *)
Definition meet_disjunction_right : Prop :=
  ∀ (A B : Type)
    (fits_a : Typing_env.t -> A -> Prop)
    (satisfied_a : static_env -> env -> A -> Prop)
    (fits_b : Typing_env.t -> B -> Prop)
    (satisfied_b : static_env -> env -> B -> Prop)
    (join : join_scoped_envs) (choices : meet_choices)
    (mh : meet_expanded_head)
    (meet_a : Meet_env.t -> A -> A -> option (Meet_result.t A))
    (meet_b : Meet_env.t -> B -> B -> option (Meet_result.t B))
    (bottom_a : unit -> A) (bottom_b : unit -> B),
    join_scoped_envs_sound join ->
    define_again choices = false ->
    meet_expanded_head_keeps mh ->
    meet_expanded_head_sound mh ->
    part_stable fits_a satisfied_a ->
    part_stable fits_b satisfied_b ->
    fits_by_kinds fits_a ->
    fits_by_kinds fits_b ->
    part_meet_ok fits_a satisfied_a meet_a ->
    part_meet_ok fits_b satisfied_b meet_b ->
    (* The two sides exclude each other. Otherwise a value of one side by
       the first input and of the other by the second may satisfy neither
       of the two meets. *)
    (∀ (statics : static_env) (valuation : env) (a : A) (b : B),
       satisfied_a statics valuation a ->
       satisfied_b statics valuation b ->
       False) ->
    (∀ tenv : Typing_env.t, fits_a tenv (bottom_a tt)) ->
    (∀ tenv : Typing_env.t, fits_b tenv (bottom_b tt)) ->
    part_meet_ok (disjunction_fits fits_a fits_b)
      (disjunction_satisfied satisfied_a satisfied_b)
      (meet_disjunction_of join choices mh meet_a meet_b bottom_a bottom_b).

Definition meet_disjunction_ok_statement : Prop := meet_disjunction_right.
