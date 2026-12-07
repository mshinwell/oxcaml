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


(* The arms of a [Switch], each rewritten under what its arm knows.

   This file is to be reviewed: the two definitions and the
   statements. [simplify_expr] (FlambdaSimplifyPassSpec.v) calls
   [simplify_switch], which leaves the arms unchanged when it returns a
   [Switch], and not the functions here.

   For each arm, Simplify (middle_end/flambda2/simplify/
   simplify_switch_expr.ml, [simplify_arm]) makes an environment in
   which the scrutinee is the number of the arm, and replaces the
   arguments of the arm's [Apply_cont] by their canonical elements
   there: [switch x with 0 -> k x | 1 -> k' x] becomes
   [switch x with 0 -> k 0 | 1 -> k' 1]. It makes that environment by
   a meet and drops an arm where the meet is bottom, as
   FlambdaSimplifySwitchArmsSpec.v models. Here [arm_env]
   (FlambdaSimplifyPassSpec.v) uses no meet: if the canonical element
   of the scrutinee is a variable of naked immediate kind that may
   occur in terms, it tries to make it an alias of the number of the
   arm. The rewrite keeps every arm of a [Switch] that remains. The
   result of [simplify_switch_and_arms] refines the [Switch] in every
   state that satisfies the typing environment
   ([env_satisfies_strictly]). The README.md of
   middle_end/flambda2/rocq/ explains the terms equivalent and refines.

   [switch_arms_refined_under_statement] is
   [switch_arms_refined_statement] (FlambdaSimplifySwitchArmsSpec.v)
   with the condition that the static environment is valid taken out
   of both the premise on each arm and the conclusion. Both functions
   commute with renaming, and two examples show what
   [simplify_switch_and_arms] computes. The proofs are in
   FlambdaSimplifyArmsProofs.v. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec FlambdaValueSpec FlambdaPrimitive
  FlambdaPrimitiveSpec
  FlambdaSemanticsSpec FlambdaNominalSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaTypingEnv FlambdaTypingEnvSpec
  FlambdaTypingEnvExamplesSpec FlambdaTypingEnvRefinementSpec
  FlambdaEnvRenameSpec FlambdaSimplifyPrimitivesSpec FlambdaSimplifyPassSpec.
From OxCamlFlambda2 Require Import FlambdaPrimitiveLawsSpec.
Import ListNotations.

Local Open Scope Z_scope.

(* ======================================================================== *)
(* The function                                                             *)
(* ======================================================================== *)

(* If every argument of the arm's [Apply_cont] has a canonical element in
   the environment of the arm, replace each by it. Otherwise keep the arm
   unchanged. *)
Definition simplify_arm_args (tenv : Typing_env.t) (scrutinee : simple)
    (arm : Z * apply_cont) : Z * apply_cont :=
  (fst arm, simplify_apply_cont (arm_env tenv scrutinee (fst arm)) (snd arm)).

(* If [simplify_switch] returns a [Switch], rewrite each of its arms by
   [simplify_arm_args]. Otherwise keep the result. *)
Definition simplify_switch_and_arms (tenv : Typing_env.t) (scrutinee : simple)
    (arms : list (Z * apply_cont)) : expr :=
  match simplify_switch tenv scrutinee arms with
  | Switch scrutinee' arms' =>
    Switch scrutinee' (map (simplify_arm_args tenv scrutinee') arms')
  | (Let _ _ _ _ | Let_set_of_closures _ _ _ _ | Let_static _ _
    | Let_cont_non_recursive _ _ _ | Let_cont_recursive _ _ | Apply _
    | Apply_cont _ | Invalid) as e =>
    e
  end.

(* ======================================================================== *)
(* The statements                                                           *)
(* ======================================================================== *)

(* An arm rewritten is equivalent to the arm in every state that
   satisfies [tenv] and in which the scrutinee is the number of the arm. *)
Definition simplify_arm_args_equivalent_statement : Prop :=
  ∀ (tenv : Typing_env.t) (scrutinee : simple) (arm : Z * apply_cont)
    (vars : env) (conts : cont_env) (statics : static_env) (hp : heap)
      (rd : read_record),
    env_satisfies_strictly tenv statics vars ->
    eval_simple vars scrutinee
    = Some (Value_const (Naked_immediate (fst arm))) ->
    equivalent (State (Apply_cont (snd arm)) vars conts statics hp rd)
      (State (Apply_cont (snd (simplify_arm_args tenv scrutinee arm))) vars
         conts statics hp rd).

(* [ac'] refines [ac] in every state that satisfies [tenv] and in which
   the scrutinee is [i]. *)
Definition arm_refines_where_taken_under (tenv : Typing_env.t)
    (scrutinee : simple) (i : Z) (ac ac' : apply_cont) : Prop :=
  ∀ (vars : env) (conts : cont_env) (statics : static_env) (hp : heap)
    (rd : read_record),
    env_satisfies_strictly tenv statics vars ->
    eval_simple vars scrutinee = Some (Value_const (Naked_immediate i)) ->
    refines (State (Apply_cont ac) vars conts statics hp rd)
      (State (Apply_cont ac') vars conts statics hp rd).

(* The arms of a [Switch] may each be replaced by an arm for the same
   number that refines it where it is taken. *)
Definition switch_arms_refined_under_statement : Prop :=
  ∀ (tenv : Typing_env.t) (scrutinee : simple)
    (arms arms' : list (Z * apply_cont)),
    Forall2
      (fun arm arm' =>
         fst arm' = fst arm
         ∧ arm_refines_where_taken_under tenv scrutinee (fst arm) (snd arm)
             (snd arm'))
      arms arms' ->
    expr_refines_under tenv (Switch scrutinee arms) (Switch scrutinee arms').

(* What the function answers refines the [Switch], in every state
   that satisfies the environment. *)
Definition simplify_switch_and_arms_refines_statement : Prop :=
  ∀ (tenv : Typing_env.t) (scrutinee : simple) (arms : list (Z * apply_cont)),
    expr_refines_under tenv (Switch scrutinee arms)
      (simplify_switch_and_arms tenv scrutinee arms).

(* [simplify_arm_args] commutes with renaming. The number of an arm holds
   no name. *)
Definition simplify_arm_args_equivariant_statement : Prop :=
  ∀ (r : renaming) (tenv : Typing_env.t) (scrutinee : simple)
    (arm : Z * apply_cont),
    simplify_arm_args (rename_typing_env r tenv) (rename_simple r scrutinee)
      (fst arm, rename_apply_cont r (snd arm))
    = (fst (simplify_arm_args tenv scrutinee arm),
       rename_apply_cont r (snd (simplify_arm_args tenv scrutinee arm))).

(* [simplify_switch_and_arms] commutes with renaming: the arms are
   renamed as [rename_expr] renames those of a [Switch]. *)
Definition simplify_switch_and_arms_equivariant_statement : Prop :=
  ∀ (r : renaming) (tenv : Typing_env.t) (scrutinee : simple)
    (arms : list (Z * apply_cont)),
    simplify_switch_and_arms (rename_typing_env r tenv)
      (rename_simple r scrutinee)
      (map (fun arm => (fst arm, rename_apply_cont r (snd arm))) arms)
    = rename_expr r (simplify_switch_and_arms tenv scrutinee arms).

(* ======================================================================== *)
(* Examples                                                                 *)
(* ======================================================================== *)

(* [switch x | 0 -> k (x, 10) | 1 -> k (x, 20)], where nothing is known
   of the naked immediate [x], which is bound to [Opaque_identity] of a
   constant: the arms become [k (0, 10)] and [k (1, 20)]. *)
Definition example_scrutinee_under_arms_statement : Prop :=
  ∀ k : continuation,
    match
      let_env Typing_env.create example_x naked_immediate_kind
        (example_opaque naked_immediate_kind (Naked_immediate 0))
    with
    | Some tenv =>
      Some
        (simplify_switch_and_arms tenv (Var example_x)
           [(0,
             Apply_cont_expr k [Var example_x; Const (Tagged_immediate 10)]
               None);
            (1,
             Apply_cont_expr k [Var example_x; Const (Tagged_immediate 20)]
               None)])
    | None => None
    end
    = Some
        (Switch (Var example_x)
           [(0,
             Apply_cont_expr k
               [Const (Naked_immediate 0); Const (Tagged_immediate 10)] None);
            (1,
             Apply_cont_expr k
               [Const (Naked_immediate 1); Const (Tagged_immediate 20)] None)]).

(* [let y = opaque 1 in let x = Untag_immediate y in
   switch x | 0 -> k y | 1 -> k y]: the arms keep [y], of which [x] is the
   untagging, as Simplify does: the canonical element of [y] is [y]. *)
Definition example_tagging_under_arms_statement : Prop :=
  ∀ k : continuation,
    match
      let_env Typing_env.create example_y Value
        (example_opaque Value (Tagged_immediate 1))
    with
    | Some tenv_y =>
      match
        let_env tenv_y example_x naked_immediate_kind
          (Prim (Unary Untag_immediate) [Var example_y])
      with
      | Some tenv =>
        Some
          (simplify_switch_and_arms tenv (Var example_x)
             [(0, Apply_cont_expr k [Var example_y] None);
              (1, Apply_cont_expr k [Var example_y] None)])
      | None => None
      end
    | None => None
    end
    = Some
        (Switch (Var example_x)
           [(0, Apply_cont_expr k [Var example_y] None);
            (1, Apply_cont_expr k [Var example_y] None)]).
