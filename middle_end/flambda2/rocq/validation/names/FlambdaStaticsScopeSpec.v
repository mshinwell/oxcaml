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


(* The static and parameter rewrites of the validation keep scope.

   This file is to be reviewed: the statements.

   The README.md of middle_end/flambda2/rocq/ explains the terms keeps
   scope, closed code, the validation, the term before and a round.

   The check of the validation (FlambdaValidateSpec.validate_unit)
   applies rewrites to the term before besides those of its rounds: it
   removes static bindings, lifts, uses what the unit binds its symbols
   to and what is known of the static closures in sight, removes value
   slots and moves the bindings of code up. It also applies
   FlambdaStaticsOrderSpec.order_statics_as, with the tidied term after
   as the pattern. The file states that each of these keeps scope, and that so
   do the rewrites of the parameters of continuations that the check
   applies. A statement that the check answers the same on renamed terms
   needs this once a round makes names (the last section of
   FlambdaValidatorEquivarianceSpec.v).

   Each statement assumes that the code of the term is closed, which
   [keeps_scope] asks. The statement of [read_slots] also assumes
   [closed_slots] of the slots that it is given.

   Nothing is trusted here. The proofs are in
   FlambdaStaticsScopeProofs.v, which needs no review. *)

From Stdlib Require Import ZArith List.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaContainerTypesSpec
  FlambdaSemanticsSpec FlambdaBindersSpec FlambdaUnusedStaticsSpec
  FlambdaStaticsOrderSpec FlambdaMyClosureSpec FlambdaLiftSpec
  FlambdaLiftFromCodeSpec FlambdaLiftFromArmsSpec FlambdaLiftAroundSpec
  FlambdaUnusedSlotsSpec
  FlambdaKnownSymbolsSpec FlambdaKnownClosuresSpec FlambdaFloatCodeSpec
  FlambdaGroupsUpSpec FlambdaKnownSlotsSpec FlambdaStubCallsSpec
  FlambdaUnaliasParamsSpec FlambdaWrapReturnsSpec FlambdaUntagParamsSpec
  FlambdaGiveScrutineeSpec FlambdaArmNumbersSpec FlambdaShadowParamsSpec
  FlambdaTwinParamsSpec FlambdaValidateSpec
  FlambdaValidatorEquivarianceSpec.
From OxCamlFlambda2 Require FlambdaBindConstParamsSpec.
From OxCamlFlambda2 Require Import FlambdaUnaliasRecParamsSpec.
From OxCamlFlambda2 Require Import FlambdaLiftObservedSpec.
Import ListNotations.

(* ======================================================================== *)
(* The removal of static bindings                                           *)
(* ======================================================================== *)

(* [erase_expr] removes the bindings of the names given, in code and in
   handlers as well. *)
Definition erase_expr_keeps_scope_statement : Prop :=
  ∀ D : dropped, keeps_scope (erase_expr D).

(* [without_statics] is [drop_statics], which answers the term of
   [erase_expr] where the term refers to none of the names, then the
   rewrites [drop_deleted_code] and [merge_statics]; or the term as it is. *)
Definition without_statics_keeps_scope_statement : Prop :=
  ∀ unused : dropped, keeps_scope (without_statics unused).

(* ======================================================================== *)
(* The order of static bindings                                             *)
(* ======================================================================== *)

(* [order_statics_as] puts first, in a group of static bindings, the
   bindings of the names that the group at the same place in [pattern]
   binds, in the order of [pattern]. *)
Definition order_statics_as_keeps_scope_statement : Prop :=
  ∀ pattern : expr, keeps_scope (order_statics_as pattern).

(* ======================================================================== *)
(* The lifting                                                              *)
(* ======================================================================== *)

(* [lift_expr] makes of each [Let] at the paths given that [lift_named]
   can lift a static binding of what the [Let] made and a [Let] of the
   symbol. *)
Definition lift_expr_keeps_scope_statement : Prop :=
  ∀ (lets : list (path * lift_to)) (at_path : path),
    keeps_scope (lift_expr lets at_path).

(* At the selected paths, [lift_from_code] replaces liftable defining
   expressions that mention no variable with symbols. For paths selected
   by [K] in code bodies, it collects the bindings beside the code. *)
Definition lift_from_code_keeps_scope_statement : Prop :=
  ∀ (K : lets_in_code) (lets : list (path * lift_to)) (at_path : path),
    keeps_scope (lift_from_code K lets at_path).

(* Outside code, [lift_to_head] replaces selected liftable expressions
   that mention no variable with symbols and binds those symbols around
   the unit. *)
Definition lift_to_head_keeps_scope_statement : Prop :=
  ∀ lets : list (path * lift_to), keeps_scope (lift_to_head lets).

(* [lift_around] puts a symbol in the place of a defining expression,
   and a group of static bindings before a [Let_cont]. A group may mention
   variables, so the rewrite is made only where [around_ok] passes, which
   asks that a group put mentions only variables of that [Let_cont]. *)
Definition lift_around_keeps_scope_statement : Prop :=
  ∀ (lets : list (path * lift_to))
    (groups : list (path * list static_binding)) (at_path : path),
    keeps_scope
      (fun e =>
         if around_ok lets groups [] at_path e
         then lift_around lets groups at_path e
         else e).

(* [bind_my_closures] binds, in each code given, the variable that the
   code has for its closure to the symbol given with it, where the code
   marks that variable as used and does not have it as a parameter. *)
Definition bind_my_closures_keeps_scope_statement : Prop :=
  ∀ known : list (code_id * symbol), keeps_scope (bind_my_closures known).

(* [with_lifting] is the lifting as the check applies it: the liftings
   above, each where its conditions hold, then the tables and the copies
   of code given. *)
Definition with_lifting_keeps_scope_statement : Prop :=
  ∀ L : lifting, keeps_scope (with_lifting L).

(* [with_lifting_observed] is [with_lifting] without the test of the
   exits and that of the heap. *)
Definition with_lifting_observed_keeps_scope_statement : Prop :=
  ∀ L : lifting, keeps_scope (with_lifting_observed L).

(* ======================================================================== *)
(* What the unit binds its symbols to                                       *)
(* ======================================================================== *)

(* [fold_known] puts a constant or a symbol in the place of a defining
   expression, and makes an indirect call a direct call of the same callee
   with the same arguments. *)
Definition fold_known_keeps_scope_statement : Prop :=
  ∀ statics sets : static_env, keeps_scope (fold_known statics sets).

(* [with_known] is [fold_known], or the term as it is. *)
Definition with_known_keeps_scope_statement : Prop := keeps_scope with_known.

(* ======================================================================== *)
(* The value slots that the unit gives one symbol or constant               *)
(* ======================================================================== *)

(* [read_slots] puts a symbol or a constant in the place of the
   projection of a value slot. The statement assumes [closed_slots]: every
   slot listed holds a symbol or a constant. *)
Definition read_slots_keeps_scope_statement : Prop :=
  ∀ (known : known_slots) (syms : list symbol),
    closed_slots known = true -> keeps_scope (read_slots known syms).

(* [read_known_slots] is [read_slots] where its checks pass, or the term
   as it is. *)
Definition read_known_slots_keeps_scope_statement : Prop :=
  keeps_scope read_known_slots.

(* [read_known_slots_anywhere] is [read_known_slots] with the symbols of
   [static_names] taken to be in scope. *)
Definition read_known_slots_anywhere_keeps_scope_statement : Prop :=
  keeps_scope read_known_slots_anywhere.

(* ======================================================================== *)
(* The direct calls of the code of a stub                                   *)
(* ======================================================================== *)

(* [demote_stub_calls] makes, in the code of the stubs of a unit, a
   direct call an indirect call of the same callee with the same
   arguments. *)
Definition demote_stub_calls_keeps_scope_statement : Prop :=
  keeps_scope demote_stub_calls.

(* [demote_full_stub_calls] turns some direct calls in the code of stubs
   into calls of known arity, of the same callee with the same
   arguments. *)
Definition demote_full_stub_calls_keeps_scope_statement : Prop :=
  keeps_scope demote_full_stub_calls.

(* ======================================================================== *)
(* The removal of value slots                                               *)
(* ======================================================================== *)

(* [drop_slots] removes the value slots given from static sets of
   closures, and with them the variables they hold. *)
Definition drop_slots_keeps_scope_statement : Prop :=
  ∀ dropped : list value_slot, keeps_scope (drop_slots dropped).

(* [without_slots] is [drop_slots] followed by the removal of the [Let]s
   that nothing uses, in the term and in its code, or the term as it
   is. *)
Definition without_slots_keeps_scope_statement : Prop :=
  ∀ slots : list value_slot, keeps_scope (without_slots slots).

(* ======================================================================== *)
(* What is known of the static closures in sight                            *)
(* ======================================================================== *)

(* [use_known_closures] puts, for the projection of a value slot of a
   static closure in sight, what the slot holds, and makes a call of such
   a closure direct. *)
Definition use_known_closures_keeps_scope_statement : Prop :=
  keeps_scope use_known_closures.

(* ======================================================================== *)
(* The bindings of code moved up                                            *)
(* ======================================================================== *)

(* [float_code] moves the bindings of code out of [Let]s and
   continuations. *)
Definition float_code_keeps_scope_statement : Prop := keeps_scope float_code.

(* ======================================================================== *)
(* The groups moved above continuation bindings                             *)
(* ======================================================================== *)

(* [groups_up] moves a group of static bindings from the head of the
   body of a [Let_cont] to before it. *)
Definition groups_up_keeps_scope_statement : Prop := keeps_scope groups_up.

(* ======================================================================== *)
(* The static bindings that need nothing bound first                        *)
(* ======================================================================== *)

(* Where its conditions hold, [with_statics_first] applies [hoist_statics],
   which moves to the head of the unit the bindings of code and of symbols
   whose constant has a value in the empty environment, and tidies groups. *)
Definition with_statics_first_keeps_scope_statement : Prop :=
  ∀ Ls : list lifting, keeps_scope (with_statics_first Ls).

(* ======================================================================== *)
(* A parameter that every application gives one variable                    *)
(* ======================================================================== *)

(* [unalias_params] removes a parameter of a continuation that every
   application gives one variable, and has the handler begin with a [Let]
   of the parameter to that variable. *)
Definition unalias_params_keeps_scope_statement : Prop :=
  keeps_scope unalias_params.

(* ======================================================================== *)
(* A parameter that every application gives the number of its arm           *)
(* ======================================================================== *)

(* [give_scrutinees] puts the scrutinee of a [Switch] in the place of an
   argument of a continuation that is the number of the arm known there:
   in an arm, or in a handler that only arms of one number apply. *)
Definition give_scrutinees_keeps_scope_statement : Prop :=
  keeps_scope give_scrutinees.

(* ======================================================================== *)
(* The scrutinee is the number of the arm                                   *)
(* ======================================================================== *)

(* [numbers_in_arms] puts a constant in the place of a variable where it
   is read: in the arguments of continuations and of primitives, in a
   defining expression that is the variable, and in the scrutinee of a
   [Switch]. *)
Definition numbers_in_arms_keeps_scope_statement : Prop :=
  keeps_scope numbers_in_arms.

(* ======================================================================== *)
(* An unused parameter of a continuation that a call returns to             *)
(* ======================================================================== *)

(* [wrap_returns] removes a parameter that its handler does not use from
   a continuation that a call returns to. Each call that returns to it
   returns to a wrapper that applies it to the parameters that are left. *)
Definition wrap_returns_keeps_scope_statement : Prop :=
  keeps_scope wrap_returns.

(* ======================================================================== *)
(* Parameters that are only untagged or passed on                           *)
(* ======================================================================== *)

(* [untag_params] untags parameters of continuations that hold a tagged
   immediate and are only untagged or passed on. *)
Definition untag_params_keeps_scope_statement : Prop :=
  keeps_scope untag_params.

(* ======================================================================== *)
(* Parameters bound again at the head of their handlers, and their twins    *)
(* ======================================================================== *)

(* [shadow_params] binds again, at the head of the handler of a
   continuation, parameters of that handler to themselves. *)
Definition shadow_params_keeps_scope_statement : Prop :=
  keeps_scope shadow_params.

(* For a handler parameter [p] with a leading alias [Let x = p],
   [twin_params] can remove the [Let] and put [x] in the old position of
   [p]. It appends [p] as the twin and untags it. *)
Definition twin_params_keeps_scope_statement : Prop :=
  keeps_scope twin_params.

(* ======================================================================== *)
(* A parameter that every application gives one symbol or one constant      *)
(* ======================================================================== *)

(* [bind_const_params] removes a parameter of a continuation that every
   application gives one symbol or one constant, and has the handler begin
   with a [Let] of the parameter to it. *)
Definition bind_const_params_keeps_scope_statement : Prop :=
  keeps_scope FlambdaBindConstParamsSpec.bind_const_params.

(* ======================================================================== *)
(* A parameter of a loop that every turn passes on                          *)
(* ======================================================================== *)

Definition unalias_rec_params_keeps_scope_statement : Prop :=
  keeps_scope unalias_rec_params.
