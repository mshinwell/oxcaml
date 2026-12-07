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

(* Renamings act on states, and execution commutes with them.

   This file is to be reviewed: the action on what a state holds
   ([rename_cont_value] and the definitions after it), and the
   statements.

   [rename_expr] renames terms, code included, as the compiler does
   ([apply_renaming_static_const_or_code], [Code0.apply_renaming],
   [apply_renaming_function_params_and_body]). Here the action is extended to
   states. It leaves values, symbols, code ids and slots as they are.

   The action on states is a group action, of the permutations and not of the
   lists of swaps. A step, a run and a behaviour commute with it at every
   state, closed code or not, as do [fold_constants] and [inline_calls]. So
   renaming preserves equivalence and refinement, and a renaming that fixes
   the continuations through which a state exits gives an equivalent state.

   The compiler builds these permutations within one unit from
   [Renaming.empty] with [add_variable], [add_fresh_variable],
   [add_continuation], [add_fresh_continuation] and [compose];
   [Bound_pattern.renaming] fixes symbols and code ids at [Static]. A renaming
   with an import map ([Renaming.create_import_map]), which can drop unused
   slots in [Set_of_closures.apply_renaming], is not modelled. The model takes
   the renaming first and applies it at once; the compiler takes the term
   first and delays renamings at name abstractions. The terms agree up to
   fresh names in what [pattern_match] shows, not as trees.

   The README.md of middle_end/flambda2/rocq/ explains the terms used. Nothing
   is trusted here; the proofs are in FlambdaEquivarianceProofs.v. *)

From Stdlib Require Import ZArith List.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaContainerTypesSpec
  FlambdaSemanticsSpec FlambdaNominalSpec FlambdaAlphaSpec FlambdaInlineSpec
  FlambdaNormaliseSpec.
Import ListNotations.

(* ======================================================================== *)
(* The action on states                                                     *)
(* ======================================================================== *)

(* A continuation value is renamed throughout, a way out ([Outer])
   included. The values kept by [Extra_args] and [Over_application] hold
   no variable and no continuation, and are left as they are. *)
Fixpoint rename_cont_value (r : renaming) (c : cont_value) : cont_value :=
  match c with
  | Closure h vars conts recursive =>
    Closure (rename_handler r h) (rename_env r vars)
      (map (fun '(k, c) => (rename_continuation r k, rename_cont_value r c))
         conts)
      (rename_handlers r recursive)
  | Outer k => Outer (rename_continuation r k)
  | Extra_args c extra => Extra_args (rename_cont_value r c) extra
  | Over_application remaining remaining_arity return_arity return_to exn_to =>
    Over_application remaining remaining_arity return_arity
      (rename_cont_value r return_to) (rename_cont_value r exn_to)
  | Return_at kinds return_to => Return_at kinds (rename_cont_value r return_to)
  end.

Definition rename_cont_env (r : renaming) (conts : cont_env) : cont_env :=
  map (fun '(k, c) => (rename_continuation r k, rename_cont_value r c)) conts.

(* The code is renamed. The statically allocated values hold no variable
   and no continuation. *)
Definition rename_static_env (r : renaming) (statics : static_env)
    : static_env :=
  Static_env (map_values (rename_code r) (static_code statics))
    (static_values statics).

Definition rename_state (r : renaming) (s : state) : state :=
  State (rename_expr r (state_expr s)) (rename_env r (state_vars s))
    (rename_cont_env r (state_conts s))
    (rename_static_env r (state_statics s)) (state_heap s) (state_reads s).

(* Of an exit, only the continuation is renamed. *)
Definition rename_result (r : renaming) (result : step_result)
    : step_result :=
  match result with
  | Step s => Step (rename_state r s)
  | Exit k vs hp rd => Exit (rename_continuation r k) vs hp rd
  | Undefined => Undefined
  end.

Definition rename_behaviour (r : renaming) (b : behaviour) : behaviour :=
  match b with
  | Exits k vs hp => Exits (rename_continuation r k) vs hp
  | Goes_wrong => Goes_wrong
  | Diverges => Diverges
  end.

Definition rename_state_identity_statement : Prop :=
  ∀ s : state, rename_state identity_renaming s = s.

Definition rename_state_compose_statement : Prop :=
  ∀ (second first : renaming) (s : state),
    rename_state (compose_renaming second first) s
    = rename_state second (rename_state first s).

Definition rename_state_inverse_statement : Prop :=
  ∀ (r : renaming) (s : state),
    rename_state (inverse_renaming r) (rename_state r s) = s
    ∧ rename_state r (rename_state (inverse_renaming r) s) = s.

(* ======================================================================== *)
(* Execution is equivariant                                                 *)
(* ======================================================================== *)

Definition step_equivariant_statement : Prop :=
  ∀ (r : renaming) (s : state),
    step (rename_state r s) = rename_result r (step s).

Definition run_equivariant_statement : Prop :=
  ∀ (r : renaming) (fuel : nat) (s : state),
    run fuel (rename_state r s) = rename_result r (run fuel s).

Definition behaves_equivariant_statement : Prop :=
  ∀ (r : renaming) (s : state) (b : behaviour),
    behaves (rename_state r s) (rename_behaviour r b) <-> behaves s b.

Definition equivalent_equivariant_statement : Prop :=
  ∀ (r : renaming) (s s' : state),
    equivalent s s' -> equivalent (rename_state r s) (rename_state r s').

Definition refines_equivariant_statement : Prop :=
  ∀ (r : renaming) (source target : state),
    refines source target ->
    refines (rename_state r source) (rename_state r target).

(* Two expressions that are equivalent with one choice of names are
   equivalent with every other. *)
Definition expr_equivalent_equivariant_statement : Prop :=
  ∀ (r : renaming) (e e' : expr),
    expr_equivalent e e' ->
    expr_equivalent (rename_expr r e) (rename_expr r e').

Definition expr_refines_equivariant_statement : Prop :=
  ∀ (r : renaming) (source target : expr),
    expr_refines source target ->
    expr_refines (rename_expr r source) (rename_expr r target).

(* A renaming that fixes each continuation through which a state exits
   gives a state equivalent to it. *)
Definition renamed_state_equivalent_statement : Prop :=
  ∀ (r : renaming) (s : state),
    (∀ (k : continuation) (vs : list value) (hp : heap),
      behaves s (Exits k vs hp) -> rename_continuation r k = k) ->
    equivalent s (rename_state r s).

(* ======================================================================== *)
(* Two rewrites are equivariant                                             *)
(* ======================================================================== *)

(* [fold_constants] rewrites one construct at a time. *)
Definition fold_constants_equivariant_statement : Prop :=
  ∀ (r : renaming) (e : expr),
    fold_constants (rename_expr r e) = rename_expr r (fold_constants e).

(* Inlining renames the continuations of the code that it inlines. The
   code [known] is renamed with the expression; [kept] names code by code
   ids, which no renaming changes. *)
Definition inline_calls_equivariant_statement : Prop :=
  ∀ (r : renaming) (kept : list code_id) (known : list (code_id * code))
    (e : expr),
    inline_calls kept (map_values (rename_code r) known) (rename_expr r e)
    = rename_expr r (inline_calls kept known e).
