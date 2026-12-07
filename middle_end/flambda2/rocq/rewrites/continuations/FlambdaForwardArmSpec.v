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

(* This file defines a pass that sends an application to an arm of a Switch.

   This file is to be reviewed: [forward_to_arms],
   [forward_to_arms_kinded] and [forward_to_arms_in_code] with what
   they are made of, which are extracted and run by the validation of
   middle_end/flambda2/tests/semantics/, and the three statements.
   The validation applies [forward_to_arms] to the term before
   (FlambdaValidateSpec.first_phase_round) and the other two to the
   term after (FlambdaValidateSpec.inline_once_applied_after,
   FlambdaValidateSpec.normalise_after_round).

   Let the handler of a non-recursive continuation [k] be a [Switch] on one
   of its parameters. Where an application of [k], or an arm of a [Switch]
   that applies [k], gives that parameter a constant naked immediate (an
   untagged integer), and an arm has that number, the pass may replace the
   application by the [Apply_cont] of that arm, with the arguments put for
   the parameters (FlambdaForwardSpec.forwarded). [arm_of_apply_cont] and
   [forward_to_arm_apply_cont] give the conditions. The [Let_cont] stays;
   FlambdaUnusedContsSpec.remove_unused_conts removes it if [k] is no
   longer free in its body.

   A match after the branches that build a variant have met has this shape
   once the parameters of [k] are unboxed and the continuations that its
   handler binds are bound outside it (FlambdaLiftContsSpec.v). Simplify
   gives each application a handler of its own only under
   [-flambda2-match-in-match] (driver/oxcaml_flags.ml,
   [Default.match_in_match]; simplify/simplify_switch_expr.ml,
   [decide_continuation_specialization]; simplify/simplify_let_cont_expr.ml,
   [specialize_continuation_if_needed]). Otherwise, in the handler that it
   leaves, an arm whose number no application gives may read a constant
   where the term before reads a parameter (simplify/join_points.ml,
   [compute_handler_env]). Where nothing names [k] in either term once the
   applications go to their arms, both handlers can be removed.

   [forward_to_arms], for the term before, asks nothing of the kinds. Its
   result refines the term but need not be equivalent to it: the
   application that it replaces is undefined where an argument has no
   value, or does not have the kind or satisfy the subkind that the handler
   gives its parameter (FlambdaSemanticsApplyContSpec.apply_cont_value; a
   subkind
   says more of a value than its kind, decision D25), and the [Apply_cont]
   of the arm need not be. [forward_to_arms_kinded], for the term after,
   forwards only where the arguments are known to have those kinds and
   subkinds, and [forward_to_arms_in_code] applies it in the bodies of
   code, which [forward_to_arms] and [forward_to_arms_kinded] do not enter.
   The results of [forward_to_arms_kinded] and [forward_to_arms_in_code]
   are equivalent to the term.

   The README.md of middle_end/flambda2/rocq/ explains the terms
   normalisation, refinement, equivalence, and the term before and the term
   after. The proofs are in FlambdaForwardArmProofs.v. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaKind FlambdaTermLanguage
  FlambdaContainerTypesSpec FlambdaValueSpec FlambdaSemanticsSpec
  FlambdaNormaliseSpec
  FlambdaCodeLetsSpec FlambdaForwardSpec FlambdaForwardKindedSpec
  FlambdaStatedScopeSpec.
Import ListNotations.

(* ======================================================================== *)
(* Where an application goes                                                *)
(* ======================================================================== *)

(* The position of a variable among the parameters. *)
Fixpoint position_of (x : variable) (params : list variable) : option nat :=
  match params with
  | [] => None
  | y :: params =>
    if Pos.eqb x y then Some O
    else
      match position_of x params with
      | Some i => Some (S i)
      | None => None
      end
  end.

(* What is kept of a continuation whose handler is a [Switch] on one of
   its parameters: the parameters, the metadata, the position of the
   parameter tested, the arms, and the body of the [Let_cont]. *)
Definition arm_entry : Type :=
  list variable * handler_metadata * nat * list (Z * apply_cont) * expr.

(* The entries of the continuations in scope, the most recently bound
   first; [None] for a continuation whose applications are left alone. *)
Definition arm_forwards : Type := list (continuation * option arm_entry).

(* The entry of a continuation if [handler], once the pass has been through
   it, is a [Switch] on a parameter; [body] is the body of the [Let_cont].
   Where [kinded], a handler without one kind per parameter has none. *)

Definition arm_entry_of (kinded : bool) (params : list variable)
    (metadata : handler_metadata) (handler body : expr) : option arm_entry :=
  match handler with
  | Switch (Var p) arms =>
    if kinded
       && negb (Nat.eqb (length params) (length (hm_params_kinds metadata)))
    then None
    else
      match position_of p params with
      | Some i => Some (params, metadata, i, arms, body)
      | None => None
      end
  | _ => None
  end.

(* The arm selected by a constant naked immediate ([find_arm]), with the
   parameters, kinds and subkinds of the continuation. The result is [None]
   if no arm matches or [forwarding] rejects it. *)
Definition arm_of_apply_cont (F : arm_forwards) (ac : apply_cont)
    : option
        (list variable * (list flambda_kind * list param_subkind)
         * apply_cont) :=
  match lookup (ac_continuation ac) F with
  | Some (Some (params, metadata, i, arms, body)) =>
    match nth_error (ac_args ac) i with
    | Some (Const (Naked_immediate n)) =>
      match find_arm n arms with
      | Some target =>
        match
          forwarding (ac_continuation ac) params metadata (Apply_cont target)
            body
        with
        | Some (params, target) =>
          Some
            (params, (hm_params_kinds metadata, hm_params_subkinds metadata),
             target)
        | None => None
        end
      | None => None
      end
    | _ => None
    end
  | _ => None
  end.

(* An [Apply_cont] sent to its arm if it has one argument per parameter,
   neither it nor the arm has a trap action, and, where [kinded], the
   arguments are known to have the kinds and subkinds of the parameters. *)
Definition forward_to_arm_apply_cont (kinded : bool) (G : kinds_in_scope)
    (S : stated_in_scope) (F : arm_forwards) (ac : apply_cont) : apply_cont :=
  match arm_of_apply_cont F ac with
  | Some (params, (kinds, sks), target) =>
    if
      Nat.eqb (length (ac_args ac)) (length params)
      && no_trap_action ac && no_trap_action target
      && (negb kinded
          || (have_kinds G (ac_args ac) kinds
              && are_stated S (ac_args ac) sks))
    then forwarded params (ac_args ac) target
    else ac
  | None => ac
  end.

(* ======================================================================== *)
(* The pass                                                                 *)
(* ======================================================================== *)

(* [F] holds the entries of the continuations in scope, [G] the kinds of
   the variables in scope and [S] what is known of their values
   (FlambdaStatedScopeSpec.v). Only the kinded pass uses them to decide
   whether to forward. *)
Fixpoint forward_to_arms_under (kinded : bool) (G : kinds_in_scope)
    (S : stated_in_scope) (F : arm_forwards) (e : expr) : expr :=
  match e with
  | Let x kind d body =>
    Let x kind d
      (forward_to_arms_under kinded ((x, kind) :: G)
         ((x, stated_of_named S d) :: S) F body)
  | Let_set_of_closures xs decls slots body =>
    Let_set_of_closures xs decls slots
      (forward_to_arms_under kinded
         (params_in_scope xs (map (fun _ => Value) xs) G)
         (params_stated xs [] S) F body)
  | Let_static bindings body =>
    Let_static bindings (forward_to_arms_under kinded G S F body)
  | Let_cont_non_recursive k (Handler params metadata handler) body =>
    let handler :=
      forward_to_arms_under kinded
        (params_in_scope params (hm_params_kinds metadata) G)
        (params_stated params (hm_params_subkinds metadata) S) F handler
    in
    Let_cont_non_recursive k (Handler params metadata handler)
      (forward_to_arms_under kinded G S
         ((k, arm_entry_of kinded params metadata handler body) :: F) body)
  | Let_cont_recursive handlers body =>
    let F := map (fun '(k, _) => (k, None)) handlers ++ F in
    Let_cont_recursive
      (map (fun '(k, h) => (k, forward_to_arms_in_handler kinded G S F h))
         handlers)
      (forward_to_arms_under kinded G S F body)
  | Apply _ | Invalid => e
  | Apply_cont ac => Apply_cont (forward_to_arm_apply_cont kinded G S F ac)
  | Switch scrutinee arms =>
    Switch scrutinee
      (map
         (fun arm =>
            (fst arm, forward_to_arm_apply_cont kinded G S F (snd arm)))
         arms)
  end
with forward_to_arms_in_handler (kinded : bool) (G : kinds_in_scope)
    (S : stated_in_scope) (F : arm_forwards) (h : continuation_handler)
    : continuation_handler :=
  match h with
  | Handler params metadata handler =>
    Handler params metadata
      (forward_to_arms_under kinded
         (params_in_scope params (hm_params_kinds metadata) G)
         (params_stated params (hm_params_subkinds metadata) S) F handler)
  end.

(* For the term before: nothing is asked of the kinds. *)
Definition forward_to_arms (e : expr) : expr :=
  forward_to_arms_under false [] [] [] e.

(* For the term after: an application is forwarded only where its arguments
   are known to have the kinds and satisfy the subkinds of the parameters. *)
Definition forward_to_arms_kinded (e : expr) : expr :=
  forward_to_arms_under true [] [] [] e.

Definition forward_to_arms_refines_statement : Prop :=
  ∀ e : expr, expr_refines e (forward_to_arms e).

Definition forward_to_arms_kinded_equivalent_statement : Prop :=
  ∀ e : expr, expr_equivalent e (forward_to_arms_kinded e).

(* ======================================================================== *)
(* The pass in the bodies of code                                           *)
(* ======================================================================== *)

(* The kinded pass in the body of a piece of code, started with the kinds
   of what a call binds (FlambdaCodeLetsSpec.code_in_scope) and with what
   is known of the parameters (FlambdaStatedScopeSpec.code_stated). *)
Definition forward_to_arms_in_binding (binding : static_binding)
    : static_binding :=
  match binding with
  | Bind_code id (Code params my_closure ret exn metadata body) =>
    Bind_code id
      (Code params my_closure ret exn metadata
         (forward_to_arms_under true (code_in_scope params my_closure metadata)
            (code_stated params my_closure metadata) [] body))
  | Bind_deleted_code _ | Bind_symbol _ _ => binding
  end.

Fixpoint forward_to_arms_in_code (e : expr) : expr :=
  match e with
  | Let x kind d body => Let x kind d (forward_to_arms_in_code body)
  | Let_set_of_closures xs decls slots body =>
    Let_set_of_closures xs decls slots (forward_to_arms_in_code body)
  | Let_static bindings body =>
    Let_static (map forward_to_arms_in_binding bindings)
      (forward_to_arms_in_code body)
  | Let_cont_non_recursive k h body =>
    Let_cont_non_recursive k (forward_to_arms_in_code_handler h)
      (forward_to_arms_in_code body)
  | Let_cont_recursive handlers body =>
    Let_cont_recursive
      (map (fun '(k, h) => (k, forward_to_arms_in_code_handler h)) handlers)
      (forward_to_arms_in_code body)
  | Apply _ | Apply_cont _ | Switch _ _ | Invalid => e
  end
with forward_to_arms_in_code_handler (h : continuation_handler)
    : continuation_handler :=
  match h with
  | Handler params metadata handler =>
    Handler params metadata (forward_to_arms_in_code handler)
  end.

Definition forward_to_arms_in_code_equivalent_statement : Prop :=
  ∀ e : expr, expr_equivalent e (forward_to_arms_in_code e).
