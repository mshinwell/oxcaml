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


(* The rewrites and checks of the validation commute with renaming.

   This file is to be reviewed: [rewrite_equivariant], the action of a
   renaming on what a pass carries (the definitions named [rename_...]),
   and the statements. Also [renames_alike], [equivariant_up_to],
   [keeps_scope], [rename_conts_alike] and [equivariant_up_to_avoiding].

   A rewrite that takes only a term commutes with renaming when it gives,
   on the renamed term, the renamed result ([rewrite_equivariant]). One
   that also takes names, or something that holds names, does so when
   those are renamed with the term; a check does when it answers the same.
   Symbols, code ids and slots are not renamed. FlambdaEquivarianceSpec.v
   states this of execution, of [fold_constants] and of [inline_calls].

   The statements before the section "Rewrites that make names" are
   equations about every term; four have a premise on a function that
   they are given. The validation applies one rewrite that makes names,
   [rename_apart_avoiding], which commutes with renaming only up to the
   names that it makes, on terms whose code is closed
   ([equivariant_up_to_avoiding]). The last section concludes that
   [validate_unit] answers the same on a pair of terms and on the pair
   renamed, where the code of the term before is closed
   ([validate_unit_equivariant_statement]).

   The README.md of middle_end/flambda2/rocq/ explains the terms renaming,
   commutes with renaming, up to the names that it makes, and keeps scope.

   Nothing is trusted here. The proofs are in
   FlambdaValidatorEquivarianceProofs.v, which needs no review. *)

From Stdlib Require Import ZArith List.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaContainerTypesSpec
  FlambdaSemanticsSpec FlambdaNominalSpec FlambdaAlphaSpec
  FlambdaNormaliseSpec FlambdaEquivarianceSpec FlambdaUnusedContsSpec
  FlambdaUnusedStaticsSpec FlambdaBlockLoadSpec FlambdaUnboxSpec
  FlambdaBindersSpec FlambdaWellFormedSpec FlambdaWellKindedSpec
  FlambdaLiftSpec FlambdaCompareSpec FlambdaCompareOrderSpec
  FlambdaRecHandlersSpec
  FlambdaSinkContsSpec FlambdaSinkUsesSpec FlambdaShortcutSpec
  FlambdaSameHandlersSpec FlambdaUnusedParamsSpec
  FlambdaLoopAliasesSpec FlambdaLoopLetsSpec FlambdaCodeLetsSpec
  FlambdaParamAliasesSpec
  FlambdaForwardSpec FlambdaForwardJumpsSpec FlambdaForwardKindedSpec
  FlambdaForwardArmSpec
  FlambdaInlineTailSpec FlambdaLoopifySpec
  FlambdaDeadParamsSpec FlambdaRenameApartSpec FlambdaUnusedProjectionsSpec
  FlambdaReadsAfterSpec
  FlambdaUnaliasParamsSpec FlambdaWrapReturnsSpec FlambdaUntagParamsSpec
  FlambdaGiveScrutineeSpec FlambdaArmNumbersSpec FlambdaShadowParamsSpec
  FlambdaTwinParamsSpec FlambdaValidateSpec.
From OxCamlFlambda2 Require FlambdaBindConstParamsSpec.
From OxCamlFlambda2 Require Import FlambdaUnaliasRecParamsSpec.
From OxCamlFlambda2Types Require Import FlambdaTypesSpec FlambdaAliasesSpec.
From OxCamlFlambda2 Require Import FlambdaLiftObservedSpec.
Import ListNotations.

(* A rewrite commutes with renaming when rewriting the renamed term gives
   the renamed result. *)
Definition rewrite_equivariant (f : expr -> expr) : Prop :=
  ∀ (r : renaming) (e : expr), f (rename_expr r e) = rename_expr r (f e).

(* ======================================================================== *)
(* The checks of FlambdaNormaliseSpec.v                                     *)
(* ======================================================================== *)

(* The names in scope are renamed with the term. *)
Definition expr_in_scope_equivariant_statement : Prop :=
  ∀ (r : renaming) (vs : list variable) (ks : list continuation) (e : expr),
    expr_in_scope (map (rename_variable r) vs)
      (map (rename_continuation r) ks) (rename_expr r e)
    = expr_in_scope vs ks e.

(* Whether a call may be inlined, the call and the code being renamed
   together. *)
Definition inlinable_b_equivariant_statement : Prop :=
  ∀ (r : renaming) (ap : apply_expr) (c : code),
    inlinable_b (rename_apply r ap) (rename_code r c) = inlinable_b ap c.

(* The same for a call that gives tupled code a tuple. *)
Definition tupled_inlinable_b_equivariant_statement : Prop :=
  ∀ (r : renaming) (ap : apply_expr) (c : code),
    tupled_inlinable_b (rename_apply r ap) (rename_code r c)
    = tupled_inlinable_b ap c.

Definition var_free_b_equivariant_statement : Prop :=
  ∀ (r : renaming) (x : variable) (e : expr),
    var_free_b (rename_variable r x) (rename_expr r e) = var_free_b x e.

(* ======================================================================== *)
(* The rewrites of FlambdaNormaliseSpec.v                                   *)
(* ======================================================================== *)

Definition remove_unused_lets_equivariant_statement : Prop :=
  rewrite_equivariant remove_unused_lets.

(* The continuation, the parameters and the handler are renamed with the
   body; the kinds of the parameters hold no names and stay. Where one
   side gives no result, so does the other. *)
Definition inline_cont_at_tail_equivariant_statement : Prop :=
  ∀ (r : renaming) (k : continuation) (params : list variable)
    (metadata : handler_metadata) (handler body : expr),
    inline_cont_at_tail (rename_continuation r k)
      (map (rename_variable r) params) metadata (rename_expr r handler)
      (rename_expr r body)
    = option_map (rename_expr r)
        (inline_cont_at_tail k params metadata handler body).

Definition inline_tail_conts_equivariant_statement : Prop :=
  rewrite_equivariant inline_tail_conts.

Definition drop_deleted_code_equivariant_statement : Prop :=
  rewrite_equivariant drop_deleted_code.

Definition remove_unused_total_lets_equivariant_statement : Prop :=
  rewrite_equivariant remove_unused_total_lets.

(* The variables in scope are renamed with the term; the kinds of their
   binders have no names in them and stay
   (FlambdaNormaliseSpec.rename_kinds_in_scope). *)
Definition remove_unused_defined_lets_equivariant_statement : Prop :=
  ∀ (r : renaming) (kinds : kinds_in_scope) (e : expr),
    remove_unused_defined_lets (rename_kinds_in_scope r kinds)
      (rename_expr r e)
    = rename_expr r (remove_unused_defined_lets kinds e).

(* The removal of the projections of function slots that nothing uses
   (FlambdaUnusedProjectionsSpec.v), with what it knows of the sets of
   closures renamed with the term ([rename_known_sets]); then the pass as
   the validation runs it, with nothing known. *)
Definition remove_projections_knowing_equivariant_statement : Prop :=
  ∀ (r : renaming) (known : known_sets) (e : expr),
    remove_projections_knowing (rename_known_sets r known) (rename_expr r e)
    = rename_expr r (remove_projections_knowing known e).

Definition remove_unused_projections_equivariant_statement : Prop :=
  ∀ (r : renaming) (e : expr),
    remove_unused_projections (rename_expr r e)
    = rename_expr r (remove_unused_projections e).

(* The test that decides whether a call agrees with the code called in
   its arities. It reads arities, which have no names in them, and how
   many parameters the code has. *)
Definition call_agrees_b_equivariant_statement : Prop :=
  ∀ (r : renaming) (ap : apply_expr) (c : code),
    call_agrees_b (rename_apply r ap) (rename_code r c) = call_agrees_b ap c.

(* The code known is renamed with the term, as for [inline_calls]. What
   is known of the symbols holds no variable and no continuation, and the
   code whose calls are not inlined is named by code ids, which no
   renaming changes. *)
Definition inline_known_calls_equivariant_statement : Prop :=
  ∀ (r : renaming) (kept : list code_id) (known_code : list (code_id * code))
    (known_symbols : list (symbol * option code_id)) (e : expr),
    inline_known_calls kept (map_values (rename_code r) known_code)
      known_symbols (rename_expr r e)
    = rename_expr r (inline_known_calls kept known_code known_symbols e).

Definition merge_statics_equivariant_statement : Prop :=
  rewrite_equivariant merge_statics.

Definition collapse_switches_equivariant_statement : Prop :=
  rewrite_equivariant collapse_switches.

Definition thread_switches_equivariant_statement : Prop :=
  rewrite_equivariant thread_switches.

(* A rewrite taken into the bodies of code. *)
Definition rewrite_code_equivariant_statement : Prop :=
  ∀ f : expr -> expr,
    rewrite_equivariant f -> rewrite_equivariant (rewrite_code f).

(* ======================================================================== *)
(* FlambdaUnusedContsSpec.v                                                 *)
(* ======================================================================== *)

Definition cont_free_b_equivariant_statement : Prop :=
  ∀ (r : renaming) (k : continuation) (e : expr),
    cont_free_b (rename_continuation r k) (rename_expr r e) = cont_free_b k e.

Definition remove_unused_conts_equivariant_statement : Prop :=
  rewrite_equivariant remove_unused_conts.

(* ======================================================================== *)
(* FlambdaUnusedStaticsSpec.v                                               *)
(* ======================================================================== *)

(* The names removed are symbols and code ids, which no renaming moves:
   the argument that holds them is as it was. *)
Definition expr_avoids_equivariant_statement : Prop :=
  ∀ (r : renaming) (D : dropped) (e : expr),
    expr_avoids D (rename_expr r e) = expr_avoids D e.

Definition erase_expr_equivariant_statement : Prop :=
  ∀ D : dropped, rewrite_equivariant (erase_expr D).

(* Where [drop_statics] fails on one of the two terms, it fails on the
   other. *)
Definition drop_statics_equivariant_statement : Prop :=
  ∀ (r : renaming) (D : dropped) (e : expr),
    drop_statics D (rename_expr r e)
    = option_map (rename_expr r) (drop_statics D e).

Definition binds_only_kept_equivariant_statement : Prop :=
  ∀ (r : renaming) (D : dropped) (e : expr),
    binds_only_kept D (rename_expr r e) = binds_only_kept D e.

(* The condition on the environments under which removing static
   bindings is sound (the premise of
   FlambdaUnusedStaticsSpec.drop_statics_refines_statement), with the
   action of FlambdaEquivarianceSpec.v on what a state holds. *)
Definition envs_free_of_equivariant_statement : Prop :=
  ∀ (r : renaming) (D : dropped) (vars : env) (conts : cont_env)
    (statics : static_env),
    envs_free_of D (rename_env r vars) (rename_cont_env r conts)
      (rename_static_env r statics)
    = envs_free_of D vars conts statics.

(* ======================================================================== *)
(* FlambdaBlockLoadSpec.v: what is known of blocks                          *)
(* ======================================================================== *)

(* The pass carries what is known of the blocks of the term, which holds
   variables: those that are known to be blocks, and those that the
   fields of a block are known to hold. A renaming acts on both. The
   symbols that are known to be blocks, the tags and the numbers of
   fields are as they were. *)
Definition rename_known_block (r : renaming) (block : known_block)
    : known_block :=
  (fst block, map (option_map (rename_simple r)) (snd block)).

Definition rename_known_blocks (r : renaming) (known : known_blocks)
    : known_blocks :=
  Known_blocks
    (map
       (fun entry =>
          (rename_variable r (fst entry), rename_known_block r (snd entry)))
       (known_vars known))
    (map_values (rename_known_block r) (known_symbols known)).

(* What is known is renamed with the term. *)
Definition load_blocks_knowing_equivariant_statement : Prop :=
  ∀ (r : renaming) (known : known_blocks) (e : expr),
    load_blocks_knowing (rename_known_blocks r known) (rename_expr r e)
    = rename_expr r (load_blocks_knowing known e).

(* The pass as the validation runs it, with nothing known. *)
Definition load_known_blocks_equivariant_statement : Prop :=
  rewrite_equivariant load_known_blocks.

(* The same of the loads of known blocks that the normalisation of the
   term after applies (FlambdaReadsAfterSpec.load_known_blocks_surely). *)
Definition load_blocks_knowing_surely_equivariant_statement : Prop :=
  ∀ (r : renaming) (known : known_blocks) (e : expr),
    load_blocks_knowing_surely (rename_known_blocks r known) (rename_expr r e)
    = rename_expr r (load_blocks_knowing_surely known e).

Definition load_known_blocks_surely_equivariant_statement : Prop :=
  rewrite_equivariant load_known_blocks_surely.

(* ======================================================================== *)
(* FlambdaUnboxSpec.v: what is known of wrapped numbers                     *)
(* ======================================================================== *)

(* As for blocks: a variable known to be a wrapped number is renamed, and
   so is what it wraps. What is known of a symbol is a constant. *)
Definition rename_known_numbers (r : renaming) (known : known_numbers)
    : known_numbers :=
  Known_numbers
    (map
       (fun entry =>
          (rename_variable r (fst entry),
           (fst (snd entry), rename_simple r (snd (snd entry)))))
       (known_wrapped_vars known))
    (known_boxed_symbols known).

Definition unbox_numbers_knowing_equivariant_statement : Prop :=
  ∀ (r : renaming) (known : known_numbers) (e : expr),
    unbox_numbers_knowing (rename_known_numbers r known) (rename_expr r e)
    = rename_expr r (unbox_numbers_knowing known e).

Definition unbox_known_numbers_equivariant_statement : Prop :=
  rewrite_equivariant unbox_known_numbers.

(* ======================================================================== *)
(* The types library: following aliases                                     *)
(* ======================================================================== *)

(* FlambdaAliasesSpec.follow_aliases carries a typing environment of the
   first model of the types (FlambdaTypesSpec.v): a list of variables,
   each with a type that may name variables. A renaming acts on both. *)
Definition rename_naive_type (r : renaming) (t : flambda_type)
    : flambda_type :=
  match t with
  | Unknown => Unknown
  | Bottom => Bottom
  | Equals s => Equals (rename_simple r s)
  | Closure_of code value_slots =>
    Closure_of code
      (map (fun slot => (fst slot, rename_simple r (snd slot))) value_slots)
  end.

Definition rename_naive_typing_env (r : renaming) (tenv : typing_env)
    : typing_env :=
  map
    (fun entry =>
       (rename_variable r (fst entry), rename_naive_type r (snd entry)))
    tenv.

Definition follow_aliases_equivariant_statement : Prop :=
  ∀ (r : renaming) (tenv : typing_env) (e : expr),
    follow_aliases (rename_naive_typing_env r tenv) (rename_expr r e)
    = rename_expr r (follow_aliases tenv e).

(* The pass as the validation runs it, with nothing known. *)
Definition follow_aliases_unknowing_equivariant_statement : Prop :=
  rewrite_equivariant (follow_aliases []).

(* ======================================================================== *)
(* The checks of FlambdaWellFormedSpec.v                                    *)
(* ======================================================================== *)

(* The continuations that a term may apply and does not bind, as that
   file computes them: those of the renamed term are the images of
   those of the term, in the same order. *)
Definition well_formed_free_continuations_equivariant_statement : Prop :=
  ∀ (r : renaming) (e : expr),
    free_continuations (rename_expr r e)
    = map (rename_continuation r) (free_continuations e).

(* The continuations that a term uses: the same, renamed. *)
Definition continuations_used_equivariant_statement : Prop :=
  ∀ (r : renaming) (e : expr),
    continuations_used (rename_expr r e)
    = map (rename_continuation r) (continuations_used e).

Definition raises_to_equivariant_statement : Prop :=
  ∀ (r : renaming) (k : continuation) (e : expr),
    raises_to (rename_continuation r k) (rename_expr r e) = raises_to k e.

(* Where static bindings may be. The exception continuation of the unit
   is renamed with the term. Whether a handler says that it is an
   exception handler is in its metadata, which a renaming keeps. *)
Definition handler_at_unit_toplevel_equivariant_statement : Prop :=
  ∀ (r : renaming) (unit_exn k : continuation) (h : continuation_handler)
    (body : expr),
    handler_at_unit_toplevel (rename_continuation r unit_exn)
      (rename_continuation r k) (rename_handler r h) (rename_expr r body)
    = handler_at_unit_toplevel unit_exn k h body.

Definition statics_at_unit_toplevel_equivariant_statement : Prop :=
  ∀ (r : renaming) (unit_exn : continuation) (toplevel : bool) (e : expr),
    statics_at_unit_toplevel (rename_continuation r unit_exn) toplevel
      (rename_expr r e)
    = statics_at_unit_toplevel unit_exn toplevel e.

(* The check that static bindings are outside loops and code reads no
   name. *)
Definition statics_outside_loops_and_code_equivariant_statement : Prop :=
  ∀ (r : renaming) (outside : bool) (e : expr),
    statics_outside_loops_and_code outside (rename_expr r e)
    = statics_outside_loops_and_code outside e.

(* The static names that a term binds are those of the renamed term,
   for a way of reading the names of a binding that does not look at
   its variables and continuations. *)
Definition static_names_equivariant_statement : Prop :=
  ∀ (r : renaming) (names_of : static_binding -> list positive) (e : expr),
    (∀ binding : static_binding,
      names_of (rename_static_binding r binding) = names_of binding) ->
    static_names names_of (rename_expr r e) = static_names names_of e.

(* In particular, the code ids and the symbols that a term binds are
   those that the renamed term binds. *)
Definition bound_static_names_equivariant_statement : Prop :=
  ∀ (r : renaming) (e : expr),
    static_names code_ids_of_binding (rename_expr r e)
    = static_names code_ids_of_binding e
    ∧ static_names symbols_of_binding (rename_expr r e)
      = static_names symbols_of_binding e.

Definition sets_well_formed_equivariant_statement : Prop :=
  ∀ (r : renaming) (e : expr),
    sets_well_formed (rename_expr r e) = sets_well_formed e.

Definition numbers_in_range_equivariant_statement : Prop :=
  ∀ (r : renaming) (e : expr),
    numbers_in_range (rename_expr r e) = numbers_in_range e.

(* The checks that keep exception handlers apart from the other
   continuations: the tests of how a term uses a continuation
   ([applies_cont], [gives_extra_args], [installs_or_removes]), the check
   of the continuations that code or a unit does not bind
   ([ways_out_well_formed]), and the checks of a term and of a unit. *)
Definition applies_cont_equivariant_statement : Prop :=
  ∀ (r : renaming) (k : continuation) (e : expr),
    applies_cont (rename_continuation r k) (rename_expr r e)
    = applies_cont k e.

Definition gives_extra_args_equivariant_statement : Prop :=
  ∀ (r : renaming) (k : continuation) (e : expr),
    gives_extra_args (rename_continuation r k) (rename_expr r e)
    = gives_extra_args k e.

Definition installs_or_removes_equivariant_statement : Prop :=
  ∀ (r : renaming) (k : continuation) (e : expr),
    installs_or_removes (rename_continuation r k) (rename_expr r e)
    = installs_or_removes k e.

Definition ways_out_well_formed_equivariant_statement : Prop :=
  ∀ (r : renaming) (exn : continuation) (e : expr),
    ways_out_well_formed (rename_continuation r exn) (rename_expr r e)
    = ways_out_well_formed exn e.

Definition exn_handlers_well_formed_equivariant_statement : Prop :=
  ∀ (r : renaming) (e : expr),
    exn_handlers_well_formed (rename_expr r e) = exn_handlers_well_formed e.

Definition unit_exn_handlers_well_formed_equivariant_statement : Prop :=
  ∀ (r : renaming) (unit_exn : continuation) (e : expr),
    unit_exn_handlers_well_formed (rename_continuation r unit_exn)
      (rename_expr r e)
    = unit_exn_handlers_well_formed unit_exn e.

(* The check of trap actions follows a term with the stack of the
   exception handlers installed, and gives its demands: each continuation
   that the term may go to and does not bind, with the stack there. A
   renaming renames every continuation and keeps the order. *)
Definition rename_trap_stack (r : renaming) (ts : trap_stack) : trap_stack :=
  map (rename_continuation r) ts.

Definition rename_demands (r : renaming) (ds : demands) : demands :=
  map (fun d => (rename_continuation r (fst d), rename_trap_stack r (snd d)))
    ds.

(* The demands of the renamed term under the renamed stack are those of
   the term, renamed; where the term does not follow the discipline,
   the renamed term does not either. *)
Definition trap_demands_equivariant_statement : Prop :=
  ∀ (r : renaming) (ts : trap_stack) (e : expr),
    trap_demands (rename_trap_stack r ts) (rename_expr r e)
    = option_map (rename_demands r) (trap_demands ts e).

Definition traps_well_formed_equivariant_statement : Prop :=
  ∀ (r : renaming) (unit_exn : continuation) (e : expr),
    traps_well_formed (rename_continuation r unit_exn) (rename_expr r e)
    = traps_well_formed unit_exn e.

(* One value for each continuation of a unit: the test of how a term
   uses a continuation ([gives_one_value]), the check of the code that
   a term binds ([code_raises_one_value]), and the check of a unit. *)
Definition gives_one_value_equivariant_statement : Prop :=
  ∀ (r : renaming) (k : continuation) (e : expr),
    gives_one_value (rename_continuation r k) (rename_expr r e)
    = gives_one_value k e.

Definition code_raises_one_value_equivariant_statement : Prop :=
  ∀ (r : renaming) (e : expr),
    code_raises_one_value (rename_expr r e) = code_raises_one_value e.

Definition unit_exits_one_value_equivariant_statement : Prop :=
  ∀ (r : renaming) (unit_return unit_exn : continuation) (e : expr),
    unit_exits_one_value (rename_continuation r unit_return)
      (rename_continuation r unit_exn) (rename_expr r e)
    = unit_exits_one_value unit_return unit_exn e.

(* A call with no callee is direct: the check reads whether a call has
   a callee and its call kind, and a renaming changes neither. *)
Definition no_callee_calls_direct_equivariant_statement : Prop :=
  ∀ (r : renaming) (e : expr),
    no_callee_calls_direct (rename_expr r e) = no_callee_calls_direct e.

(* The interface of a unit is its return and exception continuations; a
   renaming renames both. *)
Definition rename_unit_interface (r : renaming) (u : unit_interface)
    : unit_interface :=
  Unit_interface (rename_continuation r (unit_return u))
    (rename_continuation r (unit_exn u)).

(* A renamed unit, with its interface renamed, is well-formed exactly
   when the unit is. Three of the conditions are those of
   FlambdaBindersSpec.v, which FlambdaAlphaSpec.v states of a renaming. *)
Definition well_formed_unit_equivariant_statement : Prop :=
  ∀ (r : renaming) (u : unit_interface) (e : expr),
    well_formed_unit (rename_unit_interface r u) (rename_expr r e)
    = well_formed_unit u e.

(* The test of the states that the machine makes undefined to keep a
   static binding from being executed twice, with the action of
   FlambdaEquivarianceSpec.v on states. *)
Definition static_fault_equivariant_statement : Prop :=
  ∀ (r : renaming) (s : state),
    static_fault (rename_state r s) = static_fault s.

(* ======================================================================== *)
(* The passes for loops                                                     *)
(* ======================================================================== *)

(* A rewrite taken into the handlers of recursive continuations
   (FlambdaRecHandlersSpec.v) commutes with renaming when the rewrite
   does. *)
Definition rewrite_rec_handlers_equivariant_statement : Prop :=
  ∀ f : expr -> expr,
    rewrite_equivariant f -> rewrite_equivariant (rewrite_rec_handlers f).

(* Moving a continuation to the handler that alone uses it
   (FlambdaSinkContsSpec.v). *)
Definition sink_let_conts_equivariant_statement : Prop :=
  rewrite_equivariant sink_let_conts.

(* Moving a continuation down past the bindings under it
   (FlambdaSinkUsesSpec.v). *)
Definition sink_conts_to_uses_equivariant_statement : Prop :=
  rewrite_equivariant sink_conts_to_uses.

(* An arm of a [Switch] that applies a continuation which only applies
   another (FlambdaShortcutSpec.v). *)
Definition shortcut_switches_equivariant_statement : Prop :=
  rewrite_equivariant shortcut_switches.

(* A continuation whose handler is that of a continuation bound around
   it applies that one (FlambdaSameHandlersSpec.v). *)
Definition share_handlers_equivariant_statement : Prop :=
  rewrite_equivariant share_handlers.

(* Removing the parameters of a continuation that its handler does not
   use (FlambdaUnusedParamsSpec.v). *)
Definition drop_unused_params_equivariant_statement : Prop :=
  rewrite_equivariant drop_unused_params.

(* Removing the parameters of a loop that are only passed round it, and
   the [Let]s that only they need (FlambdaDeadParamsSpec.v). *)
Definition drop_dead_params_equivariant_statement : Prop :=
  rewrite_equivariant drop_dead_params.

(* Following aliases into the handlers of recursive continuations
   (FlambdaLoopAliasesSpec.v), with the action on the typing
   environment that [follow_aliases] has. *)
Definition follow_aliases_in_loops_equivariant_statement : Prop :=
  ∀ (r : renaming) (tenv : typing_env) (e : expr),
    follow_aliases_in_loops (rename_naive_typing_env r tenv)
      (rename_expr r e)
    = rename_expr r (follow_aliases_in_loops tenv e).

(* The pass as the validation runs it, with nothing known. *)
Definition follow_aliases_in_loops_unknowing_equivariant_statement : Prop :=
  rewrite_equivariant (follow_aliases_in_loops []).

(* Removing the unused [Let]s that are sure to have a value, in the
   handlers of recursive continuations too (FlambdaLoopLetsSpec.v):
   the kinds of what is in scope are renamed with the term. The
   validation runs it with nothing in scope. *)
Definition remove_unused_defined_lets_in_loops_equivariant_statement : Prop :=
  ∀ (r : renaming) (kinds : kinds_in_scope) (e : expr),
    remove_unused_defined_lets_in_loops (rename_kinds_in_scope r kinds)
      (rename_expr r e)
    = rename_expr r (remove_unused_defined_lets_in_loops kinds e).

(* The same pass in the body of each piece of code, started with the
   parameters of the code and [my_closure] in scope
   (FlambdaCodeLetsSpec.v). *)
Definition remove_unused_defined_lets_in_code_equivariant_statement : Prop :=
  rewrite_equivariant remove_unused_defined_lets_in_code.

(* Binding a parameter that every application gives the same thing
   (FlambdaParamAliasesSpec.v). *)
Definition bind_aliased_params_equivariant_statement : Prop :=
  rewrite_equivariant bind_aliased_params.

(* An application of a continuation that only applies another
   (FlambdaForwardSpec.v). *)
Definition forward_applications_equivariant_statement : Prop :=
  rewrite_equivariant forward_applications.

(* The same with the calls taken on or not
   (FlambdaForwardSpec.forward_applications_with). A call is taken on
   when it is made to return to the continuation that the handler of its
   return continuation applies, that handler passing its parameters on
   as they are. *)
Definition forward_applications_with_equivariant_statement : Prop :=
  ∀ calls : bool, rewrite_equivariant (forward_applications_with calls).

(* The same for the continuations of no parameters, where it is an
   equivalence (FlambdaForwardJumpsSpec.v). *)
Definition forward_jumps_equivariant_statement : Prop :=
  rewrite_equivariant forward_jumps.

(* The same where the arguments are known to have the kinds of the
   parameters, an equivalence too (FlambdaForwardKindedSpec.v). *)
Definition forward_kinded_equivariant_statement : Prop :=
  rewrite_equivariant forward_kinded.

(* The same pass in the body of each piece of code, started with the
   kinds of the parameters of the code and of [my_closure]. *)
Definition forward_kinded_in_code_equivariant_statement : Prop :=
  rewrite_equivariant forward_kinded_in_code.

(* Making an application go straight to the arm that the handler of its
   continuation takes for the number that it gives to the parameter tested
   (FlambdaForwardArmSpec.v): asking nothing of kinds, knowing that the
   arguments have the kinds of the parameters, and the latter in the body
   of each piece of code. *)
Definition forward_to_arms_equivariant_statement : Prop :=
  rewrite_equivariant forward_to_arms.

Definition forward_to_arms_kinded_equivariant_statement : Prop :=
  rewrite_equivariant forward_to_arms_kinded.

Definition forward_to_arms_in_code_equivariant_statement : Prop :=
  rewrite_equivariant forward_to_arms_in_code.

(* Inlining a continuation at the end of its scope, where its handler
   gives one kind for each parameter (FlambdaInlineTailSpec.v). *)
Definition inline_tail_conts_kinded_equivariant_statement : Prop :=
  rewrite_equivariant inline_tail_conts_kinded.

(* Taking away a parameter of a continuation that every application gives
   the same variable, with the same binding at the applications and at the
   handler (FlambdaUnaliasParamsSpec.v); the check does this once the
   continuations are placed. FlambdaStaticsScopeSpec.v states that it
   keeps scope, as it does for the next eight rewrites. *)
Definition unalias_params_equivariant_statement : Prop :=
  rewrite_equivariant unalias_params.

(* Giving a parameter of a continuation the scrutinee of a [Switch] where
   every application gives it the number of the arm that it is in
   (FlambdaGiveScrutineeSpec.v). *)
Definition give_scrutinees_equivariant_statement : Prop :=
  rewrite_equivariant give_scrutinees.

(* Putting the number of an arm for the scrutinee of its [Switch], and the
   tagged number for the variable whose untagging is the scrutinee, where
   the arm, and the handler that only that arm applies, use them
   (FlambdaArmNumbersSpec.v). *)
Definition numbers_in_arms_equivariant_statement : Prop :=
  rewrite_equivariant numbers_in_arms.

(* Removing a parameter that its handler does not use, of a continuation
   that a call returns to, the call returning to a wrapper
   (FlambdaWrapReturnsSpec.v). *)
Definition wrap_returns_equivariant_statement : Prop :=
  rewrite_equivariant wrap_returns.

(* Untagging, for a set of positions at once, the parameters of
   continuations that hold a tagged immediate and are only untagged or
   passed on (FlambdaUntagParamsSpec.v). *)
Definition untag_params_equivariant_statement : Prop :=
  rewrite_equivariant untag_params.

(* Binding again, at the head of their handlers, the parameters of
   continuations that hold a tagged immediate and are untagged
   (FlambdaShadowParamsSpec.v). *)
Definition shadow_params_equivariant_statement : Prop :=
  rewrite_equivariant shadow_params.

(* Giving a twin that holds the number to a parameter of a continuation
   that the head of its handler binds again (FlambdaTwinParamsSpec.v). *)
Definition twin_params_equivariant_statement : Prop :=
  rewrite_equivariant twin_params.

(* Taking away a parameter of a continuation that every application gives
   one symbol or one constant (FlambdaBindConstParamsSpec.v). *)
Definition bind_const_params_equivariant_statement : Prop :=
  rewrite_equivariant FlambdaBindConstParamsSpec.bind_const_params.

(* Taking away a parameter of a loop that every turn passes on as it is
   and that the loop is given one variable for
   (FlambdaUnaliasRecParamsSpec.v). *)
Definition unalias_rec_params_equivariant_statement : Prop :=
  rewrite_equivariant unalias_rec_params.

(* FlambdaLoopifySpec.loopify_unit is given, for each code id to make a
   loop of, the continuation of the loop. A renaming renames the
   continuation and not the code id. *)
Definition rename_loopified (r : renaming) (G : loopified) : loopified :=
  map (fun entry => (fst entry, rename_continuation r (snd entry))) G.

Definition loopify_unit_equivariant_statement : Prop :=
  ∀ (r : renaming) (G : loopified) (e : expr),
    loopify_unit (rename_loopified r G) (rename_expr r e)
    = rename_expr r (loopify_unit G e).

(* ======================================================================== *)
(* The normalisations of FlambdaValidateSpec.v                              *)
(* ======================================================================== *)

(* A rewrite that commutes with renaming does so however many times it
   is applied. *)
Definition iterate_equivariant_statement : Prop :=
  ∀ (rounds : nat) (f : expr -> expr),
    rewrite_equivariant f -> rewrite_equivariant (iterate rounds f).

(* The first phase of the term before: the round for an expression, for
   the body of code and for a term. These rounds inline no call and make
   no name. *)
Definition normalise_expr_params_equivariant_statement : Prop :=
  rewrite_equivariant normalise_expr_params.

Definition normalise_code_params_equivariant_statement : Prop :=
  rewrite_equivariant normalise_code_params.

Definition normalise_params_round_equivariant_statement : Prop :=
  rewrite_equivariant normalise_params_round.

(* That round and what follows it in the first phase
   ([first_phase_round]). *)
Definition first_phase_round_equivariant_statement : Prop :=
  rewrite_equivariant first_phase_round.

(* The round of the second phase of the term before, once its calls are
   inlined and its binders have names of their own. *)
Definition normalise_before_inlined_equivariant_statement : Prop :=
  rewrite_equivariant normalise_before_inlined.

(* The normalisation of the term after, which [normalise_after_round],
   [normalise_expr_after], [normalise_code_after] and
   [inline_once_applied_after] define (FlambdaValidateSpec.v). The code
   whose calls are not inlined is named by code ids, which no renaming
   changes. *)
Definition normalise_after_equivariant_statement : Prop :=
  ∀ (rounds : nat) (kept : list code_id),
    rewrite_equivariant (normalise_after rounds kept).

(* The placing of continuations that the check makes, once, of each
   term that it compares after the first comparison
   (FlambdaValidateSpec.placed). *)
Definition placed_equivariant_statement : Prop :=
  rewrite_equivariant placed.

(* What the check makes of each term that it compares after the first
   comparison: its continuations placed, then rounds of
   FlambdaValidateSpec.tidy_before_round for the term before or of
   [tidy_after_round] for the term after, then
   FlambdaGroupsUpSpec.groups_up. *)
Definition tidied_before_equivariant_statement : Prop :=
  ∀ rounds : nat, rewrite_equivariant (tidied_before rounds).

Definition tidied_after_equivariant_statement : Prop :=
  ∀ rounds : nat, rewrite_equivariant (tidied_after rounds).

(* The removal of the static bindings of the names given, where nothing
   refers to them. *)
Definition without_statics_equivariant_statement : Prop :=
  ∀ D : dropped, rewrite_equivariant (without_statics D).

(* The same removal from the head of the term after, where the checks of
   FlambdaUnusedHeadStaticsSpec.head_statics_removable pass
   (FlambdaValidateSpec.without_head_statics). *)
Definition without_head_statics_equivariant_statement : Prop :=
  ∀ D : dropped, rewrite_equivariant (without_head_statics D).

(* The demotion of the exception handlers that no call can raise to, and
   the rounds that follow it (FlambdaValidateSpec.demote_and_tidy), with
   which the normalisation of the term before and the liftings made in
   turn end. *)
Definition demote_and_tidy_equivariant_statement : Prop :=
  ∀ rounds : nat, rewrite_equivariant (demote_and_tidy rounds).

(* What ends the liftings made in turn
   (FlambdaValidateSpec.demote_and_tidy_known): [demote_and_tidy], then
   rounds that use what is known of the static closures in sight, of the
   symbols that the unit binds and of the value slots, each followed by
   [demote_and_tidy] again. *)
Definition demote_and_tidy_known_equivariant_statement : Prop :=
  ∀ rounds : nat, rewrite_equivariant (demote_and_tidy_known rounds).

(* The term after with all its code bound first and its static bindings
   tidied, where the conditions of FlambdaHoistCodeSpec.hoist_code hold,
   and as it is where they do not (FlambdaValidateSpec.with_code_first). *)
Definition with_code_first_equivariant_statement : Prop :=
  rewrite_equivariant with_code_first.

(* ======================================================================== *)
(* The check of kinds of FlambdaWellKindedSpec.v                            *)
(* ======================================================================== *)

(* The check of kinds is given the kinds of the variables in scope and
   the kinds of the parameters of the continuations in scope. A renaming
   renames each name and keeps what it is bound to. The kinds of the value
   slots are keyed by slots, which are not renamed. *)
Definition rename_kind_env (r : renaming) (kinds : kind_env) : kind_env :=
  Keyed.map_keys (rename_variable r) kinds.

Definition rename_arity_env (r : renaming) (conts : arity_env) : arity_env :=
  Keyed.map_keys (rename_continuation r) conts.

(* The kinds of the parameters of a handler have no names in them. *)
Definition handler_kinds_equivariant_statement : Prop :=
  ∀ (r : renaming) (h : continuation_handler),
    handler_kinds (rename_handler r h) = handler_kinds h.

(* The kind that is found for a [Simple], for the arguments of a
   primitive or of a call, and for a defining expression. *)
Definition kind_of_simple_equivariant_statement : Prop :=
  ∀ (r : renaming) (kinds : kind_env) (s : simple),
    kind_of_simple (rename_kind_env r kinds) (rename_simple r s)
    = kind_of_simple kinds s.

Definition kinds_of_simples_equivariant_statement : Prop :=
  ∀ (r : renaming) (kinds : kind_env) (args : list simple),
    kinds_of_simples (rename_kind_env r kinds) (map (rename_simple r) args)
    = kinds_of_simples kinds args.

Definition kind_of_named_equivariant_statement : Prop :=
  ∀ (r : renaming) (slots : slot_kinds) (kinds : kind_env) (d : named),
    kind_of_named slots (rename_kind_env r kinds) (rename_named r d)
    = kind_of_named slots kinds d.

(* The kinds of parameters are bound for the renamed parameters as for
   the parameters. *)
Definition bind_param_kinds_equivariant_statement : Prop :=
  ∀ (r : renaming) (params : list variable) (params_kinds : list flambda_kind)
    (kinds : kind_env),
    bind_param_kinds (map (rename_variable r) params) params_kinds
      (rename_kind_env r kinds)
    = option_map (rename_kind_env r)
        (bind_param_kinds params params_kinds kinds).

(* The checks of a static constant, of an application of a
   continuation and of a call. *)
Definition static_const_well_kinded_equivariant_statement : Prop :=
  ∀ (r : renaming) (slots : slot_kinds) (kinds : kind_env)
    (const : static_const),
    static_const_well_kinded slots (rename_kind_env r kinds)
      (rename_static_const r const)
    = static_const_well_kinded slots kinds const.

Definition apply_cont_well_kinded_equivariant_statement : Prop :=
  ∀ (r : renaming) (kinds : kind_env) (conts : arity_env) (ac : apply_cont),
    apply_cont_well_kinded (rename_kind_env r kinds) (rename_arity_env r conts)
      (rename_apply_cont r ac)
    = apply_cont_well_kinded kinds conts ac.

Definition apply_well_kinded_equivariant_statement : Prop :=
  ∀ (r : renaming) (kinds : kind_env) (conts : arity_env) (ap : apply_expr),
    apply_well_kinded (rename_kind_env r kinds) (rename_arity_env r conts)
      (rename_apply r ap)
    = apply_well_kinded kinds conts ap.

(* The check of a term, what is in scope being renamed with the term;
   and the check of a unit, its two continuations being renamed with
   it. *)
Definition well_kinded_equivariant_statement : Prop :=
  ∀ (r : renaming) (slots : slot_kinds) (kinds : kind_env) (conts : arity_env)
    (e : expr),
    well_kinded slots (rename_kind_env r kinds) (rename_arity_env r conts)
      (rename_expr r e)
    = well_kinded slots kinds conts e.

Definition well_kinded_unit_equivariant_statement : Prop :=
  ∀ (r : renaming) (slots : slot_kinds) (unit_return unit_exn : continuation)
    (e : expr),
    well_kinded_unit slots (rename_continuation r unit_return)
      (rename_continuation r unit_exn) (rename_expr r e)
    = well_kinded_unit slots unit_return unit_exn e.

(* ======================================================================== *)
(* The check                                                                *)
(* ======================================================================== *)

(* A renaming renames the two continuations of the unit of a lifting, and
   nothing else: the other fields name [Let]s by their paths, symbols,
   code ids, constants and flags. A table to bind may hold a variable, but
   such a table is not bound (FlambdaUnusedHeadStaticsSpec.add_head_tables). *)
Definition rename_lifting (r : renaming) (L : lifting) : lifting :=
  Lifting (rename_unit_interface r (lifting_unit L)) (lifted_lets L)
    (lifted_my_closures L) (lifted_out_of_code L) (lifted_to_head L)
    (lifted_around L) (groups_put L) (tables_put L) (code_copied L)
    (made_closures_called L) (own_closures_known L).

(* What the check makes of a lifting, of the value slots to remove and of
   what the unit binds its symbols to (FlambdaValidateSpec.with_lifting,
   [without_slots], [with_known]): each applies rewrites of other files
   where their tests pass, and leaves the term as it is where they do not.
   The lifting is renamed with the term; the value slots are not.
   FlambdaStaticsScopeSpec.v states that the three keep scope. *)
Definition with_lifting_equivariant_statement : Prop :=
  ∀ (r : renaming) (L : lifting) (e : expr),
    with_lifting (rename_lifting r L) (rename_expr r e)
    = rename_expr r (with_lifting L e).

(* The same of FlambdaLiftObservedSpec.with_lifting_observed, the lifting
   without the two tests of the unit, that of its exits and that of the
   heap, which the check does not apply. *)
Definition with_lifting_observed_equivariant_statement : Prop :=
  ∀ (r : renaming) (L : lifting) (e : expr),
    with_lifting_observed (rename_lifting r L) (rename_expr r e)
    = rename_expr r (with_lifting_observed L e).

Definition without_slots_equivariant_statement : Prop :=
  ∀ slots : list value_slot, rewrite_equivariant (without_slots slots).

Definition with_known_equivariant_statement : Prop :=
  rewrite_equivariant with_known.

(* The statements about [validate_unit], about the liftings made in turn
   and about the putting first of the static bindings are in the last
   section, as a round of the term before makes names. *)

(* ======================================================================== *)
(* Rewrites that make names                                                 *)
(* ======================================================================== *)

(* Two renamings rename alike the free variables and the free
   continuations of a term, as [free_variables_of_expr] and
   [free_continuations_of_expr] give them, including those of its code. *)
Definition renames_alike (r r' : renaming) (e : expr) : Prop :=
  (∀ x : variable,
    among x (free_variables_of_expr e) = true ->
    rename_variable r' x = rename_variable r x)
  ∧ (∀ k : continuation,
      among k (free_continuations_of_expr e) = true ->
      rename_continuation r' k = rename_continuation r k).

(* On a term whose code is closed, the result for the renamed term is the
   result under a second renaming that renames the free names of the
   result as the first does. The two renamings may differ on the names
   bound in the result and on names that are not in it. *)
Definition equivariant_up_to (f : expr -> expr) : Prop :=
  ∀ (r : renaming) (e : expr),
    code_closed e = true ->
    ∃ r' : renaming,
      renames_alike r r' (f e) ∧ f (rename_expr r e) = rename_expr r' (f e).

(* On a term whose code is closed, the code of the result is closed, and
   every variable and continuation free in the result is free in the term.
   Symbols and code ids are not counted: no renaming moves one, and the
   result may mention or bind one that the term does not. *)
Definition keeps_scope (f : expr -> expr) : Prop :=
  ∀ e : expr,
    code_closed e = true ->
    code_closed (f e) = true
    ∧ (∀ x : variable,
        among x (free_variables_of_expr (f e)) = true ->
        among x (free_variables_of_expr e) = true)
    ∧ (∀ k : continuation,
        among k (free_continuations_of_expr (f e)) = true ->
        among k (free_continuations_of_expr e) = true).

(* A rewrite that commutes with renaming does so up to the names that
   it makes: the second renaming may be taken to be the first. *)
Definition rewrite_equivariant_up_to_statement : Prop :=
  ∀ f : expr -> expr, rewrite_equivariant f -> equivariant_up_to f.

(* Two rewrites that keep scope, one after the other, keep scope; and
   if each commutes with renaming up to the names that it makes, so
   does the one after the other. *)
Definition keeps_scope_compose_statement : Prop :=
  ∀ f g : expr -> expr,
    keeps_scope f -> keeps_scope g -> keeps_scope (fun e => g (f e)).

Definition equivariant_up_to_compose_statement : Prop :=
  ∀ f g : expr -> expr,
    keeps_scope f ->
    keeps_scope g ->
    equivariant_up_to f ->
    equivariant_up_to g ->
    equivariant_up_to (fun e => g (f e)).

(* The same of a rewrite applied a number of times. *)
Definition keeps_scope_iterate_statement : Prop :=
  ∀ (rounds : nat) (f : expr -> expr),
    keeps_scope f -> keeps_scope (iterate rounds f).

Definition equivariant_up_to_iterate_statement : Prop :=
  ∀ (rounds : nat) (f : expr -> expr),
    keeps_scope f -> equivariant_up_to f ->
    equivariant_up_to (iterate rounds f).

(* The comparison is up to bound names, so it does not tell apart two
   renamings of its first term that rename the free names of that term
   alike: it answers as it does of the two terms not renamed. *)
Definition expr_eqb_renamed_alike_statement : Prop :=
  ∀ (r r' : renaming) (e e' : expr),
    code_closed e = true ->
    renames_alike r r' e ->
    expr_eqb [] [] (rename_expr r' e) (rename_expr r e')
    = expr_eqb [] [] e e'.

(* So where the first term of a comparison is the result of a rewrite
   that keeps scope and commutes with renaming up to the names that it
   makes, the comparison answers the same when the term rewritten and
   the second term are renamed. *)
Definition expr_eqb_up_to_statement : Prop :=
  ∀ (f : expr -> expr) (r : renaming) (e e' : expr),
    keeps_scope f ->
    equivariant_up_to f ->
    code_closed e = true ->
    expr_eqb [] [] (f (rename_expr r e)) (rename_expr r e')
    = expr_eqb [] [] (f e) e'.

(* What [expr_eqb_renamed_alike_statement] says, of the comparison that
   lets its second term state less
   (FlambdaCompareOrderSpec.expr_says_at_least), which [validate_unit]
   asks of a term made from the term before and one made from the term
   after. Again the first term is the one under the second renaming. *)
Definition expr_says_at_least_renamed_alike_statement : Prop :=
  ∀ (r r' : renaming) (e e' : expr),
    code_closed e = true ->
    renames_alike r r' e ->
    expr_says_at_least [] [] (rename_expr r' e) (rename_expr r e')
    = expr_says_at_least [] [] e e'.

(* Two renamings rename the continuations of a list alike. *)
Definition rename_conts_alike (r r' : renaming) (ks : list continuation)
    : Prop :=
  ∀ k : continuation,
    among k ks = true -> rename_continuation r' k = rename_continuation r k.

(* [equivariant_up_to] for a rewrite that is given continuations that the
   names it makes are to avoid: the continuations are renamed with the
   term, and the second renaming does to them what the first does. The
   term need not mention them, and [renames_alike] is only about the free
   names of the result. *)
Definition equivariant_up_to_avoiding
    (f : list continuation -> expr -> expr) : Prop :=
  ∀ (r : renaming) (avoid : list continuation) (e : expr),
    code_closed e = true ->
    ∃ r' : renaming,
      renames_alike r r' (f avoid e)
      ∧ rename_conts_alike r r' avoid
      ∧ f (map (rename_continuation r) avoid) (rename_expr r e)
        = rename_expr r' (f avoid e).

(* A rewrite that commutes with renaming, and does nothing with the
   continuations that it is given, does so in that sense: the second
   renaming may be taken to be the first. *)
Definition rewrite_equivariant_up_to_avoiding_statement : Prop :=
  ∀ f : expr -> expr,
    rewrite_equivariant f -> equivariant_up_to_avoiding (fun _ => f).

(* Applying a rewrite that commutes with renaming and keeps scope, before
   or after, keeps this property. Applied after, it also asks that the
   rewrite given the list keeps scope, for every list. *)
Definition equivariant_up_to_avoiding_before_statement : Prop :=
  ∀ (f : list continuation -> expr -> expr) (g : expr -> expr),
    keeps_scope g ->
    rewrite_equivariant g ->
    equivariant_up_to_avoiding f ->
    equivariant_up_to_avoiding (fun avoid e => f avoid (g e)).

Definition equivariant_up_to_avoiding_after_statement : Prop :=
  ∀ (f : list continuation -> expr -> expr) (g : expr -> expr),
    (∀ avoid : list continuation, keeps_scope (f avoid)) ->
    keeps_scope g ->
    rewrite_equivariant g ->
    equivariant_up_to_avoiding f ->
    equivariant_up_to_avoiding (fun avoid e => g (f avoid e)).

(* So does applying the rewrite a number of times with the same
   continuations, where it keeps scope for every list. *)
Definition equivariant_up_to_avoiding_iterate_statement : Prop :=
  ∀ (rounds : nat) (f : list continuation -> expr -> expr),
    (∀ avoid : list continuation, keeps_scope (f avoid)) ->
    equivariant_up_to_avoiding f ->
    equivariant_up_to_avoiding (fun avoid => iterate rounds (f avoid)).

(* Given no continuation to avoid, such a rewrite commutes with renaming
   up to the names that it makes in the first sense. *)
Definition equivariant_up_to_avoiding_nothing_statement : Prop :=
  ∀ f : list continuation -> expr -> expr,
    equivariant_up_to_avoiding f -> equivariant_up_to (f []).

(* A rewrite [f], then a second one [g], and then a third [h] only where
   [g] changed the term: where the comparison finds what [f] gave and what
   [g] made of it the same up to bound names, the result is what [f] gave.
   This keeps scope, and commutes with renaming up to the names that it
   makes, where the three rewrites do. *)
Definition keeps_scope_unless_same_statement : Prop :=
  ∀ f g h : expr -> expr,
    keeps_scope f -> keeps_scope g -> keeps_scope h ->
    keeps_scope
      (fun e => if expr_eqb [] [] (f e) (g (f e)) then f e else h (g (f e))).

Definition equivariant_up_to_unless_same_statement : Prop :=
  ∀ f g h : expr -> expr,
    keeps_scope f -> keeps_scope g -> keeps_scope h ->
    equivariant_up_to f -> equivariant_up_to g -> equivariant_up_to h ->
    equivariant_up_to
      (fun e => if expr_eqb [] [] (f e) (g (f e)) then f e else h (g (f e))).

(* The same where the first and the third are given continuations to
   avoid, the same ones, and the second commutes with renaming and is
   given none. *)
Definition equivariant_up_to_avoiding_unless_same_statement : Prop :=
  ∀ (f h : list continuation -> expr -> expr) (g : expr -> expr),
    (∀ avoid : list continuation, keeps_scope (f avoid)) ->
    keeps_scope g ->
    (∀ avoid : list continuation, keeps_scope (h avoid)) ->
    equivariant_up_to_avoiding f ->
    rewrite_equivariant g ->
    equivariant_up_to_avoiding h ->
    equivariant_up_to_avoiding
      (fun avoid e =>
         if expr_eqb [] [] (f avoid e) (g (f avoid e)) then f avoid e
         else h avoid (g (f avoid e))).

(* ======================================================================== *)
(* The validation, one of whose rewrites makes names                        *)
(* ======================================================================== *)

(* [rename_apart_avoiding] commutes with renaming up to the names that it
   makes, in the sense of [equivariant_up_to_avoiding], and [rename_apart],
   which is given nothing to avoid, in the sense of [equivariant_up_to].
   They follow from [rename_apart_avoiding_equivariant_up_to_statement]
   (FlambdaRenameApartCanonicalSpec.v) and
   FlambdaKeepsScopeSpec.rename_apart_avoiding_keeps_scope_statement. *)
Definition rename_apart_avoiding_commutes_up_to_statement : Prop :=
  equivariant_up_to_avoiding rename_apart_avoiding.

Definition rename_apart_commutes_up_to_statement : Prop :=
  equivariant_up_to rename_apart.

(* A round of the second phase of the term before keeps scope, and so
   does the normalisation of the term before: the rounds of the first
   phase, then those of the second, then the rewrites from the types
   (FlambdaSimplifyPassSpec.simplify_by_types) under the test of scope
   FlambdaGuardScopeSpec.guard_scope, then the rounds of the second phase
   once more, then [demote_and_tidy]. *)
(* CR-someday mshinwell: [normalise_before_round_keeps_scope_statement]
   covers the round with no continuations to avoid. This file gives no
   separate scope statement for the round with a nonempty list. *)
Definition normalise_before_round_keeps_scope_statement : Prop :=
  ∀ kept : list code_id, keeps_scope (normalise_before_round kept).

Definition normalise_before_keeps_scope_statement : Prop :=
  ∀ (rounds : nat) (kept : list code_id),
    keeps_scope (normalise_before rounds kept).

(* The placing of continuations, which the check applies after the
   normalisations, keeps scope. *)
Definition placed_keeps_scope_statement : Prop := keeps_scope placed.

(* So does what the check then makes of the term before
   ([tidied_before]). *)
Definition tidied_before_keeps_scope_statement : Prop :=
  ∀ rounds : nat, keeps_scope (tidied_before rounds).

(* When the rounds of the term before are over, the check either takes
   its calls on or leaves the term as it is
   (FlambdaValidateSpec.with_returns). It chooses by [keeps_a_return]. *)
Definition with_returns_equivariant_statement : Prop :=
  ∀ taken : bool, rewrite_equivariant (with_returns taken).

Definition with_returns_keeps_scope_statement : Prop :=
  ∀ taken : bool, keeps_scope (with_returns taken).

Definition keeps_a_return_equivariant_statement : Prop :=
  ∀ (r : renaming) (e : expr),
    keeps_a_return (rename_expr r e) = keeps_a_return e.

(* A round of the second phase of the term before and the normalisation
   of the term before commute with renaming up to the names that they
   make: a round gives every binder a name of its own. *)
Definition normalise_before_round_equivariant_up_to_statement : Prop :=
  ∀ kept : list code_id, equivariant_up_to (normalise_before_round kept).

Definition normalise_before_equivariant_up_to_statement : Prop :=
  ∀ (rounds : nat) (kept : list code_id),
    equivariant_up_to (normalise_before rounds kept).

(* The same of the normalisation of a term in which something was lifted
   (FlambdaValidateSpec.normalise_lifted). In its rounds the names made
   avoid the continuations that it is given
   (FlambdaValidateSpec.normalise_before_round_avoiding), and the second
   renaming does to those continuations what the first does. *)
Definition normalise_lifted_keeps_scope_statement : Prop :=
  ∀ (rounds : nat) (avoid : list continuation) (kept : list code_id),
    keeps_scope (normalise_lifted rounds avoid kept).

Definition normalise_lifted_equivariant_up_to_statement : Prop :=
  ∀ (rounds : nat) (kept : list code_id),
    equivariant_up_to_avoiding
      (fun avoid => normalise_lifted rounds avoid kept).

(* The liftings made in turn (FlambdaValidateSpec.lifted_in_turn), each
   followed by [normalise_lifted_own] with the flags of the lifting, keep
   scope. *)
Definition lifted_in_turn_keeps_scope_statement : Prop :=
  ∀ (rounds : nat) (avoid : list continuation) (kept : list code_id)
    (Ls : list lifting),
    keeps_scope (lifted_in_turn rounds avoid Ls kept).

(* The liftings made in turn commute with renaming up to the names that
   the normalisations make, where the continuations to avoid include the
   two of the unit of each lifting. The liftings and those continuations
   are renamed by [r]; the term may be under another renaming [r1] that
   does what [r] does to its free names and to those continuations, as
   a normalisation leaves the term for the next lifting. The renaming
   [r'] of the result does the same to its free names and to them. *)
Definition lifted_in_turn_equivariant_up_to_statement : Prop :=
  ∀ (r : renaming) (rounds : nat) (avoid : list continuation)
    (kept : list code_id) (Ls : list lifting),
    (∀ L : lifting,
      In L Ls ->
      among (unit_return (lifting_unit L)) avoid = true
      ∧ among (unit_exn (lifting_unit L)) avoid = true) ->
    ∀ (r1 : renaming) (e : expr),
      code_closed e = true ->
      renames_alike r r1 e ->
      rename_conts_alike r r1 avoid ->
      ∃ r' : renaming,
        renames_alike r r' (lifted_in_turn rounds avoid Ls kept e)
        ∧ rename_conts_alike r r' avoid
        ∧ lifted_in_turn rounds (map (rename_continuation r) avoid)
            (map (rename_lifting r) Ls) kept (rename_expr r1 e)
          = rename_expr r' (lifted_in_turn rounds avoid Ls kept e).

(* The putting first of the static bindings
   (FlambdaValidateSpec.with_statics_first) reads the two continuations of
   the unit of the first lifting. The check applies it to the term before
   with the liftings made, which is then under a renaming of its own: so
   the liftings are under [r] and the term under [r'], which does to the
   continuations of the units of the liftings what [r] does.
   FlambdaStaticsScopeSpec.v states that it keeps scope. *)
Definition with_statics_first_renamed_alike_statement : Prop :=
  ∀ (r r' : renaming) (Ls : list lifting) (e : expr),
    rename_conts_alike r r' (unit_continuations Ls) ->
    with_statics_first (map (rename_lifting r) Ls) (rename_expr r' e)
    = rename_expr r' (with_statics_first Ls e).

(* [validate_unit] gives the same verdict on two terms and on the two
   renamed by one renaming, the loops and the liftings that it is given
   being renamed with them. The theorem assumes that the code of the term
   before is closed, and nothing of the term after. The number of rounds,
   the static bindings and value slots to remove, and the code whose calls
   are not inlined are not renamed. *)
Definition validate_unit_equivariant_statement : Prop :=
  ∀ (r : renaming) (rounds : nat) (unused : dropped)
    (slots : list value_slot) (G : loopified) (Ls : list lifting)
    (kept : list code_id) (before after : expr),
    (* CR-someday mshinwell: The premise [code_closed before] leaves out a
       term before whose code is open; the code of a well-formed unit is
       closed. [validate_unit_renamed_alike_statement] has the same
       premise. *)
    code_closed before = true ->
    validate_unit rounds unused slots (rename_loopified r G)
      (map (rename_lifting r) Ls) kept (rename_expr r before)
      (rename_expr r after)
    = validate_unit rounds unused slots G Ls kept before after.

(* The same where the term before is under a second renaming [r1] that
   does what [r] does to its free names and to the continuations that the
   validation is given and the term need not mention: those of the units
   of the liftings and those given for the loops. This is the form for a
   caller that has rewritten the term before with a rewrite that makes
   names. *)
Definition validate_unit_renamed_alike_statement : Prop :=
  ∀ (r r1 : renaming) (rounds : nat) (unused : dropped)
    (slots : list value_slot) (G : loopified) (Ls : list lifting)
    (kept : list code_id) (before after : expr),
    code_closed before = true ->
    renames_alike r r1 before ->
    rename_conts_alike r r1 (unit_continuations Ls ++ map snd G) ->
    validate_unit rounds unused slots (rename_loopified r G)
      (map (rename_lifting r) Ls) kept (rename_expr r1 before)
      (rename_expr r after)
    = validate_unit rounds unused slots G Ls kept before after.
