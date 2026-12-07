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


(* Rewriting code and loops with what is known of symbols in scope.
   The two rewrites apply a rewrite to the bodies of code and to the
   handlers of recursive continuations, and give it what the static
   bindings in scope make known of their symbols. With them the unboxing
   of parameters knows the static blocks and boxed numbers of the unit in
   functions and loops.

   This file is to be reviewed: [facts_of_symbols], [symbols_only] and
   [symbols_bound_as], which say what is known of symbols and when it
   holds; [rewrite_code_in_scope] and [rewrite_rec_handlers_in_scope],
   which are extracted and run by the validation of
   middle_end/flambda2/tests/semantics/; and the statements. The
   validation uses the two in the first phase of its normalisation of
   the term before (FlambdaValidateSpec.normalise_params_round).

   Simplify simplifies a function where it simplifies its set of closures
   (simplify/simplify_set_of_closures.ml), knowing the blocks and boxed
   numbers bound to symbols by then (simplify/simplify_static_const.ml,
   [simplify_static_consts], [simplify_static_const_of_kind_value]). It
   unboxes a parameter of a continuation by the type of each argument at its
   application (simplify/unboxing/unboxing_epa.ml, [unbox_arg]).

   For code, the static bindings in scope are the [Let_static]s that its
   binding is under and its own group, all bound before a call can find
   the code (FlambdaSemanticsLetSpec.eval_static_bindings); for a handler, those
   that its [Let_cont] is under. Nothing is known of an import, nor of a
   symbol bound further down the unit, which Simplify may know.

   The statements are of every state in which what is known holds
   ([refines_where_known]), as one rewrite is applied inside the other: if
   the rewrite given refines there, so do the two, and from no facts they
   refine under all environments. The README.md of middle_end/flambda2/rocq/
   explains refinement, the term before and under all environments. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlOption OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaContainerTypesSpec
  FlambdaValueSpec FlambdaSemanticsSpec FlambdaNormaliseSpec
  FlambdaBlockLoadSpec FlambdaUnboxSpec FlambdaUnboxParamsSpec
  FlambdaUnboxVariantsSpec.
Import ListNotations.

(* ======================================================================== *)
(* What is known of symbols                                                 *)
(* ======================================================================== *)

(* A field that is known to hold a symbol or a constant; a field that
   holds a variable becomes unknown. *)
Definition closed_field (field : option simple) : option simple :=
  match field with
  | Some (Symbol _ | Const _) => field
  | Some (Var _) | None => None
  end.

(* What is known of symbols alone: the tag of each known block of a
   symbol and its fields that hold symbols and constants, and the boxed
   constants of symbols. Nothing of a variable and no read is kept: code has no
   variable of the unit in scope, and a handler may bind one again. *)
Definition facts_of_symbols (known : facts) : facts :=
  Facts
    (Known_blocks []
       (map
          (fun entry =>
             (fst entry,
              (fst (snd entry), map closed_field (snd (snd entry)))))
          (known_symbols (facts_blocks known))))
    (Known_numbers [] (known_boxed_symbols (facts_numbers known)))
    [].

(* What is known is of symbols alone. *)
Definition symbols_only (known : facts) : Prop :=
  facts_of_symbols known = known.

(* What is known of symbols under a group of static bindings: of the
   symbols known before, and of those of the group. *)
Definition symbols_under_statics (known : facts)
    (bindings : list static_binding) : facts :=
  facts_of_symbols (facts_under_statics known bindings).

(* The value [v] is that of the field, if the field is known. *)
Definition field_as (field : option simple) (v : value) : Prop :=
  match field with
  | Some s => eval_simple [] s = Some v
  | None => True
  end.

(* What is known of symbols holds in a static environment: a symbol whose
   block is known is bound to a block of that tag and of as many fields,
   whose known fields have their known values, and a symbol known to be a
   boxed constant is bound to the box of it. *)
Definition symbols_bound_as (known : facts) (statics : static_env) : Prop :=
  (∀ (s : symbol) (tag : Z) (fields : list (option simple)),
    (s, (tag, fields)) ∈ known_symbols (facts_blocks known) ->
    ∃ vs : list value,
      Forall2 field_as fields vs
      ∧ lookup s (static_values statics) = Some (Static_block tag vs))
  ∧ (∀ (s : symbol) (c : const),
      (s, c) ∈ known_boxed_symbols (facts_numbers known) ->
      lookup s (static_values statics)
      = Some (Static_boxed_number (Value_const c))).

(* ======================================================================== *)
(* The two rewrites                                                         *)
(* ======================================================================== *)

(* [f], given what is known of the symbols in scope, applied to the body
   of every piece of code. The symbols in scope where code is bound are
   those of the groups of static bindings that the binding is under and
   those of its own group. As in FlambdaNormaliseSpec.rewrite_code, the
   body is left alone if the rewrite would change whether it binds
   something static. *)
Fixpoint rewrite_code_in_scope (f : facts -> expr -> expr) (known : facts)
    (e : expr) : expr :=
  match e with
  | Let x kind d body => Let x kind d (rewrite_code_in_scope f known body)
  | Let_set_of_closures xs decls slots body =>
    Let_set_of_closures xs decls slots (rewrite_code_in_scope f known body)
  | Let_static bindings body =>
    let known := symbols_under_statics known bindings in
    Let_static (map (rewrite_code_in_binding (f known)) bindings)
      (rewrite_code_in_scope f known body)
  | Let_cont_non_recursive k h body =>
    Let_cont_non_recursive k (rewrite_code_in_scope_in_handler f known h)
      (rewrite_code_in_scope f known body)
  | Let_cont_recursive handlers body =>
    Let_cont_recursive
      (map (fun '(k, h) => (k, rewrite_code_in_scope_in_handler f known h))
         handlers)
      (rewrite_code_in_scope f known body)
  | Apply _ | Apply_cont _ | Switch _ _ | Invalid => e
  end
with rewrite_code_in_scope_in_handler (f : facts -> expr -> expr)
    (known : facts) (h : continuation_handler) : continuation_handler :=
  match h with
  | Handler params metadata handler =>
    Handler params metadata (rewrite_code_in_scope f known handler)
  end.

(* [f], given what is known of the symbols in scope, applied to the
   handler of every recursive continuation; in a handler that has a
   recursive [Let_cont] of its own, the handlers of that one first, as
   in FlambdaRecHandlersSpec.rewrite_rec_handlers. The symbols in scope
   are those of the groups of static bindings that the [Let_cont] is
   under. *)
Fixpoint rewrite_rec_handlers_in_scope (f : facts -> expr -> expr)
    (known : facts) (e : expr) : expr :=
  match e with
  | Let x kind d body =>
    Let x kind d (rewrite_rec_handlers_in_scope f known body)
  | Let_set_of_closures xs decls slots body =>
    Let_set_of_closures xs decls slots
      (rewrite_rec_handlers_in_scope f known body)
  | Let_static bindings body =>
    Let_static bindings
      (rewrite_rec_handlers_in_scope f
         (symbols_under_statics known bindings) body)
  | Let_cont_non_recursive k h body =>
    Let_cont_non_recursive k
      (rewrite_rec_handlers_in_scope_in_handler f known h)
      (rewrite_rec_handlers_in_scope f known body)
  | Let_cont_recursive handlers body =>
    Let_cont_recursive
      (map (fun '(k, h) => (k, rewrite_rec_handler_in_scope f known h))
         handlers)
      (rewrite_rec_handlers_in_scope f known body)
  | Apply _ | Apply_cont _ | Switch _ _ | Invalid => e
  end
with rewrite_rec_handlers_in_scope_in_handler (f : facts -> expr -> expr)
    (known : facts) (h : continuation_handler) : continuation_handler :=
  match h with
  | Handler params metadata handler =>
    Handler params metadata (rewrite_rec_handlers_in_scope f known handler)
  end
with rewrite_rec_handler_in_scope (f : facts -> expr -> expr)
    (known : facts) (h : continuation_handler) : continuation_handler :=
  match h with
  | Handler params metadata handler =>
    Handler params metadata
      (rewrite_code_body (f known)
         (rewrite_rec_handlers_in_scope f known handler))
  end.

(* ======================================================================== *)
(* The statements                                                           *)
(* ======================================================================== *)

(* A rewrite that takes what is known of symbols refines wherever that
   holds: in every state whose static environment binds the symbols as
   they are known to be. *)
Definition refines_where_known (f : facts -> expr -> expr) : Prop :=
  ∀ (known : facts) (e : expr) (vars : env) (conts : cont_env)
    (statics : static_env) (hp : heap) (rd : read_record),
    symbols_only known ->
    symbols_bound_as known statics ->
    refines (State e vars conts statics hp rd)
      (State (f known e) vars conts statics hp rd).

(* Given a rewrite [f] with [refines_where_known], each of the two
   rewrites has it too. *)
Definition rewrite_code_in_scope_refines_statement : Prop :=
  ∀ f : facts -> expr -> expr,
    refines_where_known f -> refines_where_known (rewrite_code_in_scope f).

Definition rewrite_rec_handlers_in_scope_refines_statement : Prop :=
  ∀ f : facts -> expr -> expr,
    refines_where_known f ->
    refines_where_known (rewrite_rec_handlers_in_scope f).

(* Given such an [f], with nothing known at the start the two refine
   under all environments. *)
Definition rewrite_code_in_scope_expr_refines_statement : Prop :=
  ∀ (f : facts -> expr -> expr) (e : expr),
    refines_where_known f ->
    expr_refines e (rewrite_code_in_scope f no_facts e).

Definition rewrite_rec_handlers_in_scope_expr_refines_statement : Prop :=
  ∀ (f : facts -> expr -> expr) (e : expr),
    refines_where_known f ->
    expr_refines e (rewrite_rec_handlers_in_scope f no_facts e).

(* [unbox_variants_knowing], the unboxing of the parameters of
   continuations, has [refines_where_known]. *)
Definition unbox_variants_knowing_symbols_refines_statement : Prop :=
  refines_where_known unbox_variants_knowing.

(* What is known under a group of static bindings is of symbols alone.
   If what was known before is of symbols alone and holds, what is known
   under the group holds in the static environment that the group gives. *)
Definition symbols_under_statics_only_statement : Prop :=
  ∀ (known : facts) (bindings : list static_binding),
    symbols_only (symbols_under_statics known bindings).

Definition symbols_under_statics_bound_statement : Prop :=
  ∀ (known : facts) (bindings : list static_binding) (vars : env)
    (statics extended : static_env),
    symbols_only known ->
    symbols_bound_as known statics ->
    eval_static_bindings vars bindings statics = Some extended ->
    symbols_bound_as (symbols_under_statics known bindings) extended.
