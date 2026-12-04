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

(* This file states lemmas of the model about a [Let_static] whose group of
   static bindings binds no code and which the way up keeps, with its group
   replaced by one that gives the same static environment. They are meant for
   a [Let] of static constants whose constant Simplify rebuilds with a
   variable replaced by a symbol, a constant or another variable. README.md
   explains the terms model and the way up. The proofs are in
   FlambdaModelLetStaticBindingsProofs.v.

   [let_static_bindings_rebuilt_statement] is the rule of the way up. Its
   premise [static_bindings_as] holds of the same group, and of a group whose
   [Simple]s are replaced by [Simple]s of the same value
   ([static_bindings_as_replaced_statement]) or by their canonical elements
   ([static_bindings_as_canonical_statement]).

   [static_bindings_as], [static_bindings_as_same_statement],
   [let_static_bindings_rebuilt_statement] and
   [let_static_starts_as_statement] are [named_as], [named_as_same_statement],
   [let_rebuilt_statement] and [let_starts_named_as_statement] of
   FlambdaModelExitsSpec.v, said of the group of a [Let_static].
   [static_bindings_as_canonical_statement] follows the lemma
   [canonical_static_bindings_sound] (types/naive/FlambdaAliasesProofs.v,
   lines 258 to 293). The statement here relates two groups under a typing
   environment of type [Typing_env.t].
   [static_const_replaced] and [static_binding_replaced] follow the cases of
   [canonical_static_const] and [canonical_static_binding]
   (types/naive/FlambdaAliasesSpec.v, lines 154 to 177). *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaMapSpec FlambdaValueSpec FlambdaHeapSpec FlambdaSemanticsSpec
  FlambdaExitWorldSpec FlambdaRunUnderSpec FlambdaWellFormedSpec
  FlambdaRangeSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaBindingTime FlambdaTypingEnv FlambdaTypingEnvSpec
  FlambdaTypingEnvRefinementSpec.
From SimplifyAgainstModel Require Import FlambdaModelParamsDroppedSpec
  FlambdaModelTagsSpec FlambdaModelExitsSpec FlambdaModelLetStaticSpec.
Import ListNotations.

(* ======================================================================== *)
(* A group that gives what another gives                                    *)
(* ======================================================================== *)

(* [bindings'] gives what [bindings] gives: from a start under [tenv] where
   [bindings] has run in range to a static environment ([static_run_in_range],
   FlambdaModelLetStaticSpec.v), [bindings'] runs to the same one. *)
Definition static_bindings_as
    (good : Typing_env.t -> static_env -> env -> Prop) (tenv : Typing_env.t)
    (bindings bindings' : list static_binding) : Prop :=
  ∀ (statics statics' : static_env) (vars valuation : env),
    starts good tenv statics vars valuation ->
    static_run_in_range vars statics statics' ->
    eval_static_bindings vars bindings statics = Some statics' ->
    eval_static_bindings vars bindings' statics = Some statics'.

Definition static_bindings_as_same_statement : Prop :=
  ∀ (good : Typing_env.t -> static_env -> env -> Prop) (tenv : Typing_env.t)
    (bindings : list static_binding),
    static_bindings_as good tenv bindings bindings.

(* ======================================================================== *)
(* The way up                                                               *)
(* ======================================================================== *)

(* The way up at a [Let_static] that is kept: its group becomes one that
   gives what it gives, and its body is rebuilt ([rebuilt_under]) under a
   typing environment that follows the group of the term
   ([let_static_starts]). *)
Definition let_static_bindings_rebuilt_statement : Prop :=
  ∀ (good good' : Typing_env.t -> static_env -> env -> Prop)
    (tenv tenv' : Typing_env.t) (after : answers)
    (bindings bindings' : list static_binding) (body body' : expr),
    (* CR-someday mshinwell: This premise leaves out a [Let_static] whose
       group binds code. *)
    bindings_bind_no_code bindings = true ->
    static_bindings_as good tenv bindings bindings' ->
    let_static_starts good good' tenv bindings tenv' ->
    rebuilt_under good' tenv' after body body' ->
    rebuilt_under good tenv after (Let_static bindings body)
      (Let_static bindings' body').

(* If [bindings'] gives what [bindings] gives, a typing environment that
   follows [bindings'] follows [bindings]: so an environment made from the
   rebuilt group serves in the rule above. *)
Definition let_static_starts_as_statement : Prop :=
  ∀ (good good' : Typing_env.t -> static_env -> env -> Prop)
    (tenv : Typing_env.t) (bindings bindings' : list static_binding)
    (tenv' : Typing_env.t),
    static_bindings_as good tenv bindings bindings' ->
    let_static_starts good good' tenv bindings' tenv' ->
    let_static_starts good good' tenv bindings tenv'.

(* ======================================================================== *)
(* A group with [Simple]s replaced                                          *)
(* ======================================================================== *)

(* Corresponding entries have the same slot name. [replaced] relates each
   old simple to the new simple at the same position. *)
Definition value_slots_replaced (replaced : simple -> simple -> Prop)
    (slots slots' : list (value_slot * simple)) : Prop :=
  Forall2
    (fun slot slot' : value_slot * simple =>
       fst slot' = fst slot ∧ replaced (snd slot) (snd slot'))
    slots slots'.

(* [replaced] relates each old simple to the corresponding new simple in the
   value slots, fields, boxed contents or array elements. Nothing else
   differs. *)
Inductive static_const_replaced (replaced : simple -> simple -> Prop)
    : static_const -> static_const -> Prop :=
  | Static_set_of_closures_replaced (code : code_id)
      (slots slots' : list (value_slot * simple)) :
    value_slots_replaced replaced slots slots' ->
    static_const_replaced replaced (Static_const_set_of_closures code slots)
      (Static_const_set_of_closures code slots')
  | Static_closure_of_set_replaced (slot : function_slot)
      (symbols : list (function_slot * symbol))
      (decls : list (function_slot * code_id))
      (slots slots' : list (value_slot * simple)) :
    value_slots_replaced replaced slots slots' ->
    static_const_replaced replaced
      (Static_const_closure_of_set slot symbols decls slots)
      (Static_const_closure_of_set slot symbols decls slots')
  | Static_block_replaced (tag : Z) (fields fields' : list simple) :
    Forall2 replaced fields fields' ->
    static_const_replaced replaced (Static_const_block tag fields)
      (Static_const_block tag fields')
  | Static_boxed_number_replaced (contents contents' : simple) :
    replaced contents contents' ->
    static_const_replaced replaced (Static_const_boxed_number contents)
      (Static_const_boxed_number contents')
  | Static_immutable_string_same (bytes : list Z) :
    static_const_replaced replaced (Static_const_immutable_string bytes)
      (Static_const_immutable_string bytes)
  | Static_immutable_value_array_replaced (elements elements' : list simple) :
    Forall2 replaced elements elements' ->
    static_const_replaced replaced
      (Static_const_immutable_value_array elements)
      (Static_const_immutable_value_array elements').

(* [binding'] is [binding] with the [Simple]s of its constant so replaced,
   and the same symbol. A binding of code or of deleted code stays as it is. *)
Inductive static_binding_replaced (replaced : simple -> simple -> Prop)
    : static_binding -> static_binding -> Prop :=
  | Bind_code_same (id : code_id) (c : code) :
    static_binding_replaced replaced (Bind_code id c) (Bind_code id c)
  | Bind_deleted_code_same (id : code_id) :
    static_binding_replaced replaced (Bind_deleted_code id)
      (Bind_deleted_code id)
  | Bind_symbol_replaced (s : symbol) (const const' : static_const) :
    static_const_replaced replaced const const' ->
    static_binding_replaced replaced (Bind_symbol s const)
      (Bind_symbol s const').

(* A relation that holds wherever [replaced] holds may stand in its place. *)
Definition binding_replaced_included_statement : Prop :=
  ∀ (replaced replaced' : simple -> simple -> Prop)
    (binding binding' : static_binding),
    (∀ s s' : simple, replaced s s' -> replaced' s s') ->
    static_binding_replaced replaced binding binding' ->
    static_binding_replaced replaced' binding binding'.

(* Replacing only the simples of the constants preserves the group's static
   environment if each replacement gives the same evaluation result as the
   original at every start under [tenv] ([simple_as]). *)
Definition static_bindings_as_replaced_statement : Prop :=
  ∀ (good : Typing_env.t -> static_env -> env -> Prop) (tenv : Typing_env.t)
    (bindings bindings' : list static_binding),
    Forall2 (static_binding_replaced (simple_as good tenv)) bindings
      bindings' ->
    static_bindings_as good tenv bindings bindings'.

(* The same holds where each [Simple] of each constant is replaced by its
   canonical element ([canonical_in_terms], FlambdaTypingEnvRefinementSpec.v).
   The premise has the form of that of [apply_cont_canonical_statement]. *)
Definition static_bindings_as_canonical_statement : Prop :=
  ∀ (good : Typing_env.t -> static_env -> env -> Prop) (tenv : Typing_env.t)
    (bindings bindings' : list static_binding),
    Forall2 (static_binding_replaced (canonical_in_terms tenv)) bindings
      bindings' ->
    static_bindings_as good tenv bindings bindings'.
