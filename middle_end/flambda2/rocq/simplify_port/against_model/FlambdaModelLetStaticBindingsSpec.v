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

(* THE ORIGIN OF THIS FILE. [static_bindings_as],
   [static_bindings_as_same_statement],
   [let_static_bindings_rebuilt_statement] and
   [let_static_starts_as_statement] are [named_as],
   [named_as_same_statement], [let_rebuilt_statement] and
   [let_starts_named_as_statement] of FlambdaModelExitsSpec.v, a file
   of the same writer, said of the group of a [Let_static].
   [static_bindings_as_canonical_statement] is written after a lemma
   of the model, [canonical_static_bindings_sound] of
   types/naive/FlambdaAliasesProofs.v (its lines 258 to 293), a file
   of this project that has the same notice. That lemma is of the
   environment of types/naive/ (FlambdaTypesSpec.typing_env and its
   [canonical_simple]) and of a function that replaces every [Simple]
   of a group ([canonical_static_const] and
   [canonical_static_binding], lines 154 to 177 of
   types/naive/FlambdaAliasesSpec.v); the statement here is of the
   environment of the judgements ([Typing_env.t]) and of a relation
   of two groups. [static_const_replaced] and
   [static_binding_replaced] go by the cases of those two functions:
   one constructor for each case, and the same [Simple]s replaced.
   That lemma, its proof and those lines were read before this file
   was written. The premise [Forall2 (canonical_in_terms tenv)] of a
   list of [Simple]s has the form of the premise of
   FlambdaTypingEnvRefinementSpec.apply_cont_canonical_statement (its
   lines 185 to 190), of the model too. No file of the compiler was
   read for this file. *)

(* A [Let_static] that binds no code, rebuilt with its group rebuilt
   to a group that gives the same static environment: a field of a
   block, say, replaced by a [Simple] that has its value. Lemmas of
   the model, stated with the conditions of FlambdaModelExitsSpec.v
   and of FlambdaModelLetStaticSpec.v, which this file requires;
   nothing of those files changes.

   This file names the model only. It is to be reviewed: the
   definitions and the statements.

   WHAT OF SIMPLIFY THE RULES ARE FOR: a [Let] of static constants
   whose constant comes out of Simplify with some of its fields
   changed: a variable replaced by a symbol, by a constant or by
   another variable, and the rest as it was. That such [Let]s are met
   was told to the writer of the rules by the lead of the proofs
   about Simplify, in a message, from a count of the tester.
   The writer of the rules read neither that count, nor a file of the
   compiler, nor Simplify's Rocq text for them. The rules are about
   the model only: that a [Let] of Simplify reads as the [Let_static]
   of a rule, that the field which Simplify writes is the canonical
   element which the environment of a rule answers, and that the
   environment of Simplify is the one of a rule, is not proved here.

   THE TWO TERMS OF THE RULE COME TO THE SAME STATIC ENVIRONMENT by
   the first step of the [Let_static], from every start that the
   judgement counts where the first has that step: it is the premise
   [static_bindings_as]. So here, as in FlambdaModelLetStaticSpec.v,
   no rule relates different static environments made by the first
   step of a [Let_static]. What follows that step is judged by
   [after], as everywhere in FlambdaModelExitsSpec.v. Of the rebuilt
   group nothing is asked but that premise. Where the group of the
   term has no static environment the term goes wrong, and the rule
   asks nothing there.

   WHAT PAYS THE PREMISE. The same group
   ([static_bindings_as_same_statement]). A group where [Simple]s of
   the constants are replaced, each by a [Simple] that has its value
   from every start that the judgement counts ([simple_as] of
   FlambdaModelExitsSpec.v; [static_bindings_as_replaced_statement]).
   By the statements of that file a [Simple] has its own value
   ([simple_as_same_statement]) and the value of the canonical
   element that the environment answers for it
   ([simple_as_canonical_statement]): so a group may have some of its
   [Simple]s replaced by their canonical elements and the others
   left. The case where every [Simple] of the rebuilt group is the
   canonical element is stated by itself
   ([static_bindings_as_canonical_statement]). A variable replaced by
   ANOTHER VARIABLE is paid so where the two have the same value from
   every such start. Both terms run under the variables of the start,
   and no rule here is of a variable that is renamed with its binder.

   WHAT IS NOT HERE. A group that binds code. A rebuilt group that
   gives another static environment than the group: constants in
   another order, a constant bound to another symbol, two equal
   constants made one, a constant taken out or added, a field
   replaced by a [Simple] that has another value. A [Let_static]
   that is not kept. The model's [Let_set_of_closures].

   The proofs are in FlambdaModelLetStaticBindingsProofs.v, which
   needs no review. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaMapSpec FlambdaValueSpec FlambdaHeapSpec FlambdaSemanticsSpec
  FlambdaExitWorldSpec FlambdaRunUnderSpec FlambdaWellFormedSpec
  FlambdaRangeSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaBindingTime FlambdaTypingEnv FlambdaTypingEnvSpec
  FlambdaTypingEnvRefinementSpec.
From SimplifyPortAgainstModel Require Import FlambdaModelParamsDroppedSpec
  FlambdaModelTagsSpec FlambdaModelExitsSpec FlambdaModelLetStaticSpec.
Import ListNotations.

(* ======================================================================== *)
(* A group that gives what another gives                                    *)
(* ======================================================================== *)

(* The group [bindings'] gives what [bindings] gives: from a start
   under [tenv], where [bindings] has run in range to a static
   environment ([static_run_in_range] of FlambdaModelLetStaticSpec.v),
   [bindings'] runs to the same static environment. Nothing is asked
   where [bindings] has no static environment: the [Let_static] of
   [bindings] goes wrong there. It is the like of [named_as] of
   FlambdaModelExitsSpec.v. *)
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

(* The way up, the [Let_static] kept. Its group becomes one that
   gives what it gives, and its body is rebuilt under the environment
   that follows the group of the term ([let_static_starts] of
   FlambdaModelLetStaticSpec.v). With the same group it is
   [let_static_rebuilt_statement] of that file. The way down is of the
   term alone, so [let_static_exits_shown_statement] of that file
   serves here as it is. *)
Definition let_static_bindings_rebuilt_statement : Prop :=
  ∀ (good good' : Typing_env.t -> static_env -> env -> Prop)
    (tenv tenv' : Typing_env.t) (after : answers)
    (bindings bindings' : list static_binding) (body body' : expr),
    bindings_bind_no_code bindings = true ->
    static_bindings_as good tenv bindings bindings' ->
    let_static_starts good good' tenv bindings tenv' ->
    rebuilt_under good' tenv' after body body' ->
    rebuilt_under good tenv after (Let_static bindings body)
      (Let_static bindings' body').

(* ANOTHER GROUP. What follows the group [bindings'] follows a group
   that [bindings'] gives the static environment of: so an
   environment made from the rebuilt group is one for the rule above.
   (FlambdaModelLetStaticSpec.let_static_starts_typed_statement has
   one, with the types of the constants, at the property that every
   valuation has.) *)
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

(* The value slots [slots'] are [slots] with the [Simple] of each
   replaced by one that [replaced] relates to it: the same slots, in
   the same order. *)
Definition value_slots_replaced (replaced : simple -> simple -> Prop)
    (slots slots' : list (value_slot * simple)) : Prop :=
  Forall2
    (fun slot slot' : value_slot * simple =>
       fst slot' = fst slot ∧ replaced (snd slot) (snd slot'))
    slots slots'.

(* The constant [const'] is [const] with each [Simple] of its value
   slots, of its fields, of its contents or of its elements replaced
   by one that [replaced] relates to it. Nothing else differs: the
   code, the function slot, the symbols and the declarations of a
   closure, the tag of a block and the bytes of a string are the
   same, and the [Simple]s are as many and in the same order. *)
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

(* The binding [binding'] is [binding] with the [Simple]s of its
   constant so replaced: the same symbol. A binding of code, or of
   deleted code, is the same binding. *)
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

(* A relation that holds wherever [replaced] holds may stand in its
   place. *)
Definition binding_replaced_included_statement : Prop :=
  ∀ (replaced replaced' : simple -> simple -> Prop)
    (binding binding' : static_binding),
    (∀ s s' : simple, replaced s s' -> replaced' s s') ->
    static_binding_replaced replaced binding binding' ->
    static_binding_replaced replaced' binding binding'.

(* The bindings of [bindings'] are those of [bindings], one for one
   and in the same order, each [Simple] of each constant replaced by
   one that has its value from every start under [tenv] ([simple_as]
   of FlambdaModelExitsSpec.v: the [Simple] itself, or the canonical
   element that the environment answers for it, for two). Then
   [bindings'] gives what [bindings] gives. *)
Definition static_bindings_as_replaced_statement : Prop :=
  ∀ (good : Typing_env.t -> static_env -> env -> Prop) (tenv : Typing_env.t)
    (bindings bindings' : list static_binding),
    Forall2 (static_binding_replaced (simple_as good tenv)) bindings
      bindings' ->
    static_bindings_as good tenv bindings bindings'.

(* The same, each [Simple] of each constant replaced by the canonical
   element that the environment answers for it
   (FlambdaTypingEnvRefinementSpec.canonical_in_terms). *)
Definition static_bindings_as_canonical_statement : Prop :=
  ∀ (good : Typing_env.t -> static_env -> env -> Prop) (tenv : Typing_env.t)
    (bindings bindings' : list static_binding),
    Forall2 (static_binding_replaced (canonical_in_terms tenv)) bindings
      bindings' ->
    static_bindings_as good tenv bindings bindings'.
