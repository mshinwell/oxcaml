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

(* THE ORIGIN OF THIS FILE. [var_bound_of_kind_typed_statement] is a
   statement of the model,
   FlambdaTypingEnvSpec.in_scope_in_terms_bound_statement (its lines
   610 to 618, in types/env/, a file of this project that has the same
   notice), said of a start of the judgements, with the valuation
   hidden. [let_added_rebuilt_statement] is written after no
   statement; it is of the kind of the rules of a [Let] in
   FlambdaModelExitsSpec.v, a file of the same writer. No file of the
   compiler was read for this file. *)

(* A [Let] around a rebuilt term, where the term has none: the [Let]
   binds again a variable that the start binds, to a [Simple] that
   has its value. Lemmas of the model, stated with the conditions of
   FlambdaModelExitsSpec.v, which this file requires; nothing of that
   file changes.

   This file names the model only. It is to be reviewed: the
   definition and the statements.

   WHAT OF SIMPLIFY THE RULE IS FOR: the [Let]s that Simplify puts
   around the rebuilt handler of a continuation, so that the handler
   which the rebuilt [Let_cont] has is those [Let]s around the
   handler rebuilt. THE ACCOUNT WAS GIVEN TO THE WRITER OF THE RULE,
   by the lead of the proofs about Simplify and by the writer of the
   theorems about Simplify's [Let_cont], with the file and the
   lines; THE WRITER OF THE RULE READ NONE OF THOSE LINES,
   and no Rocq text of Simplify. By that account, in
   simplify/simplify_let_cont_expr.ml (the function
   [add_lets_around_handler], lines 546 to 603): the result of the
   flow analysis for the continuation has a map from variables to
   [Simple]s, and for each a [Let] of the variable to the [Simple]
   is put around the handler. The variable is a parameter that the
   analysis of aliases has removed from the continuation: an
   original parameter, or an extra one. The [Simple] is what the
   analysis found it to be an alias of: a parameter that stays, a
   variable from outside, or a variable that comes in as a new
   parameter of the continuation (lines 272 to 312). In a recursive
   group too a parameter so removed goes from its handler (lines 261
   to 270). Around the handler are put as well phantom bindings of
   unused parameters ([add_phantom_params_bindings], lines 605 to
   628) and, at the toplevel of a unit, lifted constants. The
   aliases are a result of the flow analysis and not of the typing
   environment: by the same account, nothing says that the
   environment under which the handler is simplified knows them.

   THE RULE IS FOR ONE CLASS OF THOSE [Let]s: the variable is an
   original parameter of the handler, and the [Simple] has a value
   where the handler of the term starts (a parameter that stays, a
   variable from outside). It is a rule for any variable that every
   start under the environment binds and any [Simple] that has the
   value of that variable from every such start. The model has no
   phantom binding: nothing here is of one. The rule is about the
   model only: that a handler which Simplify makes reads as the term
   of the rule, and that the [Simple] of a [Let] has the value of
   its variable, is not proved here.

   WHAT THE RULE SAYS. From a start that the judgement counts, the
   [Let] has a step, to the rebuilt term under the variables of the
   start with the variable bound again to the value that it had: the
   rebuilt term ends from there as from the variables of the start.
   So the [Let] around it is a rebuilding of what it is a rebuilding
   of, under the same environment and with the same answers. The
   environment is the same before and after: the rule may be used
   again, for a [Let] around the [Let].

   WHAT THE USER OWES. That the variable has a value of the kind of
   the [Let] from every start ([var_bound_of_kind]; paid by an
   environment that has the variable in scope in terms with a type of
   that kind, [var_bound_of_kind_typed_statement]). That the [Simple]
   has the value of the variable from every start ([simple_as] of
   FlambdaModelExitsSpec.v). Where the environment knows the two to
   be aliases, that is [simple_as_canonical_statement] of that file.
   Where it does not (by the account above nothing says that it
   does), the property of the valuations ([good]) has to say that
   the two have one value, and then who shows that every entry into
   the handler starts a run under its environment ([exits_admit],
   [entries_admit]) owes it of every entry: every application of the
   continuation gives the two the same value. That is what the
   analysis of aliases claims, and no statement here or in
   FlambdaModelExitsSpec.v gives it.

   WITH THE RULES OF A [Let_cont]. The rebuilt handler of
   [let_cont_kept_rebuilt_statement] may be such a [Let] around a
   rebuilt handler, the variable a parameter that the mask drops: the
   variable is not free in the [Let] where the [Simple] is not that
   variable (FlambdaNominalSpec.var_free_in_expr), which the mask
   asks. So may a handler of [handlers_rebuilt], which keeps its
   parameters.

   WHAT IS NOT HERE. The other classes of those [Let]s: a variable
   that is an extra parameter, and a [Simple] that comes in as a new
   parameter; the start of the handler of the term binds neither.
   (Where a handler is judged with extra parameters bound, by the
   rules of FlambdaModelLetContExtraMaskedSpec.v, its start binds
   them, and this rule serves as it is.) A recursive [Let_cont] whose
   handlers lose parameters: its rule is in
   FlambdaModelLetContRecDroppingSpec.v. A [Let] of another defining
   expression than a [Simple]. Lifted constants around a handler.

   The proofs are in FlambdaModelLetAddedProofs.v, which needs no
   review. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaMapSpec FlambdaValueSpec FlambdaHeapSpec FlambdaSemanticsSpec
  FlambdaExitWorldSpec FlambdaRunUnderSpec FlambdaNominalSpec
  FlambdaWellFormedSpec FlambdaRangeSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaBindingTime FlambdaTypingEnv FlambdaTypingEnvSpec.
From SimplifyPortAgainstModel Require Import FlambdaModelParamsDroppedSpec
  FlambdaModelTagsSpec FlambdaModelExitsSpec.
Import ListNotations.

(* ======================================================================== *)
(* A variable that every start binds                                        *)
(* ======================================================================== *)

(* From every start under [tenv], the machine binds the variable to a
   value of the kind. *)
Definition var_bound_of_kind
    (good : Typing_env.t -> static_env -> env -> Prop) (tenv : Typing_env.t)
    (x : variable) (kind : flambda_kind) : Prop :=
  ∀ (statics : static_env) (vars valuation : env),
    starts good tenv statics vars valuation ->
    ∃ v : value, lookup x vars = Some v ∧ kind_of_value v = kind.

(* A variable in scope in terms is so bound, at the kind of the type
   that the environment has for it. *)
Definition var_bound_of_kind_typed_statement : Prop :=
  ∀ (good : Typing_env.t -> static_env -> env -> Prop) (tenv : Typing_env.t)
    (x : variable) (ty : flambda_type),
    in_scope_in_terms tenv x ->
    Typing_env.find tenv (Name_var x) None = Some ty ->
    var_bound_of_kind good tenv x (FlambdaTypeGrammar.kind ty).

(* ======================================================================== *)
(* The way up                                                               *)
(* ======================================================================== *)

(* The way up, a [Let] added. [e'] is a rebuilding of [e]; the
   variable is bound to a value of the kind from every start, and the
   [Simple] has that value: the [Let] of the variable to the [Simple]
   around [e'] is a rebuilding of [e], under the same environment and
   with the same answers. *)
Definition let_added_rebuilt_statement : Prop :=
  ∀ (good : Typing_env.t -> static_env -> env -> Prop) (tenv : Typing_env.t)
    (after : answers) (x : variable) (kind : flambda_kind) (s : simple)
    (e e' : expr),
    var_bound_of_kind good tenv x kind ->
    simple_as good tenv (Var x) s ->
    rebuilt_under good tenv after e e' ->
    rebuilt_under good tenv after e (Let x kind (Simple s) e').

(* Such a [Let] does not use its variable, where its [Simple] is not
   that variable: a mask that drops the variable fits it
   (FlambdaModelParamsDroppedSpec.mask_fits asks it of each parameter
   that goes). *)
Definition let_added_not_free_statement : Prop :=
  ∀ (x : variable) (kind : flambda_kind) (s : simple) (e' : expr),
    s <> Var x -> ~ var_free_in_expr x (Let x kind (Simple s) e').
