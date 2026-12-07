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


(* The types that Simplify gives tagged and boxed numbers, and their unboxing.

   This file is to be reviewed: the definitions and the statements,
   against middle_end/flambda2/simplify/simplify_unary_primitive.ml
   ([simplify_tag_immediate], [simplify_box_number]) and
   middle_end/flambda2/simplify/unboxing/unboxing_epa.ml ([unbox_arg])
   with unboxers.ml.

   Simplify keeps [Tag_immediate] and [Box_number], and gives the variable
   of the [Let] the type of the tagged immediates, or of the boxed numbers
   of the kind, whose number has the type of the argument. The statements
   say that the value has that type, so that the body may be rewritten
   under the environment with that equation. The type of a boxed number in
   these statements has the allocation mode [Alloc_mode.Heap].

   When the argument is available at a use of a continuation, [unbox_arg]
   asks a prover about its alias type. Where the prover answers a
   [Simple], that is the extra argument; where it answers [Invalid], the
   use is invalid. The statements say that the [Let] of the unboxing
   primitive refines the [Let] of the [Simple], or is equivalent to
   [Invalid], and that the [Simple] may occur in terms. Two examples
   untag a number just tagged and unbox one just boxed.

   In FlambdaSimplifyPrimitivesSpec.v, [argument_type] says that a type is
   the one that the environment gives an argument in scope at the normal
   name mode; in FlambdaSimplifyProjectionsSpec.v, [simple_in_terms] says
   that a [Simple] may occur in terms. [expr_refines_under] is refinement
   in every state that strictly satisfies the typing environment. The
   README.md of middle_end/flambda2/rocq/ explains the terms refinement,
   equivalent and satisfies. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec FlambdaValueSpec FlambdaPrimitive
  FlambdaPrimitiveSpec
  FlambdaSemanticsSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaBindingTime FlambdaEnvAliases
  FlambdaEnvAliasesSpec FlambdaTypingEnv FlambdaTypingEnvSpec
  FlambdaTypingEnvInvariantSpec FlambdaTypingEnvExamplesSpec
  FlambdaTypingEnvRefinementSpec FlambdaProvers
  FlambdaProversSpec FlambdaSimplifyPrimitivesSpec
  FlambdaSimplifyProjectionsSpec.
From OxCamlFlambda2 Require Import FlambdaPrimitiveLawsSpec.
Import ListNotations.

Local Open Scope Z_scope.

(* ======================================================================== *)
(* A number that is tagged                                                  *)
(* ======================================================================== *)

(* [Simplify_unary_primitive.simplify_tag_immediate]: the value of
   [Tag_immediate] has the type of the tagged immediates whose number
   has the type of the argument. *)
Definition tag_immediate_typed_statement : Prop :=
  ∀ (tenv : Typing_env.t) (statics : static_env) (vars : env) (arg : simple)
    (ty : flambda_type) (v : value),
    env_satisfies tenv statics vars ->
    argument_type tenv arg ty ->
    eval_named statics vars (Prim (Unary Tag_immediate) [arg]) = Some v ->
    type_satisfied statics vars v (tag_immediate ty).

(* Hence the body of the [Let] may be rewritten under the environment in
   which [x] is defined with that type. *)
Definition let_tag_immediate_statement : Prop :=
  ∀ (tenv : Typing_env.t) (x : variable) (declared : flambda_kind)
    (arg : simple) (ty : flambda_type) (body body' : expr),
    typing_env_well_formed tenv = true ->
    Typing_env.mem None tenv (Name_var x) = false ->
    argument_type tenv arg ty ->
    let tagged := Prim (Unary Tag_immediate) [arg] in
    expr_refines_under
      (Typing_env.replace_equation
         (Typing_env.add_variable_definition tenv x Value Name_mode.normal)
         (Name_var x) (tag_immediate ty))
      body body' ->
    expr_refines_under tenv (Let x declared tagged body)
      (Let x declared tagged body').

(* ======================================================================== *)
(* A number that is boxed                                                   *)
(* ======================================================================== *)

(* [Simplify_unary_primitive.simplify_box_number]: the value of
   [Box_number] has the type of the boxed numbers of the kind whose
   contents have the type of the argument. *)
Definition box_number_typed_statement : Prop :=
  ∀ (tenv : Typing_env.t) (statics : static_env) (vars : env)
    (kind : boxable_number) (arg : simple) (ty : flambda_type) (v : value),
    env_satisfies tenv statics vars ->
    argument_type tenv arg ty ->
    eval_named statics vars (Prim (Unary (Box_number kind)) [arg]) = Some v ->
    type_satisfied statics vars v (box_number kind ty Alloc_mode.Heap).

(* As [let_tag_immediate_statement], for [Box_number]. *)
Definition let_box_number_statement : Prop :=
  ∀ (tenv : Typing_env.t) (x : variable) (declared : flambda_kind)
    (kind : boxable_number) (arg : simple) (ty : flambda_type)
    (body body' : expr),
    typing_env_well_formed tenv = true ->
    Typing_env.mem None tenv (Name_var x) = false ->
    argument_type tenv arg ty ->
    let boxed := Prim (Unary (Box_number kind)) [arg] in
    expr_refines_under
      (Typing_env.replace_equation
         (Typing_env.add_variable_definition tenv x Value Name_mode.normal)
         (Name_var x) (box_number kind ty Alloc_mode.Heap))
      body body' ->
    expr_refines_under tenv (Let x declared boxed body)
      (Let x declared boxed body').

(* ======================================================================== *)
(* The number inside                                                        *)
(* ======================================================================== *)

(* The [Simple] that the two provers answer at the normal name mode
   may occur in terms. *)
(* CR-someday mshinwell: [unboxing_provers_answer_in_terms_statement] and
   those after it leave out the choice of parameters to unbox, the extra
   parameters and arguments, poison arguments, and the inverse equations
   Simplify can record for common subexpressions. *)
Definition unboxing_provers_answer_in_terms_statement : Prop :=
  answer_in_terms
    (fun tenv t => Provers.meet_tagging_of_simple tenv Name_mode.normal t)
  ∧ ∀ kind : boxable_number,
      answer_in_terms
        (fun tenv t =>
           Provers.meet_boxed_number_containing_simple kind tenv
             Name_mode.normal t).

(* [Unboxing_epa.unbox_arg] with [Unboxers.Immediate.unboxer]: where
   [Provers.meet_tagging_of_simple] answers a [Simple] for the alias type
   of the argument, the [Let] of [Untag_immediate] on the argument refines
   the [Let] of that [Simple]; where it answers [Invalid], the [Let] is
   equivalent to [Invalid]. The prover looks at the numbers of a variant,
   so the statement assumes [types_well_formed]
   (FlambdaTypingEnvInvariantSpec.v). *)
(* CR-someday mshinwell: At [Untag_immediate] and [Unbox_number], Simplify
   meets the type of the argument with a shape and tries to reify the
   result; these statements are of the prover at continuation arguments. *)
Definition let_untag_immediate_statement : Prop :=
  ∀ (tenv : Typing_env.t) (x : variable) (declared : flambda_kind)
    (arg : simple) (body : expr),
    simple_in_terms tenv arg ->
    types_well_formed tenv ->
    let untagged := Prim (Unary Untag_immediate) [arg] in
    match
      Provers.meet_tagging_of_simple tenv Name_mode.normal
        (alias_type_of Value arg)
    with
    | Some (Meet_shortcut.Known_result s) =>
      expr_refines_under tenv (Let x declared untagged body)
        (Let x declared (Simple s) body)
    | Some Meet_shortcut.Invalid =>
      expr_equivalent_under tenv (Let x declared untagged body) Invalid
    (* CR-someday mshinwell: [let_untag_immediate_statement] leaves out
       [Need_meet], where the compiler binds a new variable to
       [Untag_immediate] on the argument, and [None], where the model's
       prover gives no answer. *)
    | Some Meet_shortcut.Need_meet | None => True
    end.

(* The same with the unboxers of the nine boxed numbers:
   [Provers.meet_boxed_number_containing_simple] and [Unbox_number]
   of the kind. *)
Definition let_unbox_number_statement : Prop :=
  ∀ (tenv : Typing_env.t) (x : variable) (declared : flambda_kind)
    (kind : boxable_number) (arg : simple) (body : expr),
    simple_in_terms tenv arg ->
    let unboxed := Prim (Unary (Unbox_number kind)) [arg] in
    match
      Provers.meet_boxed_number_containing_simple kind tenv Name_mode.normal
        (alias_type_of Value arg)
    with
    | Some (Meet_shortcut.Known_result s) =>
      expr_refines_under tenv (Let x declared unboxed body)
        (Let x declared (Simple s) body)
    | Some Meet_shortcut.Invalid =>
      expr_equivalent_under tenv (Let x declared unboxed body) Invalid
    (* CR-someday mshinwell: [let_unbox_number_statement] leaves out
       [Need_meet], where the compiler binds a new variable to
       [Unbox_number] on the argument, and [None], where the model's prover
       gives no answer. *)
    | Some Meet_shortcut.Need_meet | None => True
    end.

(* ======================================================================== *)
(* Examples                                                                 *)
(* ======================================================================== *)

(* The variables are those of FlambdaTypingEnvExamplesSpec.v. *)

(* The environment in which [x] is defined at a kind and nothing more
   is known of it, as for a parameter. *)
Definition example_number_env (kind : flambda_kind) : Typing_env.t :=
  Typing_env.add_definitions_of_params Typing_env.create [(example_x, kind)].

(* [let p = Tag_immediate x in let q = Untag_immediate p in
   apply_cont k q], for a naked immediate [x]. [p] has the type of the
   tagged immediates whose number is [x], so the prover answers [x] for
   the number in [p]: [q] is bound to [x], and [k] is applied to [x]. *)
Definition example_untag_of_tag_statement : Prop :=
  ∀ k : continuation,
    let tagged := Prim (Unary Tag_immediate) [Var example_x] in
    expr_refines_under (example_number_env naked_immediate_kind)
      (Let example_p Value tagged
         (Let example_q naked_immediate_kind
            (Prim (Unary Untag_immediate) [Var example_p])
            (Apply_cont (Apply_cont_expr k [Var example_q] None))))
      (Let example_p Value tagged
         (Let example_q naked_immediate_kind (Simple (Var example_x))
            (Apply_cont (Apply_cont_expr k [Var example_x] None)))).

(* [let p = Box_number x in let q = Unbox_number p in apply_cont k q],
   for a naked float [x]. *)
Definition example_unbox_of_box_statement : Prop :=
  ∀ k : continuation,
    let float := Naked_number Kind_naked_float in
    let boxed := Prim (Unary (Box_number Boxable_naked_float)) [Var example_x]
    in
    expr_refines_under (example_number_env float)
      (Let example_p Value boxed
         (Let example_q float
            (Prim (Unary (Unbox_number Boxable_naked_float)) [Var example_p])
            (Apply_cont (Apply_cont_expr k [Var example_q] None))))
      (Let example_p Value boxed
         (Let example_q float (Simple (Var example_x))
            (Apply_cont (Apply_cont_expr k [Var example_x] None)))).
