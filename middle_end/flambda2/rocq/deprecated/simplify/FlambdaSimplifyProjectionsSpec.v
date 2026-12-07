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


(* Loads and projections rewritten to a [Simple], and the type of a new block.

   This file is to be reviewed: the definitions and the statements,
   against middle_end/flambda2/simplify/simplify_unary_primitive.ml
   ([simplify_immutable_block_load], [simplify_project_function_slot],
   [simplify_project_value_slot]) and simplify_variadic_primitive.ml
   ([simplify_make_block]). [argument_type] and the rewrites to a constant
   and to [Invalid] are in FlambdaSimplifyPrimitivesSpec.v.

   Where a prover answers a [Simple] for a field of a block, for a closure
   of a set or for the contents of a value slot, the statements here say that
   the [Let] of the load or projection refines the [Let] of that [Simple], in
   the states that satisfy the typing environment strictly. Where it answers
   [Invalid], the [Let] is equivalent to [Invalid] in those states. Simplify
   gives the variable the alias type of the [Simple]
   ([let_simple_refines_under_statement]). For a value slot it first
   simplifies a coercion other than the identity; the model has no coercions.

   Simplify asks the provers at the name mode of the variable of the [Let];
   the model asks at the normal name mode. A [Simple] answered there may occur
   in terms ([provers_answer_in_terms_statement]), so it has in the machine
   the value that a valuation that agrees with the machine on the variables
   in scope gives it.

   In [let_make_block_statement] the allocation stays, and the body may be
   rewritten under the type of the new block.

   The proofs, in FlambdaSimplifyProjectionsProofs.v, need no review. The
   README.md of middle_end/flambda2/rocq/ explains refinement and valuation. *)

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
  FlambdaProversSpec FlambdaSimplifyPrimitivesSpec.
Import ListNotations.

Local Open Scope Z_scope.

(* ======================================================================== *)
(* A [Simple] that may occur in terms                                       *)
(* ======================================================================== *)

(* A [Simple] may occur in a term simplified under the environment: it
   is a constant, a symbol, or a variable in scope at the normal name
   mode. *)
Definition simple_in_terms (tenv : Typing_env.t) (s : simple) : Prop :=
  ∀ x : variable, s = Var x -> in_scope_in_terms tenv x.

(* Such a [Simple] has in the machine the value that it has in a valuation
   that agrees with the machine on the variables in scope
   ([agrees_in_terms]). *)
Definition simple_in_terms_agrees_statement : Prop :=
  ∀ (tenv : Typing_env.t) (valuation vars : env) (s : simple),
    agrees_in_terms tenv valuation vars ->
    simple_in_terms tenv s ->
    eval_simple vars s = eval_simple valuation s.

(* Where the environment finds the name mode of [s] itself, the canonical
   element that it answers at the normal name mode may occur in terms. *)
Definition canonical_simple_in_terms_statement : Prop :=
  ∀ (tenv : Typing_env.t) (s canonical : simple),
    Typing_env.get_canonical_simple_exn tenv (Some Name_mode.normal) None s
    = Some (Some canonical) ->
    simple_in_terms tenv canonical.

(* The [Simple] that a meet shortcut answers may occur in terms. *)
Definition answer_in_terms
    (prover : Typing_env.t -> flambda_type -> option (Meet_shortcut.t simple))
    : Prop :=
  ∀ (tenv : Typing_env.t) (t : flambda_type) (s : simple),
    prover tenv t = Some (Meet_shortcut.Known_result s) ->
    simple_in_terms tenv s.

(* The [Simple] that each of the three provers answers at the normal name
   mode may occur in terms. *)
Definition provers_answer_in_terms_statement : Prop :=
  (∀ (field_kind : flambda_kind) (field_index : nat),
    answer_in_terms
      (fun tenv t =>
         Provers.meet_block_field_simple tenv Name_mode.normal field_kind t
           field_index))
  ∧ (∀ move_to : function_slot,
      answer_in_terms
        (fun tenv t =>
           Provers.meet_project_function_slot_simple tenv Name_mode.normal t
             move_to))
  ∧ ∀ (slot : value_slot) (value_slot_kind : flambda_kind),
      answer_in_terms
        (fun tenv t =>
           Provers.meet_project_value_slot_simple tenv Name_mode.normal t
             slot value_slot_kind).

(* ======================================================================== *)
(* The conclusion                                                           *)
(* ======================================================================== *)

(* If every run of the defining expression ([exec_named]) with a result, in
   a state that satisfies the environment strictly, gives the value of [s] and
   changes neither heap nor read record, its [Let] refines the [Let] of [s]. *)
Definition let_simple_statement : Prop :=
  ∀ (tenv : Typing_env.t) (x : variable) (declared : flambda_kind)
    (defining_expr : named) (s : simple) (body : expr),
    (∀ (statics : static_env) (hp hp' : heap) (rd rd' : read_record)
       (vars : env) (v : value),
      env_satisfies_strictly tenv statics vars ->
      exec_named statics hp rd vars defining_expr = Some (v, hp', rd') ->
      eval_simple vars s = Some v ∧ hp' = hp ∧ rd' = rd) ->
    expr_refines_under tenv (Let x declared defining_expr body)
      (Let x declared (Simple s) body).

(* ======================================================================== *)
(* A load from a block                                                      *)
(* ======================================================================== *)

(* [Simplify_unary_primitive.simplify_immutable_block_load0] asks the prover
   at the result kind of the load; the model asks at the kind value. A load
   at a field below zero has no value, and the model asks about field zero. *)
(* CR-someday mshinwell: [let_block_load_statement] leaves out what Simplify
   can record at a load: a symbol projection, below the top level of the
   unit, and an equation by which an immutable block is reused. *)
Definition let_block_load_statement : Prop :=
  ∀ (tenv : Typing_env.t) (x : variable) (declared : flambda_kind)
    (kind : block_access_kind) (mut : mutability) (field : Z) (arg : simple)
    (ty : flambda_type) (body : expr),
    (* CR-someday mshinwell: [mut <> Mutable] leaves out the loads marked
       [Mutable], which Simplify gives to [simplify_mutable_block_load]; that
       function asks no prover. *)
    mut <> Mutable ->
    argument_type tenv arg ty ->
    let load := Prim (Unary (Block_load kind mut field)) [arg] in
    match
      Provers.meet_block_field_simple tenv Name_mode.normal Value ty
        (Z.to_nat field)
    with
    | Some (Meet_shortcut.Known_result s) =>
      expr_refines_under tenv (Let x declared load body)
        (Let x declared (Simple s) body)
    | Some Meet_shortcut.Invalid =>
      expr_equivalent_under tenv (Let x declared load body) Invalid
    (* CR-someday mshinwell: Where the prover answers [Need_meet] or [None],
       this arm, and the same arm of the two statements on projections from
       a closure below, is [True]. At [Need_meet] Simplify meets the type of
       the argument with a type that names the variable of the [Let]
       ([Simplify_common.simplify_projection]). *)
    | Some Meet_shortcut.Need_meet | None => True
    end.

(* ======================================================================== *)
(* The projections from a closure                                           *)
(* ======================================================================== *)

(* [Simplify_unary_primitive.simplify_project_function_slot]. *)
Definition let_project_function_slot_statement : Prop :=
  ∀ (tenv : Typing_env.t) (x : variable) (declared : flambda_kind)
    (move_from move_to : function_slot) (closure : simple)
    (ty : flambda_type) (body : expr),
    argument_type tenv closure ty ->
    let projection := Project_function_slot move_from move_to closure in
    match
      Provers.meet_project_function_slot_simple tenv Name_mode.normal ty
        move_to
    with
    | Some (Meet_shortcut.Known_result s) =>
      expr_refines_under tenv (Let x declared projection body)
        (Let x declared (Simple s) body)
    | Some Meet_shortcut.Invalid =>
      expr_equivalent_under tenv (Let x declared projection body) Invalid
    | Some Meet_shortcut.Need_meet | None => True
    end.

(* [Simplify_unary_primitive.simplify_project_value_slot]. The statement
   assumes that in a state that satisfies the environment strictly, any value
   of the projection has [value_slot_kind], the kind asked of the prover. *)
(* CR mshinwell: the premise on the kind is not one that Simplify
   checks, and nothing in the model gives it: a value slot of the
   model has no kind, and a set of closures may have contents of any
   kind in a slot. Without it the conclusion on [Invalid] is false:
   the prover, asked at the kind value about a closure whose slot
   holds a naked float, answers [Invalid], and the projection has
   that float for value (FlambdaProversExamplesSpec.v). The premise
   holds where the terms respect the kinds of the value slots, which
   is for the rulings on kinds. Discrepancy T6-4. *)
Definition let_project_value_slot_statement : Prop :=
  ∀ (tenv : Typing_env.t) (x : variable) (declared : flambda_kind)
    (project_from : function_slot) (slot : value_slot)
    (value_slot_kind : flambda_kind) (closure : simple) (ty : flambda_type)
    (body : expr),
    argument_type tenv closure ty ->
    let projection := Project_value_slot_from project_from slot closure in
    (∀ (statics : static_env) (vars : env) (v : value),
      env_satisfies_strictly tenv statics vars ->
      eval_named statics vars projection = Some v ->
      kind_of_value v = value_slot_kind) ->
    match
      Provers.meet_project_value_slot_simple tenv Name_mode.normal ty slot
        value_slot_kind
    with
    | Some (Meet_shortcut.Known_result s) =>
      expr_refines_under tenv (Let x declared projection body)
        (Let x declared (Simple s) body)
    | Some Meet_shortcut.Invalid =>
      expr_equivalent_under tenv (Let x declared projection body) Invalid
    | Some Meet_shortcut.Need_meet | None => True
    end.

(* ======================================================================== *)
(* A block that is made                                                     *)
(* ======================================================================== *)

(* The value of an argument has its type, with the variables of the machine
   as the valuation, under [env_satisfies], which exempts poison.
   [argument_type_satisfied_statement] is the strict form, under a valuation. *)
Definition argument_type_in_machine_statement : Prop :=
  ∀ (tenv : Typing_env.t) (statics : static_env) (vars : env) (arg : simple)
    (ty : flambda_type) (v : value),
    env_satisfies tenv statics vars ->
    argument_type tenv arg ty ->
    eval_simple vars arg = Some v ->
    type_satisfied statics vars v ty.

(* The variables of the type of an argument may occur in terms. *)
Definition argument_type_in_scope_statement : Prop :=
  ∀ (tenv : Typing_env.t) (arg : simple) (ty : flambda_type) (y : variable),
    argument_type tenv arg ty ->
    y ∈ free_variables ty ->
    in_scope_in_terms tenv y.

(* The type that [Simplify_variadic_primitive.simplify_make_block] gives
   the variable of a [Make_block] of an immutable block of values on the heap:
   the blocks of the tag whose fields have the types of the arguments. *)
Definition make_block_type (tag : Z) (tys : list flambda_type)
    : flambda_type :=
  immutable_block false tag (Scannable Value_only) Alloc_mode.Heap tys.

(* The value of the primitive has that type. *)
Definition make_block_typed_statement : Prop :=
  ∀ (tenv : Typing_env.t) (statics : static_env) (vars : env) (tag : Z)
    (args : list simple) (tys : list flambda_type) (v : value),
    env_satisfies tenv statics vars ->
    Forall2 (argument_type tenv) args tys ->
    (* CR-someday mshinwell: [tag < no_scan_tag] leaves out the blocks of a
       tag that is not scanned, here and in [let_make_block_statement]. The
       machine makes them; the compiler's blocks of values are scanned. *)
    tag < no_scan_tag ->
    eval_named statics vars
      (Prim (Variadic (Make_block (Block_kind_values tag))) args)
    = Some v ->
    type_satisfied statics vars v (make_block_type tag tys).

(* So the body may be rewritten under the environment that gives the variable
   that type. Simplify also meets each argument that is a variable with the
   subkind of its field, which the model's primitive does not give. *)
Definition let_make_block_statement : Prop :=
  ∀ (tenv : Typing_env.t) (x : variable) (declared : flambda_kind) (tag : Z)
    (args : list simple) (tys : list flambda_type) (body body' : expr),
    typing_env_well_formed tenv = true ->
    Typing_env.mem None tenv (Name_var x) = false ->
    Forall2 (argument_type tenv) args tys ->
    tag < no_scan_tag ->
    let make_block :=
      Prim (Variadic (Make_block (Block_kind_values tag))) args
    in
    expr_refines_under
      (Typing_env.replace_equation
         (Typing_env.add_variable_definition tenv x Value Name_mode.normal)
         (Name_var x) (make_block_type tag tys))
      body body' ->
    expr_refines_under tenv (Let x declared make_block body)
      (Let x declared make_block body').

(* ======================================================================== *)
(* An example                                                               *)
(* ======================================================================== *)

(* The variables are those of FlambdaTypingEnvExamplesSpec.v. *)

(* The environment in which [example_x] and [example_y] are defined at the
   kind value and nothing more is known of them, as for the parameters of a
   continuation or of a function. *)
Definition example_pair_env : Typing_env.t :=
  Typing_env.add_definitions_of_params Typing_env.create
    [(example_x, Value); (example_y, Value)].

(* The first field of the pair of [example_x] and [example_y] just made is
   [example_x]: [example_q] may be bound to [example_x] instead of the load,
   and the continuation applied to [example_x]. *)
Definition example_first_of_pair_statement : Prop :=
  ∀ k : continuation,
    let pair :=
      Prim (Variadic (Make_block (Block_kind_values 0)))
        [Var example_x; Var example_y]
    in
    expr_refines_under example_pair_env
      (Let example_p Value pair
         (Let example_q Value
            (Prim
               (Unary
                  (Block_load (Block_access_values (Some 0) (Some 2) Any_value)
                     Immutable 0))
               [Var example_p])
            (Apply_cont (Apply_cont_expr k [Var example_q] None))))
      (Let example_p Value pair
         (Let example_q Value (Simple (Var example_x))
            (Apply_cont (Apply_cont_expr k [Var example_x] None)))).
