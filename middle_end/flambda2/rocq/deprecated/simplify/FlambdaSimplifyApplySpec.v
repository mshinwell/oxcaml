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


(* An indirect call of unknown arity can become direct if its code is known.

   This file is to be reviewed: the definitions and the statements,
   against middle_end/flambda2/simplify/simplify_apply_expr.ml
   ([simplify_apply_shared], [simplify_function_call],
   [simplify_direct_function_call]) and, for the type of a closure
   that is made, simplify_set_of_closures.ml. Refinement relative to a
   typing environment is FlambdaTypingEnvRefinementSpec.v; the type of
   an argument and the function that computes it are
   FlambdaSimplifyPrimitivesSpec.v; the provers and what their answers
   mean are FlambdaProvers.v and FlambdaProversSpec.v; what a call
   does is FlambdaSemanticsApplySpec.v ([call_function]).

   Where the environment knows the callee and every argument, the
   rewrite replaces them by their canonical elements: the representatives
   that the environment gives them among their aliases. For an indirect
   call of unknown arity it also uses the type of the callee to choose the
   call kind. Neither step changes the arities. Their composition,
   [simplify_apply], gives a call equivalent to the original in states
   that satisfy the typing environment strictly, and it commutes with
   renaming.

   The prover asked. Simplify asks [Provers.meet_single_closures_entry].
   Here [Provers.prove_single_closures_entry] can give the function slot
   and the code of the closure, and then the direct call of that code is
   equivalent by [apply_indirect_known_statement] (FlambdaInlineSpec.v).
   The prover takes the code id to be that of the closure itself,
   whatever the age of the code ([single_closures_entry_holds],
   FlambdaProversSpec.v), and the model uses it without a lookup of code
   metadata.

   The file also gives the type of a closure bound by a [Let], and three
   examples of calls. The README.md of middle_end/flambda2/rocq/ explains
   equivalence and refinement.
   The proofs are in FlambdaSimplifyApplyProofs.v, which needs no
   review. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec FlambdaValueSpec FlambdaSemanticsSpec
  FlambdaNominalSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaTypeRenameSpec FlambdaBindingTime
  FlambdaEnvAliases FlambdaEnvAliasesSpec FlambdaTypingEnv
  FlambdaTypingEnvSpec FlambdaTypingEnvInvariantSpec FlambdaEnvRenameSpec
  FlambdaTypingEnvExamplesSpec FlambdaTypingEnvRefinementSpec
  FlambdaProvers FlambdaProversSpec FlambdaSimplifyPrimitivesSpec.
Import ListNotations.

Local Open Scope Z_scope.

(* ======================================================================== *)
(* From the type of the callee to its code                                  *)
(* ======================================================================== *)

(* Suppose the state satisfies the typing environment strictly and the callee
   evaluates to a value. If the prover identifies the code from the callee's
   type, that value denotes a closure of the identified code. *)
Definition callee_code_proved_statement : Prop :=
  ∀ (tenv : Typing_env.t) (statics : static_env) (vars : env)
    (callee : simple) (ty : flambda_type) (slot : function_slot)
    (alloc_mode : Alloc_mode.t) (entry : closures_entry)
    (function_type : function_type) (v : value),
    env_satisfies_strictly tenv statics vars ->
    argument_type tenv callee ty ->
    Provers.prove_single_closures_entry tenv ty
    = Some
        (Proof_of_property.Proved (slot, alloc_mode, entry, function_type)) ->
    eval_simple vars callee = Some v ->
    ∃ value_slots : list (value_slot * value),
      closure_of statics v
      = Some (function_type_code_id function_type, value_slots).

(* ======================================================================== *)
(* The call                                                                 *)
(* ======================================================================== *)

(* A call with another call kind. *)
Definition with_call_kind (ap : apply_expr) (kind : call_kind) : apply_expr :=
  Apply_expr (ap_callee ap) kind (ap_args ap) (ap_continuation ap)
    (ap_exn_continuation ap) (ap_exn_extra_args ap) (ap_args_arity ap)
    (ap_return_arity ap).

(* A call with another callee and other arguments. *)
Definition with_callee_and_args (ap : apply_expr) (callee : simple)
    (args : list simple) : apply_expr :=
  Apply_expr (Some callee) (ap_call_kind ap) args (ap_continuation ap)
    (ap_exn_continuation ap) (ap_exn_extra_args ap) (ap_args_arity ap)
    (ap_return_arity ap).

(* [Simplify_apply_expr.simplify_direct_function_call]: if the prover
   identifies the code from the callee's type, an indirect call of unknown
   arity is equivalent under the environment to a direct call of that code. *)
Definition apply_direct_proved_statement : Prop :=
  ∀ (tenv : Typing_env.t) (ap : apply_expr) (callee : simple)
    (ty : flambda_type) (slot : function_slot) (alloc_mode : Alloc_mode.t)
    (entry : closures_entry) (function_type : function_type),
    ap_call_kind ap = Indirect_unknown_arity ->
    ap_callee ap = Some callee ->
    argument_type tenv callee ty ->
    Provers.prove_single_closures_entry tenv ty
    = Some
        (Proof_of_property.Proved (slot, alloc_mode, entry, function_type)) ->
    expr_equivalent_under tenv (Apply ap)
      (Apply
         (with_call_kind ap (Direct (function_type_code_id function_type)))).

(* [Simplify_apply_expr.simplify_apply_shared]: replacing the callee
   and the arguments by their canonical elements gives a call equivalent
   under the typing environment. *)
Definition apply_canonical_statement : Prop :=
  ∀ (tenv : Typing_env.t) (ap : apply_expr) (callee callee' : simple)
    (args : list simple),
    ap_callee ap = Some callee ->
    canonical_in_terms tenv callee callee' ->
    Forall2 (canonical_in_terms tenv) (ap_args ap) args ->
    expr_equivalent_under tenv (Apply ap)
      (Apply (with_callee_and_args ap callee' args)).

(* ======================================================================== *)
(* The function                                                             *)
(* ======================================================================== *)

(* The call kind that the type of the callee gives a call: the direct
   call of the code answered, where the call is indirect of unknown
   arity and the prover proves an entry. Every other call keeps its kind. *)
(* CR mshinwell: Simplify asks the meet shortcut
   [Provers.meet_single_closures_entry] here, and this asks
   [Provers.prove_single_closures_entry] ("The prover asked", in the
   header). So a call whose callee may be null is left indirect, and
   no call becomes [Invalid]. The choice was made so that the
   statement does not rest on what a call does of a callee that is
   not a closure, which changes when a partial application becomes a
   value that may be called. *)
Definition direct_call_kind (tenv : Typing_env.t) (ap : apply_expr)
    : call_kind :=
  match ap_call_kind ap with
  | Direct code => Direct code
  | Indirect_unknown_arity =>
    match ap_callee ap with
    | Some callee =>
      match simplify_simple tenv callee with
      | Some (ty, _) =>
        match Provers.prove_single_closures_entry tenv ty with
        | Some (Proof_of_property.Proved (_, _, _, function_type)) =>
          Direct (function_type_code_id function_type)
        | Some Proof_of_property.Unknown | None => Indirect_unknown_arity
        end
      | None => Indirect_unknown_arity
      end
    | None => Indirect_unknown_arity
    end
  | Indirect_known_arity code_ids => Indirect_known_arity code_ids
  end.

(* The call with its callee and arguments replaced by their canonical
   elements, where the environment knows them all; otherwise the call
   as it is. *)
Definition canonical_apply (tenv : Typing_env.t) (ap : apply_expr)
    : apply_expr :=
  match ap_callee ap with
  | Some callee =>
    match simplify_simple tenv callee, simplify_simples tenv (ap_args ap) with
    | Some (_, callee'), Some answers =>
      with_callee_and_args ap callee' (map snd answers)
    | _, _ => ap
    end
  | None => ap
  end.

(* A call rewritten from the types: the call kind, then the canonical
   elements. *)
(* CR-someday mshinwell: [simplify_apply] leaves out what Simplify does at a
   call: rejecting it on argument kinds, adapting a tupled call, splitting an
   over-application, making a closure of a partial application. *)
Definition simplify_apply (tenv : Typing_env.t) (ap : apply_expr) : expr :=
  Apply (canonical_apply tenv (with_call_kind ap (direct_call_kind tenv ap))).

(* What [simplify_apply] answers is equivalent to the call under the
   environment. *)
Definition simplify_apply_equivalent_under_statement : Prop :=
  ∀ (tenv : Typing_env.t) (ap : apply_expr),
    expr_equivalent_under tenv (Apply ap) (simplify_apply tenv ap).

(* So it refines the call under the environment. *)
Definition simplify_apply_refines_under_statement : Prop :=
  ∀ (tenv : Typing_env.t) (ap : apply_expr),
    expr_refines_under tenv (Apply ap) (simplify_apply tenv ap).

(* The function commutes with renaming. *)
Definition simplify_apply_rename_statement : Prop :=
  ∀ (r : renaming) (tenv : Typing_env.t) (ap : apply_expr),
    simplify_apply (rename_typing_env r tenv) (rename_apply r ap)
    = rename_expr r (simplify_apply tenv ap).

(* ======================================================================== *)
(* A closure that is made                                                   *)
(* ======================================================================== *)

(* The closure at [slot] of a set with exactly the functions and code ids
   of [function_decls]; each pair of [combine slots tys] gives a value slot
   its type. The type gives no closure aliases and allows heap or local
   allocation. *)
(* CR-someday mshinwell: [closure_of_set_type] gives less than Simplify,
   whose type makes each closure of the set an alias of the name bound to
   it and knows the allocation mode. *)
Definition closure_of_set_type (slot : function_slot)
    (function_decls : list (function_slot * code_id))
    (slots : list value_slot) (tys : list flambda_type) : flambda_type :=
  exactly_this_closure slot
    (map_values (fun code => Or_unknown.Known (Function_type code))
       function_decls)
    [] (combine slots tys) Alloc_mode.Heap_or_local.

(* The same type for a set of one function. *)
Definition set_of_closures_type (code : code_id) (slots : list value_slot)
    (tys : list flambda_type) : flambda_type :=
  closure_of_set_type unnamed_function_slot [(unnamed_function_slot, code)]
    slots tys.

(* In a state that satisfies the environment, the value of the defining
   expression has that type, where [tys] are the types of the [Simple]s
   of the value slots. *)
Definition closure_of_set_typed_statement : Prop :=
  ∀ (tenv : Typing_env.t) (statics : static_env) (vars : env)
    (slot : function_slot) (function_decls : list (function_slot * code_id))
    (value_slots : list (value_slot * simple)) (tys : list flambda_type)
    (v : value),
    env_satisfies tenv statics vars ->
    Forall2 (argument_type tenv) (map snd value_slots) tys ->
    eval_named statics vars (Closure_of_set slot function_decls value_slots)
    = Some v ->
    type_satisfied statics vars v
      (closure_of_set_type slot function_decls (map fst value_slots) tys).

Definition set_of_closures_typed_statement : Prop :=
  ∀ (tenv : Typing_env.t) (statics : static_env) (vars : env)
    (code : code_id) (value_slots : list (value_slot * simple))
    (tys : list flambda_type) (v : value),
    env_satisfies tenv statics vars ->
    Forall2 (argument_type tenv) (map snd value_slots) tys ->
    eval_named statics vars (Set_of_closures code value_slots) = Some v ->
    type_satisfied statics vars v
      (set_of_closures_type code (map fst value_slots) tys).

(* Each free variable of the closure type is free in some type of [tys]. *)
Definition closure_of_set_type_free_variables_statement : Prop :=
  ∀ (slot : function_slot) (function_decls : list (function_slot * code_id))
    (slots : list value_slot) (tys : list flambda_type) (y : variable),
    y ∈ free_variables (closure_of_set_type slot function_decls slots tys) ->
    ∃ ty : flambda_type, ty ∈ tys ∧ y ∈ free_variables ty.

(* Renaming the type renames the types of the value slots. *)
Definition closure_of_set_type_rename_statement : Prop :=
  ∀ (r : renaming) (slot : function_slot)
    (function_decls : list (function_slot * code_id))
    (slots : list value_slot) (tys : list flambda_type),
    rename_type r (closure_of_set_type slot function_decls slots tys)
    = closure_of_set_type slot function_decls slots (map (rename_type r) tys).

(* Suppose the environment is well formed, does not bind the variable and
   gives each slot operand its type in [tys]. A refinement of the body
   under the environment that gives the variable the closure type is a
   refinement of the whole [Let]. *)
Definition let_closure_of_set_statement : Prop :=
  ∀ (tenv : Typing_env.t) (x : variable) (declared : flambda_kind)
    (slot : function_slot) (function_decls : list (function_slot * code_id))
    (value_slots : list (value_slot * simple)) (tys : list flambda_type)
    (body body' : expr),
    typing_env_well_formed tenv = true ->
    Typing_env.mem None tenv (Name_var x) = false ->
    Forall2 (argument_type tenv) (map snd value_slots) tys ->
    let closure := Closure_of_set slot function_decls value_slots in
    expr_refines_under
      (Typing_env.replace_equation
         (Typing_env.add_variable_definition tenv x Value Name_mode.normal)
         (Name_var x)
         (closure_of_set_type slot function_decls (map fst value_slots) tys))
      body body' ->
    expr_refines_under tenv (Let x declared closure body)
      (Let x declared closure body').

Definition let_set_of_closures_statement : Prop :=
  ∀ (tenv : Typing_env.t) (x : variable) (declared : flambda_kind)
    (code : code_id) (value_slots : list (value_slot * simple))
    (tys : list flambda_type) (body body' : expr),
    typing_env_well_formed tenv = true ->
    Typing_env.mem None tenv (Name_var x) = false ->
    Forall2 (argument_type tenv) (map snd value_slots) tys ->
    let closure := Set_of_closures code value_slots in
    expr_refines_under
      (Typing_env.replace_equation
         (Typing_env.add_variable_definition tenv x Value Name_mode.normal)
         (Name_var x) (set_of_closures_type code (map fst value_slots) tys))
      body body' ->
    expr_refines_under tenv (Let x declared closure body)
      (Let x declared closure body').

(* ======================================================================== *)
(* Examples                                                                 *)
(* ======================================================================== *)

(* The argument, the closure, the pair and the variable that is
   called; the code of the closure and its value slot. *)
Definition call_x : variable := 1%positive.
Definition call_g : variable := 2%positive.
Definition call_p : variable := 3%positive.
Definition call_h : variable := 4%positive.
Definition call_code : code_id := 1%positive.
Definition call_slot : value_slot := 1%positive.

(* The environment that defines [call_x] at the kind [Value] and knows
   nothing else of it, as for the parameter of a function. *)
Definition call_env : Typing_env.t :=
  Typing_env.add_definitions_of_params Typing_env.create [(call_x, Value)].

(* A call of [callee] on [call_x], that takes one value and returns
   one. *)
Definition call_of (callee : simple) (kind : call_kind)
    (k exn : continuation) : expr :=
  Apply
    (Apply_expr (Some callee) kind [Var call_x] k exn [] [Singleton Value]
       [Singleton Value]).

(* A closure of the code, whose value slot holds [call_x]. *)
Definition call_closure : named :=
  Set_of_closures call_code [(call_slot, Var call_x)].

(* [let f x = let g y = y + x in g x]: a local function called through
   its variable. The variable has the type of the closure, the prover
   proves the entry of that type, and the call becomes direct. *)
Definition example_local_function_statement : Prop :=
  ∀ k exn : continuation,
    expr_refines_under call_env
      (Let call_g Value call_closure (call_of (Var call_g)
        Indirect_unknown_arity k exn))
      (Let call_g Value call_closure
         (call_of (Var call_g) (Direct call_code) k exn)).

(* [let f x = let g y = y + x in let p = (g, x) in (fst p) x]: a
   closure read from a pair. The load becomes [call_g]
   (FlambdaSimplifyProjectionsSpec.v), and the call becomes a direct
   call through [call_g]. *)
Definition example_closure_from_pair_statement : Prop :=
  ∀ k exn : continuation,
    let pair :=
      Prim (Variadic (Make_block (Block_kind_values 0)))
        [Var call_g; Var call_x]
    in
    let load :=
      Prim
        (Unary
           (Block_load (Block_access_values (Some 0) (Some 2) Any_value)
              Immutable 0))
        [Var call_p]
    in
    expr_refines_under call_env
      (Let call_g Value call_closure
         (Let call_p Value pair
            (Let call_h Value load (call_of (Var call_h) Indirect_unknown_arity
              k exn))))
      (Let call_g Value call_closure
         (Let call_p Value pair
            (Let call_h Value (Simple (Var call_g))
               (call_of (Var call_g) (Direct call_code) k exn)))).

(* [let apply h x = h x] inlined at a call [apply g x], where [g] is the
   local function above: a [Let] binds the parameter to [call_g], as
   in the inlined body of FlambdaInlineSpec.v. The call becomes a direct
   call through [call_g]. *)
Definition example_function_argument_statement : Prop :=
  ∀ k exn : continuation,
    expr_refines_under call_env
      (Let call_g Value call_closure
         (Let call_h Value (Simple (Var call_g))
            (call_of (Var call_h) Indirect_unknown_arity k exn)))
      (Let call_g Value call_closure
         (Let call_h Value (Simple (Var call_g))
            (call_of (Var call_g) (Direct call_code) k exn))).
