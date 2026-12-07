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

(* Well-kinded terms, and the mismatches of kinds that have no step.

   This file is to be reviewed: the check ([well_kinded] and what it is
   made of, [well_kinded_unit]) against the places where the compiler
   checks kinds, cited at the definitions; what it is for a state to be
   well-kinded ([state_well_kinded]); [kind_fault]; and the statements.

   A variable of Flambda 2 has a kind ([Variable.kind]), given at its
   binder. Whatever the state, the machine has no step at a call that does
   not agree with the code it calls, at a [Let] of a value of another kind
   than its own, where a handler is applied to values of other kinds than
   its parameters, and where code returns values that do not have the
   kinds of the return arity of the call (decision D81). So the step that
   binds a variable binds it to a value of the kind of its binder. A
   primitive that is not of the heap has no value on arguments of other
   kinds than it takes (FlambdaHeapLawsSpec.exec_prim_kinds_statement).
   Simplify can replace a call or a primitive at mismatched kinds by
   [Invalid], and well-typed programs produce such calls in branches that
   are never run, for one after inlining a match on a GADT whose index has
   layout [any].

   [well_kinded] checks that the kinds that a term carries agree. A unit
   that passes it starts in a well-kinded state. Such a state has no
   [kind_fault], and if a step from it comes to a state, that state is
   well-kinded. Terms that the compiler
   accepts may fail the check (see the CR before [well_kinded]), so it is
   not part of FlambdaWellFormedSpec.well_formed_unit, and no statement
   about the compiler's terms may take it as a premise.

   The README.md of middle_end/flambda2/rocq/ explains the terms has no
   step, way out, run on its own, equivalent and refines. The proofs are
   in FlambdaWellKindedProofs.v, which needs no review. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlOption OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaCode
  FlambdaContainerTypesSpec
  FlambdaHeapSpec FlambdaSemanticsSpec.
From OxCamlFlambda2 Require Import FlambdaPrimitiveLawsSpec FlambdaHeapLawsSpec.
Import ListNotations.

(* ======================================================================== *)
(* What is in scope                                                         *)
(* ======================================================================== *)

(* The variables in scope with their kinds, the continuations in scope
   with the kinds of their parameters, and the kinds of the value slots
   ([Value_slot.kind]). *)
Definition kind_env : Type := finite_map flambda_kind.
Definition arity_env : Type := finite_map (list flambda_kind).
Definition slot_kinds : Type := finite_map flambda_kind.

Definition has_kind (found : option flambda_kind) (kind : flambda_kind)
    : bool :=
  match found with
  | Some kind' => kind_eqb kind' kind
  | None => false
  end.

Definition has_arity (found : option (list flambda_kind))
    (expected : list flambda_kind) : bool :=
  match found with
  | Some found => kinds_eqb found expected
  | None => false
  end.

(* ======================================================================== *)
(* The check of a term                                                      *)
(* ======================================================================== *)

(* [Simple.kind]; [None] for a variable that is not in scope. *)
Definition kind_of_simple (kinds : kind_env) (s : simple)
    : option flambda_kind :=
  match s with
  | Var x => lookup x kinds
  | Symbol _ => Some Value
  | Const c => Some (kind_of_const c)
  end.

Fixpoint kinds_of_simples (kinds : kind_env) (args : list simple)
    : option (list flambda_kind) :=
  match args with
  | [] => Some []
  | s :: args =>
    let* k := kind_of_simple kinds s in
    let* ks := kinds_of_simples kinds args in
    Some (k :: ks)
  end.

(* The kinds of parameters, bound as FlambdaSemanticsStateSpec.bind_params
   binds their values; there must be as many kinds as parameters. *)
Fixpoint bind_param_kinds (params : list variable)
    (params_kinds : list flambda_kind) (kinds : kind_env)
    : option kind_env :=
  match params, params_kinds with
  | [], [] => Some kinds
  | x :: params, k :: params_kinds =>
    bind_param_kinds params params_kinds ((x, k) :: kinds)
  | _, _ => None
  end.

(* The kinds of the parameters of the handlers of a recursive
   [Let_cont]. *)
Definition handler_arities
    (handlers : list (continuation * continuation_handler)) : arity_env :=
  map_values handler_kinds handlers.

Section Checker.

Variable slots : slot_kinds.

(* Each value slot holds a [Simple] in scope, of the kind of the slot. *)
Definition value_slots_well_kinded (kinds : kind_env)
    (value_slots : list (value_slot * simple)) : bool :=
  forallb
    (fun '(slot, s) =>
       match lookup slot slots with
       | Some kind => has_kind (kind_of_simple kinds s) kind
       | None => false
       end)
    value_slots.

(* [Flambda.Named.kind]: the kind of a defining expression, if what it
   reads is in scope and the value slots of a closure are well-kinded. Of a
   primitive, the check takes the result kind, and asks only that the
   arguments are in scope, as it asks of what a slot is projected from (the
   compiler checks the kinds of the arguments in
   [Simplify_primitive.arg_kind_mismatch]). *)
Definition kind_of_named (kinds : kind_env) (defining_expr : named)
    : option flambda_kind :=
  match defining_expr with
  | Simple s => kind_of_simple kinds s
  | Prim p args =>
    let* _ := kinds_of_simples kinds args in
    Some (prim_result_kind p)
  | Set_of_closures _ value_slots | Closure_of_set _ _ value_slots =>
    if value_slots_well_kinded kinds value_slots then Some Value else None
  | Project_value_slot slot closure
  | Project_value_slot_from _ slot closure =>
    let* _ := kind_of_simple kinds closure in
    lookup slot slots
  | Project_function_slot _ _ closure =>
    let* _ := kind_of_simple kinds closure in
    Some Value
  end.

(* The fields of a static block are of kind [Value]: the blocks of the
   model are blocks of values, and the compiler checks a field against the
   kind that the shape of the block gives it. *)
Definition static_const_well_kinded (kinds : kind_env)
    (const : static_const) : bool :=
  match const with
  | Static_const_set_of_closures _ value_slots
  | Static_const_closure_of_set _ _ _ value_slots =>
    value_slots_well_kinded kinds value_slots
  | Static_const_block _ fields =>
    forallb (fun s => has_kind (kind_of_simple kinds s) Value) fields
  | Static_const_immutable_value_array elements =>
    forallb (fun s => has_kind (kind_of_simple kinds s) Value) elements
  | Static_const_boxed_number contents =>
    match kind_of_simple kinds contents with
    | Some kind => is_some (boxable_number_of_kind kind)
    | None => false
    end
  | Static_const_immutable_string _ => true
  end.

(* The continuation that a trap action names is in scope. *)
Definition trap_action_in_scope (conts : arity_env) (ac : apply_cont)
    : bool :=
  match ac_trap_action ac with
  | Some action => is_bound (trap_action_handler action) conts
  | None => true
  end.

(* The arguments are in scope and have the kinds of the parameters of the
   continuation, which is in scope, as is the continuation of the trap
   action. *)
Definition apply_cont_well_kinded (kinds : kind_env) (conts : arity_env)
    (ac : apply_cont) : bool :=
  trap_action_in_scope conts ac
  && match lookup (ac_continuation ac) conts with
     | Some params_kinds =>
       has_arity (kinds_of_simples kinds (ac_args ac)) params_kinds
     | None => false
     end.

(* The arguments and any callee are in scope, whatever their kinds (the
   compiler calls [Provers.wrong_kind] when the callee has the wrong kind).
   The extra arguments of the exception continuation are of the kinds they are
   given with. The return continuation takes the kinds of the return arity,
   flattened to a list of kinds (unarized), and the exception continuation
   one [Value] followed by the kinds of the extra arguments
   ([Exn_continuation.arity]). *)
Definition apply_well_kinded (kinds : kind_env) (conts : arity_env)
    (ap : apply_expr) : bool :=
  match ap_callee ap with
  | Some callee => is_some (kind_of_simple kinds callee)
  | None => true
  end
  && is_some (kinds_of_simples kinds (ap_args ap))
  && has_arity (kinds_of_simples kinds (exn_extra_simples ap))
       (map snd (ap_exn_extra_args ap))
  && has_arity (lookup (ap_continuation ap) conts)
       (unarize (ap_return_arity ap))
  && has_arity (lookup (ap_exn_continuation ap) conts)
       (Value :: map snd (ap_exn_extra_args ap)).

(* CR mshinwell: the check answers no where the kind of a [Let] is not
   that of its defining expression, an argument of an [Apply_cont] is
   not of the kind of the parameter, the scrutinee of a [Switch] is not
   a naked immediate, the return continuation of a call does not take
   what the call says it returns, a value slot holds a [Simple] of
   another kind than the slot's, or a field of a static block is not a
   [Value]. The compiler has a check of its own for each, which stops it
   where Simplify visits the node, so Simplify never makes one of these
   [Invalid]; and no well-typed program is known to produce one. The
   machine is undefined where it executes one of the first three, and
   where a call returns a value of another kind than the handler it
   returns to takes (the CR in FlambdaSemanticsSpec.v); it does not
   test the last two. What is not decided is what they should be: an
   error of the term, as the check has it, which is then a condition
   that some terms the compiler accepts do not meet (it does not visit
   a branch it has removed); or undefined where executed, as the
   machine has the first four. Decision D10. *)

(* The check: the expression is well-kinded under the kinds of the
   variables and of the parameters of the continuations in scope. Each
   condition is one that the compiler checks where it visits the node: the
   kind of a [Let] in [Typing_env.add_variable_definition], the arguments
   of an [Apply_cont] in [Continuation_uses_env.add_continuation_use] and
   [Continuation_uses.add_use], and distinct parameters in
   [Bound_parameters.create] and [Bound_for_function.create]. *)
Fixpoint well_kinded (kinds : kind_env) (conts : arity_env) (e : expr)
    : bool :=
  match e with
  | Let x kind defining_expr body =>
    has_kind (kind_of_named kinds defining_expr) kind
    && well_kinded ((x, kind) :: kinds) conts body
  | Let_set_of_closures bound_vars function_decls value_slots body =>
    value_slots_well_kinded kinds value_slots
    && match
         bind_param_kinds bound_vars (map (fun _ => Value) function_decls)
           kinds
       with
       | Some body_kinds => well_kinded body_kinds conts body
       | None => false
       end
  | Let_static bindings body =>
    forallb (binding_well_kinded kinds) bindings
    && well_kinded kinds conts body
  | Let_cont_non_recursive k h body =>
    handler_well_kinded kinds conts h
    && well_kinded kinds ((k, handler_kinds h) :: conts) body
  | Let_cont_recursive handlers body =>
    forallb
      (fun '(_, h) =>
         handler_well_kinded kinds (handler_arities handlers ++ conts) h)
      handlers
    && well_kinded kinds (handler_arities handlers ++ conts) body
  | Apply ap => apply_well_kinded kinds conts ap
  | Apply_cont ac => apply_cont_well_kinded kinds conts ac
  | Switch scrutinee arms =>
    has_kind (kind_of_simple kinds scrutinee)
      (Naked_number Kind_naked_immediate)
    && forallb (fun arm => apply_cont_well_kinded kinds conts (snd arm)) arms
  | Invalid => true
  end
with handler_well_kinded (kinds : kind_env) (conts : arity_env)
    (h : continuation_handler) : bool :=
  match h with
  | Handler params metadata handler =>
    distinct params
    && match bind_param_kinds params (hm_params_kinds metadata) kinds with
       | Some handler_kinds => well_kinded handler_kinds conts handler
       | None => false
       end
  end
with binding_well_kinded (kinds : kind_env) (binding : static_binding)
    : bool :=
  match binding with
  | Bind_code _ c => code_well_kinded c
  | Bind_deleted_code _ => true
  | Bind_symbol _ const => static_const_well_kinded kinds const
  end
with code_well_kinded (c : code) : bool :=
  match c with
  | Code params my_closure return_continuation exn_continuation metadata
      body =>
    distinct (my_closure :: params)
    && match
         bind_param_kinds params (unarize (cm_params_arity metadata))
           (my_closure_bound (cm_is_my_closure_used metadata) my_closure
              Value)
       with
       | Some body_kinds =>
         well_kinded body_kinds
           [(return_continuation, unarize (cm_result_arity metadata));
            (exn_continuation, [Value])]
           body
       | None => false
       end
  end.

(* ======================================================================== *)
(* Well-kinded units                                                        *)
(* ======================================================================== *)

(* The interface of a unit: its return continuation takes the module
   block and its exception continuation the exception, each one argument
   of kind [Value]. *)
Definition unit_arities (unit_return unit_exn : continuation) : arity_env :=
  [(unit_return, [Value]); (unit_exn, [Value])].

(* The test tool runs the check of a unit, below, on the unit before
   Simplify and on the unit after, prints the two answers, and goes on
   whatever they are (decision D11). It is not part of
   FlambdaValidateSpec.validate_unit, whose statement has no premise
   about kinds. *)

(* A unit is well-kinded when its term is, with no variable in scope and
   its return and exception continuations each taking one [Value]. No
   statement of the tree shows that the units that closure conversion
   builds pass this check. *)
Definition well_kinded_unit (unit_return unit_exn : continuation) (e : expr)
    : bool :=
  well_kinded [] (unit_arities unit_return unit_exn) e.

(* ======================================================================== *)
(* Well-kinded states                                                       *)
(* ======================================================================== *)

(* Every closure in the value holds, in each value slot, a well-kinded
   value of the kind of the slot. The fields of a block and the callee and
   arguments of a partial application are looked into, as a closure may be
   among them. *)
Fixpoint value_well_kinded (v : value) : bool :=
  match v with
  | Value_const _ | Value_symbol _ | Value_boxed_number _
  | Value_location _ =>
    true
  | Value_closure _ value_slots | Value_closure_of_set _ _ value_slots =>
    forallb
      (fun '(slot, v) =>
         has_kind (lookup slot slots) (kind_of_value v)
         && value_well_kinded v)
      value_slots
  | Value_block _ fields | Value_immutable_array fields =>
    forallb value_well_kinded fields
  | Value_partial_application callee args _ =>
    value_well_kinded callee && forallb value_well_kinded args
  end.

Definition env_well_kinded (vars : env) : bool :=
  forallb (fun '(_, v) => value_well_kinded v) vars.

(* The kinds of the variables of an environment: those of their values. *)
Definition kinds_of_env (vars : env) : kind_env :=
  map_values kind_of_value vars.

(* The kinds of the parameters of what a continuation stands for: those of
   a handler, or those that [outer], the interface of the term, gives a way
   out of it. For a way out that [outer] does not bind, the answer only
   makes the function total ([cont_well_kinded] rejects it). Extra
   arguments take the last parameters of the continuation inside; what is
   left of an over-application takes one [Value]; a [Return_at] takes the
   kinds that it keeps. *)
Fixpoint arity_of_cont (outer : arity_env) (c : cont_value)
    : list flambda_kind :=
  match c with
  | Closure h _ _ _ => handler_kinds h
  | Outer k =>
    match lookup k outer with
    | Some params_kinds => params_kinds
    | None => []
    end
  | Extra_args c extra =>
    let params_kinds := arity_of_cont outer c in
    firstn (length params_kinds - length extra) params_kinds
  | Over_application _ _ _ _ _ => [Value]
  | Return_at kinds _ => kinds
  end.

(* The kinds of the parameters of the continuations of an environment;
   one that is not bound is a way out of the term
   (FlambdaSemanticsApplyContSpec.resolve). *)
Definition arities_of_conts (outer : arity_env) (conts : cont_env)
    : arity_env :=
  map_values (arity_of_cont outer) conts ++ outer.

(* A way out of the term must be bound by [outer]. A handler closure keeps
   well-kinded environments under which its handler, and the handlers
   defined with it, are well-kinded. Extra arguments are well-kinded values
   of the kinds of the last parameters of the continuation inside. What is
   left of an over-application keeps well-kinded arguments, a continuation
   that takes the results of the whole call and one that takes one [Value]
   for exceptions. A [Return_at] keeps a well-kinded continuation that
   takes the kinds it keeps. *)
Fixpoint cont_well_kinded (outer : arity_env) (c : cont_value) : bool :=
  match c with
  | Outer k => is_bound k outer
  | Extra_args c extra =>
    cont_well_kinded outer c
    && forallb value_well_kinded extra
    && kinds_eqb (map kind_of_value extra)
         (skipn (length (arity_of_cont outer c) - length extra)
            (arity_of_cont outer c))
  | Closure h vars conts recursive =>
    env_well_kinded vars
    && forallb (fun '(_, c) => cont_well_kinded outer c) conts
    && handler_well_kinded (kinds_of_env vars)
         (handler_arities recursive ++ arities_of_conts outer conts) h
    && forallb
         (fun '(_, h) =>
            handler_well_kinded (kinds_of_env vars)
              (handler_arities recursive ++ arities_of_conts outer conts) h)
         recursive
  | Over_application remaining _ return_arity return_to exn_to =>
    forallb value_well_kinded remaining
    && cont_well_kinded outer return_to
    && cont_well_kinded outer exn_to
    && kinds_eqb (arity_of_cont outer return_to) (unarize return_arity)
    && kinds_eqb (arity_of_cont outer exn_to) [Value]
  | Return_at kinds return_to =>
    cont_well_kinded outer return_to
    && kinds_eqb (arity_of_cont outer return_to) kinds
  end.

Definition conts_well_kinded (outer : arity_env) (conts : cont_env) : bool :=
  forallb (fun '(_, c) => cont_well_kinded outer c) conts.

Definition allocated_well_kinded (allocated : statically_allocated_value)
    : bool :=
  match allocated with
  | Static_closure code value_slots =>
    value_well_kinded (Value_closure code value_slots)
  | Static_closure_of_set slot _ function_decls value_slots =>
    value_well_kinded (Value_closure_of_set slot function_decls value_slots)
  | Static_block _ fields =>
    forallb
      (fun v => kind_eqb (kind_of_value v) Value && value_well_kinded v)
      fields
  | Static_immutable_array elements =>
    forallb
      (fun v => kind_eqb (kind_of_value v) Value && value_well_kinded v)
      elements
  | Static_boxed_number contents =>
    is_some (boxable_number_of_kind (kind_of_value contents))
  | Static_string _ | Static_imported _ => true
  end.

Definition statics_well_kinded (statics : static_env) : bool :=
  forallb (fun '(_, c) => code_well_kinded c) (static_code statics)
  && forallb (fun '(_, allocated) => allocated_well_kinded allocated)
       (static_values statics).

(* Every value that a cell of the heap holds is well-kinded, including
   those that a later write hides, as in FlambdaHeapLawsSpec.heap_values_all.
   Nothing is asked of the kinds of what a cell holds: a load tests the kind
   of what it reads (FlambdaHeapSpec.load_field). *)
Definition heap_well_kinded (hp : heap) : bool :=
  forallb
    (fun binding => forallb value_well_kinded (values_of_cell (snd binding)))
    hp.

(* A state is well-kinded when its expression is well-kinded under the
   kinds of the values of its variables and of the parameters of what its
   continuations stand for, and its values, continuations, static
   environment and heap are well-kinded. *)
Definition state_well_kinded (outer : arity_env) (s : state) : bool :=
  well_kinded (kinds_of_env (state_vars s))
    (arities_of_conts outer (state_conts s)) (state_expr s)
  && env_well_kinded (state_vars s)
  && conts_well_kinded outer (state_conts s)
  && statics_well_kinded (state_statics s)
  && heap_well_kinded (state_heap s).

(* ======================================================================== *)
(* What a well-kinded state cannot do                                       *)
(* ======================================================================== *)

(* The [Simple]s that a step of the expression evaluates. *)
Definition simples_of_static_const (const : static_const) : list simple :=
  match const with
  | Static_const_set_of_closures _ value_slots
  | Static_const_closure_of_set _ _ _ value_slots =>
    map snd value_slots
  | Static_const_block _ fields => fields
  | Static_const_immutable_value_array elements => elements
  | Static_const_boxed_number contents => [contents]
  | Static_const_immutable_string _ => []
  end.

Definition simples_of_binding (binding : static_binding) : list simple :=
  match binding with
  | Bind_symbol _ const => simples_of_static_const const
  | Bind_code _ _ | Bind_deleted_code _ => []
  end.

Definition simples_read (e : expr) : list simple :=
  match e with
  | Let _ _ (Simple s) _ => [s]
  | Let _ _ (Prim _ args) _ => args
  | Let _ _ (Set_of_closures _ value_slots) _
  | Let _ _ (Closure_of_set _ _ value_slots) _ =>
    map snd value_slots
  | Let _ _ (Project_value_slot _ closure) _
  | Let _ _ (Project_value_slot_from _ _ closure) _
  | Let _ _ (Project_function_slot _ _ closure) _ =>
    [closure]
  | Let_set_of_closures _ _ value_slots _ => map snd value_slots
  | Let_static bindings _ => flat_map simples_of_binding bindings
  | Apply ap => callee_simples ap ++ ap_args ap ++ exn_extra_simples ap
  | Apply_cont ac => ac_args ac
  | Switch scrutinee _ => [scrutinee]
  | Let_cont_non_recursive _ _ _ | Let_cont_recursive _ _ | Invalid => []
  end.

Definition unbound (vars : env) (s : simple) : bool :=
  negb (is_some (eval_simple vars s)).

(* The continuation stands for a handler that does not have as many
   parameters as the values it is given: [given], and the extra arguments
   of the continuation. What is left of an over-application takes one; a
   [Return_at] takes as many as the kinds it keeps, and passes them on. *)
Fixpoint wrong_number_given (c : cont_value) (given : nat) : bool :=
  match c with
  | Closure (Handler params _ _) _ _ _ =>
    negb (Nat.eqb (length params) given)
  | Outer _ => false
  | Extra_args c extra => wrong_number_given c (given + length extra)
  | Over_application _ _ _ _ _ => negb (Nat.eqb 1 given)
  | Return_at kinds return_to =>
    negb (Nat.eqb (length kinds) given) || wrong_number_given return_to given
  end.

Definition wrong_number_of_arguments (ac : apply_cont) (conts : cont_env)
    : bool :=
  wrong_number_given (resolve (ac_continuation ac) conts)
    (length (ac_args ac)).

(* The value that the defining expression of a [Let] gives, run as the
   step runs it (FlambdaSemanticsLetSpec.exec_named), is not of the kind that
   the
   [Let] gives its variable. *)
Definition wrong_kind_bound (statics : static_env) (hp : heap)
    (rd : read_record) (vars : env) (kind : flambda_kind) (d : named)
    : bool :=
  match exec_named statics hp rd vars d with
  | Some (v, _, _) => negb (kind_eqb (kind_of_value v) kind)
  | None => false
  end.

(* The continuation stands for a handler whose parameters have other kinds
   than the values it is given: [given], followed by the kinds of the extra
   arguments of the continuation. What is left of an over-application
   takes one [Value]; a [Return_at] takes the kinds it keeps, and passes
   the values on. *)
Fixpoint wrong_kinds_given (c : cont_value) (given : list flambda_kind)
    : bool :=
  match c with
  | Closure (Handler _ metadata _) _ _ _ =>
    negb (kinds_eqb given (hm_params_kinds metadata))
  | Outer _ => false
  | Extra_args c extra =>
    wrong_kinds_given c (given ++ map kind_of_value extra)
  | Over_application _ _ _ _ _ => negb (kinds_eqb given [Value])
  | Return_at kinds return_to =>
    negb (kinds_eqb given kinds) || wrong_kinds_given return_to given
  end.

Definition wrong_kinds_of_arguments (ac : apply_cont) (vars : env)
    (conts : cont_env) : bool :=
  match eval_simples vars (ac_args ac) with
  | Some vs =>
    wrong_kinds_given (resolve (ac_continuation ac) conts)
      (map kind_of_value vs)
  | None => false
  end.

(* The state is undefined for a reason that kinds rule out: it reads an
   unbound variable; it is a [Let] of a value of another kind than its
   own; it binds the closures of a set to another number of variables than
   the set has functions; it applies a handler to the wrong number of
   arguments, or to values of other kinds than its parameters; or it is a
   [Switch] on a value that is not of kind naked immediate. *)
(* CR-someday mshinwell: [kind_fault] leaves out states that have no step
   and can be well-kinded: a call of a non-closure, of missing code, of
   code other than named, or at other arities. It also leaves out
   undefined primitives and projections, a [Switch] on poison or without
   a matching arm, and static bindings repeated or in called code or
   recursive handlers. *)
Definition kind_fault (s : state) : bool :=
  existsb (unbound (state_vars s)) (simples_read (state_expr s))
  || match state_expr s with
     | Let _ kind d _ =>
       wrong_kind_bound (state_statics s) (state_heap s) (state_reads s)
         (state_vars s) kind d
     | Let_set_of_closures bound_vars function_decls _ _ =>
       negb (Nat.eqb (length bound_vars) (length function_decls))
     | Apply_cont ac =>
       wrong_number_of_arguments ac (state_conts s)
       || wrong_kinds_of_arguments ac (state_vars s) (state_conts s)
     | Switch scrutinee _ =>
       match eval_simple (state_vars s) scrutinee with
       | Some v =>
         negb
           (kind_eqb (kind_of_value v) (Naked_number Kind_naked_immediate))
       | None => false
       end
     | Let_static _ _ | Let_cont_non_recursive _ _ _
     | Let_cont_recursive _ _ | Apply _ | Invalid =>
       false
     end.

End Checker.

(* ======================================================================== *)
(* The statements                                                           *)
(* ======================================================================== *)

(* A call of a closure has no step if the kinds of its arguments differ
   from its argument arity, unarized. For code that is not tupled, a call
   with as many arguments as the code has parameters must match the code's
   argument kinds parameter by parameter and its result arity, and other
   calls must pass [partial_or_over_application]. For tupled code
   ([Code_metadata.is_tupled]), the model unpacks the tuple on direct calls
   and calls of unknown arity, and a call of known arity is undefined; the
   compiler passes the components on direct calls and calls of known arity
   ([simplify_direct_tuple_application]; FlambdaTupledSpec.v). *)
Definition call_at_wrong_kinds_undefined_statement : Prop :=
  ∀ (ap : apply_expr) (vars : env) (conts : cont_env) (statics : static_env)
    (hp : heap) (rd : read_record)
    (callee : value) (vs : list value) (called : code_id)
    (value_slots : list (value_slot * value)) (c : code),
    eval_callee vars ap = Some callee ->
    eval_simples vars (ap_args ap) = Some vs ->
    closure_of statics callee = Some (called, value_slots) ->
    lookup called (static_code statics) = Some c ->
    map kind_of_value vs <> unarize (ap_args_arity ap)
    (* CR-someday mshinwell: The guard [code_is_tupled c = false] leaves
       calls of tupled code out of the two comparisons with the arities of
       the code. *)
    ∨ code_is_tupled c = false
      ∧ (length (ap_args_arity ap) = length (code_params_arity c)
         ∧ (unarize_per_parameter (ap_args_arity ap)
            <> unarize_per_parameter (code_params_arity c)
            ∨ ap_return_arity ap <> code_result_arity c)
         ∨ length (ap_args_arity ap) <> length (code_params_arity c)
           ∧ partial_or_over_application (ap_args_arity ap)
               (ap_return_arity ap) (code_params_arity c)
               (code_result_arity c)
             = false) ->
    step (State (Apply ap) vars conts statics hp rd) = Undefined.

(* The step that binds a variable binds it to a value of the kind of its
   binder, whatever the state. If a [Let] has a step, it binds a value of
   its kind. *)
(* CR-someday mshinwell: The binding statements do not relate a
   variable's value at a later use to the kind of its binder in scope
   there. *)
Definition let_binds_at_kind_statement : Prop :=
  ∀ (x : variable) (kind : flambda_kind) (d : named) (body : expr)
    (vars : env) (conts : cont_env) (statics : static_env) (hp : heap)
      (rd : read_record)
      (s : state),
    step (State (Let x kind d body) vars conts statics hp rd) = Step s ->
    ∃ (v : value) (hp' : heap) (rd' : read_record),
      exec_named statics hp rd vars d = Some (v, hp', rd')
      ∧ kind_of_value v = kind
      ∧ s = State body ((x, v) :: vars) conts statics hp' rd'.

(* If a handler runs, each of its parameters is bound to a value of the
   kind that the handler gives it. *)
Definition handler_binds_at_kinds_statement : Prop :=
  ∀ (params : list variable) (metadata : handler_metadata) (handler : expr)
    (def_vars : env) (def_conts : cont_env)
    (recursive : list (continuation * continuation_handler))
    (vs : list value) (statics : static_env) (hp : heap) (rd : read_record)
      (s : state),
    apply_cont_value
      (Closure (Handler params metadata handler) def_vars def_conts recursive)
      vs statics hp rd
    = Step s ->
    map kind_of_value vs = hm_params_kinds metadata
    ∧ ∃ handler_vars : env,
        bind_params params vs def_vars = Some handler_vars
        ∧ s
          = State handler handler_vars
              (rec_closures recursive def_vars def_conts ++ def_conts)
              statics hp rd.

(* Code is entered only by a full call that has a step
   (FlambdaSemanticsCallSpec.call_code, which every call that runs code comes
   to).
   It binds the parameters of the code to values of their kinds. *)
Definition call_binds_at_kinds_statement : Prop :=
  ∀ (closure : value) (c : code) (vs : list value)
    (args_arity return_arity : arity) (return_to exn_to : cont_value)
    (statics : static_env) (hp : heap) (rd : read_record) (s : state),
    call_code closure c vs args_arity return_arity return_to exn_to statics hp
      rd
    = Step s ->
    map kind_of_value vs = code_params_kinds c
    ∧ bind_params (code_params c) vs
        (my_closure_bound (code_is_my_closure_used c) (code_my_closure c)
           closure)
      = Some (state_vars s)
    ∧ state_expr s = code_body c.

(* If a call has a shape that enters a body, a full call or an
   over-application, the closure that it gives [call_code], to which
   [my_closure] is bound where the code uses it, is of kind [Value]. A
   partial application enters no body. *)
Definition called_closure_at_kind_statement : Prop :=
  ∀ (statics : static_env) (callee : value) (kind : call_kind)
    (vs : list value) (args_arity return_arity : arity),
    match shape_of_call statics callee kind vs args_arity return_arity with
    | Some (Full_call closure _ _ _) | Some (Over_call closure _ _ _ _ _) =>
      kind_of_value closure = Value
    (* CR-someday mshinwell: The arm of [Partial_call] gives no kind for the
       partial application that the call returns, which enters no body. *)
    | Some (Partial_call _) | None => True
    end.

(* A unit that passes the check starts in a well-kinded state. A step or a
   run of a well-kinded state that comes to a state comes to a well-kinded
   one, and a well-kinded state has no [kind_fault]. A step of a
   well-kinded state exits only through a continuation that [outer] binds,
   with well-kinded values of the kinds of its parameters. *)
Definition well_kinded_unit_state_statement : Prop :=
  ∀ (slots : slot_kinds) (unit_return unit_exn : continuation) (e : expr),
    well_kinded_unit slots unit_return unit_exn e = true ->
    state_well_kinded slots (unit_arities unit_return unit_exn)
      (State e [] [] empty_static_env empty_heap no_reads)
    = true.

Definition step_well_kinded_statement : Prop :=
  ∀ (slots : slot_kinds) (outer : arity_env) (s s' : state),
    state_well_kinded slots outer s = true ->
    step s = Step s' ->
    state_well_kinded slots outer s' = true.

Definition run_well_kinded_statement : Prop :=
  ∀ (slots : slot_kinds) (outer : arity_env) (n : nat) (s s' : state),
    state_well_kinded slots outer s = true ->
    run n s = Step s' ->
    state_well_kinded slots outer s' = true.

Definition well_kinded_no_kind_fault_statement : Prop :=
  ∀ (slots : slot_kinds) (outer : arity_env) (s : state),
    state_well_kinded slots outer s = true -> kind_fault s = false.

Definition well_kinded_exit_statement : Prop :=
  ∀ (slots : slot_kinds) (outer : arity_env) (s : state) (k : continuation)
    (vs : list value) (hp : heap) (rd : read_record),
    state_well_kinded slots outer s = true ->
    step s = Exit k vs hp rd ->
    lookup k outer = Some (map kind_of_value vs)
    ∧ forallb (value_well_kinded slots) vs = true.

(* A well-kinded unit, run on its own, comes to no state that has a
   [kind_fault], and exits, if it does, through its return or its exception
   continuation with one value of kind [Value]. *)
Definition well_kinded_unit_never_faults_statement : Prop :=
  ∀ (slots : slot_kinds) (unit_return unit_exn : continuation) (e : expr)
    (n : nat) (s : state),
    well_kinded_unit slots unit_return unit_exn e = true ->
    run n (State e [] [] empty_static_env empty_heap no_reads) = Step s ->
    kind_fault s = false.

Definition well_kinded_unit_exits_statement : Prop :=
  ∀ (slots : slot_kinds) (unit_return unit_exn : continuation) (e : expr)
    (n : nat) (k : continuation) (vs : list value) (hp : heap)
      (rd : read_record),
    well_kinded_unit slots unit_return unit_exn e = true ->
    run n (State e [] [] empty_static_env empty_heap no_reads) = Exit k vs hp rd
      ->
    (k = unit_return ∨ k = unit_exn)
    ∧ ∃ v : value, vs = [v] ∧ kind_of_value v = Value.

(* ======================================================================== *)
(* What code returns                                                        *)
(* ======================================================================== *)

(* The machine tests what code returns where it returns: the return
   continuation of code that a call runs stands for a [Return_at]
   (FlambdaSemanticsCallSpec.call_code; decision D81). A return of another
   number
   of values than the kinds kept, or of a value of another kind, has no
   step. *)
Definition return_at_wrong_kinds_undefined_statement : Prop :=
  ∀ (kinds : list flambda_kind) (return_to : cont_value) (vs : list value)
    (statics : static_env) (hp : heap) (rd : read_record),
    map kind_of_value vs <> kinds ->
    apply_cont_value (Return_at kinds return_to) vs statics hp rd = Undefined.

(* The kinds kept are those of the result arity of the code, unarized: a
   full call that has a step is made at that arity. *)
Definition call_returns_at_kinds_statement : Prop :=
  ∀ (closure : value) (c : code) (vs : list value)
    (args_arity return_arity : arity) (return_to exn_to : cont_value)
    (statics : static_env) (hp : heap) (rd : read_record) (s : state),
    call_code closure c vs args_arity return_arity return_to exn_to statics hp
      rd
    = Step s ->
    unarize return_arity = code_result_kinds c
    ∧ resolve (code_return_continuation c) (state_conts s)
      = Return_at (code_result_kinds c) return_to.

(* A test of a term under which the test of the machine never fails: the
   expression gives [ret] only values of the kinds [result], with [kinds]
   the kinds of the variables in scope. An [Apply_cont] of [ret], including
   an arm of a [Switch], has arguments in scope whose kinds, in order, are
   [result]; a call that returns to [ret] is made at a return arity that is
   [result] once unarized; no call names [ret] as its exception
   continuation; and no [Let_cont] binds [ret] again. The bodies of code
   that a [Let_static] binds are not looked at, as [ret] is not in scope
   there. *)
Definition apply_cont_returns_at_kinds (ret : continuation)
    (result : list flambda_kind) (kinds : kind_env) (ac : apply_cont)
    : bool :=
  negb (Pos.eqb (ac_continuation ac) ret)
  || has_arity (kinds_of_simples kinds (ac_args ac)) result.

Definition apply_returns_at_kinds (ret : continuation)
    (result : list flambda_kind) (ap : apply_expr) : bool :=
  (* CR-someday mshinwell: A call that names [ret] as its exception
     continuation fails the test, even if it never raises. The compiler's
     terms do not raise to a return continuation. *)
  negb (Pos.eqb (ap_exn_continuation ap) ret)
  && (negb (Pos.eqb (ap_continuation ap) ret)
      || kinds_eqb (unarize (ap_return_arity ap)) result).

Fixpoint returns_at_kinds (ret : continuation) (result : list flambda_kind)
    (kinds : kind_env) (e : expr) : bool :=
  match e with
  | Let x kind _ body => returns_at_kinds ret result ((x, kind) :: kinds) body
  | Let_set_of_closures bound_vars function_decls _ body =>
    match
      bind_param_kinds bound_vars (map (fun _ => Value) function_decls) kinds
    with
    | Some body_kinds => returns_at_kinds ret result body_kinds body
    | None => false
    end
  | Let_static _ body => returns_at_kinds ret result kinds body
  | Let_cont_non_recursive k h body =>
    (* CR-someday mshinwell: A [Let_cont] that binds [ret] again fails the
       test, here and in the recursive case below. The compiler's terms have
       fresh names for their continuations. *)
    negb (Pos.eqb k ret)
    && handler_returns_at_kinds ret result kinds h
    && returns_at_kinds ret result kinds body
  | Let_cont_recursive handlers body =>
    negb (is_bound ret handlers)
    && forallb
         (fun '(_, h) => handler_returns_at_kinds ret result kinds h)
         handlers
    && returns_at_kinds ret result kinds body
  | Apply ap => apply_returns_at_kinds ret result ap
  | Apply_cont ac => apply_cont_returns_at_kinds ret result kinds ac
  (* CR-someday mshinwell: Every arm of a [Switch] is tested, including an
     arm that a run never takes. *)
  | Switch _ arms =>
    forallb
      (fun arm => apply_cont_returns_at_kinds ret result kinds (snd arm))
      arms
  | Invalid => true
  end
with handler_returns_at_kinds (ret : continuation)
    (result : list flambda_kind) (kinds : kind_env)
    (h : continuation_handler) : bool :=
  match h with
  | Handler params metadata handler =>
    match bind_param_kinds params (hm_params_kinds metadata) kinds with
    | Some handler_kinds => returns_at_kinds ret result handler_kinds handler
    | None => false
    end
  end.

(* The test of code: of its body, for its return continuation at its
   result arity, unarized, under its parameters at the kinds of its
   parameter arity, unarized, and [my_closure], where the code uses it, at
   [Value]. *)
Definition code_returns_at_kinds (c : code) : bool :=
  match
    bind_param_kinds (code_params c) (code_params_kinds c)
      (my_closure_bound (code_is_my_closure_used c) (code_my_closure c)
         Value)
  with
  | Some kinds =>
    returns_at_kinds (code_return_continuation c) (code_result_kinds c) kinds
      (code_body c)
  | None => false
  end.

(* Each variable that [kinds] gives a kind and [vars] binds holds a value
   of that kind. *)
Definition env_at_kinds (kinds : kind_env) (vars : env) : Prop :=
  ∀ (x : variable) (kind : flambda_kind) (v : value),
    lookup x kinds = Some kind ->
    lookup x vars = Some v ->
    kind_of_value v = kind.

(* If an expression passes the test and its variables hold values of the
   kinds that the test assumes, the state where [ret] stands for the
   [Return_at] of a continuation at [result] is equivalent to the state
   where [ret] stands for that continuation. *)
Definition returns_at_kinds_equivalent_statement : Prop :=
  ∀ (ret : continuation) (result : list flambda_kind) (kinds : kind_env)
    (e : expr) (vars : env) (return_to : cont_value) (conts : cont_env)
    (statics : static_env) (hp : heap) (rd : read_record),
    returns_at_kinds ret result kinds e = true ->
    env_at_kinds kinds vars ->
    equivalent
      (State e vars ((ret, Return_at result return_to) :: conts) statics hp rd)
      (State e vars ((ret, return_to) :: conts) statics hp rd).

(* The same holds of the body of code as a call enters it
   (FlambdaSemanticsCallSpec.call_code). This is what the inlining of a call
   needs
   to be an equivalence (FlambdaNormaliseSpec.inline_known_apply): the copy
   of the body that replaces the call is given the continuation that the
   call returns to. *)
Definition code_returns_at_kinds_equivalent_statement : Prop :=
  ∀ (c : code) (closure : value) (vs : list value) (callee_vars : env)
    (return_to exn_to : cont_value) (statics : static_env) (hp : heap)
    (rd : read_record),
    code_returns_at_kinds c = true ->
    kind_of_value closure = Value ->
    map kind_of_value vs = code_params_kinds c ->
    bind_params (code_params c) vs
      (my_closure_bound (code_is_my_closure_used c) (code_my_closure c)
         closure)
    = Some callee_vars ->
    equivalent
      (State (code_body c) callee_vars
         [(code_return_continuation c,
           Return_at (code_result_kinds c) return_to);
          (code_exn_continuation c, exn_to)]
         statics hp rd)
      (State (code_body c) callee_vars
         [(code_return_continuation c, return_to);
          (code_exn_continuation c, exn_to)]
         statics hp rd).

(* With no test of the term: the state where [ret] stands for a
   [Return_at] is refined by the same state with [ret] standing for the
   continuation inside, as the test of the machine can only make a run
   undefined. So the inlining of a call refines the call whatever the code
   returns (FlambdaInlineSpec.inline_statement). *)
Definition return_at_refines_statement : Prop :=
  ∀ (ret : continuation) (result : list flambda_kind) (e : expr) (vars : env)
    (return_to : cont_value) (conts : cont_env) (statics : static_env)
    (hp : heap) (rd : read_record),
    refines
      (State e vars ((ret, Return_at result return_to) :: conts) statics hp rd)
      (State e vars ((ret, return_to) :: conts) statics hp rd).
