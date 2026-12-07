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


(* Making the reads of the parameters of a loop into parameters.

   This file is to be reviewed: [unbox_loops_knowing] and what it is
   made of, which are extracted and run by the validation of
   middle_end/flambda2/tests/semantics/, and the statement.

   The pass is a normalisation that refines, which the validation applies
   to the term before in each round of its first phase, after
   [unbox_variants_knowing] ([normalise_expr_params_knowing]). The
   README.md of middle_end/flambda2/rocq/ explains the terms used here.

   Simplify uses the parameter kinds to decide what to unbox. In
   [Simplify_let_cont_expr.simplify_single_recursive_handler],
   [DE.add_parameters_with_unknown_types] gives the parameters unknown
   types. In simplify/unboxing/, [Unbox_continuation_params.make_decisions]
   at [Recursive] keeps the decision of
   [Optimistic_unboxing_decision.make_optimistic_decision] without filtering
   it by the applications or by whether unboxing pays. An extra argument may
   be in scope ([Already_in_scope] of [Unboxing_epa]) or need a read bound
   before the application ([New_let_binding]).

   The pass decides by what the term shows, not by the subkinds that a
   handler states. In a recursive continuation alone in its [Let_cont], a
   [Let] that reads a parameter becomes a parameter ([unbox_loop_read]) if
   no read of that parameter is then left ([unbox_loop_param_all]). The
   original parameter stays; [drop_dead_params] can remove it if it is
   unused. Unlike Simplify, the pass binds no read before an application:
   where the term does not show what the read gives, the pass leaves that
   parameter unchanged.

   The statement says that the pass refines, given what is known of the
   symbols in scope; where the read gives no value of its kind, the term
   goes wrong and the result may run on. FlambdaUnboxVariantsRenameSpec.v
   and FlambdaUnboxInScopeRenameSpec.v state that the pass commutes with
   renaming and keeps scope. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlOption OxCamlList.
From OxCamlFlambda2 Require Import FlambdaKind FlambdaTermLanguage
  FlambdaContainerTypesSpec
  FlambdaPrimitive FlambdaSemanticsSpec FlambdaNormaliseSpec
  FlambdaBlockLoadSpec FlambdaUnboxSpec FlambdaUnboxParamsSpec
  FlambdaUnboxVariantsSpec FlambdaUnboxInScopeSpec.
Import ListNotations.

(* Whether a [Let] of [x] stands under the bodies of [Let]s only, so
   that every run of [e] comes to it or goes wrong before it. *)
Fixpoint on_spine (x : variable) (e : expr) : bool :=
  match e with
  | Let y _ _ body => Pos.eqb x y || on_spine x body
  | Let_set_of_closures _ _ _ _ | Let_static _ _
  | Let_cont_non_recursive _ _ _ | Let_cont_recursive _ _ | Apply _
  | Apply_cont _ | Switch _ _ | Invalid =>
    false
  end.

(* The recursive [Let_cont] of [k] with the read [r] made a parameter.
   Each application of [k] is given what the term shows the read gives;
   in the handler, the new parameter is known to be that read. *)
Definition unbox_loop_read (known : facts) (k : continuation)
    (params : list variable) (metadata : handler_metadata)
    (handler body : expr) (r : read)
    : option (list variable * handler_metadata * expr * expr) :=
  let f := read_variable r in
  let p := read_primitive r in
  let i := read_position r in
  let* x := nth_error params i in
  if may_take params metadata f
     && negb (var_free_b f handler)
     && on_spine f handler
  then
    let* body := extend_applications known k i p body in
    let* without :=
      extend_applications
        (facts_under_let (facts_under_params known params) f
           (Prim (Unary p) [Var x]))
        k i p (read_without r)
    in
    Some (params ++ [f], with_one_more metadata (read_kind r), without, body)
  else None.

(* A loop that is being unboxed: its parameters, its metadata, its
   handler, and the body of its [Let_cont]. *)
Definition loop_state : Type :=
  (list variable * handler_metadata * expr * expr)%type.

Definition loop_of (k : continuation) (state : loop_state) : expr :=
  let '(params, metadata, handler, body) := state in
  Let_cont_recursive [(k, Handler params metadata handler)] body.

(* The reads of the parameter at position [i] made parameters one
   after the other, in the order of [next_read], as long as each can
   be. *)
Fixpoint unbox_loop_param (fuel : nat) (known : facts) (k : continuation)
    (i : nat) (state : loop_state) : loop_state :=
  match fuel with
  | 0 => state
  | S fuel =>
    let '(params, metadata, handler, body) := state in
    match
      (let* param := nth_error params i in
       let* r := next_read [param] handler in
       unbox_loop_read known k params metadata handler body
         (Read (read_variable r) (read_kind r) (read_primitive r) i
            (read_without r)))
    with
    | Some state => unbox_loop_param fuel known k i state
    | None => state
    end
  end.

(* Whether a defining expression is a read of the variable [x]: a
   primitive that reads a box (FlambdaUnboxParamsSpec.reads_a_box)
   applied to it. *)
Definition reads_var_named (x : variable) (d : named) : bool :=
  match d with
  | Prim (Unary p) [Var y] => reads_a_box p && Pos.eqb y x
  | _ => false
  end.

(* Whether an expression has a read of the variable [x], outside code
   and where [x] is not bound again: in the expression, under its
   static bindings, and in the handlers of the continuations that it
   binds, recursive ones included. *)
Fixpoint reads_var (x : variable) (e : expr) {struct e} : bool :=
  match e with
  | Let y _ d body =>
    reads_var_named x d || (negb (Pos.eqb y x) && reads_var x body)
  | Let_set_of_closures ys _ _ body => negb (among x ys) && reads_var x body
  | Let_static _ body => reads_var x body
  | Let_cont_non_recursive _ h body =>
    handler_reads_var x h || reads_var x body
  | Let_cont_recursive handlers body =>
    existsb (fun '(_, h) => handler_reads_var x h) handlers
    || reads_var x body
  | Apply _ | Apply_cont _ | Switch _ _ | Invalid => false
  end
with handler_reads_var (x : variable) (h : continuation_handler) {struct h}
    : bool :=
  match h with
  | Handler params _ handler => negb (among x params) && reads_var x handler
  end.

(* Whether the handler still reads the parameter at position [i]. *)
Definition reads_left (i : nat) (state : loop_state) : bool :=
  let '(params, _, handler, _) := state in
  match nth_error params i with
  | Some param => reads_var param handler
  | None => false
  end.

(* The reads of the parameter at position [i] made parameters, if that
   leaves no read of it ([reads_left]); otherwise the loop as it was. *)
Definition unbox_loop_param_all (fuel : nat) (known : facts)
    (k : continuation) (i : nat) (state : loop_state) : loop_state :=
  let unboxed := unbox_loop_param fuel known k i state in
  if reads_left i unboxed then state else unboxed.

(* The same for each of the positions given, in turn. *)
Fixpoint unbox_loop_params (fuel : nat) (known : facts) (k : continuation)
    (positions : list nat) (state : loop_state) : loop_state :=
  match positions with
  | [] => state
  | i :: positions =>
    unbox_loop_params fuel known k positions
      (unbox_loop_param_all fuel known k i state)
  end.

Definition unbox_loop_reads (known : facts) (k : continuation)
    (params : list variable) (metadata : handler_metadata)
    (handler body : expr) : expr :=
  loop_of k
    (unbox_loop_params (lets_in handler) known k (seq 0 (length params))
       (params, metadata, handler, body)).

Fixpoint unbox_loops_knowing (known : facts) (e : expr) : expr :=
  match e with
  | Let x kind d body =>
    Let x kind d (unbox_loops_knowing (facts_under_let known x d) body)
  | Let_set_of_closures xs decls slots body =>
    Let_set_of_closures xs decls slots
      (unbox_loops_knowing (facts_under_params known xs) body)
  | Let_static bindings body =>
    Let_static bindings
      (unbox_loops_knowing (facts_under_statics known bindings) body)
  | Let_cont_non_recursive k (Handler params metadata handler) body =>
    Let_cont_non_recursive k
      (Handler params metadata
         (unbox_loops_knowing (facts_under_params known params) handler))
      (unbox_loops_knowing known body)
  | Let_cont_recursive [(k, Handler params metadata handler)] body =>
    unbox_loop_reads known k params metadata handler
      (unbox_loops_knowing known body)
  | Let_cont_recursive handlers body =>
    Let_cont_recursive handlers (unbox_loops_knowing known body)
  | Apply _ | Apply_cont _ | Switch _ _ | Invalid => e
  end.

(* The pass refines, given what is known of the symbols in scope. *)
Definition unbox_loops_knowing_symbols_refines_statement : Prop :=
  refines_where_known unbox_loops_knowing.
