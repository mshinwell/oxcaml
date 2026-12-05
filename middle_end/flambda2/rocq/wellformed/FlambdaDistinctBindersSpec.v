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


(* The names of one binder are distinct: from a term to its parts, and
   from a state to the states that a run from it reaches.

   This file is to be reviewed: [cont_binders_distinct],
   [state_binders_distinct], and the statements.

   FlambdaBindersSpec.binders_distinct tests the names that are bound
   together as variables or as continuations, at every binder of a
   term, those of its handlers and of its code included; and it asks
   that a recursive [Let_cont] has a handler. It is a condition of
   FlambdaWellFormedSpec.well_formed_unit. Many statements of the model
   ask the same of the names of one binder as a premise. This file has
   the two things by which such a premise comes from the condition on
   the unit:
   - from a term to its parts: four equivalences say what the test
     asks of a term and of its parts. In a [Let_static] it asks
     nothing of the names that the bindings bind: only of the code
     bound and of the body;
   - an invariant of the machine: every term of a state (the
     expression, the handlers that the continuation environment holds,
     the code that the static environment binds) passes the test. A
     unit that passes it starts in such a state, run on its own from
     its imports; a step from such a state is to such a state; and a
     run from such a state reaches only such states.
   The proofs are in FlambdaDistinctBindersProofs.v. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaMapSpec
  FlambdaValueSpec FlambdaSemanticsSpec FlambdaHeapSpec FlambdaBindersSpec
  FlambdaImportsSpec.
Import ListNotations.

(* ======================================================================== *)
(* From a term to its parts                                                 *)
(* ======================================================================== *)

(* A [Let_set_of_closures] has distinct binders exactly when its
   variables are distinct and its body has distinct binders. *)
Definition binders_distinct_let_set_statement : Prop :=
  ∀ (bound_vars : list variable)
    (function_decls : list (function_slot * code_id))
    (value_slots : list (value_slot * simple)) (body : expr),
    binders_distinct
      (Let_set_of_closures bound_vars function_decls value_slots body)
    = true
    <-> distinct bound_vars = true ∧ binders_distinct body = true.

(* A [Let_cont] that is not recursive has distinct binders exactly when
   the parameters of its handler are distinct and the handler and the
   body have distinct binders. *)
Definition binders_distinct_let_cont_statement : Prop :=
  ∀ (k : continuation) (params : list variable) (metadata : handler_metadata)
    (handler body : expr),
    binders_distinct
      (Let_cont_non_recursive k (Handler params metadata handler) body)
    = true
    <-> distinct params = true
        ∧ binders_distinct handler = true
        ∧ binders_distinct body = true.

(* A recursive [Let_cont] has distinct binders exactly when it has a
   handler, its continuations are distinct, the parameters of each of
   its handlers are distinct, and each handler and the body have
   distinct binders. *)
Definition binders_distinct_let_cont_recursive_statement : Prop :=
  ∀ (handlers : list (continuation * continuation_handler)) (body : expr),
    binders_distinct (Let_cont_recursive handlers body) = true
    <-> handlers <> []
        ∧ distinct (map fst handlers) = true
        ∧ (∀ (k : continuation) (params : list variable)
             (metadata : handler_metadata) (handler : expr),
             (k, Handler params metadata handler) ∈ handlers ->
             distinct params = true ∧ binders_distinct handler = true)
        ∧ binders_distinct body = true.

(* A [Let_static] has distinct binders exactly when its body has, and
   each piece of code that it binds has: the parameters of the code
   and its closure variable are distinct, its return continuation is
   not its exception continuation, and its body has distinct
   binders. *)
Definition binders_distinct_let_static_statement : Prop :=
  ∀ (bindings : list static_binding) (body : expr),
    binders_distinct (Let_static bindings body) = true
    <-> (∀ (id : code_id) (params : list variable) (my_closure : variable)
           (ret exn : continuation) (metadata : code_metadata)
           (code_body : expr),
           Bind_code id (Code params my_closure ret exn metadata code_body)
           ∈ bindings ->
           distinct (my_closure :: params) = true
           ∧ ret <> exn
           ∧ binders_distinct code_body = true)
        ∧ binders_distinct body = true.

(* ======================================================================== *)
(* The states of the machine                                                *)
(* ======================================================================== *)

(* What a continuation stands for has distinct binders: every handler
   that it holds has, at any depth. A way out holds none. *)
Fixpoint cont_binders_distinct (c : cont_value) : bool :=
  match c with
  | Outer _ => true
  | Closure h _ conts recursive =>
    handler_binders_distinct h
    && forallb (fun '(_, c) => cont_binders_distinct c) conts
    && forallb (fun '(_, h) => handler_binders_distinct h) recursive
  | Extra_args c _ => cont_binders_distinct c
  | Over_application _ _ _ return_to exn_to =>
    cont_binders_distinct return_to && cont_binders_distinct exn_to
  | Return_at _ return_to => cont_binders_distinct return_to
  end.

(* Every term of the state has distinct binders: its expression, the
   handlers that each entry of its continuation environment holds, and
   the code of each entry of the list of code of its static
   environment. Both lists are read whole, the entries that an earlier
   entry hides included. A value holds no term, so the variables, the
   heap and the read record are not read. *)
Definition state_binders_distinct (s : state) : Prop :=
  binders_distinct (state_expr s) = true
  ∧ forallb (fun '(_, c) => cont_binders_distinct c) (state_conts s) = true
  ∧ forallb (fun '(_, c) => code_binders_distinct c)
      (static_code (state_statics s))
    = true.

(* A unit with distinct binders, run on its own from its imports,
   starts in such a state: nothing is bound but the imports, and they
   bind no code. [binders_distinct] is a condition of
   FlambdaWellFormedSpec.well_formed_unit. *)
Definition unit_starts_binders_distinct_statement : Prop :=
  ∀ (imports : list (symbol * import_class)) (e : expr),
    binders_distinct e = true ->
    state_binders_distinct
      (State e [] [] (imports_statics imports) empty_heap no_reads).

(* A step from such a state is to such a state. *)
Definition step_keeps_binders_distinct_statement : Prop :=
  ∀ s s' : state,
    state_binders_distinct s -> step s = Step s' -> state_binders_distinct s'.

(* So a run from such a state reaches only such states. *)
Definition run_keeps_binders_distinct_statement : Prop :=
  ∀ (n : nat) (s s' : state),
    state_binders_distinct s -> run n s = Step s' -> state_binders_distinct s'.
