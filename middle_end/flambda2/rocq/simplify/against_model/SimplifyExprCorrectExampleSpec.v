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

(* CR mshinwell: toy functions of this file make the toy's calls in the
   order in which the text of a function of Simplify makes its calls.
   The arguments, types and answers of each toy are its own, and none
   is a full transcription (PROVENANCE.md has the row, with the lines).
   - [ix_simplify_let0] and [ix_simplify_let_with]: [simplify_let0] and
     [simplify_let] (Simplify_let_expr.v). [ix_simplify_let_static]:
     the path of a Let of static constants through [simplify_let0].
   - [ix_simplify_apply]: [simplify_apply_shared], then
     [simplify_function_call_where_callee's_type_unavailable]
     (Simplify_apply_expr.v).
   - [ix_simplify_apply_cont]: [simplify_apply_cont]
     (Simplify_apply_cont_expr.v). [ix_simplify_switch]:
     [simplify_switch] (Simplify_switch_expr.v).
   - [ix_simplify_let_cont]: the body, then the arm [Non_recursive] of
     [simplify_handlers]. [ix_rec_loop] and [ix_simplify_let_cont_rec]:
     the body, then the loop of [simplify_recursive_handlers]
     (Simplify_let_cont_expr.v).
   - [ix_rebuild_let_cont], [ix_rebuild_let_cont_inlined],
     [ix_rebuild_handlers] and [ix_rebuild_let_cont_rec]:
     [rebuild_let_cont] and [rebuild_continuation_handlers_loop]
     (Simplify_let_cont_expr.v).
   - [ix_simplify_expr], [ix_rebuild_expr] and
     [ix_simplify_toplevel_common] have the shape of [simplify_expr],
     [rebuild_expr] and [simplify_toplevel_common] (Simplify_expr.v).
   This file has the MIT header of an original file: are more credits
   owed? *)



(* AN EXAMPLE OF THE INDUCTION OVER A TERM AT A SMALL MACHINE
   ([gexpr_up_then_down_statement], SimplifyExprInductionSpec.v, part
   1). The machine has a Let_cont that is not recursive (a handler of
   one parameter, a body that calls it), a recursive Let_cont (a group
   of such handlers, which may call each other and themselves), an
   Apply (a call), a Let of a function (a term that
   the way down simplifies by a function given for the bodies of
   functions), and a Let that makes the calls of the Let of the text,
   so that THE LIKE OF CLAIMS ON THOSE CALLS can be stated at the
   machine and tried there. Statements and definitions only; the
   proofs are in SimplifyExprCorrectExampleProofs.v.

   THE SIXTEEN CASES OF THE INDUCTION, TOGETHER. The induction over a
   term has eight forms, and a case for each form and each way. The
   terms of the machine have the eight forms. Each of the sixteen
   cases is a theorem of the machine. The induction is used once, and
   its conclusion is a theorem with no case left as a premise:
   [example_simplify_expr_correct_statement].
   ONE RUN, of one term that has the eight forms, goes through the
   sixteen:
   [example_run_all_forms_returns_statement].
   At each form the machine has the branch of the text that the case
   of the port is about (see THE BRANCHES).

   THE MACHINE IS MADE UP: its terms, its states, and the arguments,
   types and answers of its functions are its own. No function of the
   compiler and no function of the Rocq text of Simplify is used. THE
   ORDER OF THE CALLS of its toy functions, and the shape of their
   branches, follow functions of that text: the CR under the header
   and PROVENANCE.md name them. A computation
   takes the fuel of the run and a counter; it returns a value and a
   counter, raises, or is out of fuel. The counter gives the stamps of
   the openings and the new rewrite ids.

   THE TERMS: a Let of a simple, a Let of a function, a Let_cont, an
   Apply_cont, a Switch whose arms are Apply_conts, an Invalid, an
   Apply (a call), a recursive Let_cont, a Let of a static constant
   (one symbol bound to a block of simples).

   THE ACCUMULATOR OF THE WAY UP has the free variables so far and AN
   ENVIRONMENT OF CONTINUATIONS: a continuation may have a shortcut
   (another continuation that its uses are rebuilt to), extra
   arguments (given to it where it is the exception continuation of a
   call), uses, by their rewrite ids, that are specialised to another
   continuation, and A HANDLER ENTERED, to be put at its use. The way
   up reads the environment. It changes it at one place (a handler is
   entered while the body of its Let_cont goes up) and gives it back
   as it was. The toplevel starts the way up with the environment
   that says nothing, and with THE RESULT OF THE FLOW: the bindings
   that the way down recorded. The way up carries that field and does
   not write it.

   THE WAY UP [ix_rebuild_expr], of the shape of [rebuild_expr]: a
   simplified expression is a chain and a terminator; the chain has a
   simplified Let, a Let_cont with its simplified handler, a Let_cont
   whose handler was deleted, a Let_cont whose simplified handler is
   to be put at its one use, a recursive Let_cont with its simplified
   handlers, or a Let of a static constant; the function for the chain
   takes one fuel for each of them and one for the terminator. At a
   Let, of a variable or of a static constant, the body is rebuilt,
   then the Let is put back over it. At a Let_cont the handler
   is rebuilt, then the body; at a recursive one each handler, in
   their order, then the body. AT A Let_cont WHOSE HANDLER IS TO BE
   PUT AT ITS USE: the handler is rebuilt; it is entered for the
   continuation; the body is rebuilt, and in it an Apply_cont of the
   continuation is rebuilt as a Let of the parameter, the argument,
   over the handler entered; the rebuilt body alone is given back,
   and no Let_cont is left.

   THE WAY DOWN [ix_simplify_expr], of the shape of [simplify_expr],
   with [ix_simplify_function_body] and [ix_simplify_let] in one
   recursion on the fuel.
   - A LET, of the shape of [simplify_let] and [simplify_let0]: the
     binder is opened ([ix_let_pattern_match]: a stamp is taken);
     [ix_simplify_named] is given the function for the bodies of
     functions (a simple becomes its canonical simple and the variable
     an alias of it; the body of a function is simplified by the
     function given, down and up, and nothing is known of the
     variable); a rewrite id is made; [ix_map_flow_acc] records the
     binding with the function [ix_update_data_flow]; the body goes
     down; its continuation reads [ix_bindings_to_place], makes the
     simplified Let by [ix_simplified_let] and calls the continuation
     given.
   - A LET_CONT, body before handler: the body goes down; its
     continuation looks at the uses of the continuation that the
     accumulator has. With no use the handler is deleted. WITH ONE
     USE, OF AN Apply_cont of one argument ([ix_one_use]), the handler
     goes down with its parameter an alias of that argument, and is
     to be put at the use. Else THE JOIN ([ix_join]): where each use
     has the one argument, the same at each, and it is its own
     canonical simple in the environment of the Let_cont, the
     parameter is an alias of it; else nothing is known of the
     parameter; the handler goes down in that environment, and is
     kept. A use of an arm of a Switch, and a use of a call, are not
     of an Apply_cont.
   - A RECURSIVE LET_CONT, of the shape of the loop of
     [simplify_recursive_handlers]: the fuel of the run is read; the
     body goes down; then A LOOP ON THAT FUEL: the handler taken is
     one of the group that is not yet simplified and whose
     continuation has a use in the accumulator (from the body or from
     a handler simplified before); it goes down in the environment of
     the Let_cont with its parameter a variable of which nothing is
     known; where there is none, the simplified group, in the order
     in which its handlers were simplified, is given to the
     continuation. A handler whose continuation has no use is not
     simplified, and is not in the simplified group.
   - AN APPLY, a call that the way down keeps as it is: the callee and
     the arguments become their canonical simples; one use of the
     return continuation and one of the exception continuation are
     recorded, each of results of which nothing is known; one
     simplified call is given to the continuation. The functions for
     a term and for a simplified expression are given to it, as to
     [simplify_apply], and are not run.
   - A LET OF A STATIC CONSTANT ([ix_simplify_let_static]): the fields
     of the block become their canonical simples; the body goes down
     in the environment with the symbol defined; the continuation is
     given the simplified expression with the constant, of the
     canonical fields, kept at its place.
   - THE TOPLEVEL [ix_simplify_toplevel_common], of the shape of
     [simplify_toplevel_common]: the way down with the continuation
     that returns, then the way up at the fuel of the run with the
     continuation that returns. The function for the bodies of
     functions is the toplevel on the way down one fuel below.

   [pre] AND [post]. Down: the world is the term; the rewrite ids of
   the accumulator are below the counter; the continuation is given a
   simplified expression that has the data of the term in the
   environment of the accumulator ([ix_data]), an accumulator whose
   environment is the one after the Lets of the term ([ix_env_after])
   and whose rewrite ids are below the counter, and a terminator whose
   ids are below the counter. Up: the world is an environment and a
   term; the simplified expression has the data of the term, and EACH
   CONTINUATION THAT THE TERM NAMES STAYS in the environment of the
   accumulator ([ix_quiet]: no shortcut, no extra argument, no use
   specialised; a handler may be entered for it); the continuation is
   given a rebuilt term that stands to the term as [ix_rebuilds] says
   AT THE HANDLERS ENTERED in the environment of the accumulator, and
   an accumulator with the free names of the expression added, the
   same environment and THE SAME RESULT OF THE FLOW (the toplevel
   puts that field in; no function of the way up writes it). THE DATA
   of a Let of a function has a rebuilt term for its code that
   stands to the code as [ix_rebuilds] says,
   with no handler entered; a Let_cont has the data of its body and,
   where the handler is kept or is to be put at its use, the data of
   the handler in an environment of the parameter ([ix_param_env], at
   a join, at none, or at the argument of the one use).

   THE CASES are eight (the two Lets of a variable are one case), at
   each way: sixteen premises, each proved, IN THE FORM OF THE TWO INDUCTIONS
   ONE AFTER THE OTHER: a case of the way up takes the way up at each
   smaller fuel; a case of the way down takes the way down at each
   smaller fuel and the way up at each fuel. So the two ways hold at
   each fuel:
   [example_simplify_expr_correct_statement].
   The way up at each fuel is what a Let of a function asks: THE BODY
   OF A FUNCTION GOES UP AT THE FUEL OF THE RUN, which is not a fuel
   below that of the Let. THE LOOP OF A RECURSIVE LET_CONT RUNS ON
   THE FUEL OF THE RUN too: the case is proved by a recursion on that
   fuel, with what is kept at each turn (the rewrite ids of the
   accumulator are below the counter; each handler simplified so far
   has the data of a handler of the group).

   THE HANDLER PUT AT ITS USE: WHO OWES WHAT. The case of the way up
   of an Apply_cont asks nothing of a handler entered for its
   continuation: it gives the Let over that handler, whatever the
   handler is, and its [post] is [ix_rebuilds] at the handlers
   entered:
   [example_apply_cont_up_puts_handler_at_use_statement].
   The case of the way up of the Let_cont enters the handler that it
   has rebuilt for the handler's term, and so has, of the body,
   [ix_rebuilds] at that entry; that is what [ix_rebuilds] says of
   the Let_cont. With another handler entered, the run of the way up
   of the body returns, and the term is not what is rebuilt for the
   Let_cont:
   [example_apply_cont_up_entered_handler_is_owed_statement].

   THE BRANCHES. A case of the port, at its one choice (the head of
   SimplifyExprCorrectSpec.v says what each shuts out), is of some
   branches of the text of Simplify. What the machine has, form by
   form:
   - A Let: one variable, kept; no phantom Let, no lifted constant,
     no Let that is dropped. The Let of a function is a form of the
     machine alone.
   - A Let_cont that is not recursive, three branches: no use (the
     handler deleted); ONE USE, OF AN Apply_cont (the handler put at
     it: one of the two forms of the port's cases); a join (the
     handler kept: the other form of the port's cases). The port has
     no case of the handler deleted. The handler of the machine goes
     down in the environment of the Let_cont with the parameter an
     alias of the argument; the uses of the machine have no
     environment.
   - A recursive Let_cont: one group; no handler has the mark of an
     exception handler (the machine has no such mark).
   - An Apply: a call that is kept. The pre-condition of its way up
     is that its two continuations stay and that its use is not
     specialised ([ix_quiet]). The machine has no rewrite of the
     arguments of a continuation, so none drops a parameter.
   - An Apply_cont: no trap action (the machine has none). On the way
     up its continuation has no shortcut and its use is not
     specialised ([ix_quiet]). A HANDLER PUT AT ITS USE IS IN THE
     MACHINE'S CASE, AND IN THE PORT'S: the port has it under a
     rewrite that reads as a mask, and the machine has no rewrite.
     The current choice of the port has case clauses for both forms
     of a Let_cont that is not recursive, under their premises; this
     toy does not instantiate those premises.
   - A Switch: kept, with its arms. The machine has no Switch that
     is simplified to its one arm.
   - An Invalid.
   - A Let of a static constant: ONE SYMBOL BOUND TO ONE BLOCK, KEPT
     AT ITS PLACE, each field replaced by the canonical simple that
     the environment answers for it. The case of the port (the head
     of SimplifyLetStaticCaseSpec.v) has two classes of a constant
     kept at its place. Where each field is its own canonical simple
     the machine rebuilds the constant AS GIVEN: class (i). Else it
     rebuilds it WITH FIELDS REPLACED: class (ii). A run of each:
     [example_run_let_static_returns_statement].
     A Let of a static constant that is DROPPED has no like in the
     machine, which keeps each. A boxed number, a string, an array,
     code and a closure are not in the machine.
   - THE READINGS: the state of the machine is one counter and its
     values are data; what is read of a value is the same at each
     state.

   THE LIKE OF SIX CLAIMS ON THE CALLS OF A LET
   ([ix_let_run_claims]): the opening as a call and then the function;
   three calls keep the states (the opening; [ix_simplify_named] with
   the function for the bodies of functions at a fuel;
   [ix_map_flow_acc] with the function that records the binding); two
   calls answer at the state at which they are called. EACH HOLDS AT
   THE MACHINE, and each is exercised by the runs of a Let that
   return:
   [example_let_run_claims_hold_statement].
   The one of [ix_simplify_named] is proved from the two ways at each
   fuel and each outcome (a return or a raise), not from a fact of one
   call. Where the fuel is out it is met for want of a return:
   [example_simplify_named_out_of_fuel_statement].
   The one of [ix_map_flow_acc] leans on the rewrite id being among
   what is held: WITHOUT IT THE CLAIM IS REFUTED at the machine:
   [example_map_flow_acc_needs_rewrite_id_statement].

   THE WAY UP OF A CALL WHERE A CONTINUATION DOES NOT STAY. Where the
   two continuations of a call stay, the call is rebuilt as it is and
   the free names grow by those of the call:
   [example_apply_up_keeps_call_statement].
   Without it the rebuilt term is not the call, by a run of the way up
   for each of: extra arguments of the exception continuation (the
   free names grow by more than those of the call); a shortcut of the
   return continuation; a use of the return continuation that is
   specialised:
   [example_apply_up_exn_rewrite_changes_call_statement],
   [example_apply_up_shortcut_changes_call_statement],
   [example_apply_up_specialised_changes_call_statement].

   THE LIKE OF OTHER CLAIMS. On the way down of a Switch, with the
   continuation that returns its arguments (it holds):
   [example_switch_preserves_states_statement].
   On the recording of a use: the use is put before the uses of its
   continuation, and the uses of each other continuation, the
   environment and the bindings are as they were (it holds):
   [example_record_use_adds_one_use_statement].
   On [ix_map_flow_acc]: it changes no use (it holds):
   [example_map_flow_acc_keeps_uses_statement].

   RUNS of the toplevel, from the environment [call_env] of the landed
   instances of the model: one that returns for a term of each
   constructor; one of a term that has the eight forms; some that do
   not return.

   This is a proof-side toy, not a transcription of a compiler file as
   a whole. Source-derived call orders and control-flow shapes of its
   parts are identified in the CR and PROVENANCE.md. *)

From Stdlib Require Import ZArith String List.
Require SimplifyPort.Port_monad.
From OxCamlFlambda2 Require FlambdaModel FlambdaKindModel.
From OxCamlFlambda2Types Require FlambdaTypeGrammar FlambdaBindingTime
  FlambdaTypingEnv.
From SimplifyPortAgainstModel Require FlambdaModelCallsInstances.
From SimplifyPortAgainstModel Require Import SimplifyMachineSpec
  SimplifyExprInductionSpec.
Import ListNotations.

Module IXI := FlambdaModelCallsInstances.
Module IXE := FlambdaTypingEnv.Typing_env.

#[local] Abbreviation simple := FlambdaModel.simple.
#[local] Abbreviation variable := FlambdaModel.variable.
#[local] Abbreviation continuation := FlambdaModel.continuation.

(* No scheme of elimination is made for the types of this file (as in
   Port_monad.v): the proofs go by cases, and by induction on lists
   and on the fuel. *)
#[local] Unset Elimination Schemes.

(* ======================================================================== *)
(* 1. The small machine                                                     *)
(* ======================================================================== *)

Definition ix_comp (A : Type) : Type := nat -> nat -> gresult nat A.

Definition ix_machine : machine :=
  {| m_state := nat;
     m_comp := ix_comp;
     m_run := fun (A : Type) (m : ix_comp A) n c => m n c |}.

Definition ix_ret {A : Type} (a : A) : ix_comp A := fun _ c => GReturned a c.

Definition ix_bind {A B : Type} (m : ix_comp A) (k : A -> ix_comp B)
    : ix_comp B :=
  fun n c =>
    match m n c with
    | GReturned a c' => k a n c'
    | GRaised e c' => GRaised e c'
    | GOut_of_fuel => GOut_of_fuel
    end.

Definition ix_exn : Port_monad.exn :=
  Port_monad.Exn "Toy_call"%string Port_monad.Payload_unit.

Definition ix_raise {A : Type} : ix_comp A := fun _ c => GRaised ix_exn c.

Definition ix_out_of_fuel {A : Type} : ix_comp A := fun _ _ => GOut_of_fuel.

(* A new rewrite id: the counter. *)
Definition ix_fresh : ix_comp nat := fun _ c => GReturned c (S c).

Definition ix_of_option {A : Type} (o : option A) : ix_comp A :=
  match o with
  | Some a => ix_ret a
  | None => ix_raise
  end.

Fixpoint ix_fuel (n : nat) : Port_monad.fuel :=
  match n with
  | O => Port_monad.Out
  | S n => Port_monad.More (ix_fuel n)
  end.

(* The fuel of the run. *)
Definition ix_get_fuel : ix_comp Port_monad.fuel :=
  fun n c => GReturned (ix_fuel n) c.

(* The states: each has ok; a later state has a counter that is not
   below. *)
Definition ix_ok (_ : nat) : Prop := True.
Definition ix_stays (c c' : nat) : Prop := c <= c'.

(* ======================================================================== *)
(* 2. The terms, the simplified expressions, the accumulators               *)
(* ======================================================================== *)

Record ix_apply_cont : Type := Ix_ac {
  ix_ac_k : continuation;
  ix_ac_args : list simple
}.

Inductive ix_expr : Type :=
| Ix_let (x : variable) (s : simple) (body : ix_expr)
| Ix_let_function (x : variable) (code : ix_expr) (body : ix_expr)
| Ix_let_cont (k : continuation) (p : variable) (handler : ix_expr)
    (body : ix_expr)
| Ix_apply_cont (ac : ix_apply_cont)
| Ix_switch (scrutinee : simple) (arms : list (Z * ix_apply_cont))
| Ix_invalid (message : string)
| Ix_apply (callee : simple) (args : list simple) (k : continuation)
    (exn : continuation)
| Ix_let_cont_rec (handlers : list (continuation * variable * ix_expr))
    (body : ix_expr)
| Ix_let_static (sym : FlambdaModel.symbol) (fields : list simple)
    (body : ix_expr).

(* What a Let defines, and a Let as the way down takes it. *)
Inductive ix_named : Type :=
| Ix_named_simple (s : simple)
| Ix_named_function (code : ix_expr).

Record ix_let : Type := Ix_le {
  ix_le_var : variable;
  ix_le_named : ix_named;
  ix_le_body : ix_expr
}.

Inductive ix_rebuilt : Type :=
| Ix_rebuilt_let (x : variable) (s : simple) (body : ix_rebuilt)
| Ix_rebuilt_let_function (x : variable) (code : ix_rebuilt)
    (body : ix_rebuilt)
| Ix_rebuilt_let_cont (k : continuation) (p : variable)
    (handler : ix_rebuilt) (body : ix_rebuilt)
| Ix_rebuilt_apply_cont (ac : ix_apply_cont)
| Ix_rebuilt_switch (scrutinee : simple) (arms : list (Z * ix_apply_cont))
| Ix_rebuilt_invalid (message : string)
| Ix_rebuilt_apply (callee : simple) (args : list simple) (k : continuation)
    (exn : continuation) (exn_extra_args : list simple)
| Ix_rebuilt_let_cont_rec
    (handlers : list (continuation * variable * ix_rebuilt))
    (body : ix_rebuilt)
| Ix_rebuilt_let_static (sym : FlambdaModel.symbol) (fields : list simple)
    (body : ix_rebuilt).

(* A terminator has the rewrite id of each use that its simplification
   recorded. *)
Inductive ix_terminator : Type :=
| Ix_term_apply_cont (ac : ix_apply_cont) (id : nat)
| Ix_term_switch (scrutinee : simple) (arms : list (Z * ix_apply_cont))
    (ids : list nat)
| Ix_term_invalid (message : string)
| Ix_term_apply (callee : simple) (args : list simple) (k : continuation)
    (exn : continuation) (id_return id_exn : nat).

(* What a simplified Let binds. *)
Inductive ix_bound : Type :=
| Ix_bound_simple (s : simple)
| Ix_bound_function (code : ix_rebuilt).

(* A simplified expression: a chain, the outermost item at the head,
   and the terminator. An item is a simplified Let with its rewrite
   id, a Let_cont with its simplified handler, a Let_cont whose
   handler was deleted, a recursive Let_cont with its simplified
   handlers, a Let_cont whose simplified handler is to be put at its
   one use, or a Let of a static constant with its simplified
   fields. *)
Inductive ix_chain : Type :=
| Ix_chain_end
| Ix_chain_let (x : variable) (b : ix_bound) (rewrite_id : nat)
    (rest : ix_chain)
| Ix_chain_let_cont (k : continuation) (p : variable)
    (handler : ix_simplified) (rest : ix_chain)
| Ix_chain_no_handler (k : continuation) (rest : ix_chain)
| Ix_chain_let_cont_rec
    (handlers : list (continuation * variable * ix_simplified))
    (rest : ix_chain)
| Ix_chain_let_cont_inlined (k : continuation) (p : variable)
    (handler : ix_simplified) (rest : ix_chain)
| Ix_chain_let_static (sym : FlambdaModel.symbol) (fields : list simple)
    (rest : ix_chain)

with ix_simplified : Type :=
| Ix_se (chain : ix_chain) (t : ix_terminator).

Definition ix_se_chain (se : ix_simplified) : ix_chain :=
  match se with
  | Ix_se chain _ => chain
  end.

Definition ix_se_terminator (se : ix_simplified) : ix_terminator :=
  match se with
  | Ix_se _ t => t
  end.

(* The arguments of a use: the simples of an Apply_cont, those of an
   arm of a Switch, or the results of a call, of which nothing is
   known. Only a use of an Apply_cont may have the handler put at
   it. *)
Inductive ix_use_args : Type :=
| Ix_use_simples (args : list simple)
| Ix_use_results
| Ix_use_arm (args : list simple).

(* The accumulator of the way down: a typing environment of the model,
   the uses recorded (a continuation, a rewrite id, arguments) and the
   bindings recorded (a rewrite id, a variable). *)
Record ix_dacc : Type := Ix_da {
  ix_da_tenv : IXE.t;
  ix_da_uses : list (continuation * nat * ix_use_args);
  ix_da_flow : list (nat * variable)
}.

(* THE ENVIRONMENT OF CONTINUATIONS OF THE WAY UP: the shortcuts (a
   continuation, and the one that its uses are rebuilt to); the extra
   arguments of exception continuations; the uses that are specialised
   (a continuation, a rewrite id, and the continuation that this use
   is rebuilt to); THE HANDLERS ENTERED, each to be put at the use of
   its continuation (a continuation, the parameter and the rebuilt
   handler). *)
Record ix_uenv : Type := Ix_ue {
  ix_ue_shortcuts : list (continuation * continuation);
  ix_ue_exn_extra : list (continuation * list simple);
  ix_ue_specialised : list (continuation * nat * continuation);
  ix_ue_inlinable : list (continuation * (variable * ix_rebuilt))
}.

Definition ix_uenv_empty : ix_uenv := Ix_ue [] [] [] [].

Fixpoint ix_assoc {A : Type} (k : continuation)
    (l : list (continuation * A)) : option A :=
  match l with
  | [] => None
  | (k', a) :: l => if Pos.eqb k' k then Some a else ix_assoc k l
  end.

Definition ix_shortcut (uenv : ix_uenv) (k : continuation)
    : option continuation :=
  ix_assoc k (ix_ue_shortcuts uenv).

(* The handler entered for a continuation. *)
Definition ix_inlinable (uenv : ix_uenv) (k : continuation)
    : option (variable * ix_rebuilt) :=
  ix_assoc k (ix_ue_inlinable uenv).

Definition ix_exn_extra (uenv : ix_uenv) (k : continuation) : list simple :=
  match ix_assoc k (ix_ue_exn_extra uenv) with
  | Some extra => extra
  | None => []
  end.

Fixpoint ix_assoc_use (k : continuation) (id : nat)
    (l : list (continuation * nat * continuation)) : option continuation :=
  match l with
  | [] => None
  | (k', id', k'') :: l =>
    if andb (Pos.eqb k' k) (Nat.eqb id' id)
    then Some k''
    else ix_assoc_use k id l
  end.

Definition ix_specialised (uenv : ix_uenv) (k : continuation) (id : nat)
    : option continuation :=
  ix_assoc_use k id (ix_ue_specialised uenv).

(* The continuation that a use of [k] with the rewrite id [id] is
   rebuilt to: the one that the use is specialised to; else the
   shortcut of [k]; else [k]. *)
Definition ix_resolve (uenv : ix_uenv) (k : continuation) (id : nat)
    : continuation :=
  match ix_specialised uenv k id with
  | Some k' => k'
  | None =>
    match ix_shortcut uenv k with
    | Some k' => k'
    | None => k
    end
  end.

(* A CONTINUATION STAYS: it has no shortcut, no extra argument, and no
   use of it is specialised. A handler may be entered for it. *)
Definition ix_stays_cont (uenv : ix_uenv) (k : continuation) : Prop :=
  ix_shortcut uenv k = None
  /\ ix_exn_extra uenv k = []
  /\ forall id : nat, ix_specialised uenv k id = None.

(* The accumulator of the way up: the free variables so far, the
   environment of continuations, and the result of the flow (the
   bindings that the way down recorded, a rewrite id and a variable
   each). *)
Record ix_uacc : Type := Ix_ua {
  ix_ua_names : list variable;
  ix_ua_uenv : ix_uenv;
  ix_ua_flow_result : list (nat * variable)
}.

(* The way down answers a simplified expression and an accumulator of
   the way down; the way up answers a rebuilt term and an accumulator
   of the way up. *)
Definition ix_d2u : Type :=
  ix_dacc -> ix_simplified -> ix_comp (ix_simplified * ix_dacc).
Definition ix_after : Type :=
  ix_rebuilt -> ix_uacc -> ix_comp (ix_rebuilt * ix_uacc).

(* ======================================================================== *)
(* 3. The way up                                                            *)
(* ======================================================================== *)

Definition ix_simple_names (s : simple) : list variable :=
  match s with
  | FlambdaModel.Var x => [x]
  | _ => []
  end.

Definition ix_args_names (args : list simple) : list variable :=
  flat_map ix_simple_names args.

Definition ix_arms_names (arms : list (Z * ix_apply_cont))
    : list variable :=
  flat_map (fun arm : Z * ix_apply_cont => ix_args_names (ix_ac_args (snd arm)))
    arms.

Definition ix_terminator_names (t : ix_terminator) : list variable :=
  match t with
  | Ix_term_apply_cont ac _ => ix_args_names (ix_ac_args ac)
  | Ix_term_switch scrutinee arms _ =>
    ix_simple_names scrutinee ++ ix_arms_names arms
  | Ix_term_invalid _ => []
  | Ix_term_apply callee args _ _ _ _ =>
    ix_simple_names callee ++ ix_args_names args
  end.

Definition ix_bound_names (b : ix_bound) : list variable :=
  match b with
  | Ix_bound_simple s => ix_simple_names s
  | Ix_bound_function _ => []
  end.

(* The names of a simplified expression in the order in which the way
   up adds them: at a Let, the rest before the Let; at a Let_cont, the
   handler before the rest; at a recursive Let_cont, the handlers in
   their order, before the rest. *)
Fixpoint ix_se_names (se : ix_simplified) : list variable :=
  match se with
  | Ix_se chain t => ix_chain_names t chain
  end

with ix_chain_names (t : ix_terminator) (chain : ix_chain) {struct chain}
    : list variable :=
  match chain with
  | Ix_chain_end => ix_terminator_names t
  | Ix_chain_let _ b _ rest => ix_chain_names t rest ++ ix_bound_names b
  | Ix_chain_let_cont _ _ handler rest =>
    ix_se_names handler ++ ix_chain_names t rest
  | Ix_chain_no_handler _ rest => ix_chain_names t rest
  | Ix_chain_let_cont_rec handlers rest =>
    (fix names (hs : list (continuation * variable * ix_simplified))
         : list variable :=
       match hs with
       | [] => []
       | (_, handler) :: hs => ix_se_names handler ++ names hs
       end)
      handlers
    ++ ix_chain_names t rest
  | Ix_chain_let_cont_inlined _ _ handler rest =>
    ix_se_names handler ++ ix_chain_names t rest
  | Ix_chain_let_static _ fields rest =>
    ix_chain_names t rest ++ ix_args_names fields
  end.

(* The names of the simplified handlers of a group, in their order. *)
Fixpoint ix_handlers_names
    (handlers : list (continuation * variable * ix_simplified))
    : list variable :=
  match handlers with
  | [] => []
  | (_, handler) :: handlers =>
    ix_se_names handler ++ ix_handlers_names handlers
  end.

Definition ix_add_names (uacc : ix_uacc) (names : list variable) : ix_uacc :=
  Ix_ua (ix_ua_names uacc ++ names) (ix_ua_uenv uacc)
    (ix_ua_flow_result uacc).

(* The arms of a Switch, each with the continuation that its use is
   rebuilt to. *)
Fixpoint ix_resolve_arms (uenv : ix_uenv) (arms : list (Z * ix_apply_cont))
    (ids : list nat) : list (Z * ix_apply_cont) :=
  match arms, ids with
  | arm :: arms, id :: ids =>
    (fst arm,
     Ix_ac (ix_resolve uenv (ix_ac_k (snd arm)) id) (ix_ac_args (snd arm)))
    :: ix_resolve_arms uenv arms ids
  | _, _ => arms
  end.

(* An Apply_cont rebuilt, given the handlers entered: where a handler
   is entered for its continuation and it has one argument, a Let of
   the parameter, the argument, over that handler; else the Apply_cont
   given. *)
Definition ix_apply_cont_at
    (entered : list (continuation * (variable * ix_rebuilt)))
    (k : continuation) (args : list simple) (kept : ix_rebuilt)
    : ix_rebuilt :=
  match ix_assoc k entered, args with
  | Some (p, handler), [a] => Ix_rebuilt_let p a handler
  | _, _ => kept
  end.

(* THE TERMINATOR REBUILT, in an environment of continuations: an
   Apply_cont as the handler entered for its continuation, if there is
   one; else each use with the continuation that it is rebuilt to; a
   call with the extra arguments of its exception continuation. *)
Definition ix_rebuilt_terminator (uenv : ix_uenv) (t : ix_terminator)
    : ix_rebuilt :=
  match t with
  | Ix_term_apply_cont ac id =>
    ix_apply_cont_at (ix_ue_inlinable uenv) (ix_ac_k ac) (ix_ac_args ac)
      (Ix_rebuilt_apply_cont
         (Ix_ac (ix_resolve uenv (ix_ac_k ac) id) (ix_ac_args ac)))
  | Ix_term_switch scrutinee arms ids =>
    Ix_rebuilt_switch scrutinee (ix_resolve_arms uenv arms ids)
  | Ix_term_invalid message => Ix_rebuilt_invalid message
  | Ix_term_apply callee args k exn id_return id_exn =>
    Ix_rebuilt_apply callee args (ix_resolve uenv k id_return)
      (ix_resolve uenv exn id_exn) (ix_exn_extra uenv exn)
  end.

(* The names that the way up adds at a terminator: those of the
   terminator; at a call, those of the extra arguments of its
   exception continuation too. *)
Definition ix_up_names (uenv : ix_uenv) (t : ix_terminator)
    : list variable :=
  match t with
  | Ix_term_apply callee args _ exn _ _ =>
    ix_simple_names callee
    ++ ix_args_names args ++ ix_args_names (ix_exn_extra uenv exn)
  | _ => ix_terminator_names t
  end.

Definition ix_rebuild_terminator (t : ix_terminator) (uacc : ix_uacc)
    (after_rebuild : ix_after) : ix_comp (ix_rebuilt * ix_uacc) :=
  after_rebuild (ix_rebuilt_terminator (ix_ua_uenv uacc) t)
    (ix_add_names uacc (ix_up_names (ix_ua_uenv uacc) t)).

Definition ix_rebuilt_binding (x : variable) (b : ix_bound)
    (body : ix_rebuilt) : ix_rebuilt :=
  match b with
  | Ix_bound_simple s => Ix_rebuilt_let x s body
  | Ix_bound_function code => Ix_rebuilt_let_function x code body
  end.

Definition ix_rebuild_let (x : variable) (b : ix_bound) (body : ix_rebuilt)
    (uacc : ix_uacc) (after_rebuild : ix_after)
    : ix_comp (ix_rebuilt * ix_uacc) :=
  after_rebuild (ix_rebuilt_binding x b body)
    (ix_add_names uacc (ix_bound_names b)).

(* A Let of a static constant: the constant is put back at its place,
   over the rebuilt body. *)
Definition ix_rebuild_let_static (sym : FlambdaModel.symbol)
    (fields : list simple) (body : ix_rebuilt) (uacc : ix_uacc)
    (after_rebuild : ix_after) : ix_comp (ix_rebuilt * ix_uacc) :=
  after_rebuild (Ix_rebuilt_let_static sym fields body)
    (ix_add_names uacc (ix_args_names fields)).

(* A Let_cont, given the function for the rest of the chain and the
   function for an expression: the handler, then the body. *)
Definition ix_rebuild_let_cont
    (rebuild_body :
       ix_chain -> ix_uacc -> ix_after -> ix_comp (ix_rebuilt * ix_uacc))
    (rebuild_expr :
       ix_simplified -> ix_uacc -> ix_after ->
       ix_comp (ix_rebuilt * ix_uacc))
    (k : continuation) (p : variable) (handler : ix_simplified)
    (rest : ix_chain) (uacc : ix_uacc) (after_rebuild : ix_after)
    : ix_comp (ix_rebuilt * ix_uacc) :=
  rebuild_expr handler uacc
    (fun handler' uacc =>
       rebuild_body rest uacc
         (fun body uacc =>
            after_rebuild (Ix_rebuilt_let_cont k p handler' body) uacc)).

(* An accumulator with a handler entered for a continuation, and an
   accumulator with another environment. *)
Definition ix_enter_inlinable (k : continuation) (p : variable)
    (handler : ix_rebuilt) (uacc : ix_uacc) : ix_uacc :=
  Ix_ua (ix_ua_names uacc)
    (Ix_ue (ix_ue_shortcuts (ix_ua_uenv uacc))
       (ix_ue_exn_extra (ix_ua_uenv uacc))
       (ix_ue_specialised (ix_ua_uenv uacc))
       ((k, (p, handler)) :: ix_ue_inlinable (ix_ua_uenv uacc)))
    (ix_ua_flow_result uacc).

Definition ix_with_uenv (uenv : ix_uenv) (uacc : ix_uacc) : ix_uacc :=
  Ix_ua (ix_ua_names uacc) uenv (ix_ua_flow_result uacc).

(* A Let_cont whose handler is put at its one use: the handler; it is
   entered for the continuation; the body; the rebuilt body alone is
   given, with the environment that the handler's rebuilding gave: no
   Let_cont is left. *)
Definition ix_rebuild_let_cont_inlined
    (rebuild_body :
       ix_chain -> ix_uacc -> ix_after -> ix_comp (ix_rebuilt * ix_uacc))
    (rebuild_expr :
       ix_simplified -> ix_uacc -> ix_after ->
       ix_comp (ix_rebuilt * ix_uacc))
    (k : continuation) (p : variable) (handler : ix_simplified)
    (rest : ix_chain) (uacc : ix_uacc) (after_rebuild : ix_after)
    : ix_comp (ix_rebuilt * ix_uacc) :=
  rebuild_expr handler uacc
    (fun handler' uacc1 =>
       rebuild_body rest (ix_enter_inlinable k p handler' uacc1)
         (fun body uacc2 =>
            after_rebuild body (ix_with_uenv (ix_ua_uenv uacc1) uacc2))).

(* The handlers of a group, in their order, given the function for an
   expression. *)
Fixpoint ix_rebuild_handlers
    (rebuild_expr :
       ix_simplified -> ix_uacc -> ix_after ->
       ix_comp (ix_rebuilt * ix_uacc))
    (handlers : list (continuation * variable * ix_simplified))
    (uacc : ix_uacc)
    (after :
       list (continuation * variable * ix_rebuilt) -> ix_uacc ->
       ix_comp (ix_rebuilt * ix_uacc))
    : ix_comp (ix_rebuilt * ix_uacc) :=
  match handlers with
  | [] => after [] uacc
  | (kp, handler) :: handlers =>
    rebuild_expr handler uacc
      (fun handler' uacc =>
         ix_rebuild_handlers rebuild_expr handlers uacc
           (fun handlers' uacc => after ((kp, handler') :: handlers') uacc))
  end.

(* A recursive Let_cont: the handlers, then the body. *)
Definition ix_rebuild_let_cont_rec
    (rebuild_body :
       ix_chain -> ix_uacc -> ix_after -> ix_comp (ix_rebuilt * ix_uacc))
    (rebuild_expr :
       ix_simplified -> ix_uacc -> ix_after ->
       ix_comp (ix_rebuilt * ix_uacc))
    (handlers : list (continuation * variable * ix_simplified))
    (rest : ix_chain) (uacc : ix_uacc) (after_rebuild : ix_after)
    : ix_comp (ix_rebuilt * ix_uacc) :=
  ix_rebuild_handlers rebuild_expr handlers uacc
    (fun handlers' uacc =>
       rebuild_body rest uacc
         (fun body uacc =>
            after_rebuild (Ix_rebuilt_let_cont_rec handlers' body) uacc)).

(* THE WAY UP, of the shape of [rebuild_expr]: the function for the
   chain, which [rebuild_expr] has inside it, is here the second of
   one recursion on the fuel, with the terminator as an argument. *)
Fixpoint ix_rebuild_expr (fuel : Port_monad.fuel) (expr : ix_simplified)
    (uacc : ix_uacc) (after_rebuild : ix_after) {struct fuel}
    : ix_comp (ix_rebuilt * ix_uacc) :=
  match fuel with
  | Port_monad.Out => ix_out_of_fuel
  | Port_monad.More fuel =>
    ix_rebuild_chain fuel (ix_se_terminator expr) (ix_se_chain expr) uacc
      after_rebuild
  end

with ix_rebuild_chain (fuel : Port_monad.fuel) (t : ix_terminator)
    (chain : ix_chain) (uacc : ix_uacc) (after_rebuild : ix_after)
    {struct fuel} : ix_comp (ix_rebuilt * ix_uacc) :=
  match fuel with
  | Port_monad.Out => ix_out_of_fuel
  | Port_monad.More fuel =>
    match chain with
    | Ix_chain_end => ix_rebuild_terminator t uacc after_rebuild
    | Ix_chain_let x b _ rest =>
      ix_rebuild_chain fuel t rest uacc
        (fun body uacc => ix_rebuild_let x b body uacc after_rebuild)
    | Ix_chain_let_cont k p handler rest =>
      ix_rebuild_let_cont (ix_rebuild_chain fuel t) (ix_rebuild_expr fuel) k
        p handler rest uacc after_rebuild
    | Ix_chain_no_handler _ rest =>
      ix_rebuild_chain fuel t rest uacc after_rebuild
    | Ix_chain_let_cont_rec handlers rest =>
      ix_rebuild_let_cont_rec (ix_rebuild_chain fuel t)
        (ix_rebuild_expr fuel) handlers rest uacc after_rebuild
    | Ix_chain_let_cont_inlined k p handler rest =>
      ix_rebuild_let_cont_inlined (ix_rebuild_chain fuel t)
        (ix_rebuild_expr fuel) k p handler rest uacc after_rebuild
    | Ix_chain_let_static sym fields rest =>
      ix_rebuild_chain fuel t rest uacc
        (fun body uacc =>
           ix_rebuild_let_static sym fields body uacc after_rebuild)
    end
  end.

(* ======================================================================== *)
(* 4. The way down                                                          *)
(* ======================================================================== *)

(* What a simple becomes: the canonical simple that the model answers
   for it at the name mode normal. *)
Definition ix_canonical (tenv : IXE.t) (s : simple) : option simple :=
  match
    IXE.type_simple_in_term_exn tenv
      (Some FlambdaBindingTime.Name_mode.normal) s
  with
  | Some (Some (_, c)) => Some c
  | _ => None
  end.

Fixpoint ix_canonicals (tenv : IXE.t) (l : list simple)
    : option (list simple) :=
  match l with
  | [] => Some []
  | s :: r =>
    match ix_canonical tenv s, ix_canonicals tenv r with
    | Some c, Some cs => Some (c :: cs)
    | _, _ => None
    end
  end.

(* The environment with the variable defined at the kind Value;
   nothing more is known of the variable. *)
Definition ix_add_unknown (tenv : IXE.t) (x : variable) : IXE.t :=
  IXE.add_variable_definition tenv x FlambdaKindModel.Value
    FlambdaBindingTime.Name_mode.normal.

(* The environment with the symbol defined. *)
Definition ix_add_symbol (tenv : IXE.t) (sym : FlambdaModel.symbol)
    : IXE.t :=
  IXE.add_symbol_definition tenv sym.

(* The environment with the variable defined at the kind Value and
   made an alias of the canonical simple of the simple by the model's
   [add_alias], which takes two canonical elements. *)
Definition ix_add_alias (tenv : IXE.t) (x : variable) (s : simple)
    : option IXE.t :=
  match ix_canonical tenv s with
  | Some c =>
    match
      IXE.add_alias (ix_add_unknown tenv x) (FlambdaModel.Var x) c
    with
    | Some (FlambdaTypeGrammar.Ok res) => Some (IXE.add_alias_result_t res)
    | _ => None
    end
  | None => None
  end.

(* An accumulator with another environment. *)
Definition ix_with_tenv (tenv : IXE.t) (dacc : ix_dacc) : ix_dacc :=
  Ix_da tenv (ix_da_uses dacc) (ix_da_flow dacc).

(* One use recorded, with a new rewrite id. *)
Definition ix_record_use (dacc : ix_dacc) (k : continuation)
    (args : ix_use_args) : ix_comp (ix_dacc * nat) :=
  ix_bind ix_fresh
    (fun id =>
       ix_ret
         (Ix_da (ix_da_tenv dacc) ((k, id, args) :: ix_da_uses dacc)
            (ix_da_flow dacc),
          id)).

(* One use for each arm, in the order of the arms. *)
Fixpoint ix_record_arms (dacc : ix_dacc) (arms : list (Z * ix_apply_cont))
    : ix_comp (ix_dacc * list nat) :=
  match arms with
  | [] => ix_ret (dacc, [])
  | arm :: rest =>
    ix_bind
      (ix_record_use dacc (ix_ac_k (snd arm))
         (Ix_use_arm (ix_ac_args (snd arm))))
      (fun p =>
         ix_bind (ix_record_arms (fst p) rest)
           (fun q => ix_ret (fst q, snd p :: snd q)))
  end.

Definition ix_simplify_apply_cont (dacc : ix_dacc) (ac : ix_apply_cont)
    (down_to_up : ix_d2u) : ix_comp (ix_simplified * ix_dacc) :=
  ix_bind (ix_of_option (ix_canonicals (ix_da_tenv dacc) (ix_ac_args ac)))
    (fun args =>
       ix_bind (ix_record_use dacc (ix_ac_k ac) (Ix_use_simples args))
         (fun p =>
            down_to_up (fst p)
              (Ix_se Ix_chain_end
                 (Ix_term_apply_cont (Ix_ac (ix_ac_k ac) args) (snd p))))).

Definition ix_simplify_switch (dacc : ix_dacc) (scrutinee : simple)
    (arms : list (Z * ix_apply_cont)) (down_to_up : ix_d2u)
    : ix_comp (ix_simplified * ix_dacc) :=
  ix_bind (ix_of_option (ix_canonical (ix_da_tenv dacc) scrutinee))
    (fun scrutinee' =>
       ix_bind (ix_record_arms dacc arms)
         (fun p =>
            down_to_up (fst p)
              (Ix_se Ix_chain_end (Ix_term_switch scrutinee' arms (snd p))))).

(* AN APPLY, kept as it is. The two functions are given as to
   [simplify_apply]; a call that is kept runs neither. *)
Definition ix_simplify_apply
    (simplify_expr :
       ix_dacc -> ix_expr -> ix_d2u -> ix_comp (ix_simplified * ix_dacc))
    (rebuild_expr :
       ix_simplified -> ix_uacc -> ix_after ->
       ix_comp (ix_rebuilt * ix_uacc))
    (dacc : ix_dacc) (callee : simple) (args : list simple)
    (k exn : continuation) (down_to_up : ix_d2u)
    : ix_comp (ix_simplified * ix_dacc) :=
  ix_bind (ix_of_option (ix_canonical (ix_da_tenv dacc) callee))
    (fun callee' =>
       ix_bind (ix_of_option (ix_canonicals (ix_da_tenv dacc) args))
         (fun args' =>
            ix_bind (ix_record_use dacc k Ix_use_results)
              (fun p =>
                 ix_bind (ix_record_use (fst p) exn Ix_use_results)
                   (fun q =>
                      down_to_up (fst q)
                        (Ix_se Ix_chain_end
                           (Ix_term_apply callee' args' k exn (snd p)
                              (snd q))))))).

(* THE CALLS OF A LET. *)

(* The opening of a Let: a stamp is taken; the variable and the body
   are answered. *)
Definition ix_open_let (le : ix_let) : ix_comp (variable * ix_expr) :=
  fun _ c => GReturned (ix_le_var le, ix_le_body le) (S c).

(* The function on the opened Let: a stamp is taken, and the function
   is run on the variable and the body. *)
Definition ix_let_pattern_match {A : Type} (le : ix_let)
    (f : variable -> ix_expr -> ix_comp A) : ix_comp A :=
  fun n c => f (ix_le_var le) (ix_le_body le) n (S c).

(* What the simplification of what a Let defines answers: an
   accumulator that has the variable in its environment, and the
   bindings to place. *)
Record ix_named_result : Type := Ix_nr {
  ix_nr_dacc : ix_dacc;
  ix_nr_bindings : list (variable * ix_bound)
}.

Definition ix_function_body_simplifier : Type :=
  ix_dacc -> ix_expr -> ix_comp (ix_rebuilt * ix_uacc).

(* A simple becomes its canonical simple, and the variable an alias of
   it. The body of a function is simplified by the function given, in
   the environment of the Let with no use and no binding; nothing is
   known of the variable. *)
Definition ix_simplify_named (dacc : ix_dacc) (x : variable)
    (named : ix_named)
    (simplify_function_body : ix_function_body_simplifier)
    : ix_comp ix_named_result :=
  match named with
  | Ix_named_simple s =>
    ix_bind (ix_of_option (ix_canonical (ix_da_tenv dacc) s))
      (fun s' =>
         ix_bind (ix_of_option (ix_add_alias (ix_da_tenv dacc) x s))
           (fun tenv =>
              ix_ret
                (Ix_nr (ix_with_tenv tenv dacc) [(x, Ix_bound_simple s')])))
  | Ix_named_function code =>
    ix_bind (simplify_function_body (Ix_da (ix_da_tenv dacc) [] []) code)
      (fun p =>
         ix_ret
           (Ix_nr (ix_with_tenv (ix_add_unknown (ix_da_tenv dacc) x) dacc)
              [(x, Ix_bound_function (fst p))]))
  end.

Definition ix_bindings_to_place (r : ix_named_result)
    : ix_comp (list (variable * ix_bound)) :=
  ix_ret (ix_nr_bindings r).

(* The function that records the bindings of a result, with a rewrite
   id, in the bindings of an accumulator. *)
Definition ix_update_data_flow (r : ix_named_result) (rewrite_id : nat)
    (flow : list (nat * variable)) : ix_comp (list (nat * variable)) :=
  ix_bind (ix_bindings_to_place r)
    (fun bindings =>
       ix_ret
         (map (fun b : variable * ix_bound => (rewrite_id, fst b)) bindings
          ++ flow)).

Definition ix_map_flow_acc (dacc : ix_dacc)
    (f : list (nat * variable) -> ix_comp (list (nat * variable)))
    : ix_comp ix_dacc :=
  ix_bind (f (ix_da_flow dacc))
    (fun flow => ix_ret (Ix_da (ix_da_tenv dacc) (ix_da_uses dacc) flow)).

Fixpoint ix_place (bindings : list (variable * ix_bound)) (rewrite_id : nat)
    (chain : ix_chain) : ix_chain :=
  match bindings with
  | [] => chain
  | b :: rest =>
    Ix_chain_let (fst b) (snd b) rewrite_id (ix_place rest rewrite_id chain)
  end.

(* The simplified Let: the bindings before the chain of the body. *)
Definition ix_simplified_let (bindings : list (variable * ix_bound))
    (rewrite_id : nat) (body : ix_simplified) : ix_comp ix_simplified :=
  ix_ret
    (Ix_se (ix_place bindings rewrite_id (ix_se_chain body))
       (ix_se_terminator body)).

(* A Let, opened, of the shape of [simplify_let0]. *)
Definition ix_simplify_let0
    (simplify_expr :
       ix_dacc -> ix_expr -> ix_d2u -> ix_comp (ix_simplified * ix_dacc))
    (simplify_function_body : ix_function_body_simplifier) (dacc : ix_dacc)
    (le : ix_let) (down_to_up : ix_d2u) (x : variable) (body : ix_expr)
    : ix_comp (ix_simplified * ix_dacc) :=
  ix_bind (ix_simplify_named dacc x (ix_le_named le) simplify_function_body)
    (fun r =>
       ix_bind ix_fresh
         (fun rewrite_id =>
            ix_bind
              (ix_map_flow_acc (ix_nr_dacc r)
                 (fun flow => ix_update_data_flow r rewrite_id flow))
              (fun dacc =>
                 simplify_expr dacc body
                   (fun dacc body =>
                      ix_bind (ix_bindings_to_place r)
                        (fun bindings =>
                           ix_bind
                             (ix_simplified_let bindings rewrite_id body)
                             (fun se => down_to_up dacc se)))))).

(* A Let, of the shape of [Simplify_let_expr.simplify_let]. *)
Definition ix_simplify_let_with
    (simplify_expr :
       ix_dacc -> ix_expr -> ix_d2u -> ix_comp (ix_simplified * ix_dacc))
    (simplify_function_body : ix_function_body_simplifier) (dacc : ix_dacc)
    (le : ix_let) (down_to_up : ix_d2u)
    : ix_comp (ix_simplified * ix_dacc) :=
  ix_let_pattern_match le
    (fun x body =>
       ix_simplify_let0 simplify_expr simplify_function_body dacc le
         down_to_up x body).

(* A LET_CONT. *)

(* The arguments of the uses of a continuation. *)
Definition ix_uses_of (k : continuation)
    (uses : list (continuation * nat * ix_use_args)) : list ix_use_args :=
  flat_map
    (fun u : continuation * nat * ix_use_args =>
       if Pos.eqb (fst (fst u)) k then [snd u] else [])
    uses.

(* The one argument of a use, where it has one. *)
Definition ix_use_argument (use : ix_use_args) : option simple :=
  match use with
  | Ix_use_simples [a] => Some a
  | Ix_use_arm [a] => Some a
  | _ => None
  end.

Definition ix_same_argument (a : simple) (use : ix_use_args) : bool :=
  match ix_use_argument use with
  | Some b => if FlambdaModel.simple_eq_dec a b then true else false
  | None => false
  end.

(* THE JOIN at a handler of one parameter. A use of the results of a
   call gives no join. *)
Definition ix_join (tenv : IXE.t) (uses : list ix_use_args)
    : option simple :=
  match uses with
  | use :: rest =>
    match ix_use_argument use with
    | Some a =>
      if forallb (ix_same_argument a) rest
      then
        match ix_canonical tenv a with
        | Some c => if FlambdaModel.simple_eq_dec c a then Some a else None
        | None => None
        end
      else None
    | None => None
    end
  | [] => None
  end.

(* THE ONE USE AT WHICH THE HANDLER MAY BE PUT: the continuation has
   one use, it is of an Apply_cont, and it has one argument. *)
Definition ix_one_use (uses : list ix_use_args) : option simple :=
  match uses with
  | [Ix_use_simples [a]] => Some a
  | _ => None
  end.

(* The environment of a handler: the parameter an alias of the simple
   of the join, or a variable of which nothing is known. *)
Definition ix_param_env (tenv : IXE.t) (p : variable) (j : option simple)
    : option IXE.t :=
  match j with
  | Some a => ix_add_alias tenv p a
  | None => Some (ix_add_unknown tenv p)
  end.

Definition ix_add_let_cont (k : continuation) (p : variable)
    (handler body : ix_simplified) : ix_simplified :=
  Ix_se (Ix_chain_let_cont k p handler (ix_se_chain body))
    (ix_se_terminator body).

Definition ix_add_no_handler (k : continuation) (body : ix_simplified)
    : ix_simplified :=
  Ix_se (Ix_chain_no_handler k (ix_se_chain body)) (ix_se_terminator body).

Definition ix_add_let_cont_inlined (k : continuation) (p : variable)
    (handler body : ix_simplified) : ix_simplified :=
  Ix_se (Ix_chain_let_cont_inlined k p handler (ix_se_chain body))
    (ix_se_terminator body).

(* A Let_cont, given the function for a term: the body; then, where
   the continuation has a use, the handler: WITH THE ONE USE OF AN
   Apply_cont, in the environment with the parameter an alias of the
   argument of that use, and the handler is to be put at the use; else
   in the environment of the join, and the handler is kept. The
   accumulator given to the continuation has the environment of the
   Let_cont. *)
Definition ix_simplify_let_cont
    (simplify_expr :
       ix_dacc -> ix_expr -> ix_d2u -> ix_comp (ix_simplified * ix_dacc))
    (dacc : ix_dacc) (k : continuation) (p : variable)
    (handler body : ix_expr) (down_to_up : ix_d2u)
    : ix_comp (ix_simplified * ix_dacc) :=
  simplify_expr dacc body
    (fun dacc_body se_body =>
       match ix_uses_of k (ix_da_uses dacc_body) with
       | [] =>
         down_to_up (ix_with_tenv (ix_da_tenv dacc) dacc_body)
           (ix_add_no_handler k se_body)
       | use :: uses =>
         match ix_one_use (use :: uses) with
         | Some a =>
           ix_bind
             (ix_of_option (ix_param_env (ix_da_tenv dacc) p (Some a)))
             (fun tenv =>
                simplify_expr (ix_with_tenv tenv dacc_body) handler
                  (fun dacc_handler se_handler =>
                     down_to_up
                       (ix_with_tenv (ix_da_tenv dacc) dacc_handler)
                       (ix_add_let_cont_inlined k p se_handler se_body)))
         | None =>
           ix_bind
             (ix_of_option
                (ix_param_env (ix_da_tenv dacc) p
                   (ix_join (ix_da_tenv dacc) (use :: uses))))
             (fun tenv =>
                simplify_expr (ix_with_tenv tenv dacc_body) handler
                  (fun dacc_handler se_handler =>
                     down_to_up
                       (ix_with_tenv (ix_da_tenv dacc) dacc_handler)
                       (ix_add_let_cont k p se_handler se_body)))
         end
       end).

(* A RECURSIVE LET_CONT. *)

Definition ix_add_let_cont_rec
    (handlers : list (continuation * variable * ix_simplified))
    (body : ix_simplified) : ix_simplified :=
  Ix_se (Ix_chain_let_cont_rec handlers (ix_se_chain body))
    (ix_se_terminator body).

(* A handler that the loop may take: its continuation is not among
   those done, and it has a use. *)
Definition ix_handler_to_simplify (done : list continuation)
    (uses : list (continuation * nat * ix_use_args))
    (h : continuation * variable * ix_expr) : bool :=
  negb (existsb (Pos.eqb (fst (fst h))) done)
  && match ix_uses_of (fst (fst h)) uses with
     | [] => false
     | _ :: _ => true
     end.

(* THE LOOP ON THE HANDLERS OF A GROUP, by recursion on its own fuel:
   the handler taken is the one that comes before the others, in the
   group, among those that may be taken; it goes down in the
   environment of the Let_cont with its parameter a variable of which
   nothing is known, and the loop goes on from the accumulator that
   its continuation is given. Where no handler may be taken, the
   continuation of the Let_cont is given the accumulator, with the
   environment of the Let_cont, and the simplified group before the
   simplified body. *)
Fixpoint ix_rec_loop
    (simplify_expr :
       ix_dacc -> ix_expr -> ix_d2u -> ix_comp (ix_simplified * ix_dacc))
    (tenv : IXE.t) (handlers : list (continuation * variable * ix_expr))
    (down_to_up : ix_d2u) (se_body : ix_simplified)
    (fuel : Port_monad.fuel) (done : list continuation)
    (simplified : list (continuation * variable * ix_simplified))
    (dacc : ix_dacc) {struct fuel} : ix_comp (ix_simplified * ix_dacc) :=
  match fuel with
  | Port_monad.Out => ix_out_of_fuel
  | Port_monad.More fuel =>
    match find (ix_handler_to_simplify done (ix_da_uses dacc)) handlers with
    | None =>
      down_to_up (ix_with_tenv tenv dacc)
        (ix_add_let_cont_rec (rev simplified) se_body)
    | Some h =>
      simplify_expr (ix_with_tenv (ix_add_unknown tenv (snd (fst h))) dacc)
        (snd h)
        (fun dacc_handler se_handler =>
           ix_rec_loop simplify_expr tenv handlers down_to_up se_body fuel
             (fst (fst h) :: done) ((fst h, se_handler) :: simplified)
             dacc_handler)
    end
  end.

(* A recursive Let_cont, given the function for a term: the fuel of
   the run is read; the body; then the loop on that fuel. *)
Definition ix_simplify_let_cont_rec
    (simplify_expr :
       ix_dacc -> ix_expr -> ix_d2u -> ix_comp (ix_simplified * ix_dacc))
    (dacc : ix_dacc) (handlers : list (continuation * variable * ix_expr))
    (body : ix_expr) (down_to_up : ix_d2u)
    : ix_comp (ix_simplified * ix_dacc) :=
  ix_bind ix_get_fuel
    (fun fuel =>
       simplify_expr dacc body
         (fun dacc_body se_body =>
            ix_rec_loop simplify_expr (ix_da_tenv dacc) handlers down_to_up
              se_body fuel [] [] dacc_body)).

(* A LET OF A STATIC CONSTANT: one symbol bound to a block of simples.
   The fields become their canonical simples; the body goes down in
   the environment with the symbol defined; the continuation is given
   the simplified expression with the constant kept at its place. *)
Definition ix_add_let_static (sym : FlambdaModel.symbol)
    (fields : list simple) (body : ix_simplified) : ix_simplified :=
  Ix_se (Ix_chain_let_static sym fields (ix_se_chain body))
    (ix_se_terminator body).

Definition ix_simplify_let_static
    (simplify_expr :
       ix_dacc -> ix_expr -> ix_d2u -> ix_comp (ix_simplified * ix_dacc))
    (dacc : ix_dacc) (sym : FlambdaModel.symbol) (fields : list simple)
    (body : ix_expr) (down_to_up : ix_d2u)
    : ix_comp (ix_simplified * ix_dacc) :=
  ix_bind (ix_of_option (ix_canonicals (ix_da_tenv dacc) fields))
    (fun fields' =>
       simplify_expr
         (ix_with_tenv (ix_add_symbol (ix_da_tenv dacc) sym) dacc) body
         (fun dacc_body se_body =>
            down_to_up dacc_body (ix_add_let_static sym fields' se_body))).

(* THE TOPLEVEL, of the shape of [simplify_toplevel_common]: the way
   down, given as a function, with the continuation that returns; an
   accumulator of the way up is made, with the bindings of the
   accumulator of the way down as its result of the flow; then the
   way up, at the fuel of the run, with the continuation that
   returns. *)
Definition ix_uacc_create (dacc : ix_dacc) : ix_uacc :=
  Ix_ua [] ix_uenv_empty (ix_da_flow dacc).

Definition ix_simplify_toplevel_common (dacc : ix_dacc)
    (simplify : ix_dacc -> ix_d2u -> ix_comp (ix_simplified * ix_dacc))
    : ix_comp (ix_rebuilt * ix_uacc) :=
  ix_bind (simplify dacc (fun dacc expr => ix_ret (expr, dacc)))
    (fun p =>
       ix_bind ix_get_fuel
         (fun fuel =>
            ix_rebuild_expr fuel (fst p) (ix_uacc_create (snd p))
              (fun expr uacc => ix_ret (expr, uacc)))).

(* THE WAY DOWN, of the shape of [simplify_expr],
   [simplify_function_body] and [simplify_let]: each takes one
   fuel. *)
Fixpoint ix_simplify_expr (fuel : Port_monad.fuel) (dacc : ix_dacc)
    (expr : ix_expr) (down_to_up : ix_d2u) {struct fuel}
    : ix_comp (ix_simplified * ix_dacc) :=
  match fuel with
  | Port_monad.Out => ix_out_of_fuel
  | Port_monad.More fuel =>
    match expr with
    | Ix_let x s body =>
      ix_simplify_let fuel dacc (Ix_le x (Ix_named_simple s) body) down_to_up
    | Ix_let_function x code body =>
      ix_simplify_let fuel dacc (Ix_le x (Ix_named_function code) body)
        down_to_up
    | Ix_let_cont k p handler body =>
      ix_simplify_let_cont (ix_simplify_expr fuel) dacc k p handler body
        down_to_up
    | Ix_apply_cont ac => ix_simplify_apply_cont dacc ac down_to_up
    | Ix_switch scrutinee arms =>
      ix_simplify_switch dacc scrutinee arms down_to_up
    | Ix_invalid message =>
      down_to_up dacc (Ix_se Ix_chain_end (Ix_term_invalid message))
    | Ix_apply callee args k exn =>
      ix_simplify_apply (ix_simplify_expr fuel) (ix_rebuild_expr fuel) dacc
        callee args k exn down_to_up
    | Ix_let_cont_rec handlers body =>
      ix_simplify_let_cont_rec (ix_simplify_expr fuel) dacc handlers body
        down_to_up
    | Ix_let_static sym fields body =>
      ix_simplify_let_static (ix_simplify_expr fuel) dacc sym fields body
        down_to_up
    end
  end

with ix_simplify_function_body (fuel : Port_monad.fuel) (dacc : ix_dacc)
    (expr : ix_expr) {struct fuel} : ix_comp (ix_rebuilt * ix_uacc) :=
  match fuel with
  | Port_monad.Out => ix_out_of_fuel
  | Port_monad.More fuel =>
    ix_simplify_toplevel_common dacc
      (fun dacc down_to_up => ix_simplify_expr fuel dacc expr down_to_up)
  end

with ix_simplify_let (fuel : Port_monad.fuel) (dacc : ix_dacc)
    (le : ix_let) (down_to_up : ix_d2u) {struct fuel}
    : ix_comp (ix_simplified * ix_dacc) :=
  match fuel with
  | Port_monad.Out => ix_out_of_fuel
  | Port_monad.More fuel =>
    ix_simplify_let_with (ix_simplify_expr fuel)
      (ix_simplify_function_body fuel) dacc le down_to_up
  end.

(* The toplevel on a term, with the way down at a fuel. *)
Definition ix_simplify_toplevel (fuel : Port_monad.fuel) (dacc : ix_dacc)
    (expr : ix_expr) : ix_comp (ix_rebuilt * ix_uacc) :=
  ix_simplify_toplevel_common dacc
    (fun dacc down_to_up => ix_simplify_expr fuel dacc expr down_to_up).

(* The two functions at the types of the machine. *)
Definition ix_simp
    : Port_monad.fuel -> ix_dacc -> ix_expr ->
      (ix_dacc -> ix_simplified ->
       m_comp ix_machine (ix_simplified * ix_dacc)) ->
      m_comp ix_machine (ix_simplified * ix_dacc) :=
  ix_simplify_expr.

Definition ix_reb
    : Port_monad.fuel -> ix_simplified -> ix_uacc ->
      (ix_rebuilt -> ix_uacc -> m_comp ix_machine (ix_rebuilt * ix_uacc)) ->
      m_comp ix_machine (ix_rebuilt * ix_uacc) :=
  ix_rebuild_expr.

(* ======================================================================== *)
(* 5. The cases, [pre] and [post]                                           *)
(* ======================================================================== *)

Inductive ix_case : Type :=
| Ix_case_let
| Ix_case_let_cont
| Ix_case_apply_cont
| Ix_case_switch
| Ix_case_invalid
| Ix_case_apply
| Ix_case_let_cont_rec
| Ix_case_let_static.

Definition ix_case_of (e : ix_expr) : ix_case :=
  match e with
  | Ix_let _ _ _ => Ix_case_let
  | Ix_let_function _ _ _ => Ix_case_let
  | Ix_let_cont _ _ _ _ => Ix_case_let_cont
  | Ix_apply_cont _ => Ix_case_apply_cont
  | Ix_switch _ _ => Ix_case_switch
  | Ix_invalid _ => Ix_case_invalid
  | Ix_apply _ _ _ _ => Ix_case_apply
  | Ix_let_cont_rec _ _ => Ix_case_let_cont_rec
  | Ix_let_static _ _ _ => Ix_case_let_static
  end.

(* The world of the way down is the term; the world of the way up is
   an environment and a term. *)
Definition ix_case1 (c : ix_case) (w : ix_expr) : Prop := ix_case_of w = c.
Definition ix_case2 (c : ix_case) (w : IXE.t * ix_expr) : Prop :=
  ix_case_of (snd w) = c.

(* The rewrite ids of the uses and of the bindings of an accumulator,
   and of a terminator, are below the counter. *)
Definition ix_dacc_held (c : nat) (dacc : ix_dacc) : Prop :=
  Forall (fun u : continuation * nat * ix_use_args => snd (fst u) < c)
    (ix_da_uses dacc)
  /\ Forall (fun b : nat * variable => fst b < c) (ix_da_flow dacc).

Definition ix_terminator_held (c : nat) (t : ix_terminator) : Prop :=
  match t with
  | Ix_term_apply_cont _ id => id < c
  | Ix_term_switch _ _ ids => Forall (fun id : nat => id < c) ids
  | Ix_term_invalid _ => True
  | Ix_term_apply _ _ _ _ id_return id_exn => id_return < c /\ id_exn < c
  end.

(* The environment after the Lets of a term. *)
Fixpoint ix_env_after (tenv : IXE.t) (e : ix_expr) : option IXE.t :=
  match e with
  | Ix_let x s body =>
    match ix_add_alias tenv x s with
    | Some tenv' => ix_env_after tenv' body
    | None => None
    end
  | Ix_let_function x _ body => ix_env_after (ix_add_unknown tenv x) body
  | Ix_let_static sym _ body => ix_env_after (ix_add_symbol tenv sym) body
  | _ => Some tenv
  end.

(* One of the handlers of a group, with this continuation and this
   parameter, stands to [b] as [R] says at the parameter. *)
Definition ix_among {A B : Type} (R : variable -> A -> B -> Prop)
    : list (continuation * variable * A) -> continuation -> variable -> B ->
      Prop :=
  fix among (handlers : list (continuation * variable * A))
      (k : continuation) (p : variable) (b : B) : Prop :=
    match handlers with
    | [] => False
    | (k', p', a) :: handlers =>
      (k' = k /\ p' = p /\ R p a b) \/ among handlers k p b
    end.

(* THE CONTINUATIONS THAT A TERM NAMES. The code of a function is not
   counted: it goes up from an environment of its own. *)
Fixpoint ix_conts (e : ix_expr) : list continuation :=
  match e with
  | Ix_let _ _ body => ix_conts body
  | Ix_let_function _ _ body => ix_conts body
  | Ix_let_cont _ _ handler body => ix_conts handler ++ ix_conts body
  | Ix_apply_cont ac => [ix_ac_k ac]
  | Ix_switch _ arms =>
    map (fun arm : Z * ix_apply_cont => ix_ac_k (snd arm)) arms
  | Ix_invalid _ => []
  | Ix_apply _ _ k exn => [k; exn]
  | Ix_let_cont_rec handlers body =>
    flat_map
      (fun h : continuation * variable * ix_expr => ix_conts (snd h))
      handlers
    ++ ix_conts body
  | Ix_let_static _ _ body => ix_conts body
  end.

(* Each continuation that the term names stays. *)
Definition ix_quiet (uenv : ix_uenv) (e : ix_expr) : Prop :=
  Forall (ix_stays_cont uenv) (ix_conts e).

(* WHAT IS REBUILT, FOR A TERM, in an environment, AT THE HANDLERS
   ENTERED [entered]: each Let of a simple with the canonical simple
   of its simple, over what is rebuilt for its body in the environment
   that follows the Let; a Let of a function with what is rebuilt for
   its code with no handler entered; a Let_cont as what is rebuilt for
   its body alone, or with what is rebuilt for its handler in an
   environment of the parameter, or AS WHAT IS REBUILT FOR ITS BODY
   WITH, ENTERED FOR ITS CONTINUATION, what is rebuilt for its handler
   where the parameter is an alias of a simple; an Apply_cont with the
   canonical simples of its arguments, or, where a handler is entered
   for its continuation and it has one argument, a Let of the
   parameter over that handler; a Switch with the canonical
   simple of its scrutinee and its arms as they are; an Invalid; an
   Apply with the canonical simples of its callee and arguments; a
   recursive Let_cont with what is rebuilt for its body and, for each
   handler rebuilt, what is rebuilt for a handler of the group of that
   continuation and parameter in the environment with the parameter
   unknown; a Let of a static constant with the canonical simples of
   its fields, over what is rebuilt for its body in the environment
   with the symbol defined. *)
Fixpoint ix_rebuilds
    (entered : list (continuation * (variable * ix_rebuilt))) (tenv : IXE.t)
    (e : ix_expr) (re : ix_rebuilt) : Prop :=
  match e with
  | Ix_let x s body =>
    exists (s' : simple) (tenv' : IXE.t) (body' : ix_rebuilt),
      ix_canonical tenv s = Some s'
      /\ ix_add_alias tenv x s = Some tenv'
      /\ ix_rebuilds entered tenv' body body'
      /\ re = Ix_rebuilt_let x s' body'
  | Ix_let_function x code body =>
    exists code' body' : ix_rebuilt,
      ix_rebuilds [] tenv code code'
      /\ ix_rebuilds entered (ix_add_unknown tenv x) body body'
      /\ re = Ix_rebuilt_let_function x code' body'
  | Ix_let_cont k p handler body =>
    ix_rebuilds entered tenv body re
    \/ (exists (j : option simple) (tenv' : IXE.t)
          (handler' body' : ix_rebuilt),
          ix_param_env tenv p j = Some tenv'
          /\ ix_rebuilds entered tenv' handler handler'
          /\ ix_rebuilds entered tenv body body'
          /\ re = Ix_rebuilt_let_cont k p handler' body')
    \/ exists (a : simple) (tenv' : IXE.t) (handler' : ix_rebuilt),
         ix_param_env tenv p (Some a) = Some tenv'
         /\ ix_rebuilds entered tenv' handler handler'
         /\ ix_rebuilds ((k, (p, handler')) :: entered) tenv body re
  | Ix_apply_cont ac =>
    exists args : list simple,
      ix_canonicals tenv (ix_ac_args ac) = Some args
      /\ re
         = ix_apply_cont_at entered (ix_ac_k ac) args
             (Ix_rebuilt_apply_cont (Ix_ac (ix_ac_k ac) args))
  | Ix_switch scrutinee arms =>
    exists scrutinee' : simple,
      ix_canonical tenv scrutinee = Some scrutinee'
      /\ re = Ix_rebuilt_switch scrutinee' arms
  | Ix_invalid message => re = Ix_rebuilt_invalid message
  | Ix_apply callee args k exn =>
    exists (callee' : simple) (args' : list simple),
      ix_canonical tenv callee = Some callee'
      /\ ix_canonicals tenv args = Some args'
      /\ re = Ix_rebuilt_apply callee' args' k exn []
  | Ix_let_cont_rec handlers body =>
    exists (handlers' : list (continuation * variable * ix_rebuilt))
      (body' : ix_rebuilt),
      ix_rebuilds entered tenv body body'
      /\ Forall
           (fun entry : continuation * variable * ix_rebuilt =>
              ix_among
                (fun p handler handler' =>
                   ix_rebuilds entered (ix_add_unknown tenv p) handler
                     handler')
                handlers (fst (fst entry)) (snd (fst entry)) (snd entry))
           handlers'
      /\ re = Ix_rebuilt_let_cont_rec handlers' body'
  | Ix_let_static sym fields body =>
    exists (fields' : list simple) (body' : ix_rebuilt),
      ix_canonicals tenv fields = Some fields'
      /\ ix_rebuilds entered (ix_add_symbol tenv sym) body body'
      /\ re = Ix_rebuilt_let_static sym fields' body'
  end.

Definition ix_add_let (x : variable) (b : ix_bound) (rewrite_id : nat)
    (body : ix_simplified) : ix_simplified :=
  Ix_se (Ix_chain_let x b rewrite_id (ix_se_chain body))
    (ix_se_terminator body).

(* THE DATA OF A TERM: what a simplified expression is, for a term, in
   an environment. *)
Fixpoint ix_data (tenv : IXE.t) (e : ix_expr) (se : ix_simplified) : Prop :=
  match e with
  | Ix_let x s body =>
    exists (s' : simple) (tenv' : IXE.t) (id : nat) (se' : ix_simplified),
      ix_canonical tenv s = Some s'
      /\ ix_add_alias tenv x s = Some tenv'
      /\ ix_data tenv' body se'
      /\ se = ix_add_let x (Ix_bound_simple s') id se'
  | Ix_let_function x code body =>
    exists (code' : ix_rebuilt) (id : nat) (se' : ix_simplified),
      ix_rebuilds [] tenv code code'
      /\ ix_data (ix_add_unknown tenv x) body se'
      /\ se = ix_add_let x (Ix_bound_function code') id se'
  | Ix_let_cont k p handler body =>
    (exists se_body : ix_simplified,
       ix_data tenv body se_body /\ se = ix_add_no_handler k se_body)
    \/ (exists (j : option simple) (tenv' : IXE.t)
          (se_handler se_body : ix_simplified),
          ix_param_env tenv p j = Some tenv'
          /\ ix_data tenv' handler se_handler
          /\ ix_data tenv body se_body
          /\ se = ix_add_let_cont k p se_handler se_body)
    \/ exists (a : simple) (tenv' : IXE.t)
         (se_handler se_body : ix_simplified),
         ix_param_env tenv p (Some a) = Some tenv'
         /\ ix_data tenv' handler se_handler
         /\ ix_data tenv body se_body
         /\ se = ix_add_let_cont_inlined k p se_handler se_body
  | Ix_apply_cont ac =>
    exists (args : list simple) (id : nat),
      ix_canonicals tenv (ix_ac_args ac) = Some args
      /\ se
         = Ix_se Ix_chain_end
             (Ix_term_apply_cont (Ix_ac (ix_ac_k ac) args) id)
  | Ix_switch scrutinee arms =>
    exists (scrutinee' : simple) (ids : list nat),
      ix_canonical tenv scrutinee = Some scrutinee'
      /\ length ids = length arms
      /\ se = Ix_se Ix_chain_end (Ix_term_switch scrutinee' arms ids)
  | Ix_invalid message => se = Ix_se Ix_chain_end (Ix_term_invalid message)
  | Ix_apply callee args k exn =>
    exists (callee' : simple) (args' : list simple) (id_return id_exn : nat),
      ix_canonical tenv callee = Some callee'
      /\ ix_canonicals tenv args = Some args'
      /\ se
         = Ix_se Ix_chain_end
             (Ix_term_apply callee' args' k exn id_return id_exn)
  | Ix_let_cont_rec handlers body =>
    exists (handlers' : list (continuation * variable * ix_simplified))
      (se_body : ix_simplified),
      ix_data tenv body se_body
      /\ Forall
           (fun entry : continuation * variable * ix_simplified =>
              ix_among
                (fun p handler se_handler =>
                   ix_data (ix_add_unknown tenv p) handler se_handler)
                handlers (fst (fst entry)) (snd (fst entry)) (snd entry))
           handlers'
      /\ se = ix_add_let_cont_rec handlers' se_body
  | Ix_let_static sym fields body =>
    exists (fields' : list simple) (se' : ix_simplified),
      ix_canonicals tenv fields = Some fields'
      /\ ix_data (ix_add_symbol tenv sym) body se'
      /\ se = ix_add_let_static sym fields' se'
  end.

Definition ix_pre1 (w : ix_expr) (c : nat) (dacc : ix_dacc) (e : ix_expr)
    : Prop :=
  w = e /\ ix_dacc_held c dacc.

Definition ix_post1 (_ : ix_expr) (_ : nat) (dacc : ix_dacc) (e : ix_expr)
    (c1 : nat) (dacc' : ix_dacc) (se : ix_simplified) : Prop :=
  ix_data (ix_da_tenv dacc) e se
  /\ ix_env_after (ix_da_tenv dacc) e = Some (ix_da_tenv dacc')
  /\ ix_dacc_held c1 dacc'
  /\ ix_terminator_held c1 (ix_se_terminator se).

Definition ix_pre2 (w : IXE.t * ix_expr) (_ : nat) (se : ix_simplified)
    (uacc : ix_uacc) : Prop :=
  ix_data (fst w) (snd w) se /\ ix_quiet (ix_ua_uenv uacc) (snd w).

Definition ix_post2 (w : IXE.t * ix_expr) (_ : nat) (se : ix_simplified)
    (uacc : ix_uacc) (_ : nat) (re : ix_rebuilt) (uacc' : ix_uacc) : Prop :=
  ix_rebuilds (ix_ue_inlinable (ix_ua_uenv uacc)) (fst w) (snd w) re
  /\ ix_ua_names uacc' = ix_ua_names uacc ++ ix_se_names se
  /\ ix_ua_uenv uacc' = ix_ua_uenv uacc
  /\ ix_ua_flow_result uacc' = ix_ua_flow_result uacc.

(* ======================================================================== *)
(* 6. The premises of the theorem, and its conclusion                       *)
(* ======================================================================== *)

(* The two ways at one fuel. *)
Definition ix_both_at (f : Port_monad.fuel) : Prop :=
  gboth ix_machine ix_ok ix_stays ix_simp ix_reb ix_pre1 ix_post1 ix_pre2
    ix_post2 f.

Definition example_down_cases_cover_statement : Prop :=
  forall (w : ix_expr) (c : nat) (dacc : ix_dacc) (e : ix_expr),
    ix_pre1 w c dacc e -> exists k : ix_case, ix_case1 k w.

Definition example_up_cases_cover_statement : Prop :=
  forall (w : IXE.t * ix_expr) (c : nat) (se : ix_simplified)
    (uacc : ix_uacc),
    ix_pre2 w c se uacc -> exists k : ix_case, ix_case2 k w.

(* A case of the way up: the way up at each smaller fuel gives it at
   the fuel, at the worlds of the case. *)
Definition ix_up_case (k : ix_case) : Prop :=
  forall f : Port_monad.fuel,
    (forall f' : Port_monad.fuel,
       below f' f ->
       gcalled ix_machine ix_ok ix_stays ix_pre2 ix_post2 (ix_reb f')) ->
    gcalled ix_machine ix_ok ix_stays (gpre_at (ix_case2 k) ix_pre2) ix_post2
      (ix_reb f).

(* A case of the way down: the way down at each smaller fuel and the
   way up at each fuel give it at the fuel, at the worlds of the
   case. *)
Definition ix_down_case (k : ix_case) : Prop :=
  forall f : Port_monad.fuel,
    (forall f' : Port_monad.fuel,
       below f' f ->
       gcalled ix_machine ix_ok ix_stays ix_pre1 ix_post1 (ix_simp f'))
    /\ (forall f' : Port_monad.fuel,
          gcalled ix_machine ix_ok ix_stays ix_pre2 ix_post2 (ix_reb f')) ->
    gcalled ix_machine ix_ok ix_stays (gpre_at (ix_case1 k) ix_pre1) ix_post1
      (ix_simp f).

Definition example_let_down_correct_statement : Prop :=
  ix_down_case Ix_case_let.
Definition example_let_cont_down_correct_statement : Prop :=
  ix_down_case Ix_case_let_cont.
Definition example_apply_cont_down_correct_statement : Prop :=
  ix_down_case Ix_case_apply_cont.
Definition example_switch_down_correct_statement : Prop :=
  ix_down_case Ix_case_switch.
Definition example_invalid_down_correct_statement : Prop :=
  ix_down_case Ix_case_invalid.
Definition example_apply_down_correct_statement : Prop :=
  ix_down_case Ix_case_apply.
Definition example_let_cont_recursive_down_correct_statement : Prop :=
  ix_down_case Ix_case_let_cont_rec.
Definition example_let_static_down_correct_statement : Prop :=
  ix_down_case Ix_case_let_static.
Definition example_let_up_correct_statement : Prop := ix_up_case Ix_case_let.
Definition example_let_cont_up_correct_statement : Prop :=
  ix_up_case Ix_case_let_cont.
Definition example_apply_cont_up_correct_statement : Prop :=
  ix_up_case Ix_case_apply_cont.
Definition example_switch_up_correct_statement : Prop :=
  ix_up_case Ix_case_switch.
Definition example_invalid_up_correct_statement : Prop :=
  ix_up_case Ix_case_invalid.
Definition example_apply_up_correct_statement : Prop :=
  ix_up_case Ix_case_apply.
Definition example_let_cont_recursive_up_correct_statement : Prop :=
  ix_up_case Ix_case_let_cont_rec.
Definition example_let_static_up_correct_statement : Prop :=
  ix_up_case Ix_case_let_static.

(* THE CONCLUSION: the two ways at each fuel. *)
Definition example_simplify_expr_correct_statement : Prop :=
  forall f : Port_monad.fuel, ix_both_at f.

(* Its second part: the way up at each fuel. *)
Definition example_rebuild_expr_correct_statement : Prop :=
  forall f : Port_monad.fuel,
    gcalled ix_machine ix_ok ix_stays ix_pre2 ix_post2 (ix_reb f).

(* A use of the two ways together: a run of the toplevel that returns
   answers, at a later counter, a term that is rebuilt for the term in
   the environment of the start, and an accumulator with the free
   names of a simplified expression that has the data of the term.
   THE RESULT OF THE FLOW of that accumulator has each rewrite id
   below the counter of the end: the way down gives it of its
   bindings, and the way up has kept the field. *)
Definition example_toplevel_correct_statement : Prop :=
  forall (f : Port_monad.fuel) (dacc : ix_dacc) (e : ix_expr) (n c : nat)
    (re : ix_rebuilt) (uacc : ix_uacc) (c' : nat),
    ix_dacc_held c dacc ->
    m_run ix_machine _ (ix_simplify_toplevel f dacc e) n c
    = GReturned (re, uacc) c' ->
    c <= c'
    /\ ix_rebuilds [] (ix_da_tenv dacc) e re
    /\ Forall (fun b : nat * variable => fst b < c')
         (ix_ua_flow_result uacc)
    /\ exists se : ix_simplified,
         ix_data (ix_da_tenv dacc) e se
         /\ ix_ua_names uacc = ix_se_names se.

(* ======================================================================== *)
(* 7. The like of six claims on the calls of a Let                          *)
(* ======================================================================== *)

(* WHAT IS HELD AT A STATE: an accumulator of the way down whose
   rewrite ids are below the counter ([ix_dacc_held]); a rewrite id
   below the counter. A term, a variable and a rebuilt term have no
   rewrite id: each is held at each state, and so is an exception. *)

(* The state [c'] holds what the state [c] holds. *)
Definition ix_grows (c c' : nat) : Prop :=
  (forall dacc : ix_dacc, ix_dacc_held c dacc -> ix_dacc_held c' dacc)
  /\ (forall id : nat, id < c -> id < c').

(* THE LIKE OF [call_keeps]: from each state with ok at which the
   inputs are held, where the call returns or raises, the state after
   has ok, holds the answer of a return, holds what the state before
   held, and comes after it. Nothing is said of a run out of fuel. *)
Definition ix_call_keeps {A : Type} (inputs_held : nat -> Prop)
    (answer_held : nat -> A -> Prop) (m : ix_comp A) : Prop :=
  forall n c : nat,
    ix_ok c -> inputs_held c ->
    match m n c with
    | GReturned a c' =>
      ix_ok c' /\ answer_held c' a /\ ix_grows c c' /\ ix_stays c c'
    | GRaised _ c' => ix_ok c' /\ ix_grows c c' /\ ix_stays c c'
    | GOut_of_fuel => True
    end.

(* THE SIX, in the order of the record of claims on the calls of the
   Let of the text. *)
Record ix_let_run_claims : Prop := {
  (* The function on the opened Let runs as the opening, then the
     function on the variable and the body that the opening answers. *)
  ix_let_opens_as :
    forall (A : Type) (le : ix_let) (f : variable -> ix_expr -> ix_comp A)
      (n c : nat),
      ix_let_pattern_match le f n c
      = ix_bind (ix_open_let le) (fun opened => f (fst opened) (snd opened))
          n c;
  (* The opening keeps the states. *)
  ix_open_let_keeps :
    forall le : ix_let,
      ix_call_keeps (fun _ => True)
        (fun (_ : nat) (_ : variable * ix_expr) => True) (ix_open_let le);
  (* [ix_simplify_named], with the function for the bodies of
     functions at a fuel, keeps the states. *)
  ix_simplify_named_keeps :
    forall (dacc : ix_dacc) (x : variable) (named : ix_named)
      (f : Port_monad.fuel),
      ix_call_keeps (fun c => ix_dacc_held c dacc)
        (fun c r => ix_dacc_held c (ix_nr_dacc r))
        (ix_simplify_named dacc x named (ix_simplify_function_body f));
  (* [ix_map_flow_acc], with the function that records the bindings,
     keeps the states: the rewrite id is among the inputs held. *)
  ix_map_flow_acc_keeps :
    forall (dacc : ix_dacc) (r : ix_named_result) (rewrite_id : nat),
      ix_call_keeps (fun c => ix_dacc_held c dacc /\ rewrite_id < c)
        (fun c dacc' => ix_dacc_held c dacc')
        (ix_map_flow_acc dacc
           (fun flow => ix_update_data_flow r rewrite_id flow));
  (* [ix_bindings_to_place] answers at the state at which it is
     called. *)
  ix_bindings_to_place_same :
    forall (r : ix_named_result) (n c : nat)
      (bindings : list (variable * ix_bound)) (c' : nat),
      ix_bindings_to_place r n c = GReturned bindings c' -> c' = c;
  (* [ix_simplified_let] answers at the state at which it is called. *)
  ix_simplified_let_same :
    forall (bindings : list (variable * ix_bound)) (rewrite_id : nat)
      (body : ix_simplified) (n c : nat) (se : ix_simplified) (c' : nat),
      ix_simplified_let bindings rewrite_id body n c = GReturned se c' ->
      c' = c
}.

(* EACH OF THE SIX HOLDS AT THE MACHINE. *)
Definition example_let_run_claims_hold_statement : Prop := ix_let_run_claims.

(* MET FOR WANT OF A RETURN: at a function and the fuel that is out,
   the call of [ix_simplify_named] is out of fuel. *)
Definition example_simplify_named_out_of_fuel_statement : Prop :=
  forall (dacc : ix_dacc) (x : variable) (code : ix_expr) (n c : nat),
    ix_simplify_named dacc x (Ix_named_function code)
      (ix_simplify_function_body Port_monad.Out) n c
    = GOut_of_fuel.

(* REFUTED: the claim of [ix_map_flow_acc] without the rewrite id
   among the inputs held. *)
Definition example_map_flow_acc_needs_rewrite_id_statement : Prop :=
  ~ (forall (dacc : ix_dacc) (r : ix_named_result) (rewrite_id : nat),
       ix_call_keeps (fun c => ix_dacc_held c dacc)
         (fun c dacc' => ix_dacc_held c dacc')
         (ix_map_flow_acc dacc
            (fun flow => ix_update_data_flow r rewrite_id flow))).

(* THE LIKE OF A CLAIM ON THE WAY DOWN OF A SWITCH: with the
   continuation that returns its arguments, from a state with ok at
   which the accumulator is held, a run that returns ends at a state
   with ok that holds the accumulator and the terminator answered, and
   comes after the start. It holds at the machine. *)
Definition example_switch_preserves_states_statement : Prop :=
  forall (dacc : ix_dacc) (scrutinee : simple)
    (arms : list (Z * ix_apply_cont)) (n c : nat) (se : ix_simplified)
    (dacc' : ix_dacc) (c' : nat),
    ix_ok c -> ix_dacc_held c dacc ->
    ix_simplify_switch dacc scrutinee arms
      (fun dacc se => ix_ret (se, dacc)) n c
    = GReturned (se, dacc') c' ->
    ix_ok c' /\ ix_dacc_held c' dacc'
    /\ ix_terminator_held c' (ix_se_terminator se) /\ ix_stays c c'.

(* THE LIKE OF A CLAIM ON THE RECORDING OF A USE: where it returns,
   the uses of each other continuation, the environment and the
   bindings are as they were; the use is put before the uses of its
   continuation that the accumulator had; its rewrite id is the
   counter of the start, and the counter is one above. (The machine
   records no arity of a continuation.) It holds at the machine. *)
Definition example_record_use_adds_one_use_statement : Prop :=
  forall (dacc : ix_dacc) (k : continuation) (args : ix_use_args)
    (n c : nat) (p : ix_dacc * nat) (c' : nat),
    ix_record_use dacc k args n c = GReturned p c' ->
    (forall k' : continuation,
       k' <> k ->
       ix_uses_of k' (ix_da_uses (fst p)) = ix_uses_of k' (ix_da_uses dacc))
    /\ ix_da_tenv (fst p) = ix_da_tenv dacc
    /\ ix_da_flow (fst p) = ix_da_flow dacc
    /\ ix_uses_of k (ix_da_uses (fst p))
       = args :: ix_uses_of k (ix_da_uses dacc)
    /\ snd p = c
    /\ c' = S c.

(* THE LIKE OF A CLAIM ON [ix_map_flow_acc]: with each function, it
   changes no use, and the environment is as it was. It holds at the
   machine. *)
Definition example_map_flow_acc_keeps_uses_statement : Prop :=
  forall (dacc : ix_dacc)
    (f : list (nat * variable) -> ix_comp (list (nat * variable)))
    (n c : nat) (dacc' : ix_dacc) (c' : nat),
    ix_map_flow_acc dacc f n c = GReturned dacc' c' ->
    ix_da_uses dacc' = ix_da_uses dacc /\ ix_da_tenv dacc' = ix_da_tenv dacc.

(* THE WAY UP OF A CALL, AND THE CONTINUATIONS THAT STAY. Where the two
   continuations of a simplified call stay, the call is rebuilt as it
   is (with no extra argument), and the names that the way up adds are
   those of the call. *)
Definition example_apply_up_keeps_call_statement : Prop :=
  forall (uenv : ix_uenv) (callee : simple) (args : list simple)
    (k exn : continuation) (id_return id_exn : nat),
    ix_stays_cont uenv k -> ix_stays_cont uenv exn ->
    ix_rebuilt_terminator uenv
      (Ix_term_apply callee args k exn id_return id_exn)
    = Ix_rebuilt_apply callee args k exn []
    /\ ix_up_names uenv (Ix_term_apply callee args k exn id_return id_exn)
       = ix_simple_names callee ++ ix_args_names args ++ [].

(* ======================================================================== *)
(* 8. Runs                                                                  *)
(* ======================================================================== *)

(* THE START OF THE RUNS: the environment [call_env] of the landed
   instances of the model (the variables [call_f] and [call_a], defined
   at the kind Value), no use, no binding, the counter at zero. *)
Definition ix_dacc0 : ix_dacc := Ix_da IXI.call_env [] [].

(* An accumulator of the way up with these names, the environment
   that says nothing, and this result of the flow. *)
Definition ix_names (names : list variable) (flow : list (nat * variable))
    : ix_uacc :=
  Ix_ua names ix_uenv_empty flow.

(* A run of the toplevel: the fuel of the way down, and the fuel of the
   run, which is the fuel of the way up. *)
Definition ix_run (n1 n2 : nat) (e : ix_expr)
    : gresult nat (ix_rebuilt * ix_uacc) :=
  m_run ix_machine _ (ix_simplify_toplevel (ix_fuel n1) ix_dacc0 e) n2 0.

(* The names of the runs. [ix_y], [ix_z], [ix_g] and [ix_p] are not
   defined in [call_env]. *)
Definition ix_a : simple := FlambdaModel.Var IXI.call_a.
Definition ix_y : variable := IXI.call_y.
Definition ix_z : variable := 6%positive.
Definition ix_g : variable := 7%positive.
Definition ix_p : variable := 8%positive.
Definition ix_k1 : continuation := 5%positive.
Definition ix_k2 : continuation := 6%positive.
Definition ix_k3 : continuation := 7%positive.
Definition ix_q : variable := 9%positive.
Definition ix_r : variable := 10%positive.
Definition ix_seven : simple :=
  FlambdaModel.Const (FlambdaModel.Tagged_immediate 7).

(* k s, as a term and as a rebuilt term *)
Definition ix_k (s : simple) : ix_expr :=
  Ix_apply_cont (Ix_ac IXI.call_k [s]).
Definition ix_rebuilt_k (s : simple) : ix_rebuilt :=
  Ix_rebuilt_apply_cont (Ix_ac IXI.call_k [s]).

(* let y = a in let z = y in k z *)
Definition ix_e_let : ix_expr :=
  Ix_let ix_y ix_a
    (Ix_let ix_z (FlambdaModel.Var ix_y) (ix_k (FlambdaModel.Var ix_z))).

(* let g = fun (let y = a in k y) in k a *)
Definition ix_e_function : ix_expr :=
  Ix_let_function ix_g (Ix_let ix_y ix_a (ix_k (FlambdaModel.Var ix_y)))
    (ix_k ix_a).

(* let_cont k1 p = k p in switch a with 0 -> k1 s1 | 1 -> k1 s2 *)
Definition ix_arms (s1 s2 : simple) : list (Z * ix_apply_cont) :=
  [(0%Z, Ix_ac ix_k1 [s1]); (1%Z, Ix_ac ix_k1 [s2])].
Definition ix_e_let_cont (s1 s2 : simple) : ix_expr :=
  Ix_let_cont ix_k1 ix_p (ix_k (FlambdaModel.Var ix_p))
    (Ix_switch ix_a (ix_arms s1 s2)).

(* let_cont k1 p = k p in k a *)
Definition ix_e_let_cont_no_use : ix_expr :=
  Ix_let_cont ix_k1 ix_p (ix_k (FlambdaModel.Var ix_p)) (ix_k ix_a).

(* let_cont k1 p = k p in let y = a in k1 y *)
Definition ix_e_let_cont_let : ix_expr :=
  Ix_let_cont ix_k1 ix_p (ix_k (FlambdaModel.Var ix_p))
    (Ix_let ix_y ix_a (Ix_apply_cont (Ix_ac ix_k1 [FlambdaModel.Var ix_y]))).

(* k a *)
Definition ix_e_apply_cont : ix_expr := ix_k ix_a.

(* switch a with 0 -> k a | 1 -> exn a *)
Definition ix_arms_a : list (Z * ix_apply_cont) :=
  [(0%Z, Ix_ac IXI.call_k [ix_a]); (1%Z, Ix_ac IXI.call_exn [ix_a])].
Definition ix_e_switch : ix_expr := Ix_switch ix_a ix_arms_a.

(* invalid *)
Definition ix_e_invalid : ix_expr := Ix_invalid "no arm"%string.

(* k y, in an environment that has no y *)
Definition ix_e_free : ix_expr := ix_k (FlambdaModel.Var ix_y).

(* THE CASE OF A LET, exercised at the two ways, and with it the six
   calls of a Let. Two Lets of a simple and an Apply_cont, at the fuels
   five and four: each variable has become [a]; the counter is at five
   (two stamps, two rewrite ids of the Lets, one of the use). The
   result of the flow of the accumulator returned has the two bindings
   that the way down recorded, each with the rewrite id of its Let. *)
Definition example_run_let_returns_statement : Prop :=
  ix_run 5 4 ix_e_let
  = GReturned
      (Ix_rebuilt_let ix_y ix_a
         (Ix_rebuilt_let ix_z ix_a (ix_rebuilt_k ix_a)),
       ix_names [IXI.call_a; IXI.call_a; IXI.call_a] [(3, ix_z); (1, ix_y)])
      5.

(* A LET OF A FUNCTION: the code went down and up inside the call of
   [ix_simplify_named] (the way up at the fuel of the run, three), and
   the Let has what was rebuilt for the code. The result of the flow
   has the binding of the function; the binding of the Let in the
   code is of the toplevel of the code, and is not in it. *)
Definition example_run_let_function_returns_statement : Prop :=
  ix_run 6 3 ix_e_function
  = GReturned
      (Ix_rebuilt_let_function ix_g
         (Ix_rebuilt_let ix_y ix_a (ix_rebuilt_k ix_a)) (ix_rebuilt_k ix_a),
       ix_names [IXI.call_a] [(4, ix_g)])
      6.

(* THE CASE OF A LET_CONT, exercised at the two ways. A join on a
   variable: the two uses give [a], and in the handler the parameter
   has become [a]. A join on a constant. No join: the two uses differ,
   and the handler has its parameter. No use: the handler is deleted,
   and the body alone is rebuilt. THE ONE USE, of an Apply_cont under
   a Let: the handler goes down with its parameter an alias of [a],
   the argument of the use; on the way up it is put at the use, as a
   Let of the parameter over it, and no Let_cont is left. *)
Definition example_run_let_cont_returns_statement : Prop :=
  ix_run 2 4 (ix_e_let_cont ix_a ix_a)
  = GReturned
      (Ix_rebuilt_let_cont ix_k1 ix_p (ix_rebuilt_k ix_a)
         (Ix_rebuilt_switch ix_a (ix_arms ix_a ix_a)),
       ix_names [IXI.call_a; IXI.call_a; IXI.call_a; IXI.call_a] [])
      3
  /\ ix_run 2 4 (ix_e_let_cont ix_seven ix_seven)
     = GReturned
         (Ix_rebuilt_let_cont ix_k1 ix_p (ix_rebuilt_k ix_seven)
            (Ix_rebuilt_switch ix_a (ix_arms ix_seven ix_seven)),
          ix_names [IXI.call_a] [])
         3
  /\ ix_run 2 4 (ix_e_let_cont ix_a ix_seven)
     = GReturned
         (Ix_rebuilt_let_cont ix_k1 ix_p
            (ix_rebuilt_k (FlambdaModel.Var ix_p))
            (Ix_rebuilt_switch ix_a (ix_arms ix_a ix_seven)),
          ix_names [ix_p; IXI.call_a; IXI.call_a] [])
         3
  /\ ix_run 2 3 ix_e_let_cont_no_use
     = GReturned (ix_rebuilt_k ix_a, ix_names [IXI.call_a] []) 1
  /\ ix_run 4 5 ix_e_let_cont_let
     = GReturned
         (Ix_rebuilt_let ix_y ix_a
            (Ix_rebuilt_let ix_p ix_a (ix_rebuilt_k ix_a)),
          ix_names [IXI.call_a; IXI.call_a; IXI.call_a] [(1, ix_y)])
         4.

(* THE CASE OF AN APPLY_CONT, exercised at the two ways: the fuel one
   down and the fuel two up. *)
Definition example_run_apply_cont_returns_statement : Prop :=
  ix_run 1 2 ix_e_apply_cont
  = GReturned (ix_rebuilt_k ix_a, ix_names [IXI.call_a] []) 1.

(* THE CASE OF A SWITCH, exercised at the two ways. *)
Definition example_run_switch_returns_statement : Prop :=
  ix_run 1 2 ix_e_switch
  = GReturned
      (Ix_rebuilt_switch ix_a ix_arms_a,
       ix_names [IXI.call_a; IXI.call_a; IXI.call_a] [])
      2.

(* THE CASE OF AN INVALID, exercised at the two ways. *)
Definition example_run_invalid_returns_statement : Prop :=
  ix_run 1 2 ix_e_invalid
  = GReturned (Ix_rebuilt_invalid "no arm"%string, ix_names [] []) 0.

(* apply f a -> k | exn *)
Definition ix_callee : simple := FlambdaModel.Var IXI.call_f.
Definition ix_e_apply : ix_expr :=
  Ix_apply ix_callee [ix_a] IXI.call_k IXI.call_exn.

(* let_cont k1 p = k p in apply f a -> k1 | exn *)
Definition ix_e_let_cont_apply : ix_expr :=
  Ix_let_cont ix_k1 ix_p (ix_k (FlambdaModel.Var ix_p))
    (Ix_apply ix_callee [ix_a] ix_k1 IXI.call_exn).

(* THE CASE OF AN APPLY, exercised at the two ways: the call is kept,
   and two rewrite ids are taken. A call that returns to a handler:
   the use is of results of which nothing is known, there is no join,
   and the handler has its parameter. *)
Definition example_run_apply_returns_statement : Prop :=
  ix_run 1 2 ix_e_apply
  = GReturned
      (Ix_rebuilt_apply ix_callee [ix_a] IXI.call_k IXI.call_exn [],
       ix_names [IXI.call_f; IXI.call_a] [])
      2
  /\ ix_run 2 4 ix_e_let_cont_apply
     = GReturned
         (Ix_rebuilt_let_cont ix_k1 ix_p
            (ix_rebuilt_k (FlambdaModel.Var ix_p))
            (Ix_rebuilt_apply ix_callee [ix_a] ix_k1 IXI.call_exn []),
          ix_names [ix_p; IXI.call_f; IXI.call_a] [])
         3.

(* let_cont rec k1 p = switch p with 0 -> k p | 1 -> k1 p in k1 a *)
Definition ix_arms_loop : list (Z * ix_apply_cont) :=
  [(0%Z, Ix_ac IXI.call_k [FlambdaModel.Var ix_p]);
   (1%Z, Ix_ac ix_k1 [FlambdaModel.Var ix_p])].
Definition ix_e_loop : ix_expr :=
  Ix_let_cont_rec
    [(ix_k1, ix_p, Ix_switch (FlambdaModel.Var ix_p) ix_arms_loop)]
    (Ix_apply_cont (Ix_ac ix_k1 [ix_a])).

(* let_cont rec k1 p = k2 p and k2 q = k q and k3 r = k r in k1 a *)
Definition ix_e_group : ix_expr :=
  Ix_let_cont_rec
    [(ix_k1, ix_p, Ix_apply_cont (Ix_ac ix_k2 [FlambdaModel.Var ix_p]));
     (ix_k2, ix_q, ix_k (FlambdaModel.Var ix_q));
     (ix_k3, ix_r, ix_k (FlambdaModel.Var ix_r))]
    (Ix_apply_cont (Ix_ac ix_k1 [ix_a])).

(* THE CASE OF A RECURSIVE LET_CONT, exercised at the two ways. A loop
   that applies its own continuation: the handler is simplified with
   its parameter unknown (the body gives it [a], the handler itself
   gives it the parameter), and the loop on the handlers takes two
   turns. A group of three: the body uses the one that comes before
   the others, whose handler uses the next, which so is simplified
   after it; the last has no use, and is not in the group that is
   rebuilt. *)
Definition example_run_let_cont_recursive_returns_statement : Prop :=
  ix_run 2 4 ix_e_loop
  = GReturned
      (Ix_rebuilt_let_cont_rec
         [(ix_k1, ix_p,
           Ix_rebuilt_switch (FlambdaModel.Var ix_p) ix_arms_loop)]
         (Ix_rebuilt_apply_cont (Ix_ac ix_k1 [ix_a])),
       ix_names [ix_p; ix_p; ix_p; IXI.call_a] [])
      3
  /\ ix_run 2 4 ix_e_group
     = GReturned
         (Ix_rebuilt_let_cont_rec
            [(ix_k1, ix_p,
              Ix_rebuilt_apply_cont (Ix_ac ix_k2 [FlambdaModel.Var ix_p]));
             (ix_k2, ix_q, ix_rebuilt_k (FlambdaModel.Var ix_q))]
            (Ix_rebuilt_apply_cont (Ix_ac ix_k1 [ix_a])),
          ix_names [ix_p; ix_q; IXI.call_a] [])
         3.

(* THE WAY UP OF THE SIMPLIFIED CALL, FROM AN ENVIRONMENT IN WHICH A
   CONTINUATION DOES NOT STAY. The simplified call is the one that the
   way down gives for [ix_e_apply]: the uses have the rewrite ids zero
   and one. A run of the way up starts with no name, at the counter
   two. *)
Definition ix_se_call : ix_simplified :=
  Ix_se Ix_chain_end
    (Ix_term_apply ix_callee [ix_a] IXI.call_k IXI.call_exn 0 1).

Definition ix_up_run (n : nat) (se : ix_simplified) (uenv : ix_uenv)
    : gresult nat (ix_rebuilt * ix_uacc) :=
  m_run ix_machine _
    (ix_reb (ix_fuel n) se (Ix_ua [] uenv [])
       (fun re uacc => ix_ret (re, uacc)))
    0 2.

(* The exception continuation has an extra argument, the variable y:
   the call is rebuilt with it, the free names grow by y too, and the
   rebuilt term is not what is rebuilt for the call. *)
Definition ix_uenv_exn : ix_uenv :=
  Ix_ue [] [(IXI.call_exn, [FlambdaModel.Var ix_y])] [] [].

Definition example_apply_up_exn_rewrite_changes_call_statement : Prop :=
  ix_up_run 2 ix_se_call ix_uenv_exn
  = GReturned
      (Ix_rebuilt_apply ix_callee [ix_a] IXI.call_k IXI.call_exn
         [FlambdaModel.Var ix_y],
       Ix_ua [IXI.call_f; IXI.call_a; ix_y] ix_uenv_exn [])
      2
  /\ ~ ix_rebuilds [] IXI.call_env ix_e_apply
        (Ix_rebuilt_apply ix_callee [ix_a] IXI.call_k IXI.call_exn
           [FlambdaModel.Var ix_y]).

(* The return continuation has a shortcut to k1: the call is rebuilt
   to k1. *)
Definition ix_uenv_shortcut : ix_uenv :=
  Ix_ue [(IXI.call_k, ix_k1)] [] [] [].

Definition example_apply_up_shortcut_changes_call_statement : Prop :=
  ix_up_run 2 ix_se_call ix_uenv_shortcut
  = GReturned
      (Ix_rebuilt_apply ix_callee [ix_a] ix_k1 IXI.call_exn [],
       Ix_ua [IXI.call_f; IXI.call_a] ix_uenv_shortcut [])
      2
  /\ ~ ix_rebuilds [] IXI.call_env ix_e_apply
        (Ix_rebuilt_apply ix_callee [ix_a] ix_k1 IXI.call_exn []).

(* The use zero of the return continuation is specialised to k2: the
   call is rebuilt to k2. *)
Definition ix_uenv_specialised : ix_uenv :=
  Ix_ue [] [] [(IXI.call_k, 0, ix_k2)] [].

Definition example_apply_up_specialised_changes_call_statement : Prop :=
  ix_up_run 2 ix_se_call ix_uenv_specialised
  = GReturned
      (Ix_rebuilt_apply ix_callee [ix_a] ix_k2 IXI.call_exn [],
       Ix_ua [IXI.call_f; IXI.call_a] ix_uenv_specialised [])
      2
  /\ ~ ix_rebuilds [] IXI.call_env ix_e_apply
        (Ix_rebuilt_apply ix_callee [ix_a] ix_k2 IXI.call_exn []).

(* THE WAY UP OF AN Apply_cont WHERE A HANDLER IS ENTERED for its
   continuation: the Apply_cont of one argument is rebuilt as a Let of
   the parameter, the argument, over the handler entered, WHATEVER
   THAT HANDLER IS; the names added are those of the argument. *)
Definition example_apply_cont_up_puts_handler_at_use_statement : Prop :=
  forall (uenv : ix_uenv) (k : continuation) (p : variable)
    (handler : ix_rebuilt) (a : simple) (id : nat),
    ix_inlinable uenv k = Some (p, handler) ->
    ix_rebuilt_terminator uenv (Ix_term_apply_cont (Ix_ac k [a]) id)
    = Ix_rebuilt_let p a handler
    /\ ix_up_names uenv (Ix_term_apply_cont (Ix_ac k [a]) id)
       = ix_args_names [a].

(* THE HANDLER ENTERED IS OWED BY WHO ENTERS IT. The simplified body
   of [ix_e_let_cont_let] (a Let, and the use of k1) goes up from an
   environment in which ANOTHER handler than the rebuilt handler of
   k1 is entered for k1: the run returns, with that handler at the
   use, and the term is not what is rebuilt for the Let_cont. *)
Definition ix_se_use_under_let : ix_simplified :=
  Ix_se (Ix_chain_let ix_y (Ix_bound_simple ix_a) 1 Ix_chain_end)
    (Ix_term_apply_cont (Ix_ac ix_k1 [ix_a]) 2).

Definition ix_wrong : ix_rebuilt := Ix_rebuilt_invalid "wrong"%string.

Definition ix_uenv_wrong : ix_uenv :=
  Ix_ue [] [] [] [(ix_k1, (ix_p, ix_wrong))].

Definition example_apply_cont_up_entered_handler_is_owed_statement : Prop :=
  ix_up_run 3 ix_se_use_under_let ix_uenv_wrong
  = GReturned
      (Ix_rebuilt_let ix_y ix_a (Ix_rebuilt_let ix_p ix_a ix_wrong),
       Ix_ua [IXI.call_a; IXI.call_a] ix_uenv_wrong [])
      2
  /\ ~ ix_rebuilds [] IXI.call_env ix_e_let_cont_let
        (Ix_rebuilt_let ix_y ix_a (Ix_rebuilt_let ix_p ix_a ix_wrong)).

(* let_static s0 = block (a, 7) in k s0 *)
Definition ix_sym : FlambdaModel.symbol := 20%positive.
Definition ix_s0 : simple := FlambdaModel.Symbol ix_sym.
Definition ix_e_static : ix_expr :=
  Ix_let_static ix_sym [ix_a; ix_seven] (ix_k ix_s0).

(* let y = a in let_static s0 = block (y) in k s0 *)
Definition ix_e_static_changed : ix_expr :=
  Ix_let ix_y ix_a
    (Ix_let_static ix_sym [FlambdaModel.Var ix_y] (ix_k ix_s0)).

(* THE CASE OF A LET OF A STATIC CONSTANT, exercised at the two ways.
   Each field its own canonical simple: the constant is kept AS GIVEN,
   and the body applies k to the symbol. A field that is a variable
   with another canonical simple: the constant is kept WITH THAT FIELD
   REPLACED. *)
Definition example_run_let_static_returns_statement : Prop :=
  ix_run 2 3 ix_e_static
  = GReturned
      (Ix_rebuilt_let_static ix_sym [ix_a; ix_seven] (ix_rebuilt_k ix_s0),
       ix_names [IXI.call_a] [])
      1
  /\ ix_run 4 4 ix_e_static_changed
     = GReturned
         (Ix_rebuilt_let ix_y ix_a
            (Ix_rebuilt_let_static ix_sym [ix_a] (ix_rebuilt_k ix_s0)),
          ix_names [IXI.call_a; IXI.call_a] [(1, ix_y)])
         3.

(* ONE TERM THAT HAS THE EIGHT FORMS:
     let_static s0 = block (a, 7) in
     let y = a in
     let_cont k4 s =
       (let_cont rec k1 p = switch p with 0 -> k p | 1 -> k1 p
                 and k2 q = invalid
        in apply f s s0 -> k1 | k2)
     in k4 y
   The static constant is kept as given. The Let is kept. The Let_cont
   has the one use, of an Apply_cont: its handler is put at that use.
   The group is one group; the call is kept, and its two continuations
   are those of the group, which stay; the Switch is kept; the handler
   of the exception continuation is an Invalid. *)
Definition ix_k4 : continuation := 8%positive.
Definition ix_s : variable := 11%positive.

Definition ix_e_all : ix_expr :=
  Ix_let_static ix_sym [ix_a; ix_seven]
    (Ix_let ix_y ix_a
       (Ix_let_cont ix_k4 ix_s
          (Ix_let_cont_rec
             [(ix_k1, ix_p,
               Ix_switch (FlambdaModel.Var ix_p) ix_arms_loop);
              (ix_k2, ix_q, Ix_invalid "no result"%string)]
             (Ix_apply ix_callee [FlambdaModel.Var ix_s; ix_s0] ix_k1 ix_k2))
          (Ix_apply_cont (Ix_ac ix_k4 [FlambdaModel.Var ix_y])))).

(* THE SIXTEEN CASES IN ONE RUN: the toplevel on that term returns.
   Each of the eight forms went down and went up in it. *)
Definition example_run_all_forms_returns_statement : Prop :=
  ix_run 9 11 ix_e_all
  = GReturned
      (Ix_rebuilt_let_static ix_sym [ix_a; ix_seven]
         (Ix_rebuilt_let ix_y ix_a
            (Ix_rebuilt_let ix_s ix_a
               (Ix_rebuilt_let_cont_rec
                  [(ix_k1, ix_p,
                    Ix_rebuilt_switch (FlambdaModel.Var ix_p) ix_arms_loop);
                   (ix_k2, ix_q, Ix_rebuilt_invalid "no result"%string)]
                  (Ix_rebuilt_apply ix_callee [ix_a; ix_s0] ix_k1 ix_k2
                     [])))),
       ix_names
         [ix_p; ix_p; ix_p; IXI.call_f; IXI.call_a; IXI.call_a; IXI.call_a;
          IXI.call_a]
         [(1, ix_y)])
      7.

(* RUNS THAT DO NOT RETURN, of which the two ways say nothing: an
   Apply_cont of a variable that the environment does not have raises;
   the two Lets with one fuel less, down or up, are out of fuel; so is
   the Let of a function with one fuel less down; so is the loop on
   the handlers where the fuel of the run is one. *)
Definition example_runs_do_not_return_statement : Prop :=
  ix_run 1 2 ix_e_free = GRaised ix_exn 0
  /\ ix_run 4 4 ix_e_let = GOut_of_fuel
  /\ ix_run 5 3 ix_e_let = GOut_of_fuel
  /\ ix_run 5 6 ix_e_function = GOut_of_fuel
  /\ ix_run 2 1 ix_e_loop = GOut_of_fuel.
