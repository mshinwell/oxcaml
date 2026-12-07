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



(* An example of the induction over a term at a small machine made up for it:
   [gexpr_up_then_down_statement] (SimplifyExprInductionSpec.v) is taken at that
   machine, with each of its sixteen cases proved. The proofs are in
   SimplifyExprCorrectExampleProofs.v. README.md explains the terms way down,
   way up, fuel, over a machine and the induction over a term.

   The terms, states and functions of the machine are its own; no function of
   the compiler or of the Rocq text of Simplify runs in it. Its toy functions
   make their calls in the order of functions of that text, with branches of the
   same shape: the CR above names them. A state is a counter, which gives the
   stamps of the openings and the new rewrite ids. The terms have the eight
   forms of the induction: a Let (of a simple or of a function: one case), a
   Let_cont, an Apply_cont, a Switch, an Invalid, an Apply, a recursive Let_cont
   and a Let of a static constant.

   Section 5 gives [pre] and [post] of each way. Section 6 states the sixteen
   cases and the conclusion [example_simplify_expr_correct_statement]: the two
   ways hold at every fuel, with no case left as a premise. Section 7 states
   counterparts at the machine of claims on calls of the Rocq text, among them
   six claims on the calls of a Let ([ix_let_run_claims]), and what the way up
   makes of a call whose continuations stay. Section 8 states runs: of the
   toplevel, one that returns for each form and one of a term that has the eight
   forms ([example_run_all_forms_returns_statement]); of the way up alone, where
   a continuation of a call has a shortcut, an extra argument or a specialised
   use; and runs that do not return. *)

From Stdlib Require Import ZArith String List.
Require Simplify.Port_monad.
From OxCamlFlambda2 Require FlambdaTermLanguage FlambdaKind.
From OxCamlFlambda2Types Require FlambdaTypeGrammar FlambdaBindingTime
  FlambdaTypingEnv.
From SimplifyAgainstModel Require FlambdaModelCallsInstances.
From SimplifyAgainstModel Require Import SimplifyMachineSpec
  SimplifyExprInductionSpec.
Import ListNotations.

Module IXI := FlambdaModelCallsInstances.
Module IXE := FlambdaTypingEnv.Typing_env.

#[local] Abbreviation simple := FlambdaIdentifiers.simple.
#[local] Abbreviation variable := FlambdaIdentifiers.variable.
#[local] Abbreviation continuation := FlambdaIdentifiers.continuation.

(* As in Port_monad.v, Rocq makes no induction principles for the types of this
   file; the proofs go by cases and by induction on lists and on the fuel. *)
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

(* A new rewrite id: the counter, which goes up by one. *)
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

(* Every state satisfies [ix_ok], and [ix_stays c c'] holds when the counter
   does not go down. *)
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
| Ix_let_static (sym : FlambdaIdentifiers.symbol) (fields : list simple)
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
| Ix_rebuilt_let_static (sym : FlambdaIdentifiers.symbol) (fields : list simple)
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

(* A simplified expression: a chain of items, outermost first, and a terminator.
   [Ix_chain_no_handler] is a Let_cont whose handler was deleted, and
   [Ix_chain_let_cont_inlined] one whose handler is to be put at its one use. *)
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
| Ix_chain_let_static (sym : FlambdaIdentifiers.symbol) (fields : list simple)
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

(* The arguments of a use: the simples of an Apply_cont or of an arm of a
   Switch, or the results of a call, of which nothing is known. A handler may be
   put only at a use of an Apply_cont. *)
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

(* The environment of continuations of the way up: shortcuts (a continuation and
   the one that its uses are rebuilt to), extra arguments of exception
   continuations, uses specialised to another continuation, and the handlers
   entered, each to be put at the use of its continuation. *)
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

(* A continuation stays when it has no shortcut and no extra argument, and no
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

(* The way down returns a simplified expression and an accumulator of the way
   down; the way up returns a rebuilt term and an accumulator of the way up. *)
Definition ix_d2u : Type :=
  ix_dacc -> ix_simplified -> ix_comp (ix_simplified * ix_dacc).
Definition ix_after : Type :=
  ix_rebuilt -> ix_uacc -> ix_comp (ix_rebuilt * ix_uacc).

(* ======================================================================== *)
(* 3. The way up                                                            *)
(* ======================================================================== *)

Definition ix_simple_names (s : simple) : list variable :=
  match s with
  | FlambdaIdentifiers.Var x => [x]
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

(* The names of a simplified expression, in the order in which the way up adds
   them: those of the body before those of a Let, and those of the handlers of a
   Let_cont, in their order, before those of its body. *)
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

(* An Apply_cont rebuilt: where a handler is entered for its continuation and it
   has one argument, a Let that binds the parameter to the argument over that
   handler; else [kept]. *)
Definition ix_apply_cont_at
    (entered : list (continuation * (variable * ix_rebuilt)))
    (k : continuation) (args : list simple) (kept : ix_rebuilt)
    : ix_rebuilt :=
  match ix_assoc k entered, args with
  | Some (p, handler), [a] => Ix_rebuilt_let p a handler
  | _, _ => kept
  end.

(* The terminator rebuilt in an environment of continuations: an Apply_cont as
   [ix_apply_cont_at] gives it; the arms of a Switch that have a rewrite id, and
   the two continuations of a call, with the continuation that [ix_resolve]
   gives; and a call with the extra arguments of its exception continuation. *)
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
Definition ix_rebuild_let_static (sym : FlambdaIdentifiers.symbol)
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

(* A Let_cont whose handler is put at its one use: the handler is rebuilt and
   entered for the continuation, then the body is rebuilt. The rebuilt body
   alone is given on, with the environment of continuations that the rebuilding
   of the handler returned. *)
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

(* The way up, of the shape of [rebuild_expr]. The local function of
   [rebuild_expr] on the chain is here [ix_rebuild_chain], in the same recursion
   on the fuel, with the terminator as an argument. *)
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

(* What a simple becomes: the canonical simple that the model gives for it at
   the normal name mode. *)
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

(* The environment with the variable defined at the kind Value, with nothing
   more known of it. *)
Definition ix_add_unknown (tenv : IXE.t) (x : variable) : IXE.t :=
  IXE.add_variable_definition tenv x FlambdaKind.Value
    FlambdaBindingTime.Name_mode.normal.

(* The environment with the symbol defined. *)
Definition ix_add_symbol (tenv : IXE.t) (sym : FlambdaIdentifiers.symbol)
    : IXE.t :=
  IXE.add_symbol_definition tenv sym.

(* The environment with the variable defined at the kind Value and made an alias
   of the canonical simple of [s], by the model's [add_alias], which takes two
   canonical elements. *)
Definition ix_add_alias (tenv : IXE.t) (x : variable) (s : simple)
    : option IXE.t :=
  match ix_canonical tenv s with
  | Some c =>
    match
      IXE.add_alias (ix_add_unknown tenv x) (FlambdaIdentifiers.Var x) c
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

(* An Apply: the callee and the arguments become their canonical simples, and
   the call is kept. The two functions are passed as to [simplify_apply]; this
   function runs neither. *)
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

(* The calls of a Let. *)

(* The opening of a Let: a stamp is taken, and the variable and the body are
   returned. *)
Definition ix_open_let (le : ix_let) : ix_comp (variable * ix_expr) :=
  fun _ c => GReturned (ix_le_var le, ix_le_body le) (S c).

(* The function on the opened Let: a stamp is taken, and the function
   is run on the variable and the body. *)
Definition ix_let_pattern_match {A : Type} (le : ix_let)
    (f : variable -> ix_expr -> ix_comp A) : ix_comp A :=
  fun n c => f (ix_le_var le) (ix_le_body le) n (S c).

(* What the simplification of the defining part of a Let returns: an accumulator
   whose environment defines the variable, and the bindings to place. *)
Record ix_named_result : Type := Ix_nr {
  ix_nr_dacc : ix_dacc;
  ix_nr_bindings : list (variable * ix_bound)
}.

Definition ix_function_body_simplifier : Type :=
  ix_dacc -> ix_expr -> ix_comp (ix_rebuilt * ix_uacc).

(* A simple becomes its canonical simple, and the variable an alias of it. The
   body of a function is simplified by [simplify_function_body] in the
   environment of the Let with no use and no binding; nothing is known of the
   variable. *)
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

(* A Let_cont. *)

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
  | Some b => if FlambdaIdentifiers.simple_eq_dec a b then true else false
  | None => false
  end.

(* The join at a handler of one parameter: the one argument of every use, where
   it is the same at each and is its own canonical simple. A use of the results
   of a call gives no join. *)
Definition ix_join (tenv : IXE.t) (uses : list ix_use_args)
    : option simple :=
  match uses with
  | use :: rest =>
    match ix_use_argument use with
    | Some a =>
      if forallb (ix_same_argument a) rest
      then
        match ix_canonical tenv a with
        | Some c => if FlambdaIdentifiers.simple_eq_dec c a then Some a else None
        | None => None
        end
      else None
    | None => None
    end
  | [] => None
  end.

(* The one use at which the handler may be put: the continuation has one use, of
   an Apply_cont with one argument. *)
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

(* A Let_cont: the body goes down. A handler whose continuation has no use is
   deleted. With one use, of an Apply_cont of one argument ([ix_one_use]), the
   handler goes down with its parameter an alias of the argument and is to be
   put at the use; else it goes down in the environment of [ix_join] and is
   kept. *)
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

(* A recursive Let_cont. *)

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

(* The loop on the handlers of a group, by recursion on its own fuel. It takes
   the first handler of the group that is not done and whose continuation has a
   use, and simplifies it with its parameter unknown. When there is none, the
   simplified group is put before the body. *)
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

(* A recursive Let_cont: the fuel of the run is fetched, the body goes down,
   then the loop runs on that fuel. *)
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

(* A Let of a static constant, one symbol bound to a block of simples: the
   fields become their canonical simples, the body goes down with the symbol
   defined, and the constant is kept at its place. *)
Definition ix_add_let_static (sym : FlambdaIdentifiers.symbol)
    (fields : list simple) (body : ix_simplified) : ix_simplified :=
  Ix_se (Ix_chain_let_static sym fields (ix_se_chain body))
    (ix_se_terminator body).

Definition ix_simplify_let_static
    (simplify_expr :
       ix_dacc -> ix_expr -> ix_d2u -> ix_comp (ix_simplified * ix_dacc))
    (dacc : ix_dacc) (sym : FlambdaIdentifiers.symbol) (fields : list simple)
    (body : ix_expr) (down_to_up : ix_d2u)
    : ix_comp (ix_simplified * ix_dacc) :=
  ix_bind (ix_of_option (ix_canonicals (ix_da_tenv dacc) fields))
    (fun fields' =>
       simplify_expr
         (ix_with_tenv (ix_add_symbol (ix_da_tenv dacc) sym) dacc) body
         (fun dacc_body se_body =>
            down_to_up dacc_body (ix_add_let_static sym fields' se_body))).

(* The toplevel, of the shape of [simplify_toplevel_common]: the way down with
   the continuation that returns, then the way up at the fuel of the run, from
   an accumulator whose result of the flow is the bindings of the way down. *)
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

(* The way down, of the shape of [simplify_expr], [simplify_function_body] and
   [simplify_let], in one recursion on the fuel. *)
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

(* The world of the way down is the term, and that of the way up an environment
   and a term. [ix_case1] and [ix_case2] select the worlds of a case. *)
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

(* The continuations that a term names, not counting the code of a function,
   which goes up from an environment of its own. *)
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

(* What may be rebuilt for a term in the environment [tenv], given the handlers
   [entered]. The simples become their canonical simples, but the arms of a
   Switch stay as they are. A Let_cont may lose its handler, keep it, or have it
   entered for its continuation and put at its use. *)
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

(* The data of a term: what a simplified expression of the term may be, in an
   environment. *)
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

(* [pre] and [post] of the way down. [pre]: the world is the term, and the
   rewrite ids of the accumulator are below the counter. [post]: the simplified
   expression has the data of the term, the new accumulator has the environment
   after its Lets, and the rewrite ids of that accumulator and of the terminator
   are below the new counter. *)
Definition ix_pre1 (w : ix_expr) (c : nat) (dacc : ix_dacc) (e : ix_expr)
    : Prop :=
  w = e /\ ix_dacc_held c dacc.

Definition ix_post1 (_ : ix_expr) (_ : nat) (dacc : ix_dacc) (e : ix_expr)
    (c1 : nat) (dacc' : ix_dacc) (se : ix_simplified) : Prop :=
  ix_data (ix_da_tenv dacc) e se
  /\ ix_env_after (ix_da_tenv dacc) e = Some (ix_da_tenv dacc')
  /\ ix_dacc_held c1 dacc'
  /\ ix_terminator_held c1 (ix_se_terminator se).

(* [pre] and [post] of the way up. [pre]: the world is an environment and a
   term, the simplified expression has the data of the term in that environment,
   and each continuation that the term names stays. [post]: [ix_rebuilds] allows
   the rebuilt term at the handlers entered, the names of the expression are
   added, and the environment of continuations and the result of the flow are
   unchanged. *)
Definition ix_pre2 (w : IXE.t * ix_expr) (_ : nat) (se : ix_simplified)
    (uacc : ix_uacc) : Prop :=
  (* CR-someday mshinwell: the conjunct [ix_quiet] leaves out the runs of the
     way up in which a continuation that the term names has a shortcut, an extra
     argument or a specialised use.
     [example_apply_up_shortcut_changes_call_statement] and the two statements
     beside it show such runs. *)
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

(* A case of the way up: if the way up holds at every smaller fuel, it holds at
   the fuel at the worlds of the case. *)
Definition ix_up_case (k : ix_case) : Prop :=
  forall f : Port_monad.fuel,
    (forall f' : Port_monad.fuel,
       below f' f ->
       gcalled ix_machine ix_ok ix_stays ix_pre2 ix_post2 (ix_reb f')) ->
    gcalled ix_machine ix_ok ix_stays (gpre_at (ix_case2 k) ix_pre2) ix_post2
      (ix_reb f).

(* A case of the way down: if the way down holds at every smaller fuel and the
   way up at every fuel, the way down holds at the fuel at the worlds of the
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

(* The conclusion: the two ways hold at every fuel. *)
Definition example_simplify_expr_correct_statement : Prop :=
  forall f : Port_monad.fuel, ix_both_at f.

(* Its second part: the way up holds at every fuel. *)
Definition example_rebuild_expr_correct_statement : Prop :=
  forall f : Port_monad.fuel,
    gcalled ix_machine ix_ok ix_stays ix_pre2 ix_post2 (ix_reb f).

(* If the rewrite ids of the accumulator are below the start counter, a run of
   the toplevel that returns ends at a counter not below the start, with a term
   that [ix_rebuilds] allows for [e], every rewrite id of the result of the flow
   below the end counter, and the names of a simplified expression that has the
   data of [e]. *)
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
(* 7. Claims on calls, at the machine                                       *)
(* ======================================================================== *)

(* At the machine, a state holds an accumulator of the way down whose rewrite
   ids are below the counter ([ix_dacc_held]), and a rewrite id below the
   counter. Every state holds every term, variable, rebuilt term and
   exception. *)

(* The state [c'] holds what the state [c] holds. *)
Definition ix_grows (c c' : nat) : Prop :=
  (forall dacc : ix_dacc, ix_dacc_held c dacc -> ix_dacc_held c' dacc)
  /\ (forall id : nat, id < c -> id < c').

(* The counterpart of [call_keeps]: from every state with [ix_ok] that holds the
   inputs, where the call returns or raises, the state after has [ix_ok], holds
   the answer of a return and what the state before held, and comes after it. *)
Definition ix_call_keeps {A : Type} (inputs_held : nat -> Prop)
    (answer_held : nat -> A -> Prop) (m : ix_comp A) : Prop :=
  forall n c : nat,
    ix_ok c -> inputs_held c ->
    match m n c with
    | GReturned a c' =>
      ix_ok c' /\ answer_held c' a /\ ix_grows c c' /\ ix_stays c c'
    | GRaised _ c' => ix_ok c' /\ ix_grows c c' /\ ix_stays c c'
    (* CR-someday mshinwell: where the call runs out of fuel, the claim
       concludes [True]; this arm is in the conclusion of
       [example_let_run_claims_hold_statement]. *)
    | GOut_of_fuel => True
    end.

(* Six claims on the calls of a Let, in the order of the fields of
   [let_run_claims] (SimplifyLetCorrectSpec.v). *)
Record ix_let_run_claims : Prop := {
  (* The function on the opened Let runs as the opening, then the function on
     the variable and the body that the opening returns. *)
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
  (* [ix_map_flow_acc], with the function that records the bindings, keeps the
     states when the rewrite id is among the inputs held. *)
  ix_map_flow_acc_keeps :
    forall (dacc : ix_dacc) (r : ix_named_result) (rewrite_id : nat),
      ix_call_keeps (fun c => ix_dacc_held c dacc /\ rewrite_id < c)
        (fun c dacc' => ix_dacc_held c dacc')
        (ix_map_flow_acc dacc
           (fun flow => ix_update_data_flow r rewrite_id flow));
  (* Where [ix_bindings_to_place] returns, the state is unchanged. *)
  ix_bindings_to_place_same :
    forall (r : ix_named_result) (n c : nat)
      (bindings : list (variable * ix_bound)) (c' : nat),
      ix_bindings_to_place r n c = GReturned bindings c' -> c' = c;
  (* Where [ix_simplified_let] returns, the state is unchanged. *)
  ix_simplified_let_same :
    forall (bindings : list (variable * ix_bound)) (rewrite_id : nat)
      (body : ix_simplified) (n c : nat) (se : ix_simplified) (c' : nat),
      ix_simplified_let bindings rewrite_id body n c = GReturned se c' ->
      c' = c
}.

(* The six claims hold at the machine. *)
Definition example_let_run_claims_hold_statement : Prop := ix_let_run_claims.

(* With the function for bodies at the fuel [Out], [ix_simplify_named] on a
   function is out of fuel, so [ix_simplify_named_keeps] holds there by its arm
   for a run out of fuel. *)
Definition example_simplify_named_out_of_fuel_statement : Prop :=
  forall (dacc : ix_dacc) (x : variable) (code : ix_expr) (n c : nat),
    ix_simplify_named dacc x (Ix_named_function code)
      (ix_simplify_function_body Port_monad.Out) n c
    = GOut_of_fuel.

(* Without the rewrite id among the inputs held, the claim of
   [ix_map_flow_acc_keeps] does not hold at the machine. *)
Definition example_map_flow_acc_needs_rewrite_id_statement : Prop :=
  ~ (forall (dacc : ix_dacc) (r : ix_named_result) (rewrite_id : nat),
       ix_call_keeps (fun c => ix_dacc_held c dacc)
         (fun c dacc' => ix_dacc_held c dacc')
         (ix_map_flow_acc dacc
            (fun flow => ix_update_data_flow r rewrite_id flow))).

(* The counterpart of a claim on the way down of a Switch: with the continuation
   that returns its arguments, from a state that holds the accumulator, a run
   that returns ends at a later state that holds the new accumulator and the
   terminator. *)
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

(* The counterpart of a claim on the recording of a use: the use comes before
   the earlier uses of its continuation; the uses of every other continuation
   have the same arguments, and the environment and the bindings are unchanged;
   its rewrite id is the start counter, and the counter goes up by one. *)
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

(* The counterpart of a claim on [ix_map_flow_acc]: with every function, it
   changes neither the uses nor the environment. *)
Definition example_map_flow_acc_keeps_uses_statement : Prop :=
  forall (dacc : ix_dacc)
    (f : list (nat * variable) -> ix_comp (list (nat * variable)))
    (n c : nat) (dacc' : ix_dacc) (c' : nat),
    ix_map_flow_acc dacc f n c = GReturned dacc' c' ->
    ix_da_uses dacc' = ix_da_uses dacc /\ ix_da_tenv dacc' = ix_da_tenv dacc.

(* Where the two continuations of a simplified call stay, the way up rebuilds
   the call as it is, with no extra argument, and adds the names of the call. *)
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

(* The start of the runs: the environment [call_env] of
   FlambdaModelCallsInstances.v, which defines [call_f] and [call_a] at the kind
   Value, with no use and no binding. *)
Definition ix_dacc0 : ix_dacc := Ix_da IXI.call_env [] [].

(* An accumulator of the way up with these names, the empty environment of
   continuations and this result of the flow. *)
Definition ix_names (names : list variable) (flow : list (nat * variable))
    : ix_uacc :=
  Ix_ua names ix_uenv_empty flow.

(* A run of the toplevel: [n1] is the fuel of the way down, and [n2] the fuel of
   the run, which the way up uses. The counter starts at zero. *)
Definition ix_run (n1 n2 : nat) (e : ix_expr)
    : gresult nat (ix_rebuilt * ix_uacc) :=
  m_run ix_machine _ (ix_simplify_toplevel (ix_fuel n1) ix_dacc0 e) n2 0.

(* The names of the runs. [call_env] defines none of [ix_y], [ix_z], [ix_g] and
   [ix_p]. *)
Definition ix_a : simple := FlambdaIdentifiers.Var IXI.call_a.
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
  FlambdaIdentifiers.Const (FlambdaIdentifiers.Tagged_immediate 7).

(* k s, as a term and as a rebuilt term *)
Definition ix_k (s : simple) : ix_expr :=
  Ix_apply_cont (Ix_ac IXI.call_k [s]).
Definition ix_rebuilt_k (s : simple) : ix_rebuilt :=
  Ix_rebuilt_apply_cont (Ix_ac IXI.call_k [s]).

(* let y = a in let z = y in k z *)
Definition ix_e_let : ix_expr :=
  Ix_let ix_y ix_a
    (Ix_let ix_z (FlambdaIdentifiers.Var ix_y) (ix_k (FlambdaIdentifiers.Var ix_z))).

(* let g = fun (let y = a in k y) in k a *)
Definition ix_e_function : ix_expr :=
  Ix_let_function ix_g (Ix_let ix_y ix_a (ix_k (FlambdaIdentifiers.Var ix_y)))
    (ix_k ix_a).

(* let_cont k1 p = k p in switch a with 0 -> k1 s1 | 1 -> k1 s2 *)
Definition ix_arms (s1 s2 : simple) : list (Z * ix_apply_cont) :=
  [(0%Z, Ix_ac ix_k1 [s1]); (1%Z, Ix_ac ix_k1 [s2])].
Definition ix_e_let_cont (s1 s2 : simple) : ix_expr :=
  Ix_let_cont ix_k1 ix_p (ix_k (FlambdaIdentifiers.Var ix_p))
    (Ix_switch ix_a (ix_arms s1 s2)).

(* let_cont k1 p = k p in k a *)
Definition ix_e_let_cont_no_use : ix_expr :=
  Ix_let_cont ix_k1 ix_p (ix_k (FlambdaIdentifiers.Var ix_p)) (ix_k ix_a).

(* let_cont k1 p = k p in let y = a in k1 y *)
Definition ix_e_let_cont_let : ix_expr :=
  Ix_let_cont ix_k1 ix_p (ix_k (FlambdaIdentifiers.Var ix_p))
    (Ix_let ix_y ix_a (Ix_apply_cont (Ix_ac ix_k1 [FlambdaIdentifiers.Var ix_y]))).

(* k a *)
Definition ix_e_apply_cont : ix_expr := ix_k ix_a.

(* switch a with 0 -> k a | 1 -> exn a *)
Definition ix_arms_a : list (Z * ix_apply_cont) :=
  [(0%Z, Ix_ac IXI.call_k [ix_a]); (1%Z, Ix_ac IXI.call_exn [ix_a])].
Definition ix_e_switch : ix_expr := Ix_switch ix_a ix_arms_a.

(* invalid *)
Definition ix_e_invalid : ix_expr := Ix_invalid "no arm"%string.

(* k y, in an environment that does not bind y *)
Definition ix_e_free : ix_expr := ix_k (FlambdaIdentifiers.Var ix_y).

(* A Let of a simple, at the two ways, with the six calls of a Let: two Lets and
   an Apply_cont, at the fuels five and four. Each variable becomes [ix_a], and
   the counter ends at five, after two stamps and three rewrite ids. The result
   of the flow has the two bindings, each with the rewrite id of its Let. *)
Definition example_run_let_returns_statement : Prop :=
  ix_run 5 4 ix_e_let
  = GReturned
      (Ix_rebuilt_let ix_y ix_a
         (Ix_rebuilt_let ix_z ix_a (ix_rebuilt_k ix_a)),
       ix_names [IXI.call_a; IXI.call_a; IXI.call_a] [(3, ix_z); (1, ix_y)])
      5.

(* A Let of a function: the code goes down and up inside the call of
   [ix_simplify_named], and the way up runs at the fuel of the run. The result
   of the flow has the binding of the function but not that of the Let in the
   code, which belongs to the toplevel of the code. *)
Definition example_run_let_function_returns_statement : Prop :=
  ix_run 6 3 ix_e_function
  = GReturned
      (Ix_rebuilt_let_function ix_g
         (Ix_rebuilt_let ix_y ix_a (ix_rebuilt_k ix_a)) (ix_rebuilt_k ix_a),
       ix_names [IXI.call_a] [(4, ix_g)])
      6.

(* A Let_cont, at the two ways: a join on a variable, a join on a constant, no
   join (the two uses differ), no use (the handler is deleted), and one use of
   an Apply_cont under a Let, where the handler is put at the use as a Let of
   the parameter and no Let_cont is left. *)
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
            (ix_rebuilt_k (FlambdaIdentifiers.Var ix_p))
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

(* An Apply_cont, at the two ways: the fuel one down and two up. *)
Definition example_run_apply_cont_returns_statement : Prop :=
  ix_run 1 2 ix_e_apply_cont
  = GReturned (ix_rebuilt_k ix_a, ix_names [IXI.call_a] []) 1.

(* A Switch, at the two ways. *)
Definition example_run_switch_returns_statement : Prop :=
  ix_run 1 2 ix_e_switch
  = GReturned
      (Ix_rebuilt_switch ix_a ix_arms_a,
       ix_names [IXI.call_a; IXI.call_a; IXI.call_a] [])
      2.

(* An Invalid, at the two ways. *)
Definition example_run_invalid_returns_statement : Prop :=
  ix_run 1 2 ix_e_invalid
  = GReturned (Ix_rebuilt_invalid "no arm"%string, ix_names [] []) 0.

(* apply f a -> k | exn *)
Definition ix_callee : simple := FlambdaIdentifiers.Var IXI.call_f.
Definition ix_e_apply : ix_expr :=
  Ix_apply ix_callee [ix_a] IXI.call_k IXI.call_exn.

(* let_cont k1 p = k p in apply f a -> k1 | exn *)
Definition ix_e_let_cont_apply : ix_expr :=
  Ix_let_cont ix_k1 ix_p (ix_k (FlambdaIdentifiers.Var ix_p))
    (Ix_apply ix_callee [ix_a] ix_k1 IXI.call_exn).

(* An Apply, at the two ways: the call is kept and two rewrite ids are taken. A
   call that returns to a handler gives a use of results of which nothing is
   known, so there is no join, and the handler keeps its parameter. *)
Definition example_run_apply_returns_statement : Prop :=
  ix_run 1 2 ix_e_apply
  = GReturned
      (Ix_rebuilt_apply ix_callee [ix_a] IXI.call_k IXI.call_exn [],
       ix_names [IXI.call_f; IXI.call_a] [])
      2
  /\ ix_run 2 4 ix_e_let_cont_apply
     = GReturned
         (Ix_rebuilt_let_cont ix_k1 ix_p
            (ix_rebuilt_k (FlambdaIdentifiers.Var ix_p))
            (Ix_rebuilt_apply ix_callee [ix_a] ix_k1 IXI.call_exn []),
          ix_names [ix_p; IXI.call_f; IXI.call_a] [])
         3.

(* let_cont rec k1 p = switch p with 0 -> k p | 1 -> k1 p in k1 a *)
Definition ix_arms_loop : list (Z * ix_apply_cont) :=
  [(0%Z, Ix_ac IXI.call_k [FlambdaIdentifiers.Var ix_p]);
   (1%Z, Ix_ac ix_k1 [FlambdaIdentifiers.Var ix_p])].
Definition ix_e_loop : ix_expr :=
  Ix_let_cont_rec
    [(ix_k1, ix_p, Ix_switch (FlambdaIdentifiers.Var ix_p) ix_arms_loop)]
    (Ix_apply_cont (Ix_ac ix_k1 [ix_a])).

(* let_cont rec k1 p = k2 p and k2 q = k q and k3 r = k r in k1 a *)
Definition ix_e_group : ix_expr :=
  Ix_let_cont_rec
    [(ix_k1, ix_p, Ix_apply_cont (Ix_ac ix_k2 [FlambdaIdentifiers.Var ix_p]));
     (ix_k2, ix_q, ix_k (FlambdaIdentifiers.Var ix_q));
     (ix_k3, ix_r, ix_k (FlambdaIdentifiers.Var ix_r))]
    (Ix_apply_cont (Ix_ac ix_k1 [ix_a])).

(* A recursive Let_cont, at the two ways. A loop that applies its own
   continuation takes two turns of the loop on the handlers, and its handler
   keeps its parameter. In a group of three, the body uses the first handler,
   which uses the second; the third has no use and is not in the rebuilt
   group. *)
Definition example_run_let_cont_recursive_returns_statement : Prop :=
  ix_run 2 4 ix_e_loop
  = GReturned
      (Ix_rebuilt_let_cont_rec
         [(ix_k1, ix_p,
           Ix_rebuilt_switch (FlambdaIdentifiers.Var ix_p) ix_arms_loop)]
         (Ix_rebuilt_apply_cont (Ix_ac ix_k1 [ix_a])),
       ix_names [ix_p; ix_p; ix_p; IXI.call_a] [])
      3
  /\ ix_run 2 4 ix_e_group
     = GReturned
         (Ix_rebuilt_let_cont_rec
            [(ix_k1, ix_p,
              Ix_rebuilt_apply_cont (Ix_ac ix_k2 [FlambdaIdentifiers.Var ix_p]));
             (ix_k2, ix_q, ix_rebuilt_k (FlambdaIdentifiers.Var ix_q))]
            (Ix_rebuilt_apply_cont (Ix_ac ix_k1 [ix_a])),
          ix_names [ix_p; ix_q; IXI.call_a] [])
         3.

(* The simplified call that the way down gives for [ix_e_apply], with the
   rewrite ids zero and one, and a run of the way up from an environment of
   continuations, with no name and at the counter two. *)
Definition ix_se_call : ix_simplified :=
  Ix_se Ix_chain_end
    (Ix_term_apply ix_callee [ix_a] IXI.call_k IXI.call_exn 0 1).

Definition ix_up_run (n : nat) (se : ix_simplified) (uenv : ix_uenv)
    : gresult nat (ix_rebuilt * ix_uacc) :=
  m_run ix_machine _
    (ix_reb (ix_fuel n) se (Ix_ua [] uenv [])
       (fun re uacc => ix_ret (re, uacc)))
    0 2.

(* The exception continuation has the extra argument [ix_y]: the call is rebuilt
   with it, the names grow by [ix_y] too, and [ix_rebuilds] does not allow the
   result for the call. *)
Definition ix_uenv_exn : ix_uenv :=
  Ix_ue [] [(IXI.call_exn, [FlambdaIdentifiers.Var ix_y])] [] [].

Definition example_apply_up_exn_rewrite_changes_call_statement : Prop :=
  ix_up_run 2 ix_se_call ix_uenv_exn
  = GReturned
      (Ix_rebuilt_apply ix_callee [ix_a] IXI.call_k IXI.call_exn
         [FlambdaIdentifiers.Var ix_y],
       Ix_ua [IXI.call_f; IXI.call_a; ix_y] ix_uenv_exn [])
      2
  /\ ~ ix_rebuilds [] IXI.call_env ix_e_apply
        (Ix_rebuilt_apply ix_callee [ix_a] IXI.call_k IXI.call_exn
           [FlambdaIdentifiers.Var ix_y]).

(* The return continuation has a shortcut to [ix_k1]: the call is rebuilt to
   [ix_k1], which [ix_rebuilds] does not allow. *)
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

(* The use zero of the return continuation is specialised to [ix_k2]: the call
   is rebuilt to [ix_k2], which [ix_rebuilds] does not allow. *)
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

(* Where a handler is entered for its continuation, the way up rebuilds an
   Apply_cont of one argument as a Let that binds the parameter to the argument
   over that handler, whatever the handler is, and adds the names of the
   argument. *)
Definition example_apply_cont_up_puts_handler_at_use_statement : Prop :=
  forall (uenv : ix_uenv) (k : continuation) (p : variable)
    (handler : ix_rebuilt) (a : simple) (id : nat),
    ix_inlinable uenv k = Some (p, handler) ->
    ix_rebuilt_terminator uenv (Ix_term_apply_cont (Ix_ac k [a]) id)
    = Ix_rebuilt_let p a handler
    /\ ix_up_names uenv (Ix_term_apply_cont (Ix_ac k [a]) id)
       = ix_args_names [a].

(* On the way up, a Let_cont whose handler is put at its use enters its own
   rebuilt handler for its continuation, and the case of an Apply_cont asks
   nothing of the handler entered. With the handler [ix_wrong] entered for
   [ix_k1], the simplified body of [ix_e_let_cont_let] goes up and returns, and
   [ix_rebuilds] does not allow the result for the Let_cont. *)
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
Definition ix_sym : FlambdaIdentifiers.symbol := 20%positive.
Definition ix_s0 : simple := FlambdaIdentifiers.Symbol ix_sym.
Definition ix_e_static : ix_expr :=
  Ix_let_static ix_sym [ix_a; ix_seven] (ix_k ix_s0).

(* let y = a in let_static s0 = block (y) in k s0 *)
Definition ix_e_static_changed : ix_expr :=
  Ix_let ix_y ix_a
    (Ix_let_static ix_sym [FlambdaIdentifiers.Var ix_y] (ix_k ix_s0)).

(* A Let of a static constant, at the two ways. Where each field is its own
   canonical simple, the constant is kept as given; where a field is a variable
   with another canonical simple, it is kept with that field replaced. These are
   the classes (i) and (ii) of SimplifyLetStaticCaseSpec.v. *)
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

(* One term that has the eight forms:
     let_static s0 = block (a, 7) in
     let y = a in
     let_cont k4 s =
       (let_cont rec k1 p = switch p with 0 -> k p | 1 -> k1 p
                 and k2 q = invalid
        in apply f s s0 -> k1 | k2)
     in k4 y
   The constant and the Let are kept, the handler of [ix_k4] is put at its
   one use, and the Switch and the call are kept; the two continuations of
   the call are those of the group. *)
Definition ix_k4 : continuation := 8%positive.
Definition ix_s : variable := 11%positive.

Definition ix_e_all : ix_expr :=
  Ix_let_static ix_sym [ix_a; ix_seven]
    (Ix_let ix_y ix_a
       (Ix_let_cont ix_k4 ix_s
          (Ix_let_cont_rec
             [(ix_k1, ix_p,
               Ix_switch (FlambdaIdentifiers.Var ix_p) ix_arms_loop);
              (ix_k2, ix_q, Ix_invalid "no result"%string)]
             (Ix_apply ix_callee [FlambdaIdentifiers.Var ix_s; ix_s0] ix_k1 ix_k2))
          (Ix_apply_cont (Ix_ac ix_k4 [FlambdaIdentifiers.Var ix_y])))).

(* The toplevel on that term returns, and each of the eight forms goes down and
   up in the run. *)
Definition example_run_all_forms_returns_statement : Prop :=
  ix_run 9 11 ix_e_all
  = GReturned
      (Ix_rebuilt_let_static ix_sym [ix_a; ix_seven]
         (Ix_rebuilt_let ix_y ix_a
            (Ix_rebuilt_let ix_s ix_a
               (Ix_rebuilt_let_cont_rec
                  [(ix_k1, ix_p,
                    Ix_rebuilt_switch (FlambdaIdentifiers.Var ix_p) ix_arms_loop);
                   (ix_k2, ix_q, Ix_rebuilt_invalid "no result"%string)]
                  (Ix_rebuilt_apply ix_callee [ix_a; ix_s0] ix_k1 ix_k2
                     [])))),
       ix_names
         [ix_p; ix_p; ix_p; IXI.call_f; IXI.call_a; IXI.call_a; IXI.call_a;
          IXI.call_a]
         [(1, ix_y)])
      7.

(* Runs that do not return: an Apply_cont of a variable that the environment
   does not bind raises; the two Lets with one fuel less, down or up, are out of
   fuel, as are the Let of a function with one fuel less down and the loop on
   the handlers when the fuel of the run is one. *)
Definition example_runs_do_not_return_statement : Prop :=
  ix_run 1 2 ix_e_free = GRaised ix_exn 0
  /\ ix_run 4 4 ix_e_let = GOut_of_fuel
  /\ ix_run 5 3 ix_e_let = GOut_of_fuel
  /\ ix_run 5 6 ix_e_function = GOut_of_fuel
  /\ ix_run 2 1 ix_e_loop = GOut_of_fuel.
