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

(* CR mshinwell: two toy functions, [ix_simplify_let0] and
   [ix_simplify_let_with], make the toy's calls in the order in which
   the text of [simplify_let0] and [simplify_let] (Simplify_let_expr.v)
   makes its calls. The arguments, types and answers of the toy are its
   own (PROVENANCE.md has the row). This file has the MIT header of an
   original file: are more credits owed? *)



(* AN EXAMPLE OF THE INDUCTION OVER A TERM AT A SMALL MACHINE
   ([gexpr_induction_statement], SimplifyExprInductionSpec.v, part 1).
   The machine has a Let_cont that is not recursive (a handler of one
   parameter, a body that calls it), a Let of a function (a term that
   the way down simplifies by a function given for the bodies of
   functions), and a Let that makes the calls of the Let of the text,
   so that THE LIKE OF CLAIMS ON THOSE CALLS can be stated at the
   machine and tried there. Statements and definitions only; the
   proofs are in SimplifyExprCorrectExampleProofs.v.

   THE MACHINE IS MADE UP. Nothing here is of the compiler: no function
   of the compiler and no function of the Rocq text of Simplify is
   used; some of the text are named, for their shape. A computation
   takes the fuel of the run and a counter; it returns a value and a
   counter, raises, or is out of fuel. The counter gives the stamps of
   the openings and the new rewrite ids.

   THE TERMS: a Let of a simple, a Let of a function, a Let_cont, an
   Apply_cont, a Switch whose arms are Apply_conts, an Invalid.

   THE WAY UP [ix_rebuild_expr], of the shape of [rebuild_expr]: a
   simplified expression is a chain and a terminator; the chain has a
   simplified Let, a Let_cont with its simplified handler, or a
   Let_cont whose handler was deleted; the function for the chain
   takes one fuel for each of them and one for the terminator. At a
   Let_cont the handler is rebuilt, then the body.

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
     accumulator has. With no use the handler is deleted. Else THE JOIN
     ([ix_join]): where each use has the one argument, the same at
     each, and it is its own canonical simple in the environment of
     the Let_cont, the parameter is an alias of it; else nothing is
     known of the parameter. The handler goes down in that
     environment.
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
   term; the simplified expression has the data of the term; the
   continuation is given a rebuilt term that stands to the term as
   [ix_rebuilds] says, and an accumulator with the free names of the
   expression added. THE DATA of a Let of a function has a rebuilt
   term for its code that stands to the code as [ix_rebuilds] says; a
   Let_cont has the data of its body and, where the handler is kept,
   the data of the handler in an environment of the parameter
   ([ix_param_env], at a join or at none).

   THE CASES are five (the two Lets are one case), at each way: ten
   premises, each proved; so the two ways hold at each fuel
   ([example_simplify_expr_correct_statement]). THE BODY OF A FUNCTION
   GOES UP AT THE FUEL OF THE RUN, which is not a fuel below that of
   the Let: the premise of the way down at a Let is proved with the
   way up at each fuel, proved before
   ([example_rebuild_expr_correct_statement]; at this machine the way
   up makes no call of the way down).

   THE LIKE OF SIX CLAIMS ON THE CALLS OF A LET
   ([ix_let_run_claims]): the opening as a call and then the function;
   three calls keep the states (the opening; [ix_simplify_named] with
   the function for the bodies of functions at a fuel;
   [ix_map_flow_acc] with the function that records the binding); two
   calls answer at the state at which they are called. EACH HOLDS AT
   THE MACHINE ([example_let_run_claims_hold_statement]), and each is
   exercised by the runs of a Let that return. The one of
   [ix_simplify_named] is proved from the two ways at each fuel and
   each outcome (a return or a raise), not from a fact of one call.
   Where the fuel is out it is met for want of a return
   ([example_simplify_named_out_of_fuel_statement]). The one of
   [ix_map_flow_acc] leans on the rewrite id being among what is held:
   WITHOUT IT THE CLAIM IS REFUTED at the machine
   ([example_map_flow_acc_needs_rewrite_id_statement]). THE LIKE OF A
   CLAIM ON THE WAY DOWN OF A SWITCH, with the continuation that
   returns its arguments, holds too
   ([example_switch_preserves_states_statement]).

   RUNS of the toplevel, from the environment [call_env] of the landed
   instances of the model: one that returns for a term of each
   constructor; some that do not return.

   This file follows no file of the compiler. *)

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
| Ix_invalid (message : string).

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
| Ix_rebuilt_invalid (message : string).

(* A terminator has the rewrite id of each use that its simplification
   recorded. *)
Inductive ix_terminator : Type :=
| Ix_term_apply_cont (ac : ix_apply_cont) (id : nat)
| Ix_term_switch (scrutinee : simple) (arms : list (Z * ix_apply_cont))
    (ids : list nat)
| Ix_term_invalid (message : string).

(* What a simplified Let binds. *)
Inductive ix_bound : Type :=
| Ix_bound_simple (s : simple)
| Ix_bound_function (code : ix_rebuilt).

(* A simplified expression: a chain, the outermost item at the head,
   and the terminator. An item is a simplified Let with its rewrite
   id, a Let_cont with its simplified handler, or a Let_cont whose
   handler was deleted. *)
Inductive ix_chain : Type :=
| Ix_chain_end
| Ix_chain_let (x : variable) (b : ix_bound) (rewrite_id : nat)
    (rest : ix_chain)
| Ix_chain_let_cont (k : continuation) (p : variable)
    (handler : ix_simplified) (rest : ix_chain)
| Ix_chain_no_handler (k : continuation) (rest : ix_chain)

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

(* The accumulator of the way down: a typing environment of the model,
   the uses recorded (a continuation, a rewrite id, arguments) and the
   bindings recorded (a rewrite id, a variable). *)
Record ix_dacc : Type := Ix_da {
  ix_da_tenv : IXE.t;
  ix_da_uses : list (continuation * nat * list simple);
  ix_da_flow : list (nat * variable)
}.

(* The accumulator of the way up: the free variables so far. *)
Record ix_uacc : Type := Ix_ua {
  ix_ua_names : list variable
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
  end.

Definition ix_bound_names (b : ix_bound) : list variable :=
  match b with
  | Ix_bound_simple s => ix_simple_names s
  | Ix_bound_function _ => []
  end.

(* The names of a simplified expression in the order in which the way
   up adds them: at a Let, the rest before the Let; at a Let_cont, the
   handler before the rest. *)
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
  end.

Definition ix_add_names (uacc : ix_uacc) (names : list variable) : ix_uacc :=
  Ix_ua (ix_ua_names uacc ++ names).

Definition ix_rebuilt_terminator (t : ix_terminator) : ix_rebuilt :=
  match t with
  | Ix_term_apply_cont ac _ => Ix_rebuilt_apply_cont ac
  | Ix_term_switch scrutinee arms _ => Ix_rebuilt_switch scrutinee arms
  | Ix_term_invalid message => Ix_rebuilt_invalid message
  end.

Definition ix_rebuild_terminator (t : ix_terminator) (uacc : ix_uacc)
    (after_rebuild : ix_after) : ix_comp (ix_rebuilt * ix_uacc) :=
  after_rebuild (ix_rebuilt_terminator t)
    (ix_add_names uacc (ix_terminator_names t)).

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
    (args : list simple) : ix_comp (ix_dacc * nat) :=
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
      (ix_record_use dacc (ix_ac_k (snd arm)) (ix_ac_args (snd arm)))
      (fun p =>
         ix_bind (ix_record_arms (fst p) rest)
           (fun q => ix_ret (fst q, snd p :: snd q)))
  end.

Definition ix_simplify_apply_cont (dacc : ix_dacc) (ac : ix_apply_cont)
    (down_to_up : ix_d2u) : ix_comp (ix_simplified * ix_dacc) :=
  ix_bind (ix_of_option (ix_canonicals (ix_da_tenv dacc) (ix_ac_args ac)))
    (fun args =>
       ix_bind (ix_record_use dacc (ix_ac_k ac) args)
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
    (uses : list (continuation * nat * list simple)) : list (list simple) :=
  flat_map
    (fun u : continuation * nat * list simple =>
       if Pos.eqb (fst (fst u)) k then [snd u] else [])
    uses.

Definition ix_same_argument (a : simple) (args : list simple) : bool :=
  match args with
  | [b] => if FlambdaModel.simple_eq_dec a b then true else false
  | _ => false
  end.

(* THE JOIN at a handler of one parameter. *)
Definition ix_join (tenv : IXE.t) (uses : list (list simple))
    : option simple :=
  match uses with
  | [a] :: rest =>
    if forallb (ix_same_argument a) rest
    then
      match ix_canonical tenv a with
      | Some c => if FlambdaModel.simple_eq_dec c a then Some a else None
      | None => None
      end
    else None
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

(* A Let_cont, given the function for a term: the body; then, where
   the continuation has a use, the handler in the environment of the
   join. The accumulator given to the continuation has the environment
   of the Let_cont. *)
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
         ix_bind
           (ix_of_option
              (ix_param_env (ix_da_tenv dacc) p
                 (ix_join (ix_da_tenv dacc) (use :: uses))))
           (fun tenv =>
              simplify_expr (ix_with_tenv tenv dacc_body) handler
                (fun dacc_handler se_handler =>
                   down_to_up (ix_with_tenv (ix_da_tenv dacc) dacc_handler)
                     (ix_add_let_cont k p se_handler se_body)))
       end).

(* THE TOPLEVEL, of the shape of [simplify_toplevel_common]: the way
   down, given as a function, with the continuation that returns; an
   accumulator of the way up is made; then the way up, at the fuel of
   the run, with the continuation that returns. *)
Definition ix_uacc_create (_ : ix_dacc) : ix_uacc := Ix_ua [].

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
| Ix_case_invalid.

Definition ix_case_of (e : ix_expr) : ix_case :=
  match e with
  | Ix_let _ _ _ => Ix_case_let
  | Ix_let_function _ _ _ => Ix_case_let
  | Ix_let_cont _ _ _ _ => Ix_case_let_cont
  | Ix_apply_cont _ => Ix_case_apply_cont
  | Ix_switch _ _ => Ix_case_switch
  | Ix_invalid _ => Ix_case_invalid
  end.

(* The world of the way down is the term; the world of the way up is
   an environment and a term. *)
Definition ix_case1 (c : ix_case) (w : ix_expr) : Prop := ix_case_of w = c.
Definition ix_case2 (c : ix_case) (w : IXE.t * ix_expr) : Prop :=
  ix_case_of (snd w) = c.

(* The rewrite ids of the uses and of the bindings of an accumulator,
   and of a terminator, are below the counter. *)
Definition ix_dacc_held (c : nat) (dacc : ix_dacc) : Prop :=
  Forall (fun u : continuation * nat * list simple => snd (fst u) < c)
    (ix_da_uses dacc)
  /\ Forall (fun b : nat * variable => fst b < c) (ix_da_flow dacc).

Definition ix_terminator_held (c : nat) (t : ix_terminator) : Prop :=
  match t with
  | Ix_term_apply_cont _ id => id < c
  | Ix_term_switch _ _ ids => Forall (fun id : nat => id < c) ids
  | Ix_term_invalid _ => True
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
  | _ => Some tenv
  end.

(* WHAT IS REBUILT, FOR A TERM, in an environment: each Let of a
   simple with the canonical simple of its simple, over what is
   rebuilt for its body in the environment that follows the Let; a Let
   of a function with what is rebuilt for its code; a Let_cont as what
   is rebuilt for its body alone, or with what is rebuilt for its
   handler in an environment of the parameter; an Apply_cont with the
   canonical simples of its arguments; a Switch with the canonical
   simple of its scrutinee and its arms as they are; an Invalid. *)
Fixpoint ix_rebuilds (tenv : IXE.t) (e : ix_expr) (re : ix_rebuilt) : Prop :=
  match e with
  | Ix_let x s body =>
    exists (s' : simple) (tenv' : IXE.t) (body' : ix_rebuilt),
      ix_canonical tenv s = Some s'
      /\ ix_add_alias tenv x s = Some tenv'
      /\ ix_rebuilds tenv' body body'
      /\ re = Ix_rebuilt_let x s' body'
  | Ix_let_function x code body =>
    exists code' body' : ix_rebuilt,
      ix_rebuilds tenv code code'
      /\ ix_rebuilds (ix_add_unknown tenv x) body body'
      /\ re = Ix_rebuilt_let_function x code' body'
  | Ix_let_cont k p handler body =>
    ix_rebuilds tenv body re
    \/ exists (j : option simple) (tenv' : IXE.t)
         (handler' body' : ix_rebuilt),
         ix_param_env tenv p j = Some tenv'
         /\ ix_rebuilds tenv' handler handler'
         /\ ix_rebuilds tenv body body'
         /\ re = Ix_rebuilt_let_cont k p handler' body'
  | Ix_apply_cont ac =>
    exists args : list simple,
      ix_canonicals tenv (ix_ac_args ac) = Some args
      /\ re = Ix_rebuilt_apply_cont (Ix_ac (ix_ac_k ac) args)
  | Ix_switch scrutinee arms =>
    exists scrutinee' : simple,
      ix_canonical tenv scrutinee = Some scrutinee'
      /\ re = Ix_rebuilt_switch scrutinee' arms
  | Ix_invalid message => re = Ix_rebuilt_invalid message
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
      ix_rebuilds tenv code code'
      /\ ix_data (ix_add_unknown tenv x) body se'
      /\ se = ix_add_let x (Ix_bound_function code') id se'
  | Ix_let_cont k p handler body =>
    (exists se_body : ix_simplified,
       ix_data tenv body se_body /\ se = ix_add_no_handler k se_body)
    \/ exists (j : option simple) (tenv' : IXE.t)
         (se_handler se_body : ix_simplified),
         ix_param_env tenv p j = Some tenv'
         /\ ix_data tenv' handler se_handler
         /\ ix_data tenv body se_body
         /\ se = ix_add_let_cont k p se_handler se_body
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
    (_ : ix_uacc) : Prop :=
  ix_data (fst w) (snd w) se.

Definition ix_post2 (w : IXE.t * ix_expr) (_ : nat) (se : ix_simplified)
    (uacc : ix_uacc) (_ : nat) (re : ix_rebuilt) (uacc' : ix_uacc) : Prop :=
  ix_rebuilds (fst w) (snd w) re
  /\ ix_ua_names uacc' = ix_ua_names uacc ++ ix_se_names se.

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

(* A case of the way down, and a case of the way up: the two ways at
   each smaller fuel give the way at the fuel, at the worlds of the
   case. *)
Definition ix_down_case (k : ix_case) : Prop :=
  forall f : Port_monad.fuel,
    (forall f' : Port_monad.fuel, below f' f -> ix_both_at f') ->
    gcalled ix_machine ix_ok ix_stays (gpre_at (ix_case1 k) ix_pre1) ix_post1
      (ix_simp f).

Definition ix_up_case (k : ix_case) : Prop :=
  forall f : Port_monad.fuel,
    (forall f' : Port_monad.fuel, below f' f -> ix_both_at f') ->
    gcalled ix_machine ix_ok ix_stays (gpre_at (ix_case2 k) ix_pre2) ix_post2
      (ix_reb f).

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
Definition example_let_up_correct_statement : Prop := ix_up_case Ix_case_let.
Definition example_let_cont_up_correct_statement : Prop :=
  ix_up_case Ix_case_let_cont.
Definition example_apply_cont_up_correct_statement : Prop :=
  ix_up_case Ix_case_apply_cont.
Definition example_switch_up_correct_statement : Prop :=
  ix_up_case Ix_case_switch.
Definition example_invalid_up_correct_statement : Prop :=
  ix_up_case Ix_case_invalid.

(* THE WAY UP AT EACH FUEL, which the proof of the way down at a Let
   of a function uses: the body of the function goes up at the fuel of
   the run. *)
Definition example_rebuild_expr_correct_statement : Prop :=
  forall f : Port_monad.fuel,
    gcalled ix_machine ix_ok ix_stays ix_pre2 ix_post2 (ix_reb f).

(* THE CONCLUSION: the two ways at each fuel. *)
Definition example_simplify_expr_correct_statement : Prop :=
  forall f : Port_monad.fuel, ix_both_at f.

(* A use of the two ways together: a run of the toplevel that returns
   answers, at a later counter, a term that is rebuilt for the term in
   the environment of the start, and an accumulator with the free
   names of a simplified expression that has the data of the term. *)
Definition example_toplevel_correct_statement : Prop :=
  forall (f : Port_monad.fuel) (dacc : ix_dacc) (e : ix_expr) (n c : nat)
    (re : ix_rebuilt) (uacc : ix_uacc) (c' : nat),
    ix_dacc_held c dacc ->
    m_run ix_machine _ (ix_simplify_toplevel f dacc e) n c
    = GReturned (re, uacc) c' ->
    c <= c'
    /\ ix_rebuilds (ix_da_tenv dacc) e re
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

(* ======================================================================== *)
(* 8. Runs                                                                  *)
(* ======================================================================== *)

(* THE START OF THE RUNS: the environment [call_env] of the landed
   instances of the model (the variables [call_f] and [call_a], defined
   at the kind Value), no use, no binding, the counter at zero. *)
Definition ix_dacc0 : ix_dacc := Ix_da IXI.call_env [] [].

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
   (two stamps, two rewrite ids of the Lets, one of the use). *)
Definition example_run_let_returns_statement : Prop :=
  ix_run 5 4 ix_e_let
  = GReturned
      (Ix_rebuilt_let ix_y ix_a
         (Ix_rebuilt_let ix_z ix_a (ix_rebuilt_k ix_a)),
       Ix_ua [IXI.call_a; IXI.call_a; IXI.call_a])
      5.

(* A LET OF A FUNCTION: the code went down and up inside the call of
   [ix_simplify_named] (the way up at the fuel of the run, three), and
   the Let has what was rebuilt for the code. *)
Definition example_run_let_function_returns_statement : Prop :=
  ix_run 6 3 ix_e_function
  = GReturned
      (Ix_rebuilt_let_function ix_g
         (Ix_rebuilt_let ix_y ix_a (ix_rebuilt_k ix_a)) (ix_rebuilt_k ix_a),
       Ix_ua [IXI.call_a])
      6.

(* THE CASE OF A LET_CONT, exercised at the two ways. A join on a
   variable: the two uses give [a], and in the handler the parameter
   has become [a]. A join on a constant. No join: the two uses differ,
   and the handler has its parameter. No use: the handler is deleted,
   and the body alone is rebuilt. A use under a Let: its argument is
   [a] in the environment of the Let_cont, and the join is on [a]. *)
Definition example_run_let_cont_returns_statement : Prop :=
  ix_run 2 4 (ix_e_let_cont ix_a ix_a)
  = GReturned
      (Ix_rebuilt_let_cont ix_k1 ix_p (ix_rebuilt_k ix_a)
         (Ix_rebuilt_switch ix_a (ix_arms ix_a ix_a)),
       Ix_ua [IXI.call_a; IXI.call_a; IXI.call_a; IXI.call_a])
      3
  /\ ix_run 2 4 (ix_e_let_cont ix_seven ix_seven)
     = GReturned
         (Ix_rebuilt_let_cont ix_k1 ix_p (ix_rebuilt_k ix_seven)
            (Ix_rebuilt_switch ix_a (ix_arms ix_seven ix_seven)),
          Ix_ua [IXI.call_a])
         3
  /\ ix_run 2 4 (ix_e_let_cont ix_a ix_seven)
     = GReturned
         (Ix_rebuilt_let_cont ix_k1 ix_p
            (ix_rebuilt_k (FlambdaModel.Var ix_p))
            (Ix_rebuilt_switch ix_a (ix_arms ix_a ix_seven)),
          Ix_ua [ix_p; IXI.call_a; IXI.call_a])
         3
  /\ ix_run 2 3 ix_e_let_cont_no_use
     = GReturned (ix_rebuilt_k ix_a, Ix_ua [IXI.call_a]) 1
  /\ ix_run 4 5 ix_e_let_cont_let
     = GReturned
         (Ix_rebuilt_let_cont ix_k1 ix_p (ix_rebuilt_k ix_a)
            (Ix_rebuilt_let ix_y ix_a
               (Ix_rebuilt_apply_cont (Ix_ac ix_k1 [ix_a]))),
          Ix_ua [IXI.call_a; IXI.call_a; IXI.call_a])
         4.

(* THE CASE OF AN APPLY_CONT, exercised at the two ways: the fuel one
   down and the fuel two up. *)
Definition example_run_apply_cont_returns_statement : Prop :=
  ix_run 1 2 ix_e_apply_cont
  = GReturned (ix_rebuilt_k ix_a, Ix_ua [IXI.call_a]) 1.

(* THE CASE OF A SWITCH, exercised at the two ways. *)
Definition example_run_switch_returns_statement : Prop :=
  ix_run 1 2 ix_e_switch
  = GReturned
      (Ix_rebuilt_switch ix_a ix_arms_a,
       Ix_ua [IXI.call_a; IXI.call_a; IXI.call_a])
      2.

(* THE CASE OF AN INVALID, exercised at the two ways. *)
Definition example_run_invalid_returns_statement : Prop :=
  ix_run 1 2 ix_e_invalid
  = GReturned (Ix_rebuilt_invalid "no arm"%string, Ix_ua []) 0.

(* RUNS THAT DO NOT RETURN, of which the two ways say nothing: an
   Apply_cont of a variable that the environment does not have raises;
   the two Lets with one fuel less, down or up, are out of fuel; so is
   the Let of a function with one fuel less down. *)
Definition example_runs_do_not_return_statement : Prop :=
  ix_run 1 2 ix_e_free = GRaised ix_exn 0
  /\ ix_run 4 4 ix_e_let = GOut_of_fuel
  /\ ix_run 5 3 ix_e_let = GOut_of_fuel
  /\ ix_run 5 6 ix_e_function = GOut_of_fuel.
