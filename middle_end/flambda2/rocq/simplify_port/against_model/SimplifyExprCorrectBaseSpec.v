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


(* THE BASE OF THE ONE CHOICE OF THE INDUCTION OVER A TERM: the types of
   the clauses, the reading of a call of [Expr.descr], and the parts of
   the choice that no clause reads through a predicate for the terms
   inside ([the_uses_of], [the_kept], [the_acc_ok], [the_answers_ok]).
   The files of the clauses of each case Require this one; the choice
   (SimplifyExprCorrectSpec.v) Requires them. Definitions only. The
   provisional parts are listed in the head of SimplifyExprCorrectSpec.v.

   This file follows no file of the compiler. *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2 Require FlambdaModel.
From OxCamlFlambda2Types Require FlambdaTypingEnv.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.env.Upwards_acc.
From SimplifyPort.decl Require Flow_types Lifted_constant_state
  Named_rewrite_id.
From SimplifyPort.decl Require Continuation Downwards_acc Flambda
  Simplified_expr Upwards_acc.
From SimplifyPortAgainstModel Require FlambdaModelExitsSpec
  SimplifyApplyClausesSpec.
From SimplifyPortAgainstModel Require Export SimplifyExprInductionSpec.
Import ListNotations.

Definition reads_type : Type :=
  ocaml_state -> SimplifyPort.decl.Flambda.Expr.t -> FlambdaModel.expr ->
  Prop.

(* From the states with [ok] after [s] that hold [expr], what
   [Expr.descr] answers has [P] at the state after it. *)
Definition descr_then (St : states) (s : ocaml_state)
    (expr : SimplifyPort.decl.Flambda.Expr.t)
    (P : SimplifyPort.decl.Flambda.expr_descr -> ocaml_state -> Prop)
    : Prop :=
  later_ok St s expr (SimplifyPort.decl.Flambda.Expr.descr expr)
    (fun _ d s1 => P d s1).

Definition asks_type : Type :=
  ocaml_state -> DA.t -> FlambdaTypingEnv.Typing_env.t ->
  (SimplifyPort.decl.Continuation.t -> FlambdaModel.handler_metadata) ->
  SimplifyPort.decl.Flambda.Expr.t -> FlambdaModel.expr -> Prop.

Definition asks_up_type : Type :=
  ocaml_state -> SimplifyPort.decl.Upwards_acc.t ->
  FlambdaTypingEnv.Typing_env.t -> SimplifyPort.decl.Simplified_expr.t ->
  FlambdaModel.expr -> Prop.

(* The uses of a continuation: the landed [uses_read] widened by the
   use of a call ([uses_read_wide], SimplifyApplyClausesSpec.v), at the
   readings of the state. *)
Definition the_uses_of (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings) (s : ocaml_state) (dacc : DA.t)
    (k : SimplifyPort.decl.Continuation.t) (uses : uses_type) : Prop :=
  SimplifyApplyClausesSpec.uses_read_wide (Rs s) (Xs s) dacc k uses.

(* PROVISIONAL: every two accumulators. *)
Definition the_kept (s : ocaml_state) (dacc : DA.t) (s1 : ocaml_state)
    (dacc1 : DA.t) : Prop :=
  True.

(* THE UPWARDS ACCUMULATORS OF THE WAY UP: under the readings of the
   state, the text of the accumulator has no lifted constant and the
   unboxing rewrites no [Let] (the two fields are the empty ones). Word
   for word the [acc_text_ok] of the writer of the [Let]
   (SimplifyLetRebuildSpec.v), at [Xs s]. *)
Definition the_acc_ok (Xs : ocaml_state -> expr_readings) (s : ocaml_state)
    (uacc : SimplifyPort.decl.Upwards_acc.t) : Prop :=
  SimplifyPort.env.Upwards_acc.lifted_constants (ua_text (Xs s) uacc)
  = SimplifyPort.decl.Lifted_constant_state.empty
  /\ SimplifyPort.decl.Flow_types.Mutable_unboxing_result.let_rewrites
       (SimplifyPort.decl.Flow_types.Flow_result.mutable_unboxing_result
          (SimplifyPort.env.Upwards_acc.flow_result (ua_text (Xs s) uacc)))
     = SimplifyPort.decl.Named_rewrite_id.Map.empty.

(* THE LISTS OF VARIABLES THAT A TERM BINDS, at any depth: the variable
   of a [Let], the parameters of a handler, the variables of a set of
   closures. *)
Inductive binds_list : FlambdaModel.expr -> list FlambdaModel.variable ->
    Prop :=
| Binds_let x kind d b : binds_list (FlambdaModel.Let x kind d b) [x]
| Binds_let_body x kind d b l :
    binds_list b l -> binds_list (FlambdaModel.Let x kind d b) l
| Binds_handler_params k params md h b :
    binds_list
      (FlambdaModel.Let_cont_non_recursive k
         (FlambdaModel.Handler params md h) b)
      params
| Binds_handler k params md h b l :
    binds_list h l ->
    binds_list
      (FlambdaModel.Let_cont_non_recursive k
         (FlambdaModel.Handler params md h) b)
      l
| Binds_let_cont_body k hd b l :
    binds_list b l ->
    binds_list (FlambdaModel.Let_cont_non_recursive k hd b) l
| Binds_recursive_params hs b k params md h :
    In (k, FlambdaModel.Handler params md h) hs ->
    binds_list (FlambdaModel.Let_cont_recursive hs b) params
| Binds_recursive_handler hs b k params md h l :
    In (k, FlambdaModel.Handler params md h) hs -> binds_list h l ->
    binds_list (FlambdaModel.Let_cont_recursive hs b) l
| Binds_recursive_body hs b l :
    binds_list b l -> binds_list (FlambdaModel.Let_cont_recursive hs b) l
| Binds_closures vars fds vss b :
    binds_list (FlambdaModel.Let_set_of_closures vars fds vss b) vars
| Binds_closures_body vars fds vss b l :
    binds_list b l ->
    binds_list (FlambdaModel.Let_set_of_closures vars fds vss b) l
| Binds_static_body bs b l :
    binds_list b l -> binds_list (FlambdaModel.Let_static bs b) l.

(* A continuation that a term binds, at its top or inside it (the
   constructors of [binds_list], read for continuations). *)
Inductive binds_cont : FlambdaModel.expr -> FlambdaModel.continuation ->
    Prop :=
| Binds_cont_let_body x kind d b k :
    binds_cont b k -> binds_cont (FlambdaModel.Let x kind d b) k
| Binds_cont_non_recursive k hd b :
    binds_cont (FlambdaModel.Let_cont_non_recursive k hd b) k
| Binds_cont_handler k params md h b k' :
    binds_cont h k' ->
    binds_cont
      (FlambdaModel.Let_cont_non_recursive k
         (FlambdaModel.Handler params md h) b)
      k'
| Binds_cont_let_cont_body k hd b k' :
    binds_cont b k' ->
    binds_cont (FlambdaModel.Let_cont_non_recursive k hd b) k'
| Binds_cont_recursive hs b k h :
    In (k, h) hs -> binds_cont (FlambdaModel.Let_cont_recursive hs b) k
| Binds_cont_recursive_handler hs b k params md h k' :
    In (k, FlambdaModel.Handler params md h) hs -> binds_cont h k' ->
    binds_cont (FlambdaModel.Let_cont_recursive hs b) k'
| Binds_cont_recursive_body hs b k' :
    binds_cont b k' -> binds_cont (FlambdaModel.Let_cont_recursive hs b) k'
| Binds_cont_closures_body vars fds vss b k' :
    binds_cont b k' ->
    binds_cont (FlambdaModel.Let_set_of_closures vars fds vss b) k'
| Binds_cont_static_body bs b k' :
    binds_cont b k' -> binds_cont (FlambdaModel.Let_static bs b) k'.

(* WHAT THE RULES OF THE MODEL ASK OF THE ANSWERS AROUND A TERM: they
   permit every ending where the run fails (the landed
   [answers_fail_any]), are stable at every list of variables that the
   term binds (the landed [answers_stable]), and avoid every
   continuation that the term binds (the landed [answers_avoid]). *)
Definition the_answers_ok (e_m : FlambdaModel.expr)
    (after : FlambdaModelExitsSpec.answers) : Prop :=
  FlambdaModelExitsSpec.answers_fail_any after
  /\ (forall l : list FlambdaModel.variable,
        binds_list e_m l -> FlambdaModelExitsSpec.answers_stable l after)
  /\ (forall k : FlambdaModel.continuation,
        binds_cont e_m k -> FlambdaModelExitsSpec.answers_avoid k after).

(* EIGHT LAWS OF THE READINGS, NOT PREMISES OF THE INDUCTION: a case
   that needs one takes it as its own premise, ASSUMED (the Let writer's
   page, let-up/readings-page-1). Each is the PLAIN form, the same at
   every state; the cases of the way up take this form. None for
   [cont_of]. The last four read the bound variable of a [Let], an
   entry of the table of variables, which only grows (int_ids.ml 486 to
   506): true of the compiler IF variables are read by their ids. *)

(* True of the compiler: an accumulator is read with no table. *)
Definition ua_text_stable (Xs : ocaml_state -> expr_readings) : Prop :=
  forall (s s' : ocaml_state) (uacc : SimplifyPort.decl.Upwards_acc.t),
    ua_text (Xs s) uacc = ua_text (Xs s') uacc.

(* True of the compiler IF variables and simples are read by their ids
   (read through the tables, only a weaker form is). *)
Definition rebuilt_of_stable (Xs : ocaml_state -> expr_readings) : Prop :=
  forall (s s' : ocaml_state) (re : SimplifyPort.decl.Rebuilt_expr.t),
    rebuilt_of (Xs s) re = rebuilt_of (Xs s') re.

(* True of the compiler IF variables are read by their ids (read through
   the table of variables, only a weaker form is). *)
Definition names_of_stable (Us : ocaml_state -> up_readings) : Prop :=
  forall (s s' : ocaml_state) (no : SimplifyPort.decl.Name_occurrences.t),
    names_of (Us s) no = names_of (Us s') no.

(* True of the compiler: whether terms are rebuilt is a boolean. *)
Definition art_rebuilds_stable (Is : ocaml_state -> inline_readings)
    : Prop :=
  forall (s s' : ocaml_state) (a : SimplifyPort.decl.Are_rebuilding_terms.t),
    art_rebuilds (Is s) a <-> art_rebuilds (Is s') a.

Definition var_of_stable (Is : ocaml_state -> inline_readings) : Prop :=
  forall (s s' : ocaml_state) (v : SimplifyPort.decl.Variable_.t),
    var_of (Is s) v = var_of (Is s') v.

Definition var_kind_stable (Is : ocaml_state -> inline_readings) : Prop :=
  forall (s s' : ocaml_state) (v : SimplifyPort.decl.Variable_.t),
    var_kind (Is s) v = var_kind (Is s') v.

Definition bv_var_stable (Is : ocaml_state -> inline_readings) : Prop :=
  forall (s s' : ocaml_state) (bv : SimplifyPort.decl.Bound_var.t),
    bv_var (Is s) bv = bv_var (Is s') bv.

Definition bv_mode_stable (Is : ocaml_state -> inline_readings) : Prop :=
  forall (s s' : ocaml_state) (bv : SimplifyPort.decl.Bound_var.t),
    bv_mode (Is s) bv = bv_mode (Is s') bv.
