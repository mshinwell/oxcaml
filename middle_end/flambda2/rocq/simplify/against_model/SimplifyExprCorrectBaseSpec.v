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


(* This file defines the base of the choice for the induction over a term:
   the types of the clauses, [descr_then] for a call of [Expr.descr], and
   four parts of the choice, [the_uses_of], [the_kept], [the_acc_ok] and
   [the_answers_ok]. For the last it defines the lists of variables and the
   continuations that a term binds. It ends with eight laws of the readings.

   The files of the clauses of each case require this file, and the choice
   (SimplifyExprCorrectSpec.v) requires them. The head of
   SimplifyExprCorrectSpec.v lists the parts of the choice that are
   provisional. This file follows no file of the compiler.

   README.md explains the terms reading, model, Rocq text of Simplify,
   induction over a term and choice. *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2 Require FlambdaTermLanguage.
From OxCamlFlambda2Types Require FlambdaTypingEnv.
From Simplify Require Import Port_monad Kit_laws.
Require Simplify.env.Upwards_acc.
From Simplify.decl Require Flow_types Lifted_constant_state
  Named_rewrite_id.
From Simplify.decl Require Continuation Downwards_acc Flambda
  Simplified_expr Upwards_acc.
From SimplifyAgainstModel Require FlambdaModelExitsSpec
  SimplifyApplyClausesSpec.
From SimplifyAgainstModel Require Export SimplifyExprInductionSpec.
Import ListNotations.

Definition reads_type : Type :=
  ocaml_state -> Simplify.decl.Flambda.Expr.t -> FlambdaTermLanguage.expr ->
  Prop.

(* Wherever [Expr.descr expr] returns from a state with [ok] that comes
   after [s] and holds [expr], its answer has [P] at the state after it. *)
Definition descr_then (St : states) (s : ocaml_state)
    (expr : Simplify.decl.Flambda.Expr.t)
    (P : Simplify.decl.Flambda.expr_descr -> ocaml_state -> Prop)
    : Prop :=
  later_ok St s expr (Simplify.decl.Flambda.Expr.descr expr)
    (fun _ d s1 => P d s1).

Definition asks_type : Type :=
  ocaml_state -> DA.t -> FlambdaTypingEnv.Typing_env.t ->
  (Simplify.decl.Continuation.t -> FlambdaTermLanguage.handler_metadata) ->
  Simplify.decl.Flambda.Expr.t -> FlambdaTermLanguage.expr -> Prop.

Definition asks_up_type : Type :=
  ocaml_state -> Simplify.decl.Upwards_acc.t ->
  FlambdaTypingEnv.Typing_env.t -> Simplify.decl.Simplified_expr.t ->
  FlambdaTermLanguage.expr -> Prop.

(* [uses] are readings of the uses that [dacc] records for [k], at the
   readings of [s] ([uses_read_wide], SimplifyApplyClausesSpec.v): each by
   [use_reads] or as the use of a call ([use_reads_declared]). *)
Definition the_uses_of (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings) (s : ocaml_state) (dacc : DA.t)
    (k : Simplify.decl.Continuation.t) (uses : uses_type) : Prop :=
  SimplifyApplyClausesSpec.uses_read_wide (Rs s) (Xs s) dacc k uses.

(* Provisional: [the_kept] relates any two accumulators. *)
Definition the_kept (s : ocaml_state) (dacc : DA.t) (s1 : ocaml_state)
    (dacc1 : DA.t) : Prop :=
  True.

(* At the readings of [s], the text of the upwards accumulator [uacc] has
   no lifted constant and the unboxing rewrites no [Let]: [acc_text_ok]
   (SimplifyLetRebuildSpec.v) at [Xs s]. *)
Definition the_acc_ok (Xs : ocaml_state -> expr_readings) (s : ocaml_state)
    (uacc : Simplify.decl.Upwards_acc.t) : Prop :=
  (* CR-someday mshinwell: The way up asks this of its input accumulator
     ([up_pre], SimplifyExprInductionSpec.v), so it leaves out runs whose
     accumulator has a lifted constant or a rewrite of a [Let] by the
     unboxing. *)
  Simplify.env.Upwards_acc.lifted_constants (ua_text (Xs s) uacc)
  = Simplify.decl.Lifted_constant_state.empty
  /\ Simplify.decl.Flow_types.Mutable_unboxing_result.let_rewrites
       (Simplify.decl.Flow_types.Flow_result.mutable_unboxing_result
          (Simplify.env.Upwards_acc.flow_result (ua_text (Xs s) uacc)))
     = Simplify.decl.Named_rewrite_id.Map.empty.

(* [binds_list e l]: [l] is the singleton of the variable of a [Let], the
   parameters of a handler or the variables of a set of closures, in [e] or
   in a body or handler inside it; at a [Let_static] only the body counts. *)
Inductive binds_list : FlambdaTermLanguage.expr -> list FlambdaIdentifiers.variable ->
    Prop :=
| Binds_let x kind d b : binds_list (FlambdaTermLanguage.Let x kind d b) [x]
| Binds_let_body x kind d b l :
    binds_list b l -> binds_list (FlambdaTermLanguage.Let x kind d b) l
| Binds_handler_params k params md h b :
    binds_list
      (FlambdaTermLanguage.Let_cont_non_recursive k
         (FlambdaTermLanguage.Handler params md h) b)
      params
| Binds_handler k params md h b l :
    binds_list h l ->
    binds_list
      (FlambdaTermLanguage.Let_cont_non_recursive k
         (FlambdaTermLanguage.Handler params md h) b)
      l
| Binds_let_cont_body k hd b l :
    binds_list b l ->
    binds_list (FlambdaTermLanguage.Let_cont_non_recursive k hd b) l
| Binds_recursive_params hs b k params md h :
    In (k, FlambdaTermLanguage.Handler params md h) hs ->
    binds_list (FlambdaTermLanguage.Let_cont_recursive hs b) params
| Binds_recursive_handler hs b k params md h l :
    In (k, FlambdaTermLanguage.Handler params md h) hs -> binds_list h l ->
    binds_list (FlambdaTermLanguage.Let_cont_recursive hs b) l
| Binds_recursive_body hs b l :
    binds_list b l -> binds_list (FlambdaTermLanguage.Let_cont_recursive hs b) l
| Binds_closures vars fds vss b :
    binds_list (FlambdaTermLanguage.Let_set_of_closures vars fds vss b) vars
| Binds_closures_body vars fds vss b l :
    binds_list b l ->
    binds_list (FlambdaTermLanguage.Let_set_of_closures vars fds vss b) l
| Binds_static_body bs b l :
    binds_list b l -> binds_list (FlambdaTermLanguage.Let_static bs b) l.

(* [binds_cont e k]: a [Let_cont] in [e] binds [k], at the top of [e] or
   in a body or handler that [binds_list] goes through. *)
Inductive binds_cont : FlambdaTermLanguage.expr -> FlambdaIdentifiers.continuation ->
    Prop :=
| Binds_cont_let_body x kind d b k :
    binds_cont b k -> binds_cont (FlambdaTermLanguage.Let x kind d b) k
| Binds_cont_non_recursive k hd b :
    binds_cont (FlambdaTermLanguage.Let_cont_non_recursive k hd b) k
| Binds_cont_handler k params md h b k' :
    binds_cont h k' ->
    binds_cont
      (FlambdaTermLanguage.Let_cont_non_recursive k
         (FlambdaTermLanguage.Handler params md h) b)
      k'
| Binds_cont_let_cont_body k hd b k' :
    binds_cont b k' ->
    binds_cont (FlambdaTermLanguage.Let_cont_non_recursive k hd b) k'
| Binds_cont_recursive hs b k h :
    In (k, h) hs -> binds_cont (FlambdaTermLanguage.Let_cont_recursive hs b) k
| Binds_cont_recursive_handler hs b k params md h k' :
    In (k, FlambdaTermLanguage.Handler params md h) hs -> binds_cont h k' ->
    binds_cont (FlambdaTermLanguage.Let_cont_recursive hs b) k'
| Binds_cont_recursive_body hs b k' :
    binds_cont b k' -> binds_cont (FlambdaTermLanguage.Let_cont_recursive hs b) k'
| Binds_cont_closures_body vars fds vss b k' :
    binds_cont b k' ->
    binds_cont (FlambdaTermLanguage.Let_set_of_closures vars fds vss b) k'
| Binds_cont_static_body bs b k' :
    binds_cont b k' -> binds_cont (FlambdaTermLanguage.Let_static bs b) k'.

(* What the rules of the model ask of the answers [after] around [e_m], the
   ways in which the rebuilt term may end after an exit. Where [after]
   permits failure at an exit, it permits every ending there. Binding a list
   of variables that [e_m] binds does not change what it permits. Where it
   permits, at an exit by another continuation, to leave by one that [e_m]
   binds, it permits every ending there. *)
Definition the_answers_ok (e_m : FlambdaTermLanguage.expr)
    (after : FlambdaModelExitsSpec.answers) : Prop :=
  FlambdaModelExitsSpec.answers_fail_any after
  /\ (forall l : list FlambdaIdentifiers.variable,
        binds_list e_m l -> FlambdaModelExitsSpec.answers_stable l after)
  /\ (forall k : FlambdaIdentifiers.continuation,
        binds_cont e_m k -> FlambdaModelExitsSpec.answers_avoid k after).

(* Eight laws of the readings, each saying that a reading is the same at
   any two states. They are not premises of the induction: a case that
   needs one assumes it. The last four concern a variable, its kind, and the
   variable and name mode of a bound variable. The compiler looks up the
   kind of a variable in its table of variables (identifiers/int_ids.ml,
   line 486), where a variable is created (lines 492 to 506). *)

(* It holds of the compiler: the reading of an accumulator uses no table. *)
Definition ua_text_stable (Xs : ocaml_state -> expr_readings) : Prop :=
  forall (s s' : ocaml_state) (uacc : Simplify.decl.Upwards_acc.t),
    ua_text (Xs s) uacc = ua_text (Xs s') uacc.

(* It holds of the compiler if variables and simples are given readings by
   their ids; for readings through the tables, only a weaker form holds. *)
Definition rebuilt_of_stable (Xs : ocaml_state -> expr_readings) : Prop :=
  forall (s s' : ocaml_state) (re : Simplify.decl.Rebuilt_expr.t),
    rebuilt_of (Xs s) re = rebuilt_of (Xs s') re.

(* It holds of the compiler if variables are given readings by their ids;
   for readings through the table of variables, only a weaker form holds. *)
Definition names_of_stable (Us : ocaml_state -> up_readings) : Prop :=
  forall (s s' : ocaml_state) (no : Simplify.decl.Name_occurrences.t),
    names_of (Us s) no = names_of (Us s') no.

(* It holds of the compiler: whether terms are rebuilt is a boolean. *)
Definition art_rebuilds_stable (Is : ocaml_state -> inline_readings)
    : Prop :=
  forall (s s' : ocaml_state) (a : Simplify.decl.Are_rebuilding_terms.t),
    art_rebuilds (Is s) a <-> art_rebuilds (Is s') a.

Definition var_of_stable (Is : ocaml_state -> inline_readings) : Prop :=
  forall (s s' : ocaml_state) (v : Simplify.decl.Variable_.t),
    var_of (Is s) v = var_of (Is s') v.

Definition var_kind_stable (Is : ocaml_state -> inline_readings) : Prop :=
  forall (s s' : ocaml_state) (v : Simplify.decl.Variable_.t),
    var_kind (Is s) v = var_kind (Is s') v.

Definition bv_var_stable (Is : ocaml_state -> inline_readings) : Prop :=
  forall (s s' : ocaml_state) (bv : Simplify.decl.Bound_var.t),
    bv_var (Is s) bv = bv_var (Is s') bv.

Definition bv_mode_stable (Is : ocaml_state -> inline_readings) : Prop :=
  forall (s s' : ocaml_state) (bv : Simplify.decl.Bound_var.t),
    bv_mode (Is s) bv = bv_mode (Is s') bv.
