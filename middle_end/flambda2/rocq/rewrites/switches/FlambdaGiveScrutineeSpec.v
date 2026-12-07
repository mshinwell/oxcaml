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


(* A normalisation that passes the scrutinee of a [Switch] for its arm number.

   This file is to be reviewed: [give_scrutinees] and what it is made
   of, which are extracted and run by the validation of
   middle_end/flambda2/tests/semantics/, and the two statements. The
   validation applies the pass to each of the two terms that it
   compares, just before FlambdaUnaliasParamsSpec.unalias_params
   (FlambdaValidateSpec.tidied_before, [tidied_after]).

   Simplify can give a continuation a parameter for a primitive that is
   computed on every path to it. Each application passes the canonical
   form of what holds the result on its path, which, on a path through
   an arm of a [Switch] on the result, is the number of the arm
   (simplify/common_subexpression_elimination.ml, [join],
   [cse_with_eligible_lhs], [join_one_cse_equation]). For example, two
   arms of the test of a flag that come to the same continuation can
   give such a parameter 0 and 1, where the term before Simplify passes
   the flag.

   [give_scrutinee x k i] puts [x] for the argument at position [i] of
   an application of [k] where that argument is the naked immediate
   that [x] is known to be there. Started with nothing known of [x], it
   is an equivalence whatever [x], [k] and [i] are
   ([give_scrutinee_equivalent_statement]). The pass [give_scrutinees]
   chooses them at each non-recursive [Let_cont] outside the handlers of
   recursive continuations and the bodies of code, and keeps a rewrite
   only where FlambdaUnaliasParamsSpec.unalias_param would then take
   the parameter away. Its result is equivalent to the
   term under all environments ([give_scrutinees_equivalent_statement]).
   The README.md of middle_end/flambda2/rocq/ explains the terms
   normalisation, equivalent and under all environments.

   The functions here compare names only for equality and make none.
   The proofs are in FlambdaGiveScrutineeProofs.v, which needs no
   review. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaKind FlambdaTermLanguage
  FlambdaContainerTypesSpec FlambdaSemanticsSpec FlambdaUnusedContsSpec
  FlambdaUnaliasParamsSpec FlambdaStatedScopeSpec.
Import ListNotations.

(* ======================================================================== *)
(* What is known of the variable                                            *)
(* ======================================================================== *)

(* The number of the first arm that applies [k]. *)
Definition first_arm_of (k : continuation) (arms : list (Z * apply_cont))
    : option Z :=
  first_answer
    (fun '(d, ac) => if Pos.eqb (ac_continuation ac) k then Some d else None)
    arms.

(* Every arm that applies [k] has the number [c]. *)
Definition only_arm (k : continuation) (c : Z)
    (arms : list (Z * apply_cont)) : bool :=
  forallb
    (fun '(d, ac) => negb (Pos.eqb (ac_continuation ac) k) || Z.eqb d c)
    arms.

(* The number of the arms that apply [k], if they all have one, of the
   [Switch] on [x] that [body] is, or comes to through non-recursive
   [Let_cont]s that neither bind [k] again nor mention it in their
   handlers. *)
Fixpoint arm_fact (x : variable) (k : continuation) (body : expr)
    {struct body} : option Z :=
  match body with
  | Switch (Var y) arms =>
    if Pos.eqb y x
    then
      match first_arm_of k arms with
      | Some c => if only_arm k c arms then Some c else None
      | None => None
      end
    else None
  | Let_cont_non_recursive k' h body =>
    if Pos.eqb k' k || cont_free_in_handler_b k h then None
    else arm_fact x k body
  | _ => None
  end.

(* What is known of [x] in the arm [d] of a [Switch] on [scrutinee]. *)
Definition arm_known (x : variable) (scrutinee : simple) (d : Z)
    (known : option Z) : option Z :=
  match scrutinee with
  | Var y => if Pos.eqb y x then Some d else known
  | _ => known
  end.

(* What is known under a binder of [params], given [known] above it:
   nothing if it binds [x]. *)
Definition known_under (x : variable) (params : list variable)
    (known : option Z) : option Z :=
  if among x params then None else known.

(* ======================================================================== *)
(* The rewrite                                                              *)
(* ======================================================================== *)

(* The arguments with [x] at position [i], if the argument there is the
   naked immediate [c]. *)
Fixpoint give_nth (x : variable) (c : Z) (i : nat) (args : list simple)
    : list simple :=
  match i, args with
  | O, Const (Naked_immediate c') :: rest =>
    if Z.eqb c' c then Var x :: rest else args
  | S i, a :: rest => a :: give_nth x c i rest
  | _, _ => args
  end.

Definition give_in_apply_cont (x : variable) (k : continuation) (i : nat)
    (known : option Z) (ac : apply_cont) : apply_cont :=
  match known with
  | Some c =>
    if Pos.eqb (ac_continuation ac) k
    then
      {| ac_continuation := ac_continuation ac;
         ac_args := give_nth x c i (ac_args ac);
         ac_trap_action := ac_trap_action ac |}
    else ac
  | None => ac
  end.

(* [known] is what is known of [x], found on the way down: the number of
   the arm in an arm of a [Switch] on [x]; in the handler of a
   non-recursive continuation, the number that [arm_fact] gives, if any,
   and otherwise what is known where the handler is defined; nothing
   under a binder of [x]. The bindings of a [Let_static] are kept. *)
Fixpoint give_scrutinee (x : variable) (k : continuation) (i : nat)
    (known : option Z) (e : expr) {struct e} : expr :=
  match e with
  | Let y kind d body =>
    Let y kind d
      (give_scrutinee x k i (if Pos.eqb y x then None else known) body)
  | Let_set_of_closures ys decls slots body =>
    Let_set_of_closures ys decls slots
      (give_scrutinee x k i (known_under x ys known) body)
  | Let_static bindings body =>
    Let_static bindings (give_scrutinee x k i known body)
  | Let_cont_non_recursive k' h body =>
    Let_cont_non_recursive k'
      (give_in_handler x k i
         match arm_fact x k' body with
         | Some c => Some c
         | None => known
         end
         h)
      (give_scrutinee x k i known body)
  | Let_cont_recursive handlers body =>
    Let_cont_recursive
      (map (fun '(k', h) => (k', give_in_handler x k i known h)) handlers)
      (give_scrutinee x k i known body)
  | Apply_cont ac => Apply_cont (give_in_apply_cont x k i known ac)
  | Switch scrutinee arms =>
    Switch scrutinee
      (map
         (fun '(d, ac) =>
            (d, give_in_apply_cont x k i (arm_known x scrutinee d known) ac))
         arms)
  | Apply _ | Invalid => e
  end
with give_in_handler (x : variable) (k : continuation) (i : nat)
    (known : option Z) (h : continuation_handler) {struct h}
    : continuation_handler :=
  match h with
  | Handler params metadata handler =>
    Handler params metadata
      (give_scrutinee x k i (known_under x params known) handler)
  end.

(* Started with nothing known of [x], the rewrite gives a term
   equivalent to its input under all environments, whatever the
   variable, the continuation and the position are. *)
Definition give_scrutinee_equivalent_statement : Prop :=
  ∀ (x : variable) (k : continuation) (i : nat) (e : expr),
    expr_equivalent e (give_scrutinee x k i None e).

(* ======================================================================== *)
(* The pass                                                                 *)
(* ======================================================================== *)

(* What an application of [k] says of the variables to try: the one it
   gives at position [i], or the candidates [current] if it gives a naked
   immediate there. *)
Definition scrutinee_by (k : continuation) (i : nat)
    (current : list variable) (ac : apply_cont)
    : option (list variable) :=
  if Pos.eqb (ac_continuation ac) k
  then
    Some
      match nth_error (ac_args ac) i with
      | Some (Var y) => [y]
      | Some (Const (Naked_immediate _)) => current
      | _ => []
      end
  else None.

(* [current] with the scrutinee of a [Switch] in front, if it is a
   variable. *)
Definition scrutinee_var (current : list variable) (scrutinee : simple)
    : list variable :=
  match scrutinee with
  | Var y => y :: current
  | _ => current
  end.

(* The same for the [Switch] that [e] is, or comes to through
   non-recursive [Let_cont]s. *)
Fixpoint scrutinee_of (current : list variable) (e : expr) {struct e}
    : list variable :=
  match e with
  | Switch scrutinee _ => scrutinee_var current scrutinee
  | Let_cont_non_recursive _ _ body => scrutinee_of current body
  | _ => current
  end.

(* What the first application of [k] in [e] says ([scrutinee_by]). The
   candidates are the scrutinees of the [Switch]es around it, the nearest
   first, and in the handler of a non-recursive continuation that of the
   [Switch] that the body of its [Let_cont] comes to. All are kept, as
   the number may be that of an arm of an outer [Switch]. *)
Fixpoint first_scrutinee (k : continuation) (i : nat)
    (current : list variable) (e : expr) {struct e}
    : option (list variable) :=
  match e with
  | Let _ _ _ body | Let_set_of_closures _ _ _ body =>
    first_scrutinee k i current body
  | Let_static _ body => first_scrutinee k i current body
  | Let_cont_non_recursive _ h body =>
    match handler_first_scrutinee k i (scrutinee_of current body) h with
    | Some r => Some r
    | None => first_scrutinee k i current body
    end
  | Let_cont_recursive handlers body =>
    match
      first_answer (fun '(_, h) => handler_first_scrutinee k i current h)
        handlers
    with
    | Some r => Some r
    | None => first_scrutinee k i current body
    end
  | Apply_cont ac => scrutinee_by k i current ac
  | Switch scrutinee arms =>
    first_answer
      (fun '(_, ac) => scrutinee_by k i (scrutinee_var current scrutinee) ac)
      arms
  | Apply _ | Invalid => None
  end
with handler_first_scrutinee (k : continuation) (i : nat)
    (current : list variable) (h : continuation_handler) {struct h}
    : option (list variable) :=
  match h with
  | Handler _ _ handler => first_scrutinee k i current handler
  end.

(* [body] with the first variable of [xs] given at position [i] for
   which FlambdaUnaliasParamsSpec.unalias_param, given [S], [k] and its
   handler [h], would then take the parameter away; [body] if none. *)
Fixpoint give_first (S : stated_in_scope) (xs : list variable) (i : nat)
    (k : continuation) (h : continuation_handler) (body : expr) : expr :=
  match xs with
  | [] => body
  | x :: xs =>
    let body' := give_scrutinee x k i None body in
    match unalias_param S i k h body' with
    | Some _ => body'
    | None => give_first S xs i k h body
    end
  end.

(* The same for the variables that the first application of [k] in
   the body says to try. *)
Definition give_at (S : stated_in_scope) (i : nat) (k : continuation)
    (h : continuation_handler) (body : expr) : expr :=
  match first_scrutinee k i [] body with
  | Some xs => give_first S xs i k h body
  | None => body
  end.

(* The same for every position below [i], the last first. *)
Fixpoint give_from (S : stated_in_scope) (i : nat) (k : continuation)
    (h : continuation_handler) (body : expr) : expr :=
  match i with
  | O => body
  | Datatypes.S i => give_from S i k h (give_at S i k h body)
  end.

(* The pass applies [give_from] at each non-recursive [Let_cont] outside
   the handlers of recursive continuations and the bodies of code, after
   going into its handler and body. [S] is what is known of the
   variables bound around the [Let_cont]. *)
Fixpoint give_scrutinees_under (S : stated_in_scope) (e : expr) {struct e}
    : expr :=
  match e with
  | Let x kind d body =>
    Let x kind d
      (give_scrutinees_under ((x, stated_of_named S d) :: S) body)
  | Let_set_of_closures xs decls slots body =>
    Let_set_of_closures xs decls slots
      (give_scrutinees_under (params_stated xs [] S) body)
  | Let_static bindings body =>
    Let_static bindings (give_scrutinees_under S body)
  | Let_cont_non_recursive k (Handler params metadata handler) body =>
    let h :=
      Handler params metadata
        (give_scrutinees_under
           (params_stated params (hm_params_subkinds metadata) S) handler)
    in
    Let_cont_non_recursive k h
      (give_from S (length params) k h (give_scrutinees_under S body))
  | Let_cont_recursive handlers body =>
    Let_cont_recursive handlers (give_scrutinees_under S body)
  | Apply _ | Apply_cont _ | Switch _ _ | Invalid => e
  end.

(* The pass from nothing known. *)
Definition give_scrutinees (e : expr) : expr := give_scrutinees_under [] e.

(* The pass gives a term equivalent to its input under all
   environments. *)
Definition give_scrutinees_equivalent_statement : Prop :=
  ∀ e : expr, expr_equivalent e (give_scrutinees e).
