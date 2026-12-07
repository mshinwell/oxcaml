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

(* Removing a continuation parameter that every application gives one variable.

   This file is to be reviewed: [unalias_params] and what it is made
   of, which are extracted and run by the validation of
   middle_end/flambda2/tests/semantics/, and the statement. The
   validation applies the pass to each of the two terms that it
   compares, once it has placed their continuations
   (FlambdaValidateSpec.tidied_before, [tidied_after]). The proofs are
   in FlambdaUnaliasParamsProofs.v, which needs no review.

   The README.md of middle_end/flambda2/rocq/ explains the terms used here.

   Simplify gives a continuation a parameter for a primitive computed
   on every path to it, when no one variable in scope at the [Let_cont]
   holds the result, and the handler may use the parameter for the
   primitive (simplify/common_subexpression_elimination.ml, [join]),
   where the term before computes the primitive again. Simplify
   also removes a parameter that every path gives one variable in scope
   (simplify/flow/control_flow_graph.ml,
   [minimize_extra_args_for_one_continuation]); the pass takes such a
   parameter where the rounds of the term before leave it.

   At a non-recursive [Let_cont] of [k], the pass takes the parameter
   away from the handler and its argument away from the applications
   of [k] ([drop_arg]), and begins the handler with a [Let] of the
   parameter to the variable, at the kind of the parameter. The machine
   tests the subkind of a parameter where a handler is applied, and a
   [Let] does not (decision D25), so where the handler states a subkind
   the pass asks that the variable is known to be of it. The result is
   equivalent to the term under all environments, and the pass may be
   applied to either term. FlambdaParamAliasesSpec.bind_aliased_params
   and FlambdaDeadParamsSpec.drop_dead_params are stated as refinements,
   so the validation applies them to the term before only. The pass
   commutes with renaming and keeps scope
   (FlambdaValidatorEquivarianceSpec.v, FlambdaStaticsScopeSpec.v). *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaKind FlambdaTermLanguage
  FlambdaContainerTypesSpec FlambdaSemanticsSpec FlambdaStatedScopeSpec.
Import ListNotations.

(* A list without its element at a position. *)
Definition drop_nth {A : Type} (i : nat) (l : list A) : list A :=
  firstn i l ++ skipn (S i) l.

(* Whether every value of the kind passes the test of the subkind that a
   handler gives its parameter at a position; true where the list is too
   short to have an entry there. *)
Definition says_nothing_at (sks : list param_subkind) (i : nat) : bool :=
  match nth_error sks i with
  | Some ps => says_nothing (fst ps) (snd ps)
  | None => true
  end.

(* The first answer that a function gives of an element of a list. *)
Fixpoint first_answer {A B : Type} (f : A -> option B) (l : list A)
    : option B :=
  match l with
  | [] => None
  | a :: l =>
    match f a with
    | Some b => Some b
    | None => first_answer f l
    end
  end.

(* No trap action of [ac] names [k], and if [ac] applies [k], it gives
   position [i] the variable [x] and [ok] holds: no binder between the
   [Let_cont] of [k] and [ac] binds [x]. *)
Definition apply_cont_gives_var (k : continuation) (i : nat) (x : variable)
    (ok : bool) (ac : apply_cont) : bool :=
  match ac_trap_action ac with
  | Some action => negb (Pos.eqb (trap_action_handler action) k)
  | None => true
  end
  && (if Pos.eqb (ac_continuation ac) k
      then
        match nth_error (ac_args ac) i with
        | Some (Var y) => ok && Pos.eqb x y
        | _ => false
        end
      else true).

(* Every mention of [k] in a term is such an application, and nothing
   binds [k] again. The bodies of code are not looked into: code runs
   with its own continuations. *)
Fixpoint all_give_var (k : continuation) (i : nat) (x : variable)
    (ok : bool) (e : expr) {struct e} : bool :=
  match e with
  | Let y _ _ body => all_give_var k i x (ok && negb (Pos.eqb x y)) body
  | Let_set_of_closures ys _ _ body =>
    all_give_var k i x (ok && negb (among x ys)) body
  | Let_static _ body => all_give_var k i x ok body
  | Let_cont_non_recursive k' h body =>
    negb (Pos.eqb k' k)
    && handler_all_give_var k i x ok h
    && all_give_var k i x ok body
  | Let_cont_recursive handlers body =>
    forallb
      (fun '(k', h) =>
         negb (Pos.eqb k' k) && handler_all_give_var k i x ok h)
      handlers
    && all_give_var k i x ok body
  | Apply ap =>
    negb (Pos.eqb (ap_continuation ap) k)
    && negb (Pos.eqb (ap_exn_continuation ap) k)
  | Apply_cont ac => apply_cont_gives_var k i x ok ac
  | Switch _ arms =>
    forallb (fun '(_, ac) => apply_cont_gives_var k i x ok ac) arms
  | Invalid => true
  end
with handler_all_give_var (k : continuation) (i : nat) (x : variable)
    (ok : bool) (h : continuation_handler) {struct h} : bool :=
  match h with
  | Handler params _ handler =>
    all_give_var k i x (ok && negb (among x params)) handler
  end.

(* [None] if [ac] does not apply [k]; otherwise the variable that it
   gives at position [i], or [Some None] where that argument is missing
   or not a variable. [first_given_var] looks at the first application. *)
Definition given_var_by (k : continuation) (i : nat) (ac : apply_cont)
    : option (option variable) :=
  if Pos.eqb (ac_continuation ac) k
  then
    Some
      match nth_error (ac_args ac) i with
      | Some (Var y) => Some y
      | _ => None
      end
  else None.

Fixpoint first_given_var (k : continuation) (i : nat) (e : expr) {struct e}
    : option (option variable) :=
  match e with
  | Let _ _ _ body | Let_set_of_closures _ _ _ body => first_given_var k i body
  | Let_static _ body => first_given_var k i body
  | Let_cont_non_recursive _ h body =>
    match handler_first_given_var k i h with
    | Some r => Some r
    | None => first_given_var k i body
    end
  | Let_cont_recursive handlers body =>
    match
      first_answer (fun '(_, h) => handler_first_given_var k i h) handlers
    with
    | Some r => Some r
    | None => first_given_var k i body
    end
  | Apply_cont ac => given_var_by k i ac
  | Switch _ arms => first_answer (fun '(_, ac) => given_var_by k i ac) arms
  | Apply _ | Invalid => None
  end
with handler_first_given_var (k : continuation) (i : nat)
    (h : continuation_handler) {struct h} : option (option variable) :=
  match h with
  | Handler _ _ handler => first_given_var k i handler
  end.

(* Every application of [k] without its argument at position [i]. *)
Definition drop_arg_of (k : continuation) (i : nat) (ac : apply_cont)
    : apply_cont :=
  if Pos.eqb (ac_continuation ac) k
  then
    {| ac_continuation := ac_continuation ac;
       ac_args := drop_nth i (ac_args ac);
       ac_trap_action := ac_trap_action ac |}
  else ac.

Fixpoint drop_arg (k : continuation) (i : nat) (e : expr) {struct e}
    : expr :=
  match e with
  | Let x kind d body => Let x kind d (drop_arg k i body)
  | Let_set_of_closures xs decls slots body =>
    Let_set_of_closures xs decls slots (drop_arg k i body)
  | Let_static bindings body => Let_static bindings (drop_arg k i body)
  | Let_cont_non_recursive k' h body =>
    Let_cont_non_recursive k' (drop_arg_in_handler k i h)
      (drop_arg k i body)
  | Let_cont_recursive handlers body =>
    Let_cont_recursive
      (map (fun '(k', h) => (k', drop_arg_in_handler k i h)) handlers)
      (drop_arg k i body)
  | Apply_cont ac => Apply_cont (drop_arg_of k i ac)
  | Switch scrutinee arms =>
    Switch scrutinee (map (fun '(n, ac) => (n, drop_arg_of k i ac)) arms)
  | Apply _ | Invalid => e
  end
with drop_arg_in_handler (k : continuation) (i : nat)
    (h : continuation_handler) {struct h} : continuation_handler :=
  match h with
  | Handler params metadata handler =>
    Handler params metadata (drop_arg k i handler)
  end.

(* Takes away the parameter of [k] at [i] only if [h] is not an exception
   handler, [all_give_var] accepts the variable given to it, and [S], what
   is known in scope, shows it to be of any subkind that [h] states. *)
Definition unalias_param (S : stated_in_scope) (i : nat) (k : continuation)
    (h : continuation_handler) (body : expr)
    : option (continuation_handler * expr) :=
  match h with
  | Handler params metadata handler =>
    match nth_error params i, nth_error (hm_params_kinds metadata) i with
    | Some p, Some kind =>
      match first_given_var k i body with
      | Some (Some x) =>
        if negb (hm_is_exn_handler metadata)
           && all_give_var k i x true body
           && negb (among x params)
           && negb (among p (drop_nth i params))
           && is_stated_at S (hm_params_subkinds metadata) i (Var x)
        then
          Some
            (Handler (drop_nth i params)
               {| hm_params_kinds := drop_nth i (hm_params_kinds metadata);
                  hm_params_subkinds :=
                    drop_nth i (hm_params_subkinds metadata);
                  hm_is_exn_handler := false |}
               (Let p kind (Simple (Var x)) handler),
             drop_arg k i body)
        else None
      | _ => None
      end
    | _, _ => None
    end
  end.

(* The same for every position below [i], the last first. *)
Fixpoint unalias_from (S : stated_in_scope) (i : nat) (k : continuation)
    (h : continuation_handler) (body : expr)
    : continuation_handler * expr :=
  match i with
  | O => (h, body)
  | Datatypes.S i =>
    match unalias_param S i k h body with
    | Some (h', body') => unalias_from S i k h' body'
    | None => unalias_from S i k h body
    end
  end.

(* The pass at one node: the parameters of a non-recursive [Let_cont],
   the last first. Any other term is left as it is. *)
Definition unalias_node (S : stated_in_scope) (e : expr) : expr :=
  match e with
  | Let_cont_non_recursive k (Handler params metadata handler) body =>
    let '(h, body) :=
      unalias_from S (length params) k (Handler params metadata handler)
        body
    in
    Let_cont_non_recursive k h body
  | Let _ _ _ _ | Let_set_of_closures _ _ _ _ | Let_static _ _
  | Let_cont_recursive _ _ | Apply _ | Apply_cont _ | Switch _ _ | Invalid => e
  end.

(* [unalias_node] at every non-recursive [Let_cont] of a term outside
   recursive handlers and code, after its handler and body; [S] is what
   is known of the variables in scope (FlambdaStatedScopeSpec.v). *)
Fixpoint unalias_params_under (S : stated_in_scope) (e : expr) {struct e}
    : expr :=
  unalias_node S
    match e with
    | Let x kind d body =>
      Let x kind d (unalias_params_under ((x, stated_of_named S d) :: S) body)
    | Let_set_of_closures xs decls slots body =>
      Let_set_of_closures xs decls slots
        (unalias_params_under (params_stated xs [] S) body)
    | Let_static bindings body =>
      Let_static bindings (unalias_params_under S body)
    | Let_cont_non_recursive k (Handler params metadata handler) body =>
      Let_cont_non_recursive k
        (Handler params metadata
           (unalias_params_under
              (params_stated params (hm_params_subkinds metadata) S)
              handler))
        (unalias_params_under S body)
    | Let_cont_recursive handlers body =>
      Let_cont_recursive handlers (unalias_params_under S body)
    | Apply _ | Apply_cont _ | Switch _ _ | Invalid => e
    end.

(* The pass: the same with nothing known. It takes no parameter of a
   continuation bound in a recursive handler or in the body of code. *)
Definition unalias_params (e : expr) : expr := unalias_params_under [] e.

(* The result is equivalent to the term, under all environments. *)
Definition unalias_params_equivalent_statement : Prop :=
  ∀ e : expr, expr_equivalent e (unalias_params e).
