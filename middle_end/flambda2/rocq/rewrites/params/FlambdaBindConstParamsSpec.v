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

(* A parameter of a continuation given one constant or symbol is bound to it.
   The pass is a normalisation and an equivalence.

   This file is to be reviewed: [bind_const_params] and what it is made
   of, and the statement. The pass is written for the validation of
   middle_end/flambda2/tests/semantics/, which may apply it to either
   of the terms that it compares.

   The pass is FlambdaUnaliasParamsSpec.unalias_params for a symbol or a
   constant where that pass takes a variable. Simplify also removes such
   a parameter and binds it at the start of the handler
   ([dominator_analysis] and [find_dom] in simplify/flow/dominator_graph.ml,
   [minimize_extra_args_for_one_continuation] in
   simplify/flow/control_flow_graph.ml, and [lets_to_introduce] in
   simplify/simplify_let_cont_expr.ml).

   At a non-recursive [Let_cont] of [k], [bind_const_param] can remove a
   parameter of the handler and the matching argument of each
   application of [k], when the applications all give the same symbol or
   constant; a [Let] at the start of the handler then binds the
   parameter to that symbol or constant, at the parameter's kind. The
   machine tests the kind at the [Let] as it does at an application, but
   tests the subkind at an application only (decision D25), so the pass
   checks the subkind itself. The pass asks nothing of the variables
   bound between the [Let_cont] and an application: [eval_simple] reads
   no environment for a symbol or a constant.

   The statement says that the result is equivalent to the term, under
   all environments; FlambdaValidatorEquivarianceSpec.v and
   FlambdaStaticsScopeSpec.v state that the pass commutes with every
   renaming and keeps scope. The README.md of middle_end/flambda2/rocq/
   explains these terms. The proofs are in FlambdaBindConstParamsProofs.v,
   which needs no review. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaKind FlambdaTermLanguage
  FlambdaContainerTypesSpec FlambdaSemanticsSpec FlambdaUnaliasParamsSpec
  FlambdaStatedScopeSpec.
Import ListNotations.

Definition same_simple (s s' : simple) : bool :=
  if simple_eq_dec s s' then true else false.

(* A constant or a symbol. *)
Definition is_plain (s : simple) : bool :=
  match s with
  | Var _ => false
  | Symbol _ | Const _ => true
  end.

(* The trap action of [ac], if any, does not name [k], and if [ac]
   applies [k], its argument at position [i] is [s]. *)
Definition apply_cont_gives (k : continuation) (i : nat) (s : simple)
    (ac : apply_cont) : bool :=
  match ac_trap_action ac with
  | Some action => negb (Pos.eqb (trap_action_handler action) k)
  | None => true
  end
  && (if Pos.eqb (ac_continuation ac) k
      then
        match nth_error (ac_args ac) i with
        | Some s' => same_simple s' s
        | None => false
        end
      else true).

(* Every mention of [k] in [e], outside the bodies of code, is an
   application of [k] that gives [s] at position [i]: no call returns or
   raises to [k], no trap action names it, and no [Let_cont] binds it. *)
Fixpoint all_give (k : continuation) (i : nat) (s : simple) (e : expr)
    {struct e} : bool :=
  match e with
  | Let _ _ _ body | Let_set_of_closures _ _ _ body => all_give k i s body
  | Let_static _ body => all_give k i s body
  | Let_cont_non_recursive k' h body =>
    negb (Pos.eqb k' k) && handler_all_give k i s h && all_give k i s body
  | Let_cont_recursive handlers body =>
    forallb
      (fun '(k', h) => negb (Pos.eqb k' k) && handler_all_give k i s h)
      handlers
    && all_give k i s body
  | Apply ap =>
    negb (Pos.eqb (ap_continuation ap) k)
    && negb (Pos.eqb (ap_exn_continuation ap) k)
  | Apply_cont ac => apply_cont_gives k i s ac
  | Switch _ arms => forallb (fun '(_, ac) => apply_cont_gives k i s ac) arms
  | Invalid => true
  end
with handler_all_give (k : continuation) (i : nat) (s : simple)
    (h : continuation_handler) {struct h} : bool :=
  match h with
  | Handler _ _ handler => all_give k i s handler
  end.

(* If [ac] applies [k] with argument [s] at position [i], return
   [Some (Some s)]. If it applies [k] but lacks that argument, return
   [Some None]. Otherwise return [None]. *)
Definition given_by (k : continuation) (i : nat) (ac : apply_cont)
    : option (option simple) :=
  if Pos.eqb (ac_continuation ac) k
  then Some (nth_error (ac_args ac) i)
  else None.

(* What the first application of [k] in [e] gives at position [i], or
   [None] if [e] does not apply [k]. *)
Fixpoint first_given (k : continuation) (i : nat) (e : expr) {struct e}
    : option (option simple) :=
  match e with
  | Let _ _ _ body | Let_set_of_closures _ _ _ body => first_given k i body
  | Let_static _ body => first_given k i body
  | Let_cont_non_recursive _ h body =>
    match handler_first_given k i h with
    | Some r => Some r
    | None => first_given k i body
    end
  | Let_cont_recursive handlers body =>
    match first_answer (fun '(_, h) => handler_first_given k i h) handlers with
    | Some r => Some r
    | None => first_given k i body
    end
  | Apply_cont ac => given_by k i ac
  | Switch _ arms => first_answer (fun '(_, ac) => given_by k i ac) arms
  | Apply _ | Invalid => None
  end
with handler_first_given (k : continuation) (i : nat)
    (h : continuation_handler) {struct h} : option (option simple) :=
  match h with
  | Handler _ _ handler => first_given k i handler
  end.

(* Removes parameter [i] of [h] if [h] is not an exception handler, has a
   kind for it and has it once, and [first_given] is a symbol or constant
   that [all_give] and [is_stated_at] accept. *)
Definition bind_const_param (i : nat) (k : continuation)
    (h : continuation_handler) (body : expr)
    : option (continuation_handler * expr) :=
  match h with
  | Handler params metadata handler =>
    match nth_error params i, nth_error (hm_params_kinds metadata) i with
    | Some p, Some kind =>
      match first_given k i body with
      | Some (Some s) =>
        if is_plain s
           && negb (hm_is_exn_handler metadata)
           && all_give k i s body
           && negb (among p (drop_nth i params))
           && is_stated_at [] (hm_params_subkinds metadata) i s
        then
          Some
            (Handler (drop_nth i params)
               {| hm_params_kinds := drop_nth i (hm_params_kinds metadata);
                  hm_params_subkinds :=
                    drop_nth i (hm_params_subkinds metadata);
                  hm_is_exn_handler := false |}
               (Let p kind (Simple s) handler),
             drop_arg k i body)
        else None
      | _ => None
      end
    | _, _ => None
    end
  end.

(* Tries [bind_const_param] at each position below [i], from the last to
   the first. *)
Fixpoint bind_const_from (i : nat) (k : continuation)
    (h : continuation_handler) (body : expr)
    : continuation_handler * expr :=
  match i with
  | O => (h, body)
  | S i =>
    match bind_const_param i k h body with
    | Some (h', body') => bind_const_from i k h' body'
    | None => bind_const_from i k h body
    end
  end.

(* Applies [bind_const_from] at every non-recursive [Let_cont] of the
   term, the innermost first, but not at those in recursive handlers or in
   code, where [rewrite_code] and [rewrite_rec_handlers] can take the pass. *)
Fixpoint bind_const_params (e : expr) {struct e} : expr :=
  match e with
  | Let x kind d body => Let x kind d (bind_const_params body)
  | Let_set_of_closures xs decls slots body =>
    Let_set_of_closures xs decls slots (bind_const_params body)
  | Let_static bindings body => Let_static bindings (bind_const_params body)
  | Let_cont_non_recursive k (Handler params metadata handler) body =>
    let h := Handler params metadata (bind_const_params handler) in
    let body := bind_const_params body in
    let '(h, body) := bind_const_from (length params) k h body in
    Let_cont_non_recursive k h body
  | Let_cont_recursive handlers body =>
    Let_cont_recursive handlers (bind_const_params body)
  | Apply _ | Apply_cont _ | Switch _ _ | Invalid => e
  end.

(* The result is equivalent to the term, under all environments. *)
Definition bind_const_params_equivalent_statement : Prop :=
  ∀ e : expr, expr_equivalent e (bind_const_params e).
