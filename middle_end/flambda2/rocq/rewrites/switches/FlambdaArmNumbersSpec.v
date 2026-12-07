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



(* An equivalence: a variable is made the number that a [Switch] decided.

   This file is to be reviewed: [numbers_in_arms] and what it is made
   of, which are extracted and run by the validation of
   middle_end/flambda2/tests/semantics/, and the two statements. The
   validation applies the pass to both terms that it compares, in each
   round of their tidying, just after the unaliasing of parameters
   (FlambdaValidateSpec.tidied_before, [tidied_after]).

   Simplify simplifies each arm of a [Switch] knowing the scrutinee to be
   the number of the arm (simplify/simplify_switch_expr.ml:
   [simplify_switch], [simplify_arm]). Here [x] is known to be a number in
   an arm of a [Switch] on [x] ([arm_known]), and in the handler of a
   non-recursive continuation that [arm_fact] finds only arms of one
   number apply. Handlers defined where [x] is known inherit it; a [Let]
   of [x] or a parameter [x] forgets it ([known_under],
   FlambdaGiveScrutineeSpec.v). There [number_in_arms x] puts the naked
   number for [x] in arguments of an [Apply_cont], defining expressions,
   arguments of primitives and scrutinees of a [Switch]. If [x] is bound
   to the untagging of a variable and neither has been bound again, the
   same uses of that variable, other than arguments of an [Apply_cont],
   get the tagged number. Calls, sets of closures, projections and static
   bindings, code included, keep the variable.

   [numbers_in_arms] applies the rewrite, with nothing known at first,
   for each variable that is the scrutinee of a [Switch] of the term,
   outside code. In the validation it undoes nothing of
   FlambdaGiveScrutineeSpec.give_scrutinees: before it runs,
   [unalias_params] removes the arguments that [give_scrutinees] makes the
   variable. The functions compare names by equality only and make none.
   README.md of middle_end/flambda2/rocq/ explains the terms
   normalisation and equivalent. FlambdaArmNumbersProofs.v, which needs no
   review, has the proofs. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaKind FlambdaTermLanguage
  FlambdaContainerTypesSpec FlambdaSemanticsSpec FlambdaUnaliasParamsSpec
  FlambdaUntagParamsSpec FlambdaGiveScrutineeSpec.
Import ListNotations.

(* ======================================================================== *)
(* The rewrite                                                              *)
(* ======================================================================== *)

(* [s] with the naked immediate [c] for the variable [x]. *)
Definition number_simple (x : variable) (c : Z) (s : simple) : simple :=
  match s with
  | Var y => if Pos.eqb y x then Const (Naked_immediate c) else s
  | _ => s
  end.

Definition number_in_apply_cont (x : variable) (known : option Z)
    (ac : apply_cont) : apply_cont :=
  match known with
  | Some c =>
    {| ac_continuation := ac_continuation ac;
       ac_args := map (number_simple x c) (ac_args ac);
       ac_trap_action := ac_trap_action ac |}
  | None => ac
  end.

(* The variable that [x] is the untagging of, under a [Let] of [y] to
   [d]. A [Let] of [x] gives the variable that [d] untags, if that is
   not [x]; a [Let] of the variable known before gives none. *)
Definition source_under_let (x y : variable) (d : named)
    (source : option variable) : option variable :=
  if Pos.eqb y x
  then
    match untag_of d with
    | Some t => if Pos.eqb t x then None else Some t
    | None => None
    end
  else
    match source with
    | Some t => if Pos.eqb y t then None else source
    | None => None
    end.

(* The same under binders of the variables [params]: none if [x] or
   the variable known before is among them. *)
Definition source_under (x : variable) (params : list variable)
    (source : option variable) : option variable :=
  if among x params then None
  else
    match source with
    | Some t => if among t params then None else source
    | None => None
    end.

(* [s] with the naked immediate [c] for [x], and the tagged immediate
   [c] for the variable that [x] is the untagging of. *)
Definition number_read (x : variable) (source : option variable) (c : Z)
    (s : simple) : simple :=
  match s with
  | Var y =>
    if Pos.eqb y x then Const (Naked_immediate c)
    else
      match source with
      | Some t => if Pos.eqb y t then Const (Tagged_immediate c) else s
      | None => s
      end
  | _ => s
  end.

Definition number_in_named (x : variable) (source : option variable)
    (known : option Z) (d : named) : named :=
  match known, d with
  | Some c, Simple s => Simple (number_read x source c s)
  | Some c, Prim p args => Prim p (map (number_read x source c) args)
  | _, _ => d
  end.

Definition number_in_scrutinee (x : variable) (source : option variable)
    (known : option Z) (scrutinee : simple) : simple :=
  match known with
  | Some c => number_read x source c scrutinee
  | None => scrutinee
  end.

Fixpoint number_in_region (x : variable) (source : option variable)
    (known : option Z) (e : expr) {struct e} : expr :=
  match e with
  | Let y kind d body =>
    Let y kind (number_in_named x source known d)
      (number_in_region x (source_under_let x y d source)
         (if Pos.eqb y x then None else known) body)
  | Let_set_of_closures ys decls slots body =>
    Let_set_of_closures ys decls slots
      (number_in_region x (source_under x ys source) (known_under x ys known)
         body)
  | Let_static bindings body =>
    Let_static bindings (number_in_region x source known body)
  | Let_cont_non_recursive k h body =>
    Let_cont_non_recursive k
      (number_in_handler x source
         match arm_fact x k body with
         | Some c => Some c
         | None => known
         end
         h)
      (number_in_region x source known body)
  | Let_cont_recursive handlers body =>
    Let_cont_recursive
      (map (fun '(k, h) => (k, number_in_handler x source known h)) handlers)
      (number_in_region x source known body)
  | Apply_cont ac => Apply_cont (number_in_apply_cont x known ac)
  | Switch scrutinee arms =>
    Switch (number_in_scrutinee x source known scrutinee)
      (map
         (fun '(d, ac) =>
            (d, number_in_apply_cont x (arm_known x scrutinee d known) ac))
         arms)
  | Apply _ | Invalid => e
  end
with number_in_handler (x : variable) (source : option variable)
    (known : option Z) (h : continuation_handler) {struct h}
    : continuation_handler :=
  match h with
  | Handler params metadata handler =>
    Handler params metadata
      (number_in_region x (source_under x params source)
         (known_under x params known) handler)
  end.

(* The rewrite of a whole term, where no [Let] of [x] is in scope. *)
Definition number_in_arms (x : variable) (known : option Z) (e : expr)
    : expr :=
  number_in_region x None known e.

(* With nothing known at first, the rewrite is an equivalence under all
   environments, for every [x]. *)
Definition number_in_arms_equivalent_statement : Prop :=
  ∀ (x : variable) (e : expr), expr_equivalent e (number_in_arms x None e).

(* ======================================================================== *)
(* The pass                                                                 *)
(* ======================================================================== *)

(* The variables that are the scrutinee of a [Switch] of a term,
   outside code. *)
Fixpoint scrutinees (e : expr) {struct e} : list variable :=
  match e with
  | Let _ _ _ body | Let_set_of_closures _ _ _ body => scrutinees body
  | Let_static _ body => scrutinees body
  | Let_cont_non_recursive _ h body =>
    handler_scrutinees h ++ scrutinees body
  | Let_cont_recursive handlers body =>
    flat_map (fun '(_, h) => handler_scrutinees h) handlers
    ++ scrutinees body
  | Switch (Var x) _ => [x]
  | Switch _ _ | Apply _ | Apply_cont _ | Invalid => []
  end
with handler_scrutinees (h : continuation_handler) {struct h}
    : list variable :=
  match h with
  | Handler _ _ handler => scrutinees handler
  end.

(* The pass: the rewrite for each variable of [scrutinees e], in turn. *)
Definition numbers_in_arms (e : expr) : expr :=
  fold_left (fun e x => number_in_arms x None e) e (scrutinees e).

Definition numbers_in_arms_equivalent_statement : Prop :=
  ∀ e : expr, expr_equivalent e (numbers_in_arms e).
