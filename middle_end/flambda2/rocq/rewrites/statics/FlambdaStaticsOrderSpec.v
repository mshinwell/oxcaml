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

(* Reordering corresponding groups of static bindings preserves behaviour.

   This file is to be reviewed: [order_statics_as] and what it is made
   of, which are extracted and run by the validation of
   middle_end/flambda2/tests/semantics/, and the statements.

   Simplify builds the group of static bindings of a set of closures again,
   and the code of the functions may come out in another order. Like
   FlambdaCompareSpec.expr_eqb, the validation compares bindings in order.
   When it compares the normalised terms, it uses the normalised term after
   Simplify as the pattern for the term before. The order does not change
   what a group does: binding a name twice is undefined whichever binding
   comes first, and a constant is evaluated under the variables, not under
   what the group has bound so far
   (FlambdaSemanticsLetSpec.eval_static_bindings).

   The normalisation [order_statics_as pattern e] goes through both terms
   together. At corresponding groups it takes the names bound by the
   pattern from last to first, and for each moves the first matching
   binding, if any, to the front of the group in [e]. Where the two terms
   differ in shape, [e] is left as it is. It skips code bodies and
   recursive continuation handlers. A call is undefined if its code body
   binds a symbol or code id, as is a recursive continuation binding if
   any handler binds one (FlambdaBindersSpec.binds_statics).

   The statements say that the result is equivalent to [e], whatever
   [pattern] is, and that the normalisation commutes with renaming. The
   README.md of middle_end/flambda2/rocq/ explains these terms; the proofs
   are in FlambdaStaticsOrderProofs.v. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaContainerTypesSpec
  FlambdaSemanticsSpec FlambdaNominalSpec.
Import ListNotations.

(* ======================================================================== *)
(* A group in the order of another                                          *)
(* ======================================================================== *)

(* [binds_same_name] says whether the two bindings bind the same code id
   to code, or the same symbol. *)
Definition binds_same_name (binding binding' : static_binding) : bool :=
  match binding, binding' with
  | Bind_code id _, Bind_code id' _ => Pos.eqb id id'
  | Bind_symbol s _, Bind_symbol s' _ => Pos.eqb s s'
  | _, _ => false
  end.

(* [to_front] moves the first binding of the list for which [is_it] holds
   to the front, if there is one. *)
Fixpoint to_front (is_it : static_binding -> bool)
    (bindings : list static_binding) : list static_binding :=
  match bindings with
  | [] => []
  | binding :: rest =>
    if is_it binding then bindings
    else
      match to_front is_it rest with
      | found :: rest' =>
        if is_it found then found :: binding :: rest' else bindings
      | [] => bindings
      end
  end.

(* For each name bound by [pattern], from last to first, [order_as] moves
   the first matching binding to the front if there is one. *)
Definition order_as (pattern bindings : list static_binding)
    : list static_binding :=
  fold_right (fun named bindings => to_front (binds_same_name named) bindings)
    bindings pattern.

(* ======================================================================== *)
(* The normalisation                                                        *)
(* ======================================================================== *)

Fixpoint order_statics_as (pattern e : expr) {struct e} : expr :=
  match e, pattern with
  | Let x kind d body, Let _ _ _ pattern =>
    Let x kind d (order_statics_as pattern body)
  | Let_set_of_closures xs decls slots body,
    Let_set_of_closures _ _ _ pattern =>
    Let_set_of_closures xs decls slots (order_statics_as pattern body)
  | Let_static bindings body, Let_static pattern_bindings pattern =>
    Let_static (order_as pattern_bindings bindings)
      (order_statics_as pattern body)
  | Let_cont_non_recursive k (Handler params metadata handler) body,
    Let_cont_non_recursive _ (Handler _ _ pattern_handler) pattern =>
    Let_cont_non_recursive k
      (Handler params metadata (order_statics_as pattern_handler handler))
      (order_statics_as pattern body)
  | Let_cont_recursive handlers body, Let_cont_recursive _ pattern =>
    Let_cont_recursive handlers (order_statics_as pattern body)
  | _, _ => e
  end.

Definition order_statics_as_equivalent_statement : Prop :=
  ∀ pattern e : expr, expr_equivalent e (order_statics_as pattern e).

(* The pattern may be renamed by any renaming [r']: only its shape, its
   symbols and its code ids are used. *)
Definition order_statics_as_equivariant_statement : Prop :=
  ∀ (r r' : renaming) (pattern e : expr),
    order_statics_as (rename_expr r' pattern) (rename_expr r e)
    = rename_expr r (order_statics_as pattern e).
