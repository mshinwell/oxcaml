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

(* Sharing the projections of a value slot: a normalisation that refines.

   This file is to be reviewed: [share_known_projections] and what it
   is made of, which are extracted and run by the validation of
   middle_end/flambda2/tests/semantics/; the action of a renaming on
   what the pass knows ([rename_projected]); and the statements.

   A function projects a value slot to read a value captured in its
   closure. Inlining can leave two projections of the same slot from the
   same closure, and Simplify can reuse the first:
   [Simplify_common.simplify_projection] meets the type of the closure
   with a shape that names the variable of the first projection. The
   projections are not primitives in the model, so FlambdaCseSpec.v,
   which shares primitives, does not reach them.

   When a [Let] binds a variable to a projection from a closure other
   than that variable, [share_known_projections] records the binding.
   A later [Let] of the same projection, while the binding is known,
   binds its variable to the recorded one; nothing else is rewritten.
   As in FlambdaCseSpec.v, under a binder of a variable the pass forgets
   what it knows of the variable and of projections from it. It goes
   into the handler of a non-recursive continuation with what it knows
   where the continuation is defined, and leaves the handlers of
   recursive continuations and the bodies of code as they are. The
   closure may be a symbol whose slot may hold a variable not in scope
   at the projection, so the pass shares the projection and does not
   replace it by what the slot holds.

   The file states that the result refines the term and that the pass
   commutes with renaming, what it knows being renamed with the term.
   The README.md of middle_end/flambda2/rocq/ explains these two terms.
   The proofs are in FlambdaShareProjectionsProofs.v. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaContainerTypesSpec
  FlambdaSemanticsSpec FlambdaNormaliseSpec FlambdaNominalSpec
  FlambdaCseSpec.
Import ListNotations.

(* ======================================================================== *)
(* What is known                                                            *)
(* ======================================================================== *)

(* Whether [d] projects a value slot, in either form: naming the function
   slot it projects from or not. *)
Definition is_projection (d : named) : bool :=
  match d with
  | Project_value_slot _ _ | Project_value_slot_from _ _ _ => true
  | _ => false
  end.

(* The closure that a projection is from, as a list of one, or the empty
   list for what is not a projection. *)
Definition projected_from (d : named) : list simple :=
  match d with
  | Project_value_slot _ closure | Project_value_slot_from _ _ closure =>
    [closure]
  | _ => []
  end.

(* The variables known to hold a projection, each with the
   projection. *)
Definition projected : Type := list (variable * named).

(* What is known that does not mention [x]. *)
Definition forget_projected (x : variable) (known : projected) : projected :=
  filter
    (fun entry =>
       negb (Pos.eqb x (fst entry))
       && negb (var_in_simples x (projected_from (snd entry))))
    known.

(* [forget_projected] of each of [xs] in turn, for parameters bound one
   after the other. *)
Fixpoint forget_projected_vars (xs : list variable) (known : projected)
    : projected :=
  match xs with
  | [] => known
  | x :: xs => forget_projected_vars xs (forget_projected x known)
  end.

(* What is known in the body of a [Let] of [x] to [d]: what does not
   mention the outer [x], and that [x] holds [d] if [d] is a projection
   from a closure other than the outer [x]. *)
Definition projected_under_let (known : projected) (x : variable)
    (d : named) : projected :=
  let known := forget_projected x known in
  if is_projection d && negb (var_in_simples x (projected_from d))
  then (x, d) :: known
  else known.

(* ======================================================================== *)
(* Sharing                                                                  *)
(* ======================================================================== *)

(* Whether [d] and [d'] project the same value slot from the same closure,
   in the same form and, where they name one, from the same function slot. *)
Definition same_projection (d d' : named) : bool :=
  match d, d' with
  | Project_value_slot slot closure, Project_value_slot slot' closure' =>
    Pos.eqb slot slot' && same_simples [closure] [closure']
  | Project_value_slot_from project_from slot closure,
    Project_value_slot_from project_from' slot' closure' =>
    Pos.eqb project_from project_from'
    && Pos.eqb slot slot'
    && same_simples [closure] [closure']
  | _, _ => false
  end.

(* The first variable known to hold the projection [d]. *)
Fixpoint projected_by (known : projected) (d : named) : option variable :=
  match known with
  | [] => None
  | (x, d') :: known =>
    if same_projection d d' then Some x else projected_by known d
  end.

Definition share_projection (known : projected) (d : named) : named :=
  match projected_by known d with
  | Some x => Simple (Var x)
  | None => d
  end.

Fixpoint share_projections_knowing (known : projected) (e : expr) : expr :=
  match e with
  | Let x kind d body =>
    Let x kind (share_projection known d)
      (share_projections_knowing (projected_under_let known x d) body)
  | Let_set_of_closures xs decls slots body =>
    Let_set_of_closures xs decls slots
      (share_projections_knowing (forget_projected_vars xs known) body)
  | Let_static bindings body =>
    Let_static bindings (share_projections_knowing known body)
  | Let_cont_non_recursive k h body =>
    Let_cont_non_recursive k (share_projections_in_handler known h)
      (share_projections_knowing known body)
  | Let_cont_recursive handlers body =>
    Let_cont_recursive handlers (share_projections_knowing known body)
  | Apply _ | Apply_cont _ | Switch _ _ | Invalid => e
  end
with share_projections_in_handler (known : projected)
    (h : continuation_handler) : continuation_handler :=
  match h with
  | Handler params metadata handler =>
    Handler params metadata
      (share_projections_knowing (forget_projected_vars params known)
         handler)
  end.

Definition share_known_projections (e : expr) : expr :=
  share_projections_knowing [] e.

Definition share_known_projections_refines_statement : Prop :=
  ∀ e : expr, expr_refines e (share_known_projections e).

(* ======================================================================== *)
(* The pass commutes with renaming                                          *)
(* ======================================================================== *)

(* A renaming acts on the variables of what is known: the one bound to
   each projection, and the closure projected from where it is a
   variable. Slots are not names of the term and are not renamed. *)
Definition rename_projected (r : renaming) (known : projected) : projected :=
  map
    (fun entry => (rename_variable r (fst entry), rename_named r (snd entry)))
    known.

(* The pass commutes with renaming, what it knows being renamed with the
   term. *)
Definition share_projections_knowing_equivariant_statement : Prop :=
  ∀ (r : renaming) (known : projected) (e : expr),
    share_projections_knowing (rename_projected r known) (rename_expr r e)
    = rename_expr r (share_projections_knowing known e).

(* The pass as the validation runs it, with nothing known, commutes with
   renaming. *)
Definition share_known_projections_equivariant_statement : Prop :=
  ∀ (r : renaming) (e : expr),
    share_known_projections (rename_expr r e)
    = rename_expr r (share_known_projections e).
