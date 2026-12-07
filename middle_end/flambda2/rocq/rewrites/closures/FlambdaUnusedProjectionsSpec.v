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

(* Removing unused function-slot projections gives an equivalent term.
   The removal is a normalisation of the term after.

   This file is to be reviewed: [remove_unused_projections] and what it
   is made of, which are extracted and run by the validation of
   middle_end/flambda2/tests/semantics/ on the term after Simplify
   (FlambdaValidateSpec.v); the action of a renaming on what the pass
   knows ([rename_known_sets]); and the statement.

   The compiler binds all the closures of a set together. In the expanded
   form (FlambdaClosureTermsSpec.let_closures), one [Let] binds the first
   closure and one [Let] for each other closure projects it from the
   first. Where only the first is used, the term after has [Let]s of
   projections that nothing uses, which
   FlambdaNormaliseSpec.remove_unused_defined_lets does not remove: a
   projection has a value only on a closure that is at the slot it moves
   from and whose set has the slot it moves to.

   [remove_unused_projections] records, for each variable that a [Let]
   binds to a closure made from a set, the slot of the closure and the
   functions of the set. It removes a [Let] that binds a projection from
   such a variable at the kind [Value] if [projection_defined] holds and
   the bound variable is not free in the rewritten body. A [Let] that
   binds the projection at another kind has no step, so the pass keeps it.
   As in FlambdaCseSpec.v, what is known of a variable is forgotten under
   a binder of it, the handler of a non-recursive continuation is
   rewritten with what is known where it is defined, and recursive
   handlers and the bodies of code are left as they are.

   The README.md of middle_end/flambda2/rocq/ explains the terms
   normalisation, equivalent and the term after. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaContainerTypesSpec
  FlambdaSemanticsSpec FlambdaNormaliseSpec FlambdaNominalSpec.
Import ListNotations.

(* ======================================================================== *)
(* What is known                                                            *)
(* ======================================================================== *)

(* The variables known to be bound to a closure made from a set, each
   with the slot of the closure and the functions of the set. *)
Definition known_sets : Type :=
  list (variable * (function_slot * list (function_slot * code_id))).

(* What is known of the variables other than [x]. *)
Definition forget_set (x : variable) (known : known_sets) : known_sets :=
  filter (fun entry => negb (Pos.eqb x (fst entry))) known.

(* What is known of the variables other than those of [xs]. *)
Fixpoint forget_sets (xs : list variable) (known : known_sets)
    : known_sets :=
  match xs with
  | [] => known
  | x :: xs => forget_sets xs (forget_set x known)
  end.

(* What is known in the body of a [Let] of [x] to [d]: nothing of an
   outer [x], and, if [d] makes a closure from a set, that [x] is that
   closure. *)
Definition sets_under_let (known : known_sets) (x : variable) (d : named)
    : known_sets :=
  let known := forget_set x known in
  match d with
  | Closure_of_set slot function_decls _ =>
    (x, (slot, function_decls)) :: known
  | _ => known
  end.

(* ======================================================================== *)
(* The projections that have a value                                        *)
(* ======================================================================== *)

(* [d] projects a function slot from a variable known to be a closure
   that is at the slot that [d] moves from and whose set has that slot and
   the slot that [d] moves to. *)
Definition projection_defined (known : known_sets) (d : named) : bool :=
  match d with
  | Project_function_slot move_from move_to (Var closure) =>
    match lookup closure known with
    | Some (slot, function_decls) =>
      Pos.eqb slot move_from
      && is_bound move_from function_decls
      && is_bound move_to function_decls
    | None => false
    end
  | _ => false
  end.

Fixpoint remove_projections_knowing (known : known_sets) (e : expr) : expr :=
  match e with
  | Let x kind d body =>
    let body' := remove_projections_knowing (sets_under_let known x d) body in
    if kind_eqb kind Value
       && projection_defined known d
       && negb (var_free_b x body')
    then body'
    else Let x kind d body'
  | Let_set_of_closures xs decls slots body =>
    Let_set_of_closures xs decls slots
      (remove_projections_knowing (forget_sets xs known) body)
  | Let_static bindings body =>
    Let_static bindings (remove_projections_knowing known body)
  | Let_cont_non_recursive k (Handler params metadata handler) body =>
    Let_cont_non_recursive k
      (Handler params metadata
         (remove_projections_knowing (forget_sets params known) handler))
      (remove_projections_knowing known body)
  | Let_cont_recursive handlers body =>
    Let_cont_recursive handlers (remove_projections_knowing known body)
  | Apply _ | Apply_cont _ | Switch _ _ | Invalid => e
  end.

Definition remove_unused_projections (e : expr) : expr :=
  remove_projections_knowing [] e.

Definition remove_unused_projections_equivalent_statement : Prop :=
  ∀ e : expr, expr_equivalent e (remove_unused_projections e).

(* ======================================================================== *)
(* Renaming what is known                                                   *)
(* ======================================================================== *)

(* A renaming acts on the variables of what is known; the slots and the
   code ids are not renamed. *)
Definition rename_known_sets (r : renaming) (known : known_sets)
    : known_sets :=
  map (fun entry => (rename_variable r (fst entry), snd entry)) known.
