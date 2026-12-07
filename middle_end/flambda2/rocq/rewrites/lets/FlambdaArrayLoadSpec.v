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


(* The length and a load of a known immutable array: a refining normalisation.

   This file is to be reviewed: [load_known_arrays] and what it is made
   of, which are extracted and run by the validation of
   middle_end/flambda2/tests/semantics/; [rename_known_arrays]; and the
   statements.

   Where the type of an array gives its length, Simplify makes the length
   a constant (Simplify_unary_primitive.simplify_array_length). For a
   known immutable array (Simplify_variadic_primitive.simplify_make_array)
   it checks that the element kind matches the load's result kind. At a
   single known tagged index it then makes the load [Invalid] if out of
   bounds; otherwise it gives the load the element's type and tries to
   reify it (Simplify_binary_primitive.simplify_array_load). The model has
   no types of arrays, so [load_known_arrays] does this where the term
   alone shows the array, as FlambdaBlockLoadSpec.load_known_blocks does
   for blocks: for a variable that a [Let] binds to a
   [Make_immutable_array], and for a symbol that a [Let_static] binds to a
   [Static_const_immutable_value_array]. It leaves a load out of bounds as
   it is, keeps each [Let], and forgets what it knows of a variable where
   the variable is bound again. It goes into the handlers of non-recursive
   continuations only; FlambdaValidateReadingSpec.read_arrays applies it in
   the other handlers and in the bodies of code, with nothing known.

   The result refines the term but need not be equivalent to it, as a
   load has no value where the element is not of its load kind
   (FlambdaPrimitiveSpec.array_loaded): the pass is for the term before
   Simplify. FlambdaValidateReadingSpec.v says why it is not in the rounds
   of FlambdaValidateSpec.validate_unit. The README.md of
   middle_end/flambda2/rocq/ explains refinement and the term before.

   The proofs are in FlambdaArrayLoadProofs.v, which needs no review. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaContainerTypesSpec
  FlambdaPrimitive FlambdaPrimitiveSpec FlambdaSemanticsSpec
  FlambdaNominalSpec FlambdaNormaliseSpec FlambdaBlockLoadSpec.
Import ListNotations.

(* ======================================================================== *)
(* What is known                                                            *)
(* ======================================================================== *)

(* What is known of an array: for each element, what it holds if that is
   known. The list has one entry for each element, so the length of the
   array is known. *)
Definition known_array : Type := list (option simple).

(* The variables and the symbols known to be immutable arrays. A name may
   be listed more than once, and then every entry for it holds. *)
Record known_arrays : Type := Known_arrays {
  known_array_vars : list (variable * known_array);
  known_array_symbols : list (symbol * known_array)
}.

Definition no_arrays : known_arrays := Known_arrays [] [].

(* What is known of an array once [x] is bound again: of the elements
   that held the old [x], nothing. *)
Definition forget_in_array (x : variable) (array : known_array)
    : known_array :=
  map (forget_field x) array.

(* What is known once [x] is bound again: nothing of the variable [x],
   and nothing of the elements of other arrays that held the old [x]. *)
Definition forget_array_var (x : variable) (known : known_arrays)
    : known_arrays :=
  Known_arrays
    (map (fun entry => (fst entry, forget_in_array x (snd entry)))
       (filter (fun entry => negb (Pos.eqb x (fst entry)))
          (known_array_vars known)))
    (map (fun entry => (fst entry, forget_in_array x (snd entry)))
       (known_array_symbols known)).

(* The same for parameters, bound one after the other. *)
Fixpoint forget_array_vars (xs : list variable) (known : known_arrays)
    : known_arrays :=
  match xs with
  | [] => known
  | x :: xs => forget_array_vars xs (forget_array_var x known)
  end.

(* The array that a [Let] of [d] makes, if [d] is a [Make_immutable_array]:
   an immutable array of values, at any array kind. A mutable array is made
   by a primitive of the heap, so nothing is known of it. *)
Definition array_made_by (d : named) : option known_array :=
  match d with
  | Prim (Variadic (Make_immutable_array _)) elements =>
    Some (map Some elements)
  | _ => None
  end.

(* What is known in the body of a [Let] of [x] to [d]: nothing that
   mentions the old [x], and, if [d] makes an array, that [x] is that
   array. An element of it that is the old [x] is not known. *)
Definition arrays_under_let (known : known_arrays) (x : variable)
    (d : named) : known_arrays :=
  let known := forget_array_var x known in
  match array_made_by d with
  | Some array =>
    Known_arrays ((x, forget_in_array x array) :: known_array_vars known)
      (known_array_symbols known)
  | None => known
  end.

(* The array that a static binding binds a symbol to, if any. *)
Definition static_array_made (binding : static_binding)
    : list (symbol * known_array) :=
  match binding with
  | Bind_symbol s (Static_const_immutable_value_array elements) =>
    [(s, map Some elements)]
  | _ => []
  end.

(* What is known in the body of a [Let_static]: also the arrays that it
   binds to symbols. *)
Definition arrays_under_statics (known : known_arrays)
    (bindings : list static_binding) : known_arrays :=
  Known_arrays (known_array_vars known)
    (flat_map static_array_made bindings ++ known_array_symbols known).

(* ======================================================================== *)
(* The length and the elements of a known array                             *)
(* ======================================================================== *)

Definition known_array_of (known : known_arrays) (s : simple)
    : option known_array :=
  match s with
  | Var x => lookup x (known_array_vars known)
  | Symbol sym => lookup sym (known_array_symbols known)
  | Const _ => None
  end.

(* The length of a known array: the number of its elements, if that is in
   range for a tagged immediate (as in FlambdaPrimitiveSpec.array_length_of). *)
Definition length_of_known (array : known_array) : option simple :=
  let n := Z.of_nat (length array) in
  if in_range (int_width Standard_tagged_immediate) n
  then Some (Const (Tagged_immediate n))
  else None.

(* The element of a known array at an index that is a constant tagged
   immediate, if the array has an element there and what it holds is
   known. *)
Definition element_loaded (array : known_array) (index : simple)
    : option simple :=
  match index with
  | Const (Tagged_immediate i) =>
    if (0 <=? i)%Z
    then
      match nth_error array (Z.to_nat i) with
      | Some (Some contents) => Some contents
      | Some None | None => None
      end
    else None
  | _ => None
  end.

(* What a primitive computes of a known array, where the term alone says
   it: [Array_length], and [Array_load] at a constant index. The kinds and
   the mark of mutability of the primitive do not matter. *)
(* CR-someday mshinwell: [of_known_array] does not use a [Switch] on the
   length of an array to simplify a test of an index in one of its arms. *)
Definition of_known_array (known : known_arrays) (p : prim)
    (args : list simple) : option simple :=
  match p, args with
  | Unary (Array_length _), [array] =>
    match known_array_of known array with
    | Some array => length_of_known array
    | None => None
    end
  | Binary (Array_load _ _ _), [array; index] =>
    match known_array_of known array with
    | Some array => element_loaded array index
    | None => None
    end
  | _, _ => None
  end.

(* A primitive applied to a known array is what it computes of it. *)
Definition load_known_array_named (known : known_arrays) (d : named)
    : named :=
  match d with
  | Prim p args =>
    match of_known_array known p args with
    | Some result => Simple result
    | None => d
    end
  | _ => d
  end.

Fixpoint load_arrays_knowing (known : known_arrays) (e : expr) : expr :=
  match e with
  | Let x kind d body =>
    Let x kind (load_known_array_named known d)
      (load_arrays_knowing (arrays_under_let known x d) body)
  | Let_set_of_closures xs decls slots body =>
    Let_set_of_closures xs decls slots
      (load_arrays_knowing (forget_array_vars xs known) body)
  | Let_static bindings body =>
    Let_static bindings
      (load_arrays_knowing (arrays_under_statics known bindings) body)
  | Let_cont_non_recursive k h body =>
    Let_cont_non_recursive k (load_arrays_in_handler known h)
      (load_arrays_knowing known body)
  | Let_cont_recursive handlers body =>
    Let_cont_recursive handlers (load_arrays_knowing known body)
  | Apply _ | Apply_cont _ | Switch _ _ | Invalid => e
  end
with load_arrays_in_handler (known : known_arrays)
    (h : continuation_handler) : continuation_handler :=
  match h with
  | Handler params metadata handler =>
    Handler params metadata
      (load_arrays_knowing (forget_array_vars params known) handler)
  end.

Definition load_known_arrays (e : expr) : expr :=
  load_arrays_knowing no_arrays e.

(* ======================================================================== *)
(* The statements                                                           *)
(* ======================================================================== *)

(* The result refines the term, under all environments. *)
Definition load_known_arrays_refines_statement : Prop :=
  ∀ e : expr, expr_refines e (load_known_arrays e).

(* A renaming of what is known: it renames the variables known to be
   arrays and the variables that elements are known to hold, and leaves
   the symbols and the numbers of elements as they are. *)
Definition rename_known_array (r : renaming) (array : known_array)
    : known_array :=
  map (option_map (rename_simple r)) array.

Definition rename_known_arrays (r : renaming) (known : known_arrays)
    : known_arrays :=
  Known_arrays
    (map
       (fun entry =>
          (rename_variable r (fst entry), rename_known_array r (snd entry)))
       (known_array_vars known))
    (map_values (rename_known_array r) (known_array_symbols known)).

(* The pass commutes with renaming when what it knows is renamed with the
   term. *)
Definition load_arrays_knowing_equivariant_statement : Prop :=
  ∀ (r : renaming) (known : known_arrays) (e : expr),
    load_arrays_knowing (rename_known_arrays r known) (rename_expr r e)
    = rename_expr r (load_arrays_knowing known e).

(* The pass with nothing known, as FlambdaValidateReadingSpec.v applies
   it, commutes with renaming. *)
Definition load_known_arrays_equivariant_statement : Prop :=
  ∀ (r : renaming) (e : expr),
    load_known_arrays (rename_expr r e)
    = rename_expr r (load_known_arrays e).
