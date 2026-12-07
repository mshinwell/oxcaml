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

(* Two equivalences: reading a known block, removing an unused allocation.
   Both are normalisations of the term after Simplify. The README.md of
   middle_end/flambda2/rocq/ explains the terms normalisation, equivalent,
   and the term before and the term after.

   This file is to be reviewed: [surely_value], [surely_immediate],
   [load_known_blocks_surely], [remove_constant_allocations] and what
   they are made of, which are extracted and run by the validation of
   middle_end/flambda2/tests/semantics/; and the statements.

   Where the validation inlines a call in both terms, a block and the loads
   from it can become known. The term before may then lose such loads, and the
   blocks left unused, by refinements (FlambdaBlockLoadSpec.load_known_blocks,
   FlambdaNormaliseSpec.remove_unused_lets). These are not equivalences: a
   load has no value on a field not of the kind it reads, and a [Let] whose
   defining expression has no value has no step. The passes here do the
   same in some of the cases where neither can happen.
   - [load_known_blocks_surely] knows the blocks that
     FlambdaBlockLoadSpec.load_known_blocks knows. It replaces [Is_int]
     and [Get_tag] of a known block by constants, and a load by what the
     field holds when [of_known_block] returns it and it passes
     [surely_value], which a variable does not. The [Let] stays, binding
     the result.
   - [remove_constant_allocations] removes the [Let] at the kind [Value] of
     an allocation that passes [allocation_of_constants], if the rewritten
     body does not use its variable.

   The proofs are in FlambdaReadsAfterProofs.v, which needs no review. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaContainerTypesSpec
  FlambdaPrimitive FlambdaPrimitiveSpec FlambdaSemanticsSpec
  FlambdaNormaliseSpec FlambdaNominalSpec FlambdaBlockLoadSpec.
Import ListNotations.

(* ======================================================================== *)
(* What the form of a simple shows                                          *)
(* ======================================================================== *)

(* A symbol, bound or not, or a constant tagged immediate, in range or not:
   a simple whose value, if it has one, is of kind [Value]. *)
Definition surely_value (s : simple) : bool :=
  match s with
  | Symbol _ | Const (Tagged_immediate _) => true
  | Var _ | Const _ => false
  end.

(* A constant tagged immediate in range: its value is a tagged immediate
   (FlambdaPrimitiveSpec.is_tagged_immediate). *)
Definition surely_immediate (s : simple) : bool :=
  match s with
  | Const (Tagged_immediate i) =>
    in_range (int_width Standard_tagged_immediate) i
  | Var _ | Symbol _ | Const _ => false
  end.

(* ======================================================================== *)
(* Reading a known block                                                    *)
(* ======================================================================== *)

(* For [Is_int] and [Get_tag], what [of_known_block] returns. For a load,
   what it returns, only if that passes [surely_value]. *)
(* CR-someday mshinwell: [of_known_block_surely] leaves a load of a field
   that is a variable, even from a block that [Make_block] makes at
   [Block_kind_values], whose fields are all of kind [Value]. *)
Definition of_known_block_surely (p : unary_primitive)
    (block : known_block) : option simple :=
  match p with
  | Block_load _ _ _ =>
    match of_known_block p block with
    | Some contents => if surely_value contents then Some contents else None
    | None => None
    end
  | Is_int _ | Get_tag => of_known_block p block
  | _ => None
  end.

Definition load_known_named_surely (known : known_blocks) (d : named) : named :=
  match d with
  | Prim p args =>
    match unary_applied p args with
    | Some (p, block) =>
      match known_block_of known block with
      | Some known_block =>
        match of_known_block_surely p known_block with
        | Some result => Simple result
        | None => d
        end
      | None => d
      end
    | None => d
    end
  | _ => d
  end.

Fixpoint load_blocks_knowing_surely (known : known_blocks) (e : expr) : expr :=
  match e with
  | Let x kind d body =>
    Let x kind (load_known_named_surely known d)
      (load_blocks_knowing_surely (known_under_let known x d) body)
  | Let_set_of_closures xs decls slots body =>
    Let_set_of_closures xs decls slots
      (load_blocks_knowing_surely (forget_vars xs known) body)
  | Let_static bindings body =>
    Let_static bindings
      (load_blocks_knowing_surely (known_under_statics known bindings) body)
  | Let_cont_non_recursive k h body =>
    Let_cont_non_recursive k (load_blocks_in_handler_surely known h)
      (load_blocks_knowing_surely known body)
  | Let_cont_recursive handlers body =>
    Let_cont_recursive handlers (load_blocks_knowing_surely known body)
  | Apply _ | Apply_cont _ | Switch _ _ | Invalid => e
  end
with load_blocks_in_handler_surely (known : known_blocks)
    (h : continuation_handler) : continuation_handler :=
  match h with
  | Handler params metadata handler =>
    Handler params metadata
      (load_blocks_knowing_surely (forget_vars params known) handler)
  end.

Definition load_known_blocks_surely (e : expr) : expr :=
  load_blocks_knowing_surely no_blocks e.

Definition load_known_blocks_surely_equivalent_statement : Prop :=
  ∀ e : expr, expr_equivalent e (load_known_blocks_surely e).

(* [load_known_named_surely] leaves a defining expression as it is or gives
   what [load_known_named] gives. *)
Definition load_known_named_surely_loads_statement : Prop :=
  ∀ (known : known_blocks) (d : named),
    load_known_named_surely known d = d
    ∨ load_known_named_surely known d = load_known_named known d.

(* ======================================================================== *)
(* Removing an allocation of constants that nothing uses                    *)
(* ======================================================================== *)

(* A [Make_block] or a [Make_immutable_array] whose arguments are all
   constant tagged immediates in range. *)
Definition allocation_of_constants (d : named) : bool :=
  match d with
  | Prim (Variadic (Make_block (Block_kind_values _))) args
  | Prim (Variadic (Make_immutable_array _)) args =>
    forallb surely_immediate args
  | _ => false
  end.

Fixpoint remove_constant_allocations (e : expr) : expr :=
  match e with
  | Let x kind d body =>
    let body' := remove_constant_allocations body in
    if kind_eqb kind Value
       && allocation_of_constants d
       && negb (var_free_b x body')
    then body'
    else Let x kind d body'
  | Let_set_of_closures xs decls slots body =>
    Let_set_of_closures xs decls slots
      (remove_constant_allocations body)
  | Let_static bindings body =>
    Let_static bindings (remove_constant_allocations body)
  | Let_cont_non_recursive k (Handler params metadata handler) body =>
    Let_cont_non_recursive k
      (Handler params metadata (remove_constant_allocations handler))
      (remove_constant_allocations body)
  | Let_cont_recursive handlers body =>
    Let_cont_recursive handlers (remove_constant_allocations body)
  | Apply _ | Apply_cont _ | Switch _ _ | Invalid => e
  end.

Definition remove_constant_allocations_equivalent_statement : Prop :=
  ∀ e : expr, expr_equivalent e (remove_constant_allocations e).

(* Such an allocation has a value of kind [Value], whatever the
   variables and the symbols are bound to. *)
Definition allocation_of_constants_defined_statement : Prop :=
  ∀ (statics : static_env) (vars : env) (d : named),
    allocation_of_constants d = true ->
    ∃ v : value,
      eval_named statics vars d = Some v ∧ kind_of_value v = Value.

(* ======================================================================== *)
(* Renaming                                                                 *)
(* ======================================================================== *)

(* Both passes compare variables for equality and make no name, so each
   commutes with renaming. The statement for [load_blocks_knowing_surely],
   with what is known renamed too, is in FlambdaValidatorEquivarianceSpec.v. *)
Definition remove_constant_allocations_equivariant_statement : Prop :=
  ∀ (r : renaming) (e : expr),
    remove_constant_allocations (rename_expr r e)
    = rename_expr r (remove_constant_allocations e).
