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

(* The relations "is free in", which do not go into code.

   This file is to be reviewed: [var_free_in_expr] and
   [cont_free_in_expr], with the relations for the parts of a term that
   they are made of, and the statements that a renaming keeps them
   ([var_free_equivariant_statement], [cont_free_equivariant_statement]).

   The model has two accounts of the free names of a term. The functions
   of FlambdaBindersSpec.v go into code, as the compiler's [free_names]
   does. The relations of this file do not: a name that occurs only in
   the code of a term is not free by them. The two agree where code is
   closed (FlambdaFreeNamesSpec.v). The comment above [any_handler]
   lists what is written with the relations; the statements about a
   binding that is not used are (FlambdaUnusedBindingsSpec.v).

   The proofs are in FlambdaFreeNamesRelationsProofs.v, which needs no
   review. The README.md of middle_end/flambda2/rocq/ explains the terms
   closed code and renaming. *)

From Stdlib Require Import ZArith List.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaContainerTypesSpec
  FlambdaPermutationSpec FlambdaRenamingSpec FlambdaFiniteSupportExprSpec.
Import ListNotations.

(* A variable, or a continuation, is free in a term. These relations do
   not go into code: a name that occurs only in the code of a term is
   not free by them. The free names of a term are the functions of
   FlambdaBindersSpec.v, which do, and no statement that a bound name
   may be renamed, and no rule of FlambdaAlphaSpec.alpha_equivalent, is
   written with these relations. They are still here for:
   - the three statements of FlambdaUnusedBindingsSpec.v about a
     binding that is not used, which ask nothing of the code;
   - FlambdaInlineSpec.inlinable, of code whose body binds nothing
     static, so that there is no code in it for the two accounts to
     differ on;
   - one statement of FlambdaRenameApartSpec.v;
   - FlambdaFreeNamesSpec.v, which says how they relate to the
     functions;
   - the proofs, many of which are written with them, and the tests of
     freedom that the rewrites of the validator run
     (FlambdaNormaliseSpec.var_free_b, FlambdaUnusedContsSpec.cont_free_b),
     which do not go into code either and are proved sound for these.
   [var_free_in_simple] and [var_free_in_simples] say that a variable is
   one of some simples, where there is no code and no binder. *)

(* Some handler of the list satisfies [P]. *)
Fixpoint any_handler {A : Type} (P : A -> Prop)
    (handlers : list (continuation * A)) : Prop :=
  match handlers with
  | [] => False
  | (_, h) :: handlers => P h ∨ any_handler P handlers
  end.

Definition var_free_in_simple (x : variable) (s : simple) : Prop :=
  match s with
  | Var y => x = y
  | Symbol _ | Const _ => False
  end.

Definition var_free_in_simples (x : variable) (args : list simple) : Prop :=
  Exists (var_free_in_simple x) args.

Definition var_free_in_named (x : variable) (defining_expr : named) : Prop :=
  match defining_expr with
  | Simple s => var_free_in_simple x s
  | Prim _ args => var_free_in_simples x args
  | Set_of_closures _ value_slots | Closure_of_set _ _ value_slots =>
    Exists (fun slot => var_free_in_simple x (snd slot)) value_slots
  | Project_value_slot _ closure | Project_value_slot_from _ _ closure
  | Project_function_slot _ _ closure =>
    var_free_in_simple x closure
  end.

Definition var_free_in_static_const (x : variable) (const : static_const)
    : Prop :=
  match const with
  | Static_const_set_of_closures _ value_slots
  | Static_const_closure_of_set _ _ _ value_slots =>
    Exists (fun slot => var_free_in_simple x (snd slot)) value_slots
  | Static_const_block _ fields => var_free_in_simples x fields
  | Static_const_immutable_value_array elements =>
    var_free_in_simples x elements
  | Static_const_boxed_number contents => var_free_in_simple x contents
  | Static_const_immutable_string _ => False
  end.

(* Code has no free variable of the term around it, whatever is in it. *)
Definition var_free_in_static_binding (x : variable)
    (binding : static_binding) : Prop :=
  match binding with
  | Bind_code _ _ | Bind_deleted_code _ => False
  | Bind_symbol _ const => var_free_in_static_const x const
  end.

(* A [Let] binds its variable in its body, and a [Let_set_of_closures]
   its variables; a handler binds its parameters. *)
Fixpoint var_free_in_expr (x : variable) (e : expr) : Prop :=
  match e with
  | Let y _ defining_expr body =>
    var_free_in_named x defining_expr ∨ (x <> y ∧ var_free_in_expr x body)
  | Let_set_of_closures bound_vars _ value_slots body =>
    Exists (fun slot => var_free_in_simple x (snd slot)) value_slots
    ∨ (x ∉ bound_vars ∧ var_free_in_expr x body)
  | Let_static bindings body =>
    Exists (var_free_in_static_binding x) bindings ∨ var_free_in_expr x body
  | Let_cont_non_recursive _ handler body =>
    var_free_in_handler x handler ∨ var_free_in_expr x body
  | Let_cont_recursive handlers body =>
    any_handler (var_free_in_handler x) handlers ∨ var_free_in_expr x body
  | Apply ap =>
    match ap_callee ap with
    | Some callee => var_free_in_simple x callee
    | None => False
    end
    ∨ var_free_in_simples x (ap_args ap)
    ∨ var_free_in_simples x (exn_extra_simples ap)
  | Apply_cont ac => var_free_in_simples x (ac_args ac)
  | Switch scrutinee arms =>
    var_free_in_simple x scrutinee
    ∨ Exists (fun arm => var_free_in_simples x (ac_args (snd arm))) arms
  | Invalid => False
  end
with var_free_in_handler (x : variable) (h : continuation_handler) : Prop :=
  match h with
  | Handler params _ handler => x ∉ params ∧ var_free_in_expr x handler
  end.

(* A non-recursive [Let_cont] binds its continuation in its body; a
   recursive one binds its continuations in its body and its handlers. The
   continuation that a trap action names is free as the one applied is
   ([Name_occurrences] counts the two apart). *)
Fixpoint cont_free_in_expr (k : continuation) (e : expr) : Prop :=
  match e with
  | Let _ _ _ body | Let_set_of_closures _ _ _ body | Let_static _ body =>
    cont_free_in_expr k body
  | Let_cont_non_recursive bound handler body =>
    cont_free_in_handler k handler ∨ (k <> bound ∧ cont_free_in_expr k body)
  | Let_cont_recursive handlers body =>
    lookup k handlers = None
    ∧ (any_handler (cont_free_in_handler k) handlers
       ∨ cont_free_in_expr k body)
  | Apply ap => k = ap_continuation ap ∨ k = ap_exn_continuation ap
  | Apply_cont ac => k ∈ apply_cont_continuations ac
  | Switch _ arms =>
    Exists (fun arm => k ∈ apply_cont_continuations (snd arm)) arms
  | Invalid => False
  end
with cont_free_in_handler (k : continuation) (h : continuation_handler)
    : Prop :=
  match h with
  | Handler _ _ handler => cont_free_in_expr k handler
  end.

(* The relations commute with a renaming. They are another notion than
   the functions of FlambdaBindersSpec.v where code is not closed, so
   this is another fact than the two statements of
   FlambdaFiniteSupportExprSpec.v about those functions. The three
   statements of FlambdaUnusedBindingsSpec.v about a binding that is
   not used are written with these relations. *)
Definition var_free_equivariant_statement : Prop :=
  ∀ (r : renaming) (x : variable) (e : expr),
    var_free_in_expr (rename_variable r x) (rename_expr r e)
    <-> var_free_in_expr x e.

Definition cont_free_equivariant_statement : Prop :=
  ∀ (r : renaming) (k : continuation) (e : expr),
    cont_free_in_expr (rename_continuation r k) (rename_expr r e)
    <-> cont_free_in_expr k e.
