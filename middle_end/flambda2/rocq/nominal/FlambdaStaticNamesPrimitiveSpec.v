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

(* A renaming of symbols and of code ids keeps the evaluations that a
   [Let] and a [Let_static] use.

   This file is to be reviewed: [relabel_value_and_heap], and the
   statements. Each statement is an equation, at every renaming and
   every argument, with no premise: where the evaluation gives a
   result, the evaluation of the arguments renamed gives that result
   renamed, and where it gives none, it gives none.

   FlambdaStaticNamesSpec.v has the action: a renaming of symbols and of
   code ids (FlambdaStaticNamesSpec.static_renaming) moves each symbol
   and each code id of a term, of a value, of the static environment
   (its keys too) and of the cells of the heap. The evaluations here
   may copy a symbol or a code id into their result. Where they test
   which name they have, they test it by equality: of two names, by
   membership in a list, or by a lookup in the static environment. A
   permutation is one to one, so it keeps each of these tests. An
   allocation chooses a new location from the keys of the heap alone
   (FlambdaHeapSpec.fresh_location), and the action leaves those keys
   unchanged; so the two allocations choose the same location, and the
   equation holds of them too.
   The proofs are in FlambdaStaticNamesPrimitiveProofs.v. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlOption OxCamlList.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaMapSpec
  FlambdaValueSpec FlambdaPrimitiveSpec FlambdaHeapSpec FlambdaStateSpec
  FlambdaEvalSpec
  FlambdaSemanticsSpec FlambdaHeapExecNamedSpec FlambdaNominalSpec
  FlambdaStaticNamesSpec.
Import ListNotations.

(* ======================================================================== *)
(* A simple, and a primitive                                                *)
(* ======================================================================== *)

Definition eval_simple_relabelled_statement : Prop :=
  ∀ (r : static_renaming) (vars : env) (s : simple),
    eval_simple (relabel_env r vars) (relabel_simple r s)
    = option_map (relabel_value r) (eval_simple vars s).

(* FlambdaPrimitiveSpec.eval_prim, which evaluates a primitive with no
   heap, at every primitive. *)
Definition eval_prim_relabelled_statement : Prop :=
  ∀ (r : static_renaming) (statics : static_env) (prim : prim)
    (vs : list value),
    eval_prim (relabel_static_env r statics) prim (map (relabel_value r) vs)
    = option_map (relabel_value r) (eval_prim statics prim vs).

(* The value and the heap that a primitive gives, renamed. *)
Definition relabel_value_and_heap (r : static_renaming)
    (result : value * heap) : value * heap :=
  (relabel_value r (fst result), relabel_heap r (snd result)).

(* Every primitive, on the heap: those that read it, those that write
   it and the two that allocate among them. *)
Definition exec_prim_relabelled_statement : Prop :=
  ∀ (r : static_renaming) (statics : static_env) (h : heap) (prim : prim)
    (vs : list value),
    exec_prim (relabel_static_env r statics) (relabel_heap r h) prim
      (map (relabel_value r) vs)
    = option_map (relabel_value_and_heap r) (exec_prim statics h prim vs).

(* ======================================================================== *)
(* A defining expression                                                    *)
(* ======================================================================== *)

(* FlambdaEvalSpec.eval_named, at every defining expression. For a
   primitive it evaluates the arguments and asks [eval_prim]. *)
Definition eval_named_relabelled_statement : Prop :=
  ∀ (r : static_renaming) (statics : static_env) (vars : env)
    (defining_expr : named),
    eval_named (relabel_static_env r statics) (relabel_env r vars)
      (relabel_named r defining_expr)
    = option_map (relabel_value r) (eval_named statics vars defining_expr).

(* FlambdaHeapExecNamedSpec.heap_exec_named: a primitive is
   FlambdaHeapSpec.exec_prim on the heap, and anything else is
   [eval_named] with the heap unchanged. It gives the value and the
   heap of FlambdaEvalSpec.exec_named, which the rule of a [Let] asks;
   [exec_named] gives back the read record that it is given as
   well. *)
Definition heap_exec_named_relabelled_statement : Prop :=
  ∀ (r : static_renaming) (statics : static_env) (h : heap) (vars : env)
    (defining_expr : named),
    heap_exec_named (relabel_static_env r statics) (relabel_heap r h)
      (relabel_env r vars) (relabel_named r defining_expr)
    = option_map (relabel_value_and_heap r)
        (heap_exec_named statics h vars defining_expr).

(* ======================================================================== *)
(* The bindings of a [Let_static]                                           *)
(* ======================================================================== *)

(* FlambdaEvalSpec.eval_static_bindings takes the bindings of a group
   in order. A [Bind_code] or a [Bind_symbol] gives none where its key
   is bound in its list of the static environment, by the environment
   given or by an earlier binding of the group; otherwise it puts its
   entry in front of that list. A [Bind_symbol] gives none also where
   its constant has no value. A [Bind_deleted_code] leaves the
   environment unchanged. The names that the bindings bind are renamed
   with the keys of the static environment, so a key is bound after
   the renaming exactly when it is bound before. *)
Definition eval_static_bindings_relabelled_statement : Prop :=
  ∀ (r : static_renaming) (vars : env) (bindings : list static_binding)
    (statics : static_env),
    eval_static_bindings (relabel_env r vars)
      (map (relabel_static_binding r) bindings) (relabel_static_env r statics)
    = option_map (relabel_static_env r)
        (eval_static_bindings vars bindings statics).
