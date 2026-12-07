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

(* The evaluations used by [Let] and [Let_static] commute with static renaming.

   Each statement is an equation, at every renaming and every argument:
   where the evaluation gives a result, the evaluation of the renamed
   arguments gives that result renamed, and where it gives none, it gives
   none. A static renaming ([static_renaming]) renames symbols and code ids:
   it moves each symbol and code id of a term, a value, the static
   environment (its keys included) and the cells of the heap.

   The evaluations may copy a symbol or a code id into their result. They
   test a name only by equality, by membership in a list or by a lookup in
   the static environment, and a permutation keeps each of these tests. An
   allocation chooses a new location from the keys of the heap alone
   ([fresh_location]), and the renaming leaves those keys unchanged.
   The proofs are in FlambdaStaticNamesPrimitiveProofs.v. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlOption OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaContainerTypesSpec
  FlambdaValueSpec FlambdaPrimitiveSpec FlambdaHeapSpec
  FlambdaSemanticsStateSpec
  FlambdaSemanticsLetSpec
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

(* This is the equation for [eval_prim], which evaluates a primitive
   without a heap. *)
Definition eval_prim_relabelled_statement : Prop :=
  ∀ (r : static_renaming) (statics : static_env) (prim : prim)
    (vs : list value),
    eval_prim (relabel_static_env r statics) prim (map (relabel_value r) vs)
    = option_map (relabel_value r) (eval_prim statics prim vs).

(* This renames the value and the heap that a primitive gives. *)
Definition relabel_value_and_heap (r : static_renaming)
    (result : value * heap) : value * heap :=
  (relabel_value r (fst result), relabel_heap r (snd result)).

(* This is the equation for [exec_prim], which runs a primitive on the
   heap. It covers the primitives that read the heap, those that write it
   and the two that allocate. *)
Definition exec_prim_relabelled_statement : Prop :=
  ∀ (r : static_renaming) (statics : static_env) (h : heap) (prim : prim)
    (vs : list value),
    exec_prim (relabel_static_env r statics) (relabel_heap r h) prim
      (map (relabel_value r) vs)
    = option_map (relabel_value_and_heap r) (exec_prim statics h prim vs).

(* ======================================================================== *)
(* A defining expression                                                    *)
(* ======================================================================== *)

(* This is the equation for [eval_named]. For a primitive, [eval_named]
   evaluates the arguments and calls [eval_prim]. *)
Definition eval_named_relabelled_statement : Prop :=
  ∀ (r : static_renaming) (statics : static_env) (vars : env)
    (defining_expr : named),
    eval_named (relabel_static_env r statics) (relabel_env r vars)
      (relabel_named r defining_expr)
    = option_map (relabel_value r) (eval_named statics vars defining_expr).

(* [heap_exec_named] runs a primitive by [exec_prim]; otherwise it calls
   [eval_named] and leaves the heap unchanged. The rule of a [Let] uses
   [exec_named], which gives the same value and heap and the read record. *)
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

(* [eval_static_bindings] takes the bindings in order and skips deleted
   code. It gives none for a [Bind_code] or [Bind_symbol] whose key is bound
   already, or a [Bind_symbol] whose constant has no value. *)
Definition eval_static_bindings_relabelled_statement : Prop :=
  ∀ (r : static_renaming) (vars : env) (bindings : list static_binding)
    (statics : static_env),
    eval_static_bindings (relabel_env r vars)
      (map (relabel_static_binding r) bindings) (relabel_static_env r statics)
    = option_map (relabel_static_env r)
        (eval_static_bindings vars bindings statics).
