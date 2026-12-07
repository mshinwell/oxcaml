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


(* This pass refines a term by inlining direct calls at chosen places.
   The validation applies it as a normalisation.

   This file is to be reviewed: [inline_calls_at_paths] and
   [inline_calls_at], which are extracted and run by the validation
   of middle_end/flambda2/tests/semantics/
   (FlambdaValidateInliningSpec.v gives the second the term before),
   and the statements.

   FlambdaNormaliseSpec.inline_calls chooses the calls to inline by
   code, while Simplify chooses by call: it may inline one call of a
   function and leave another. Here the choice is by place. A place is
   a FlambdaLiftSpec.path, counted as in that file and as
   FlambdaLiftFromCodeSpec.lift_from_code walks the term; a place in
   code is counted from the body of the code. A call at a chosen place
   is given to FlambdaNormaliseSpec.inline_apply with no code that is
   kept from inlining, and the tests of [inline_apply] decide whether
   it is inlined, split as an over-application or left as it is. Every
   other call is left as it is. The places are not trusted.

   What is known at a place is the code that the groups of static
   bindings around it bind, with the bodies that this pass gives that
   code. In the body of code, the code of its own group is not known:
   so, in a term whose code ids are distinct, a call of code to itself
   or to code bound with it is not inlined here
   (FlambdaInlineSiblingsSpec.inline_sibling_calls is for the second).
   A call that an inlining brings into the term is left for another
   application of the pass.

   The README.md of middle_end/flambda2/rocq/ explains the terms
   normalisation, refines, the term before and trusted. The proofs are
   in FlambdaInlineCallsAtProofs.v. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaContainerTypesSpec
  FlambdaSemanticsSpec FlambdaNominalSpec FlambdaNormaliseSpec
  FlambdaLiftSpec.
Import ListNotations.

(* The places chosen in code: for a code id, the paths of the calls to
   rewrite in the body of its code. *)
Definition calls_in_code : Type := list (code_id * list path).

Definition calls_of (K : calls_in_code) (id : code_id) : list path :=
  match lookup id K with
  | Some sites => sites
  | None => []
  end.

(* The expression at the path [at_path], with the calls at [sites]
   rewritten, and in the body of each code that it binds, the calls at the
   paths that [K] gives for its code id. [known] is as for [inline_calls]. *)
Fixpoint inline_calls_at_paths (K : calls_in_code) (sites : list path)
    (known : list (code_id * code)) (at_path : path) (e : expr) : expr :=
  match e with
  | Let x kind d body =>
    Let x kind d (inline_calls_at_paths K sites known (xO at_path) body)
  | Let_set_of_closures xs decls slots body =>
    Let_set_of_closures xs decls slots
      (inline_calls_at_paths K sites known (xO at_path) body)
  | Let_static bindings body =>
    let bindings := map (binding_inline_calls_at_paths K known) bindings in
    Let_static bindings
      (inline_calls_at_paths K sites (codes_of bindings known) (xO at_path)
         body)
  | Let_cont_non_recursive k h body =>
    Let_cont_non_recursive k
      (handler_inline_calls_at_paths K sites known (xI at_path) h)
      (inline_calls_at_paths K sites known (xO at_path) body)
  | Let_cont_recursive handlers body =>
    Let_cont_recursive
      (rec_handlers_map (handler_inline_calls_at_paths K sites known)
         (xI at_path) handlers)
      (inline_calls_at_paths K sites known (xO at_path) body)
  | Apply ap => if among at_path sites then inline_apply [] known ap else e
  | Apply_cont _ | Switch _ _ | Invalid => e
  end
with handler_inline_calls_at_paths (K : calls_in_code) (sites : list path)
    (known : list (code_id * code)) (at_path : path)
    (h : continuation_handler) : continuation_handler :=
  match h with
  | Handler params metadata handler =>
    Handler params metadata
      (inline_calls_at_paths K sites known at_path handler)
  end
with binding_inline_calls_at_paths (K : calls_in_code)
    (known : list (code_id * code)) (binding : static_binding)
    : static_binding :=
  match binding with
  | Bind_code id (Code params my_closure ret exn metadata body) =>
    Bind_code id
      (Code params my_closure ret exn metadata
         (inline_calls_at_paths K (calls_of K id) known root body))
  | Bind_deleted_code _ | Bind_symbol _ _ => binding
  end.

(* The same of a whole term: [sites] are the places chosen outside
   code, and [K] those chosen in code. Nothing is known at its head. *)
Definition inline_calls_at (sites : list path) (K : calls_in_code)
    (e : expr) : expr :=
  inline_calls_at_paths K sites [] root e.

(* The result refines the term, under all environments. *)
Definition inline_calls_at_refines_statement : Prop :=
  ∀ (sites : list path) (K : calls_in_code) (e : expr),
    expr_refines e (inline_calls_at sites K e).

(* The rewrite commutes with renaming, since a call is chosen by where
   it stands. Code ids are not renamed. *)
Definition inline_calls_at_equivariant_statement : Prop :=
  ∀ (r : renaming) (sites : list path) (K : calls_in_code) (e : expr),
    inline_calls_at sites K (rename_expr r e)
    = rename_expr r (inline_calls_at sites K e).
