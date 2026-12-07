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

(* Making the code of a term state no older version.

   Code may state the code of which it is a newer version
   ([cm_newer_version_of], FlambdaCodeMetadata.v). [forget_versions] makes every
   piece of code of a term, at any depth, state none, and leaves the rest of
   the term as it is. The machine [step] does not read that field, and the
   statement says that a term and the term that [forget_versions] gives are
   equivalent under all environments. The README.md of
   middle_end/flambda2/rocq/ explains the terms machine, step and
   equivalent.

   The statement is of [step] only. [step_aged] (FlambdaCodeAgeCallsSpec.v)
   is [step] with a relation of code ages as a parameter. [step_versions]
   (FlambdaCodeVersionsSpec.v) gives it the relation made from the older
   versions that the code of the static environment states ([code_age_of]),
   and so reads the field.

   The proof is in FlambdaForgetVersionsProofs.v. *)

From Stdlib Require Import List.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaSemanticsSpec.
Import ListNotations.

(* The same metadata, stating no older version. *)
Definition no_older_version (m : code_metadata) : code_metadata :=
  {| cm_params_arity := cm_params_arity m;
     cm_params_subkinds := cm_params_subkinds m;
     cm_result_arity := cm_result_arity m;
     cm_result_subkinds := cm_result_subkinds m;
     cm_is_tupled := cm_is_tupled m;
     cm_is_stub := cm_is_stub m;
     cm_newer_version_of := None;
     cm_is_my_closure_used := cm_is_my_closure_used m |}.

Fixpoint forget_versions (e : expr) : expr :=
  match e with
  | Let x kind d body => Let x kind d (forget_versions body)
  | Let_set_of_closures xs decls slots body =>
    Let_set_of_closures xs decls slots (forget_versions body)
  | Let_static bindings body =>
    Let_static (map forget_versions_binding bindings) (forget_versions body)
  | Let_cont_non_recursive k h body =>
    Let_cont_non_recursive k (forget_versions_handler h)
      (forget_versions body)
  | Let_cont_recursive handlers body =>
    Let_cont_recursive
      (map (fun '(k, h) => (k, forget_versions_handler h)) handlers)
      (forget_versions body)
  | Apply _ | Apply_cont _ | Switch _ _ | Invalid => e
  end
with forget_versions_handler (h : continuation_handler)
    : continuation_handler :=
  match h with
  | Handler params metadata handler =>
    Handler params metadata (forget_versions handler)
  end
with forget_versions_binding (binding : static_binding) : static_binding :=
  match binding with
  | Bind_code id c => Bind_code id (forget_versions_code c)
  | Bind_deleted_code _ | Bind_symbol _ _ => binding
  end
with forget_versions_code (c : code) : code :=
  match c with
  | Code params my_closure ret exn metadata body =>
    Code params my_closure ret exn (no_older_version metadata)
      (forget_versions body)
  end.

(* Making each piece of code of a term state no older version gives a term
   equivalent to it under all environments. *)
Definition forget_versions_equivalent_statement : Prop :=
  forall e : expr, expr_equivalent e (forget_versions e).
