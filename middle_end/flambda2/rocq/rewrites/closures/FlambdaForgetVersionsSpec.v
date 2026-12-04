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

(* A term with the older version that its code states taken out.

   Code may state the code of which it is a newer version
   (FlambdaModel.cm_newer_version_of). [forget_versions] makes every
   code of a term, at every depth (in handlers and in the bodies of
   code), state none, and leaves every other part of the term as it
   is. The statement is of the machine [step]
   (FlambdaSemanticsSpec.step), which does not read that field: on it
   the two terms are equivalent under every environment
   ([forget_versions_equivalent_statement]).

   FlambdaCodeAgeCallsSpec.step_aged is [step] with a code age relation
   as a parameter, any relation. It does not read the field itself,
   though a relation that it is given may be made from the field; at the
   empty relation it is [step]
   (FlambdaCodeAgeCallsSpec.step_aged_empty_statement).
   FlambdaCodeVersionsSpec.step_versions is [step_aged] at the relation
   made from the older versions that the code of the static environment
   states (FlambdaCodeVersionsSpec.code_age_of): that machine reads the
   field. The statement is of [step] only.

   This file is to be reviewed: [no_older_version], against the record
   FlambdaModel.code_metadata (every field but the older version is
   kept); [forget_versions] and its three parts, against the
   constructors of FlambdaModel.expr (each part of a term is kept but
   the metadata of its code); and the statement.

   The proofs are in FlambdaForgetVersionsProofs.v, which needs no
   review. *)

From Stdlib Require Import List.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaSemanticsSpec.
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

(* A term and the term with its older versions taken out are
   equivalent under every environment. *)
Definition forget_versions_equivalent_statement : Prop :=
  forall e : expr, expr_equivalent e (forget_versions e).
