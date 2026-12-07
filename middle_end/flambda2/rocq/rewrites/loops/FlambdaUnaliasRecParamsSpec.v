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

(* Taking away a parameter that a loop passes on unchanged.

   This file is to be reviewed: [unalias_rec_param], [unalias_rec_from],
   [unalias_rec_params_under] and [unalias_rec_params], which are
   extracted and run by the validation of
   middle_end/flambda2/tests/semantics/
   (FlambdaValidateSpec.tidy_expr_before, tidy_expr_after and
   arms_expr_before apply the pass), and the statement.

   When Simplify turns self tail calls into jumps, the recursive continuation
   can keep a parameter that every turn passes on unchanged. In

     let rec loop acc n = if n <= 0 then acc else loop acc (n - 1)

   each turn gives the first parameter itself, and the entry gives it a
   variable from outside. [unalias_rec_param] takes away such a parameter [p]
   of the one continuation [k] of a recursive [Let_cont]: the applications of
   [k] lose the argument, and the handler begins with a [Let] that binds [p],
   at the kind that the handler had for it, to the variable [x] that every
   application in the body gives. The bodies of code are not looked into,
   here or in the tests. The tests ask that the handler is no exception
   handler, and that every application of [k] gives [x] in the body and [p]
   in the handler, with no binder on the way binding the variable given, and
   that [k] is mentioned nowhere else ([all_give_var]). They also ask that
   neither [x] nor [p] is one of the other parameters, and that [x] is known
   to be of the subkind that the handler states for [p] ([is_stated_at],
   decision D25). [x] may be [p]: the [Let] then binds [p] to the variable of
   that name from outside, which the parameter hid. This is [unalias_params]
   (FlambdaUnaliasParamsSpec.v) for a loop: a normalisation that is an
   equivalence, terms that the README.md of middle_end/flambda2/rocq/
   explains. The proofs are in FlambdaUnaliasRecParamsProofs.v. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaKind FlambdaTermLanguage
  FlambdaContainerTypesSpec FlambdaSemanticsSpec FlambdaUnaliasParamsSpec
  FlambdaStatedScopeSpec.
Import ListNotations.

Definition unalias_rec_param (S : stated_in_scope) (i : nat)
    (k : continuation)
    (h : continuation_handler) (body : expr)
    : option (continuation_handler * expr) :=
  match h with
  | Handler params metadata handler =>
    match nth_error params i, nth_error (hm_params_kinds metadata) i with
    | Some p, Some kind =>
      match first_given_var k i body with
      | Some (Some x) =>
        if negb (hm_is_exn_handler metadata)
           && all_give_var k i x true body
           && all_give_var k i p true handler
           && negb (among x (drop_nth i params))
           && negb (among p (drop_nth i params))
           && is_stated_at S (hm_params_subkinds metadata) i (Var x)
        then
          Some
            (Handler (drop_nth i params)
               {| hm_params_kinds := drop_nth i (hm_params_kinds metadata);
                  hm_params_subkinds :=
                    drop_nth i (hm_params_subkinds metadata);
                  hm_is_exn_handler := false |}
               (Let p kind (Simple (Var x)) (drop_arg k i handler)),
             drop_arg k i body)
        else None
      | _ => None
      end
    | _, _ => None
    end
  end.

(* [unalias_rec_param] at every position below [i], the last first. *)
Fixpoint unalias_rec_from (S : stated_in_scope) (i : nat) (k : continuation)
    (h : continuation_handler) (body : expr)
    : continuation_handler * expr :=
  match i with
  | O => (h, body)
  | Datatypes.S i =>
    match unalias_rec_param S i k h body with
    | Some (h', body') => unalias_rec_from S i k h' body'
    | None => unalias_rec_from S i k h body
    end
  end.

(* The pass, with what is known of the variables in scope: at every
   recursive [Let_cont] that binds one continuation, its parameters, after
   its body. Of the handlers, it goes into non-recursive ones only. *)
Fixpoint unalias_rec_params_under (S : stated_in_scope) (e : expr)
    {struct e} : expr :=
  match e with
  | Let x kind d body =>
    Let x kind d
      (unalias_rec_params_under ((x, stated_of_named S d) :: S) body)
  | Let_set_of_closures xs decls slots body =>
    Let_set_of_closures xs decls slots
      (unalias_rec_params_under (params_stated xs [] S) body)
  | Let_static bindings body =>
    Let_static bindings (unalias_rec_params_under S body)
  | Let_cont_non_recursive k (Handler params metadata handler) body =>
    Let_cont_non_recursive k
      (Handler params metadata
         (unalias_rec_params_under
            (params_stated params (hm_params_subkinds metadata) S) handler))
      (unalias_rec_params_under S body)
  | Let_cont_recursive handlers body =>
    let body := unalias_rec_params_under S body in
    match handlers with
    | [(k, Handler params metadata handler)] =>
      let '(h, body) :=
        unalias_rec_from S (length params) k
          (Handler params metadata handler) body
      in
      Let_cont_recursive [(k, h)] body
    | _ => Let_cont_recursive handlers body
    end
  | Apply _ | Apply_cont _ | Switch _ _ | Invalid => e
  end.

(* The same from nothing known. *)
Definition unalias_rec_params (e : expr) : expr :=
  unalias_rec_params_under [] e.

(* The result behaves as the term does, under all environments. *)
Definition unalias_rec_params_equivalent_statement : Prop :=
  ∀ e : expr, expr_equivalent e (unalias_rec_params e).
