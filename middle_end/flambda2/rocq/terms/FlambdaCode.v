(**************************************************************************)
(*                                                                        *)
(*                                 OCaml                                  *)
(*                                                                        *)
(*                       Pierre Chambart, OCamlPro                        *)
(*           Mark Shinwell and Leo White, Jane Street Europe              *)
(*                                                                        *)
(*   Copyright 2013--2019 OCamlPro SAS                                    *)
(*   Copyright 2014--2019 Jane Street Group LLC                           *)
(*                                                                        *)
(*   All rights reserved.  This file is distributed under the terms of    *)
(*   the GNU Lesser General Public License version 2.1, with the          *)
(*   special exception on linking described in the file LICENSE.          *)
(*                                                                        *)
(**************************************************************************)

(* The projections of code: the parts of a [Code], and what its metadata
   states, after terms/code0.ml and terms/code.ml of the compiler, whose
   [Code0] reads the same of a piece of code. In this order:
   - [code_params], [code_my_closure], [code_return_continuation] and
     [code_exn_continuation], the variables and the continuations that
     code binds;
   - [code_params_arity], [code_result_arity], [code_is_tupled],
     [code_is_stub], [code_newer_version_of] and
     [code_is_my_closure_used], read from its metadata
     (FlambdaCodeMetadata.v);
   - [my_closure_bound], what [my_closure] is bound to where the body
     starts, and [code_bound_variables], the variables that a call of the
     code binds;
   - [code_params_kinds] and [code_result_kinds], the kinds of the
     parameters and of the results, unarized;
   - [code_params_subkinds] and [code_result_subkinds], what they state
     beyond kinds; and [code_body].
   A term is written with the constructor [Code] (FlambdaTermLanguage.v)
   and read with these. The file is not exported by
   FlambdaTermLanguage.v, which it requires: a file that reads code
   requires it.
   Where its parts come from: PROVENANCE.md of this folder. The README.md
   of middle_end/flambda2/rocq/ explains the term machine. *)

From Stdlib Require Import ZArith List.
From OxCamlStdlib Require Import OxCamlLogic.
From OxCamlFlambda2 Require Import FlambdaTermLanguage.
Import ListNotations.

#[local] Set Warnings "-register-all".

Definition code_params (c : code) : list variable :=
  match c with Code params _ _ _ _ _ => params end.

Definition code_my_closure (c : code) : variable :=
  match c with Code _ my_closure _ _ _ _ => my_closure end.

Definition code_return_continuation (c : code) : continuation :=
  match c with Code _ _ return_continuation _ _ _ => return_continuation end.

Definition code_exn_continuation (c : code) : continuation :=
  match c with Code _ _ _ exn_continuation _ _ => exn_continuation end.

(* The arities of the parameters of code, and of its results. *)
Definition code_params_arity (c : code) : arity :=
  match c with Code _ _ _ _ metadata _ => cm_params_arity metadata end.

Definition code_result_arity (c : code) : arity :=
  match c with Code _ _ _ _ metadata _ => cm_result_arity metadata end.

(* Whether code is tupled. *)
Definition code_is_tupled (c : code) : bool :=
  match c with Code _ _ _ _ metadata _ => cm_is_tupled metadata end.

(* Whether code is a stub. *)
Definition code_is_stub (c : code) : bool :=
  match c with Code _ _ _ _ metadata _ => cm_is_stub metadata end.

(* The code of which code states that it is a newer version, if it
   states one. *)
Definition code_newer_version_of (c : code) : option code_id :=
  match c with Code _ _ _ _ metadata _ => cm_newer_version_of metadata end.

(* Whether the code says that its body may use [my_closure]. *)
Definition code_is_my_closure_used (c : code) : bool :=
  match c with
  | Code _ _ _ _ metadata _ => cm_is_my_closure_used metadata
  end.

(* What [my_closure] is bound to where the body of code starts, as a
   list of bindings: to [a] where the code says that [my_closure] is
   used ([used]), and to nothing otherwise. With the closure called
   for [a] it is the environment in which the machine binds the
   parameters (FlambdaSemanticsCallSpec.call_code); a check of the body of
   code starts from it with what it knows of [my_closure] for [a]. *)
Definition my_closure_bound {A : Type} (used : bool) (my_closure : variable)
    (a : A) : list (variable * A) :=
  if used then [(my_closure, a)] else [].

(* The variables that a call of code binds: [my_closure], where the
   code says that it is used, and the parameters. *)
Definition code_bound_variables (c : code) : list variable :=
  map fst
    (my_closure_bound (code_is_my_closure_used c) (code_my_closure c) tt)
  ++ code_params c.

(* The kinds of the parameters of code, and of the parameters of its
   return continuation. *)
Definition code_params_kinds (c : code) : list flambda_kind :=
  unarize (code_params_arity c).

Definition code_result_kinds (c : code) : list flambda_kind :=
  unarize (code_result_arity c).

Definition code_params_subkinds (c : code) : list param_subkind :=
  match c with Code _ _ _ _ metadata _ => cm_params_subkinds metadata end.

Definition code_result_subkinds (c : code) : list param_subkind :=
  match c with Code _ _ _ _ metadata _ => cm_result_subkinds metadata end.

Definition code_body (c : code) : expr :=
  match c with Code _ _ _ _ _ body => body end.
