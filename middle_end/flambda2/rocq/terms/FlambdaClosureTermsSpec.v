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

(* The header above is retained from FlambdaModel.v, from which the three
   definitions of this file were moved with their comments unchanged: it
   is the header of middle_end/flambda2/terms/flambda.mli. The
   attribution account of FlambdaModel.v, which that file keeps, counts
   these definitions among those "written for the model": none of them is
   a transcription of a file of the compiler.

   Builders of terms for a set of closures of several functions. They are
   not syntax: each makes a term of the syntax of FlambdaModel.v. In this
   order:
   - [let_projections]: each variable bound, by a [Let], to the
     projection of its function slot from one closure;
   - [let_closures]: the compiler's [Let] of a set of closures
     ([Bound_pattern.Set_of_closures]) as [Let]s of one variable each:
     the first closure is made and the others are projected from it.
     [Let_set_of_closures] is the binding itself, one form of [expr];
   - [bind_closures]: the bindings of a [Let_static] that bind the
     closures of a static set to their symbols, one [Bind_symbol] each.

   README.md of this folder, section "FlambdaModel.v", says how the two
   forms of the binding of a set of closures relate. *)

From Stdlib Require Import ZArith List.
From OxCamlStdlib Require Import OxCamlLogic.
From OxCamlFlambda2 Require Import FlambdaModel.
Import ListNotations.
#[local] Set Warnings "-register-all".

(* ======================================================================== *)
(* Sets of closures of several functions                                    *)
(* ======================================================================== *)

(* Each variable bound to the projection of its function slot from the
   closure [base], which is at [base_slot]. A closure has kind [Value]. *)
Fixpoint let_projections (base : variable) (base_slot : function_slot)
    (bound : list (variable * function_slot)) (body : expr) : expr :=
  match bound with
  | [] => body
  | (x, slot) :: bound =>
    Let x Value (Project_function_slot base_slot slot (Var base))
      (let_projections base base_slot bound body)
  end.

(* The compiler's [Let] of a set of closures as [Let]s of one variable
   each ([Let_set_of_closures] is the binding itself): the variables
   [bound_vars] ([Bound_pattern.Set_of_closures]) are bound, in the order
   of the functions of the set, to its closures. The first closure is
   made and the others are projected from it. There must be as many
   variables as functions, and at least one; otherwise there is no such
   term. *)
Definition let_closures (bound_vars : list variable)
    (function_decls : list (function_slot * code_id))
    (value_slots : list (value_slot * simple)) (body : expr)
    : option expr :=
  match bound_vars, function_decls with
  | x :: bound_vars, (slot, _) :: other_decls =>
    if Nat.eqb (length bound_vars) (length other_decls)
    then
      Some
        (Let x Value (Closure_of_set slot function_decls value_slots)
           (let_projections x slot
              (combine bound_vars (map fst other_decls)) body))
    else None
  | _, _ => None
  end.

(* The static set of closures whose closures are bound to
   [closure_symbols], as the bindings of a [Let_static]: one for each
   symbol. *)
Definition bind_closures (closure_symbols : list (function_slot * symbol))
    (function_decls : list (function_slot * code_id))
    (value_slots : list (value_slot * simple)) : list static_binding :=
  map
    (fun '(slot, s) =>
       Bind_symbol s
         (Static_const_closure_of_set slot closure_symbols function_decls
            value_slots))
    closure_symbols.
