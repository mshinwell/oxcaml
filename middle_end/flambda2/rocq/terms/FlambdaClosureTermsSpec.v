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

(* Builders of terms for a set of closures of several functions. They are
   not forms of the syntax: each makes a term of FlambdaModel.v.

   - [let_projections] binds each of a list of variables, by a [Let], to
     the projection of its function slot from one closure.
   - [let_closures] writes the compiler's [Let] of a set of closures
     ([Bound_pattern.Set_of_closures]) as [Let]s of one variable each: the
     first closure is made and the others are projected from it. The
     binding itself is [Let_set_of_closures], a form of [expr].
   - [bind_closures] gives the bindings of a [Let_static] that bind the
     closures of a static set to their symbols, one [Bind_symbol] each.

   The section "FlambdaModel.v" of README.md in this folder says how the
   two forms of the binding of a set of closures relate. *)

(* The header above is retained from FlambdaModel.v, from which the three
   definitions of this file were moved with their comments unchanged: it
   is the header of middle_end/flambda2/terms/flambda.mli. The
   attribution account of FlambdaModel.v, which that file keeps, counts
   these definitions among those "written for the model": none of them is
   a transcription of a file of the compiler. *)

From Stdlib Require Import ZArith List.
From OxCamlStdlib Require Import OxCamlLogic.
From OxCamlFlambda2 Require Import FlambdaModel.
Import ListNotations.
#[local] Set Warnings "-register-all".

(* ======================================================================== *)
(* Sets of closures of several functions                                    *)
(* ======================================================================== *)

(* Binds each variable of [bound], by a [Let] of kind [Value], to the
   projection of its function slot from the closure [base], which is at
   [base_slot]. *)
Fixpoint let_projections (base : variable) (base_slot : function_slot)
    (bound : list (variable * function_slot)) (body : expr) : expr :=
  match bound with
  | [] => body
  | (x, slot) :: bound =>
    Let x Value (Project_function_slot base_slot slot (Var base))
      (let_projections base base_slot bound body)
  end.

(* Binds [bound_vars], in the order of [function_decls], to the closures
   of a new set: a [Let] makes the first closure and [let_projections]
   projects the others from it. It answers [None] unless there are as many
   variables as functions, and at least one. *)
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

(* The bindings of a [Let_static] that bind each symbol of
   [closure_symbols] to the closure at its function slot of one static
   set. *)
Definition bind_closures (closure_symbols : list (function_slot * symbol))
    (function_decls : list (function_slot * code_id))
    (value_slots : list (value_slot * simple)) : list static_binding :=
  map
    (fun '(slot, s) =>
       Bind_symbol s
         (Static_const_closure_of_set slot closure_symbols function_decls
            value_slots))
    closure_symbols.
