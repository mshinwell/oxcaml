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

(* The terms of Flambda 2 as the semantics sees them: a fragment of the
   compiler's terms/flambda.mli, with the compiler's names. This file
   holds the term language, and exports the files that it is made of:
   FlambdaKind.v, FlambdaPrimitive.v, FlambdaIdentifiers.v (names,
   constants, simples), FlambdaArity.v, FlambdaApplyContExpr.v,
   FlambdaApplyExpr.v and FlambdaCodeMetadata.v. In this order:
   - [named], [Flambda.named]: a simple, a primitive applied, the closure
     of a new set of closures, or a projection from a closure;
   - [static_const], [Static_const.t], what a symbol may be bound to, and
     [static_const_eq_dec];
   - [handler_metadata], what a continuation handler is annotated with,
     with its two makers and its test;
   - [expr], [Flambda.expr], with [continuation_handler],
     [static_binding] and [code], the code of a function; and the three
     projections of a handler.
   The projections of code are FlambdaCode.v. The main differences from
   the compiler: names are plain, and a binder shadows (there is no
   [Name_abstraction]); a [Let] binds one variable, and the [Let] of a
   set of closures and that of static constants are forms of their own;
   a set of closures has two presentations, of one function and of
   several; a number has no range in its type. DIFFERENCES.md of this
   folder has them in full.
   Where its parts come from: PROVENANCE.md of this folder. *)

From Stdlib Require Import ZArith List.
From OxCamlStdlib Require Import OxCamlLogic.
From OxCamlFlambda2 Require Export FlambdaKind FlambdaPrimitive
  FlambdaIdentifiers FlambdaArity FlambdaApplyContExpr FlambdaApplyExpr
  FlambdaCodeMetadata.
Import ListNotations.

#[local] Set Warnings "-register-all".

(* [Flambda.named]. [Set_of_closures] has the compiler's name and is
   narrower than the compiler's [Set_of_closures], which is a whole set:
   it is the closure of one code, with no set of closures around it and
   no function slot named. It has the values of its value slots, and
   [Project_value_slot] reads one of them from a closure whatever
   function slot it is at; it has the compiler's name and is narrower
   than the compiler's [Project_value_slot], which names the function
   slot that it projects from.

   [Closure_of_set] is the closure at [slot] of a new set of closures
   ([Set_of_closures.t]): [function_decls] are its functions, the code of
   each function slot in the order of [Function_declarations.funs_in_order],
   and [value_slots] the values of its value slots, which its functions
   share. [Project_value_slot_from] is the value of a value slot of the
   set of which [closure] is the closure at [project_from], and
   [Project_function_slot] the closure at [move_to] of the set of which
   [closure] is the closure at [move_from]. *)
Inductive named : Type :=
  | Simple (s : simple)
  | Prim (p : prim) (args : list simple)
  | Set_of_closures (code : code_id)
      (value_slots : list (value_slot * simple))
  | Closure_of_set (slot : function_slot)
      (function_decls : list (function_slot * code_id))
      (value_slots : list (value_slot * simple))
  | Project_value_slot (slot : value_slot) (closure : simple)
  | Project_value_slot_from (project_from : function_slot)
      (slot : value_slot) (closure : simple)
  | Project_function_slot (move_from move_to : function_slot)
      (closure : simple).

(* CR mshinwell: the model also has the forms with a whole set
   ([Closure_of_set], [Static_const_closure_of_set],
   [Project_value_slot_from]), whose names are not the compiler's
   either; should the compiler's names go to those, and the one-code
   forms ([Set_of_closures], [Static_const_set_of_closures],
   [Project_value_slot]) be retired? *)

(* [Static_const.t]: what a symbol may be bound to. Its fields are
   [Simple]s, where the compiler has, for a boxed number, a constant or a
   variable. A block is immutable. [Static_const_immutable_value_array]
   is the compiler's [Immutable_value_array], of its elements: the
   constant has no array kind.

   [Static_const_set_of_closures] has the compiler's name and is narrower
   than the compiler's [Static_const.Set_of_closures], which is a whole
   set: it is the closure of one code with no set around it and no
   function slot named, as [Set_of_closures] is.

   [Static_const_closure_of_set] is the closure at [slot] of a static set
   of closures; [closure_symbols] are the symbols that the closures of the
   set are bound to ([Bound_static.Pattern.Set_of_closures]), this one
   included. *)
Inductive static_const : Type :=
  | Static_const_set_of_closures (code : code_id)
      (value_slots : list (value_slot * simple))
  | Static_const_closure_of_set (slot : function_slot)
      (closure_symbols : list (function_slot * symbol))
      (function_decls : list (function_slot * code_id))
      (value_slots : list (value_slot * simple))
  | Static_const_block (tag : Z) (fields : list simple)
  | Static_const_boxed_number (contents : simple)
  | Static_const_immutable_string (bytes : list Z)
  | Static_const_immutable_value_array (elements : list simple).

Definition static_const_eq_dec :
  forall const const' : static_const, {const = const'} + {const <> const'}.
Proof.
  decide equality;
    try apply Pos.eq_dec; try apply Z.eq_dec; try apply simple_eq_dec;
    apply list_eq_dec; try apply Z.eq_dec; try apply simple_eq_dec;
    decide equality; try apply Pos.eq_dec; apply simple_eq_dec.
Defined.

(* What a continuation handler is annotated with: the kinds of its
   parameters (those of its [Bound_parameters.t]), one to a parameter,
   and whether it is an exception handler
   ([Continuation_handler.is_exn_handler]).

   [hm_params_subkinds] is what the parameters state beyond their
   kinds, in the order of the parameters. The empty list states
   nothing, and a list shorter than the parameters states nothing of
   those that are left. Decision D25, at parameters. *)
Record handler_metadata : Type := Handler_metadata {
  hm_params_kinds : list flambda_kind;
  hm_params_subkinds : list param_subkind;
  hm_is_exn_handler : bool
}.

(* The metadata of a handler that is not an exception handler, and
   states nothing of its parameters beyond their kinds. *)
Definition make_handler_metadata (params_kinds : list flambda_kind)
    : handler_metadata :=
  {| hm_params_kinds := params_kinds;
     hm_params_subkinds := [];
     hm_is_exn_handler := false |}.

(* The metadata of an exception handler, which states nothing of its
   parameters beyond their kinds. *)
Definition make_exn_handler_metadata (params_kinds : list flambda_kind)
    : handler_metadata :=
  {| hm_params_kinds := params_kinds;
     hm_params_subkinds := [];
     hm_is_exn_handler := true |}.

Definition handler_metadata_eqb (m m' : handler_metadata) : bool :=
  kinds_eqb (hm_params_kinds m) (hm_params_kinds m')
  && param_subkinds_eqb (hm_params_subkinds m) (hm_params_subkinds m')
  && Bool.eqb (hm_is_exn_handler m) (hm_is_exn_handler m').

(* [Flambda.expr], [Flambda.continuation_handler],
   [Flambda.static_const_or_code] with the name it is bound to, and
   [Function_params_and_body], the code of a function.

   The arms of a [Switch] are a [Target_ocaml_int.Map.t] in the compiler;
   here they are an association list, of which the first arm with a given
   discriminant counts.

   The body of code runs with the parameters and the closure called
   ([my_closure]) as its only variables, and the return and exception
   continuations as its only continuations.

   A [Let] gives the kind of its variable. A handler and code give the
   kinds of their parameters, and code those of its results, in their
   metadata. [my_closure] has kind [Value], and an exception continuation
   takes one argument of kind [Value].

   A [Let_set_of_closures] makes a new set of closures and binds
   [bound_vars] to its closures, in the order of [function_decls]: the
   first variable to the closure at the first function slot, and so on.
   [function_decls] and [value_slots] are those of [Closure_of_set]. The
   variables are bound in [body] and not in [value_slots], and each has
   kind [Value]. *)
Inductive expr : Type :=
  | Let (x : variable) (kind : flambda_kind) (defining_expr : named)
      (body : expr)
  | Let_set_of_closures (bound_vars : list variable)
      (function_decls : list (function_slot * code_id))
      (value_slots : list (value_slot * simple)) (body : expr)
  | Let_static (bindings : list static_binding) (body : expr)
  | Let_cont_non_recursive (k : continuation)
      (handler : continuation_handler) (body : expr)
  | Let_cont_recursive (handlers : list (continuation * continuation_handler))
      (body : expr)
  | Apply (ap : apply_expr)
  | Apply_cont (ac : apply_cont)
  | Switch (scrutinee : simple) (arms : list (Z * apply_cont))
  | Invalid
with continuation_handler : Type :=
  | Handler (params : list variable) (metadata : handler_metadata)
      (handler : expr)
with static_binding : Type :=
  | Bind_code (id : code_id) (c : code)
  | Bind_deleted_code (id : code_id)
  | Bind_symbol (s : symbol) (const : static_const)
with code : Type :=
  | Code (params : list variable) (my_closure : variable)
      (return_continuation exn_continuation : continuation)
      (metadata : code_metadata) (body : expr).

(* The kinds of the parameters of a handler. *)
Definition handler_kinds (h : continuation_handler) : list flambda_kind :=
  match h with Handler _ metadata _ => hm_params_kinds metadata end.

(* Whether a handler is an exception handler. *)
Definition handler_is_exn_handler (h : continuation_handler) : bool :=
  match h with Handler _ metadata _ => hm_is_exn_handler metadata end.

(* What the parameters of a handler state beyond their kinds; and what
   the parameters of code, and its results, state. *)
Definition handler_params_subkinds (h : continuation_handler)
    : list param_subkind :=
  match h with Handler _ metadata _ => hm_params_subkinds metadata end.
