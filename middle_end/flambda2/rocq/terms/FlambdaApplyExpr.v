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

(* The application of a function, [Apply_expr.t], with its call kind,
   after terms/call_kind.ml and terms/apply_expr.ml of the compiler. In
   this order:
   - [call_kind], [Call_kind.Function_call.t]: the code called is known
     ([Direct]), or it is that of whatever closure the callee turns out to
     be, called at any arity ([Indirect_unknown_arity]) or at the arity of
     the call ([Indirect_known_arity]), with the code ids that it may be
     where the call lists them;
   - [apply_expr], the record of an [Apply]: the callee, if the call names
     one, the call kind, the arguments, the return continuation, the
     exception continuation with its extra arguments and their kinds, and
     the arities that the call is made at;
   - [callee_simples], [exn_extra_simples] and [no_exn_extra_args]: the
     callee as a list, the extra arguments without their kinds, and
     whether there are none.
   The other call kinds of the compiler (methods, C calls, effects) and
   the modes and attributes of an [Apply] are left out. What each call
   kind means is semantics/FlambdaSemanticsCallSpec.v. [Apply] is a form
   of [expr] (FlambdaTermLanguage.v).
   Where its parts come from: PROVENANCE.md of this folder. The README.md
   of middle_end/flambda2/rocq/ explains the term machine. *)

From Stdlib Require Import ZArith List.
From OxCamlStdlib Require Import OxCamlLogic.
From OxCamlFlambda2 Require Import FlambdaKind FlambdaIdentifiers
  FlambdaArity.
Import ListNotations.

#[local] Set Warnings "-register-all".

(* [Call_kind.Function_call.t]. The code called is known ([Direct]), or
   it is that of whatever closure the callee turns out to be. Such a
   call is the generic application ([Indirect_unknown_arity]), or it
   promises that the callee is a closure of code that has the arity of
   the call ([Indirect_known_arity]). A call of known arity may list
   code ids ([Code_id.Set.t Or_unknown.t]: no list is [Unknown]). In
   the compiler the callee is then one of the functions listed or a
   simplified version of one; here, by a choice of the model, the code
   id of the callee is one of those listed (decision D59), and the
   semantics asks of a list only what its members are. What each kind
   means is at FlambdaSemanticsCallSpec.shape_of_closure_call. Where a
   comment of these files says "an indirect call" and no more, it is a
   call of unknown arity. *)
Inductive call_kind : Type :=
  | Direct (code : code_id)
  | Indirect_unknown_arity
  | Indirect_known_arity (code_ids : option (list code_id)).

(* [Apply_expr.t]. An exception raised by the call goes to the exception
   continuation, which is applied to the exception followed by the extra
   arguments, each given with its kind ([Exn_continuation.t]). The
   arities are those the call is made at ([Apply_expr.args_arity],
   [return_arity]): the kinds of its arguments, which are unarized,
   grouped by parameter, and those of the results it expects. The callee
   may be omitted ([Apply_expr.callee] is a [Simple.t option]): the
   compiler allows it for a direct call and for an effect operation,
   which the model has not got ([Apply_expr.invariant]). The machine
   runs a call with no callee as the full call of the code that it
   names, where that code says that [my_closure] is not used
   (FlambdaSemanticsCallSpec.shape_of_no_callee_call). *)
Record apply_expr : Type := Apply_expr {
  ap_callee : option simple;
  ap_call_kind : call_kind;
  ap_args : list simple;
  ap_continuation : continuation;
  ap_exn_continuation : continuation;
  ap_exn_extra_args : list (simple * flambda_kind);
  ap_args_arity : arity;
  ap_return_arity : arity
}.

(* The simple that a call names for its callee, as a list: one, or none
   where the call has no callee. *)
Definition callee_simples (ap : apply_expr) : list simple :=
  match ap_callee ap with
  | Some callee => [callee]
  | None => []
  end.

(* The extra arguments of the exception continuation of a call, without
   their kinds. *)
Definition exn_extra_simples (ap : apply_expr) : list simple :=
  map fst (ap_exn_extra_args ap).

Definition no_exn_extra_args (ap : apply_expr) : bool :=
  match ap_exn_extra_args ap with
  | [] => true
  | _ :: _ => false
  end.
