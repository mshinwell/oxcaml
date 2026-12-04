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

(* The rules of control flow: what the name of a continuation resolves to,
   the closures of the handlers of a recursive [Let_cont], the choice of an
   arm of a [Switch], and the application of a continuation
   ([apply_cont_value], [apply_continuation]). An exception handler is a
   continuation, and a raise is an application of one; a trap action is not
   executed. The laws that a file of this name held before are in
   FlambdaControlFlowLawsSpec.v.

   In this order: [resolve], what the name of a continuation stands for in
   a state; [rec_closures], the closures of the handlers of a recursive
   [Let_cont]; [find_arm] and [naked_immediate_of_value], for a [Switch];
   [apply_cont_value] and [apply_continuation]; and the rules of the two
   forms of [Let_cont], of [Apply_cont] and of [Switch]
   ([rule_let_cont_non_recursive], [rule_let_cont_recursive],
   [rule_apply_cont], [rule_switch]), the arms of [step] for those forms,
   given names. The compiler has no
   machine: these are the model's own. wellformed/FlambdaTrapSpec.v has
   the second machine, which goes by a stack of exception handlers, and
   the statement that the two agree on a unit run on its own that passes
   the check of traps and whose binders are distinct
   ([stack_agrees_statement]).

   Every definition of this file but the four rules at its end was moved
   here, with its comments and unchanged, from FlambdaSemanticsSpec.v as it
   was before the split, and
   the header above is retained from that file. The account of the whole
   machine is README.md of this folder, section "The machine". The three
   definitions that are written after files of the compiler,
   [tuple_access], [tuple_fields_from] and [detuple], and the attribution
   account that names them are in FlambdaCallSpec.v.

   Read before this file: FlambdaCallSpec.v. Read after it:
   FlambdaSemanticsSpec.v, which has [step]. *)

From Stdlib Require Import ZArith List.
From OxCamlStdlib Require Import OxCamlLogic OxCamlOption OxCamlList.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaMapSpec.
From OxCamlFlambda2 Require Import FlambdaValueSpec FlambdaPrimitiveSpec
  FlambdaHeapSpec FlambdaSubkindSpec.
From OxCamlFlambda2 Require Export FlambdaStateSpec FlambdaEvalSpec
  FlambdaCallSpec.
Import ListNotations.

#[local] Set Warnings "-register-all".

(* What a continuation name stands for: a continuation with no binding is
   a way out of the term. *)
Definition resolve (k : continuation) (conts : cont_env) : cont_value :=
  match lookup k conts with
  | Some c => c
  | None => Outer k
  end.

(* The closures of the handlers of a recursive [Let_cont] defined under
   [vars] and [conts]. *)
Definition rec_closures
    (handlers : list (continuation * continuation_handler)) (vars : env)
    (conts : cont_env) : cont_env :=
  map (fun '(k, h) => (k, Closure h vars conts handlers)) handlers.

Fixpoint find_arm (i : Z) (arms : list (Z * apply_cont)) : option apply_cont :=
  match arms with
  | [] => None
  | (discriminant, ac) :: arms =>
    if Z.eqb i discriminant then Some ac else find_arm i arms
  end.

(* What a [Switch] may be on. *)
Definition naked_immediate_of_value (v : value) : option Z :=
  match v with
  | Value_const (Naked_immediate i) => Some i
  | _ => None
  end.

(* Applying a handler runs it under the environments of its definition,
   with its parameters bound and, for a recursive one, the handlers defined
   with it in scope again. The values must be of the kinds that the
   handler gives its parameters: otherwise there is no step. Applying a
   way out ends execution, whatever the values: a way out is the
   interface of the term, which says nothing of kinds. Applying a
   continuation that has extra arguments applies it to the arguments
   followed by those: so the extra arguments are tested with the others,
   by the handler that they reach. Applying what is left of an
   over-application, to the one value that the full call returned, is
   an indirect call of that value with the arguments that remain; its
   exception continuation is that of the over-application, extra
   arguments included. No variable is bound there, and the kind of the
   value is not tested: a value that can be called is of kind
   [Value]. Applying what the return continuation of code stands for
   ([Return_at]) applies the continuation that the call returns to,
   where the values are of the kinds kept, in number and each in its
   place: otherwise there is no step. So code leaves by a way out, which
   tests nothing, only with values of the kinds of the return arity of
   the call that runs it. Decision D81.

   The values must also be of what the handler states of its
   parameters beyond their kinds ([values_of_subkinds], against
   [hm_params_subkinds]): otherwise there is no step. So a handler is
   not entered with a value of another shape, whichever it is: an
   ordinary one, one of a recursive group, an exception handler, the
   one that a call returns to. Decision D25, at parameters. *)
Fixpoint apply_cont_value (c : cont_value) (vs : list value)
    (statics : static_env) (hp : heap) (rd : read_record)
      {struct c} : step_result :=
  match c with
  | Outer k => Exit k vs hp rd
  | Closure (Handler params metadata handler) def_vars def_conts recursive =>
    if kinds_eqb (map kind_of_value vs) (hm_params_kinds metadata)
    then
      if values_of_subkinds statics vs (hm_params_subkinds metadata)
      then
        match bind_params params vs def_vars with
        | Some handler_vars =>
          Step (State handler handler_vars
            (rec_closures recursive def_vars def_conts ++ def_conts) statics
              hp rd)
        | None => Undefined
        end
      else Undefined
    else Undefined
  | Extra_args c extra => apply_cont_value c (vs ++ extra) statics hp rd
  | Over_application remaining remaining_arity return_arity return_to exn_to =>
    match vs with
    | [v] =>
      run_call
        (fun partial => apply_cont_value return_to [partial] statics hp rd)
        (shape_of_call statics v Indirect_unknown_arity remaining
           remaining_arity return_arity)
        return_arity return_to exn_to statics hp rd
    | _ => Undefined
    end
  | Return_at kinds return_to =>
    if kinds_eqb (map kind_of_value vs) kinds
    then apply_cont_value return_to vs statics hp rd
    else Undefined
  end.

Definition apply_continuation (k : continuation) (vs : list value)
    (conts : cont_env) (statics : static_env) (hp : heap)
      (rd : read_record) : step_result :=
  apply_cont_value (resolve k conts) vs statics hp rd.

(* ======================================================================== *)
(* The rules of [Let_cont], [Apply_cont] and [Switch]                       *)
(* ======================================================================== *)

(* The arms of [step] (FlambdaSemanticsSpec.v) for these forms. *)

(* A non-recursive [Let_cont]: its continuation is bound to the closure of
   its handler under the environments of here; then the body runs. *)
Definition rule_let_cont_non_recursive (k : continuation)
    (h : continuation_handler) (body : expr) (vars : env) (conts : cont_env)
    (statics : static_env) (hp : heap) (rd : read_record) : step_result :=
  Step (State body vars ((k, Closure h vars conts []) :: conts) statics hp rd).

(* A recursive [Let_cont]: each of its continuations is bound to the
   closure of its handler, with all the handlers of the group in scope in
   each ([rec_closures]); then the body runs. It is undefined if one of
   the handlers binds something static ([handlers_bind_statics]). *)
Definition rule_let_cont_recursive
    (handlers : list (continuation * continuation_handler)) (body : expr)
    (vars : env) (conts : cont_env) (statics : static_env) (hp : heap)
    (rd : read_record) : step_result :=
  if handlers_bind_statics handlers then Undefined
  else
    Step
      (State body vars (rec_closures handlers vars conts ++ conts) statics hp
         rd).

(* An [Apply_cont]: what its continuation stands for is applied to the
   values of its arguments ([apply_continuation]). Its trap action is not
   executed. *)
Definition rule_apply_cont (ac : apply_cont) (vars : env) (conts : cont_env)
    (statics : static_env) (hp : heap) (rd : read_record) : step_result :=
  match eval_simples vars (ac_args ac) with
  | Some vs => apply_continuation (ac_continuation ac) vs conts statics hp rd
  | None => Undefined
  end.

(* A [Switch]: the scrutinee must be a naked immediate, and the arm of
   that value is taken, as an [Apply_cont]; where no arm has it, the
   [Switch] is undefined. *)
Definition rule_switch (scrutinee : simple) (arms : list (Z * apply_cont))
    (vars : env) (conts : cont_env) (statics : static_env) (hp : heap)
    (rd : read_record) : step_result :=
  match eval_simple vars scrutinee with
  | Some v =>
    match naked_immediate_of_value v with
    | Some i =>
      match find_arm i arms with
      | Some ac => Step (State (Apply_cont ac) vars conts statics hp rd)
      | None => Undefined
      end
    | None => Undefined
    end
  | None => Undefined
  end.
