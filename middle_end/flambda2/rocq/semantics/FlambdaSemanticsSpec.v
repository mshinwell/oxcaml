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

(* How a term of Flambda 2 runs, and when two terms behave alike. This file
   defines the rules of [Apply] and [Invalid], the step function [step] of
   the machine, [run], the behaviours of a state, and equivalence and
   refinement. The README.md of middle_end/flambda2/rocq/ explains these
   terms, and the section "The machine" of semantics/README.md gives the
   whole account of the machine. *)

(* The following attribution account is retained from this file before it was
   split. In that account, 'this file' and 'the rest of the file' mean the
   pre-split FlambdaSemanticsSpec.v. The three definitions it names,
   [tuple_access], [tuple_fields_from] and [detuple], are now in
   FlambdaCallSpec.v, moved there with their comments unchanged. The five
   files of the split retain this file's former header. *)

(* Parts of this file are written after parts of two files of the compiler;
   the file as a whole transcribes none. [tuple_access] is the kind of block
   access that [project_tuple] builds in
   middle_end/flambda2/simplify/simplify_common.ml: values, the tag 0, the
   size of the tuple, any value as the kind of a field; and the load that
   [tuple_fields_from] evaluates is the immutable load at it that the same
   function builds. In [detuple], the arity that results is the one that
   [simplify_direct_tuple_application] builds in
   middle_end/flambda2/simplify/simplify_apply_expr.ml: as many values as
   the tuple has components, then the arity of the call less its first
   parameter. The rest of the file, the abstract machine and what it means
   for two terms to behave alike, is not a transcription: where one of its
   comments names a file of the compiler, it says what the compiler does
   there, or quotes it.

   The header above is that of
   middle_end/flambda2/simplify/simplify_common.ml,
   the first of the files of the compiler of which this file transcribes
   parts. The others:
   - middle_end/flambda2/simplify/simplify_apply_expr.ml,
     whose header differs from the one above; its lines of authors and
     of copyright:
(*                       Pierre Chambart, OCamlPro                        *)
(*           Mark Shinwell and Leo White, Jane Street Europe              *)
(*   Copyright 2013--2020 OCamlPro SAS                                    *)
(*   Copyright 2014--2020 Jane Street Group LLC                           *)
   *)

From Stdlib Require Import ZArith List.
From OxCamlStdlib Require Import OxCamlLogic OxCamlOption OxCamlList.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaMapSpec.
From OxCamlFlambda2 Require Export FlambdaValueSpec FlambdaPrimitiveSpec
  FlambdaHeapSpec FlambdaSubkindSpec.
From OxCamlFlambda2 Require Export FlambdaStateSpec FlambdaEvalSpec
  FlambdaCallSpec FlambdaControlFlowSpec.
Import ListNotations.

#[local] Set Warnings "-register-all".

(* The value of the callee of a call, where the call names one. *)
Definition eval_callee (vars : env) (ap : apply_expr) : option value :=
  match ap_callee ap with
  | Some callee => eval_simple vars callee
  | None => None
  end.

(* A call of [callee]: [shape_of_call] gives the shape of the call and
   [run_call] runs it, passing a partial application to the return
   continuation [return_to]. *)
Definition call_function (callee : value) (kind : call_kind)
    (vs : list value) (args_arity return_arity : arity)
    (return_to exn_to : cont_value) (statics : static_env)
      (hp : heap) (rd : read_record) : step_result :=
  run_call (fun partial => apply_cont_value return_to [partial] statics hp rd)
    (shape_of_call statics callee kind vs args_arity return_arity)
    return_arity return_to exn_to statics hp rd.

(* A call with no callee: [shape_of_no_callee_call] gives the shape of the
   call, never a partial application, and [run_call] runs it. *)
Definition call_no_callee (kind : call_kind) (vs : list value)
    (args_arity return_arity : arity) (return_to exn_to : cont_value)
    (statics : static_env) (hp : heap) (rd : read_record) : step_result :=
  run_call (fun _ => Undefined)
    (shape_of_no_callee_call statics kind vs args_arity) return_arity
    return_to exn_to statics hp rd.

(* The rule of [Apply]: it evaluates the arguments, the extra arguments of
   the exception continuation and the callee, if there is one. If all have
   values, it resolves both continuations and makes the call. *)
Definition rule_apply (ap : apply_expr) (vars : env) (conts : cont_env)
    (statics : static_env) (hp : heap) (rd : read_record) : step_result :=
  match ap_callee ap with
  | Some callee_simple =>
    match
      eval_simple vars callee_simple, eval_simples vars (ap_args ap),
      eval_simples vars (exn_extra_simples ap)
    with
    | Some callee, Some vs, Some extra =>
      call_function callee (ap_call_kind ap) vs (ap_args_arity ap)
        (ap_return_arity ap) (resolve (ap_continuation ap) conts)
        (with_extra_args (resolve (ap_exn_continuation ap) conts) extra)
        statics hp rd
    | _, _, _ => Undefined
    end
  | None =>
    match
      eval_simples vars (ap_args ap),
      eval_simples vars (exn_extra_simples ap)
    with
    | Some vs, Some extra =>
      call_no_callee (ap_call_kind ap) vs (ap_args_arity ap)
        (ap_return_arity ap) (resolve (ap_continuation ap) conts)
        (with_extra_args (resolve (ap_exn_continuation ap) conts) extra)
        statics hp rd
    | _, _ => Undefined
    end
  end.

(* [Invalid] has no step: reaching it is undefined behaviour. *)
Definition rule_invalid : step_result := Undefined.

(* One step of the machine: the rule for the form of the state's expression,
   which comes to [Step], [Exit] or [Undefined]. There is no call stack. A
   raise applies the exception continuation; trap actions are not executed. *)
Definition step (s : state) : step_result :=
  match s with
  | State (Let x kind defining_expr body) vars conts statics hp rd =>
    rule_let x kind defining_expr body vars conts statics hp rd
  | State (Let_set_of_closures bound_vars function_decls value_slots body)
      vars conts statics hp rd =>
    rule_let_set_of_closures bound_vars function_decls value_slots body vars
      conts statics hp rd
  | State (Let_static bindings body) vars conts statics hp rd =>
    rule_let_static bindings body vars conts statics hp rd
  | State (Let_cont_non_recursive k h body) vars conts statics hp rd =>
    rule_let_cont_non_recursive k h body vars conts statics hp rd
  | State (Let_cont_recursive handlers body) vars conts statics hp rd =>
    rule_let_cont_recursive handlers body vars conts statics hp rd
  | State (Apply ap) vars conts statics hp rd =>
    rule_apply ap vars conts statics hp rd
  | State (Apply_cont ac) vars conts statics hp rd =>
    rule_apply_cont ac vars conts statics hp rd
  | State (Switch scrutinee arms) vars conts statics hp rd =>
    rule_switch scrutinee arms vars conts statics hp rd
  | State Invalid _ _ _ _ _ => rule_invalid
  end.

(* At most [fuel] steps: the state reached, or how execution ended. *)
Fixpoint run (fuel : nat) (s : state) : step_result :=
  match fuel with
  | O => Step s
  | S fuel =>
    match step s with
    | Step s' => run fuel s'
    | result => result
    end
  end.

(* ======================================================================== *)
(* Behaviours                                                               *)
(* ======================================================================== *)

(* What a run of a state comes to: an exit through a continuation, with
   values and a heap; going wrong; or divergence. *)
Inductive behaviour : Type :=
  | Exits (k : continuation) (vs : list value) (hp : heap)
  | Goes_wrong
  | Diverges.

(* For [Exits], some run of [s] ends in an exit with the given continuation,
   values and heap, whatever its read record. For [Goes_wrong], some run ends
   in [Undefined]. For [Diverges], [run] reaches a state at every fuel. *)
Definition behaves (s : state) (b : behaviour) : Prop :=
  match b with
  | Exits k vs hp =>
    ∃ (fuel : nat) (rd : read_record), run fuel s = Exit k vs hp rd
  | Goes_wrong => ∃ fuel : nat, run fuel s = Undefined
  | Diverges => ∀ fuel : nat, ∃ s' : state, run fuel s = Step s'
  end.

(* Two states are equivalent when they have the same behaviours. *)
Definition equivalent (s s' : state) : Prop :=
  ∀ b : behaviour, behaves s b <-> behaves s' b.

(* Every exit of the source is an exit of the target with the same
   continuation, values and heap. If the target exits or goes wrong, the
   source has that behaviour or goes wrong. [refines] implies
   [refines_up_to_locations], the relation of decision D40. *)
(* CR mshinwell: An exit does not carry the static environment of the
   state that exits, and a symbol is a value whether it is bound or
   not. So a target may exit with a symbol that it never binds, and
   refine a source that binds it:
   FlambdaExitBoundSpec.refined_exit_unbound_statement has such a
   pair. Of a unit run from its imports and the empty heap, what says
   that the symbols at its exit are bound is three tests of the unit
   (FlambdaExitBoundSpec.unit_refines_exits_bound_statement joins them
   to a refinement of two such units), and they do not say what a
   symbol is bound to. The comparison that is intended is of exits
   that carry their static environments, with a symbol followed to
   what it is bound to. The relation of decision D40
   (FlambdaUpToLocationsSpec.refines_up_to_locations) is not that
   comparison: it follows no symbol and reads no static environment.
   Decision D57. *)
Definition refines (source target : state) : Prop :=
  (∀ (k : continuation) (vs : list value) (hp : heap),
    behaves source (Exits k vs hp) -> behaves target (Exits k vs hp))
  ∧ (∀ b : behaviour,
      b <> Diverges ->
      behaves target b -> behaves source b ∨ behaves source Goes_wrong).

(* [equivalent] of two expressions, under all environments. *)
Definition expr_equivalent (e e' : expr) : Prop :=
  ∀ (vars : env) (conts : cont_env) (statics : static_env) (hp : heap)
    (rd : read_record),
    equivalent (State e vars conts statics hp rd)
      (State e' vars conts statics hp rd).

(* [refines] of two expressions, under all environments. *)
Definition expr_refines (source target : expr) : Prop :=
  ∀ (vars : env) (conts : cont_env) (statics : static_env) (hp : heap)
    (rd : read_record),
    refines (State source vars conts statics hp rd)
      (State target vars conts statics hp rd).
