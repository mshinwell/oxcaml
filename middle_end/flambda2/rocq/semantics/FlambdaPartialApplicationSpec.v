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

(* What a call comes to when it gives too few or too many arguments.

   This file is to be reviewed: the statements, against
   FlambdaSemanticsCallSpec.shape_of_closure_call, [shape_of_call] and
   [apply_cont_value], which they restate as steps, and against what the
   compiler does with such calls (simplify/simplify_apply_expr.ml,
   [simplify_direct_partial_application] and
   [simplify_direct_over_application]; at run time, [caml_applyN] and
   [caml_curryN]).

   When a call makes a partial application, its return continuation receives
   a value that keeps the closure, arguments and argument arity
   ([apply_partial_statement]). A valid indirect call of unknown arity of
   that value supplies the saved arguments before the new ones
   ([apply_partial_application_statement]). So the two calls are refined by
   the one call ([partial_then_apply_statement]).

   In an over-application the full call takes the first arguments
   ([apply_over_statement]). If it returns one value, that value is called
   with the remaining arguments ([over_application_applied_statement]). The
   over-application is refined by the term that Simplify makes of an
   over-application of a known function ([over_application_split_statement]),
   except that Simplify opens regions around the calls where the function may
   allocate locally, which the model drops, and makes the handler [Invalid]
   where the code does not return one [Value].

   The statements about a call of a closure assume that its code is not
   tupled; FlambdaTupledSpec.v is about calls of tupled code. A call
   evaluates the extra arguments of its exception continuation even
   where it only makes a partial application. The README.md of
   middle_end/flambda2/rocq/ explains the term refinement. *)

From Stdlib Require Import ZArith List.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaCode
  FlambdaContainerTypesSpec
  FlambdaSemanticsSpec FlambdaNominalSpec FlambdaWellFormedSpec
  FlambdaWellKindedSpec.
Import ListNotations.

(* ======================================================================== *)
(* Partial applications                                                     *)
(* ======================================================================== *)

(* A call that gives a closure fewer arguments than its code has
   parameters, of the kinds of its arity and at arities that pass the
   compiler's test [partial_or_over_application], applies its return
   continuation to the partial application of the closure to the
   arguments. *)
Definition apply_partial_statement : Prop :=
  ∀ (ap : apply_expr) (vars : env) (conts : cont_env) (statics : static_env)
    (hp : heap) (rd : read_record)
    (callee : value) (vs extra : list value) (called : code_id)
    (slots : list (value_slot * value)) (c : code),
    eval_callee vars ap = Some callee ->
    eval_simples vars (ap_args ap) = Some vs ->
    eval_simples vars (exn_extra_simples ap) = Some extra ->
    closure_of statics callee = Some (called, slots) ->
    ap_call_kind ap = Indirect_unknown_arity
    ∨ ap_call_kind ap = Direct called ->
    lookup called (static_code statics) = Some c ->
    code_is_tupled c = false ->
    length (ap_args_arity ap) < length (code_params_arity c) ->
    map kind_of_value vs = unarize (ap_args_arity ap) ->
    partial_or_over_application (ap_args_arity ap) (ap_return_arity ap)
      (code_params_arity c) (code_result_arity c)
    = true ->
    step (State (Apply ap) vars conts statics hp rd)
    = apply_continuation (ap_continuation ap)
        [Value_partial_application callee vs (ap_args_arity ap)] conts
        statics hp rd.

(* An indirect call of unknown arity of a partial application, at a
   nonempty arity and with arguments of its kinds, calls the closure
   kept with the arguments kept followed by those of the call. The
   statement assumes that the closure kept is not a partial application. *)
Definition apply_partial_application_statement : Prop :=
  ∀ (ap : apply_expr) (vars : env) (conts : cont_env) (statics : static_env)
    (hp : heap) (rd : read_record)
    (closure : value) (applied vs extra : list value)
    (applied_arity : arity),
    eval_callee vars ap
    = Some (Value_partial_application closure applied applied_arity) ->
    eval_simples vars (ap_args ap) = Some vs ->
    eval_simples vars (exn_extra_simples ap) = Some extra ->
    ap_call_kind ap = Indirect_unknown_arity ->
    ap_args_arity ap <> [] ->
    map kind_of_value vs = unarize (ap_args_arity ap) ->
    partial_application_of closure = None ->
    step (State (Apply ap) vars conts statics hp rd)
    = call_function closure Indirect_unknown_arity (applied ++ vs)
        (applied_arity ++ ap_args_arity ap) (ap_return_arity ap)
        (resolve (ap_continuation ap) conts)
        (with_extra_args (resolve (ap_exn_continuation ap) conts) extra)
        statics hp rd.

(* A call of a partial application is undefined if it is not an
   indirect call of unknown arity, or if its argument arity is empty. *)
Definition apply_partial_application_undefined_statement : Prop :=
  ∀ (ap : apply_expr) (vars : env) (conts : cont_env) (statics : static_env)
    (hp : heap) (rd : read_record)
    (closure : value) (applied : list value) (applied_arity : arity),
    eval_callee vars ap
    = Some (Value_partial_application closure applied applied_arity) ->
    ap_call_kind ap <> Indirect_unknown_arity ∨ ap_args_arity ap = [] ->
    step (State (Apply ap) vars conts statics hp rd) = Undefined.

(* A call of a partial application whose own arguments are not of the
   kinds of its own arity is undefined, as Simplify checks every call
   ([simplify_apply_shared]). Checking the arguments kept and the new
   ones together would let a partial application that no call makes
   hide the mismatch ([malformed_partial_application_statement]). *)
Definition apply_partial_application_kinds_statement : Prop :=
  ∀ (ap : apply_expr) (vars : env) (conts : cont_env) (statics : static_env)
    (hp : heap) (rd : read_record)
    (closure : value) (applied vs : list value) (applied_arity : arity),
    eval_callee vars ap
    = Some (Value_partial_application closure applied applied_arity) ->
    eval_simples vars (ap_args ap) = Some vs ->
    map kind_of_value vs <> unarize (ap_args_arity ap) ->
    step (State (Apply ap) vars conts statics hp rd) = Undefined.

(* A call that gives a closure fewer arguments than its code has
   parameters, whose result is at once called with more arguments, is
   refined by the one call with all the arguments. The statement assumes
   that [p], the parameter of the handler of [k], is not free in the
   arguments of the second call nor in its extra arguments. *)
Definition partial_then_apply_statement : Prop :=
  ∀ (f : simple) (kind : call_kind) (args args' : list simple)
    (k k' exn exn' : continuation)
    (extra extra' : list (simple * flambda_kind)) (p : variable)
    (metadata : handler_metadata)
    (args_arity args_arity' partial_arity return_arity : arity) (vars : env)
    (conts : cont_env) (statics : static_env) (hp : heap) (rd : read_record)
      (callee : value)
    (called : code_id) (slots : list (value_slot * value)) (c : code),
    eval_simple vars f = Some callee ->
    closure_of statics callee = Some (called, slots) ->
    kind = Indirect_unknown_arity ∨ kind = Direct called ->
    lookup called (static_code statics) = Some c ->
    code_is_tupled c = false ->
    length args_arity < length (code_params_arity c) ->
    args_arity' <> [] ->
    ~ var_free_in_simples p args' ->
    ~ var_free_in_simples p (map fst extra') ->
    refines
      (State
         (Let_cont_non_recursive k
            (Handler [p] metadata
               (Apply
                  (Apply_expr (Some (Var p)) Indirect_unknown_arity args' k'
                     exn' extra' args_arity' return_arity)))
            (Apply
               (Apply_expr (Some f) kind args k exn extra args_arity
                  partial_arity)))
         vars conts statics hp rd)
      (State
         (Apply
            (Apply_expr (Some f) kind (args ++ args') k' exn' extra'
               (args_arity ++ args_arity') return_arity))
         vars conts statics hp rd).

(* ======================================================================== *)
(* Over-applications                                                        *)
(* ======================================================================== *)

(* A call that gives a closure more arguments than its code has
   parameters, of the kinds of its arity and at arities that pass
   [partial_or_over_application], is a full call of the code at its
   result arity, with as many arguments as [cardinal_unarized] counts in
   its parameter arity. The full call returns to what is left of the
   application, which keeps the other arguments and the continuations of
   the call; both raise to the exception continuation of the call, with
   its extra arguments. *)
Definition apply_over_statement : Prop :=
  ∀ (ap : apply_expr) (vars : env) (conts : cont_env) (statics : static_env)
    (hp : heap) (rd : read_record)
    (callee : value) (vs extra : list value) (called : code_id)
    (slots : list (value_slot * value)) (c : code),
    eval_callee vars ap = Some callee ->
    eval_simples vars (ap_args ap) = Some vs ->
    eval_simples vars (exn_extra_simples ap) = Some extra ->
    closure_of statics callee = Some (called, slots) ->
    ap_call_kind ap = Indirect_unknown_arity
    ∨ ap_call_kind ap = Direct called ->
    lookup called (static_code statics) = Some c ->
    code_is_tupled c = false ->
    length (code_params_arity c) < length (ap_args_arity ap) ->
    map kind_of_value vs = unarize (ap_args_arity ap) ->
    partial_or_over_application (ap_args_arity ap) (ap_return_arity ap)
      (code_params_arity c) (code_result_arity c)
    = true ->
    step (State (Apply ap) vars conts statics hp rd)
    = call_code callee c
        (firstn (cardinal_unarized (code_params_arity c)) vs)
        (firstn (length (code_params_arity c)) (ap_args_arity ap))
        (code_result_arity c)
        (Over_application
           (skipn (cardinal_unarized (code_params_arity c)) vs)
           (partially_apply (ap_args_arity ap)
              (length (code_params_arity c)))
           (ap_return_arity ap) (resolve (ap_continuation ap) conts)
           (with_extra_args (resolve (ap_exn_continuation ap) conts) extra))
        (with_extra_args (resolve (ap_exn_continuation ap) conts) extra)
        statics hp rd.

(* What is left of an over-application, applied to one value, is an
   indirect call of that value with the arguments that remain; applied
   to none or to several, it is undefined. *)
Definition over_application_applied_statement : Prop :=
  ∀ (remaining : list value) (remaining_arity return_arity : arity)
    (return_to exn_to : cont_value) (vs : list value) (statics : static_env)
      (hp : heap) (rd : read_record),
    apply_cont_value
      (Over_application remaining remaining_arity return_arity return_to
         exn_to)
      vs statics hp rd
    = match vs with
      | [v] =>
        call_function v Indirect_unknown_arity remaining remaining_arity
          return_arity return_to exn_to statics hp rd
      | _ => Undefined
      end.

(* An over-application is refined by the term that splits it, as
   [Simplify_common.split_direct_over_application] does: the full call,
   direct and at the arities of the code, with as many arguments as
   [cardinal_unarized] counts in its parameter arity, whose result the
   handler of [k] calls indirectly with the other arguments. Both calls
   have the exception continuation of the call, with its extra
   arguments. The statement assumes that [k] is not that continuation,
   and that [p], the parameter of the handler, is not free in the other
   arguments nor in the extra arguments. *)
(* CR-someday mshinwell: [over_application_split_statement] puts no condition on
   the handler of [k] where the result arity of the code is not one [Value]: the
   over-application is undefined there. *)
Definition over_application_split_statement : Prop :=
  ∀ (f : simple) (kind : call_kind) (args args' : list simple)
    (k k' exn' : continuation) (extra : list (simple * flambda_kind))
    (p : variable)
    (args_arity args_arity' return_arity : arity) (vars : env)
    (conts : cont_env) (statics : static_env) (hp : heap) (rd : read_record)
      (callee : value)
    (called : code_id) (slots : list (value_slot * value)) (c : code),
    eval_simple vars f = Some callee ->
    closure_of statics callee = Some (called, slots) ->
    lookup called (static_code statics) = Some c ->
    (* CR-someday mshinwell: This premise leaves out over-applications of
       tupled code; FlambdaTupledSpec.v states their steps but not their
       split. *)
    code_is_tupled c = false ->
    length args_arity = length (code_params_arity c) ->
    length args = cardinal_unarized (code_params_arity c) ->
    args_arity' <> [] ->
    k <> exn' ->
    ~ var_free_in_simples p args' ->
    ~ var_free_in_simples p (map fst extra) ->
    refines
      (State
         (Apply
            (Apply_expr (Some f) kind (args ++ args') k' exn' extra
               (args_arity ++ args_arity') return_arity))
         vars conts statics hp rd)
      (State
         (Let_cont_non_recursive k
            (Handler [p] (make_handler_metadata [Value])
               (Apply
                  (Apply_expr (Some (Var p)) Indirect_unknown_arity args' k'
                     exn' extra args_arity' return_arity)))
            (Apply
               (Apply_expr (Some f) (Direct called) args k exn' extra
                  (code_params_arity c) (code_result_arity c))))
         vars conts statics hp rd).

(* ======================================================================== *)
(* Two examples                                                             *)
(* ======================================================================== *)

(* [first x y] is [x], and [identity x] is [x]; both are bound
   statically. *)
Section Examples.

Let x : variable := 1%positive.
Let y : variable := 2%positive.
Let my_closure : variable := 3%positive.
Let partial : variable := 4%positive.
Let ret : continuation := 1%positive.
Let exn : continuation := 2%positive.
Let done : continuation := 1%positive.
Let error : continuation := 2%positive.
Let apply_rest : continuation := 3%positive.

Definition one_value : arity := [Singleton Value].

Definition first_code : code :=
  Code [x; y] my_closure ret exn
    (make_code_metadata [Singleton Value; Singleton Value] one_value)
    (Apply_cont (Apply_cont_expr ret [Var x] None)).

Definition identity_code : code :=
  Code [x] my_closure ret exn (make_code_metadata one_value one_value)
    (Apply_cont (Apply_cont_expr ret [Var x] None)).

Definition first_code_id : code_id := 1%positive.
Definition identity_code_id : code_id := 2%positive.
Definition first_symbol : symbol := 1%positive.
Definition identity_symbol : symbol := 2%positive.

Definition example_bindings : list static_binding :=
  [Bind_code first_code_id first_code;
   Bind_code identity_code_id identity_code;
   Bind_symbol first_symbol (Static_const_set_of_closures first_code_id []);
   Bind_symbol identity_symbol
     (Static_const_set_of_closures identity_code_id [])].

(* This unit calls [first 1], then applies its result to [2]. *)
Definition partial_example : expr :=
  Let_static example_bindings
    (Let_cont_non_recursive apply_rest
       (Handler [partial] (make_handler_metadata [Value])
          (Apply
             (Apply_expr (Some (Var partial)) Indirect_unknown_arity
                [Const (Tagged_immediate 2)] done error [] one_value
                one_value)))
       (Apply
          (Apply_expr (Some (Symbol first_symbol)) Indirect_unknown_arity
             [Const (Tagged_immediate 1)] apply_rest error [] one_value
             one_value))).

(* [identity first 1 2]: [identity] is given three arguments and has one
   parameter, so it is called with [first], and its result with the two
   that remain. *)
Definition over_example : expr :=
  Let_static example_bindings
    (Apply
       (Apply_expr (Some (Symbol identity_symbol)) Indirect_unknown_arity
          [Symbol first_symbol; Const (Tagged_immediate 1);
           Const (Tagged_immediate 2)]
          done error []
          [Singleton Value; Singleton Value; Singleton Value] one_value)).

(* Run on their own, both return 1. *)
Definition examples_run_statement : Prop :=
  ∀ e : expr,
    e ∈ [partial_example; over_example] ->
    behaves (State e [] [] empty_static_env empty_heap no_reads)
      (Exits done [Value_const (Tagged_immediate 1)] empty_heap).

(* Both are well-formed units, and pass the check of kinds. *)
Definition examples_well_formed_statement : Prop :=
  ∀ e : expr,
    e ∈ [partial_example; over_example] ->
    well_formed_unit (Unit_interface done error) e = true
    ∧ well_kinded_unit [] done error e = true.

(* A partial application that no call makes: it keeps one argument, at
   an arity with no parameter. Called with no argument at an arity of one
   [Value], it would give [identity] one [Value] for its one parameter if
   the arguments kept and the new ones were checked together. The call
   is undefined, as its own arguments are not of the kinds of its arity. *)
Definition malformed_partial_application_statement : Prop :=
  step
    (State
       (Apply
          (Apply_expr (Some (Var partial)) Indirect_unknown_arity [] done error
             [] one_value one_value))
       [(partial,
         Value_partial_application (Value_closure identity_code_id [])
           [Value_const (Tagged_immediate 5)] [])]
       []
       (Static_env [(identity_code_id, identity_code)] []) empty_heap no_reads)
  = Undefined.

(* [raise x] raises [x]. The machine does not execute the trap action
   [Pop]. *)
Definition raise_code : code :=
  Code [x] my_closure ret exn (make_code_metadata one_value one_value)
    (Apply_cont
       (Apply_cont_expr exn [Var x] (Some (Pop exn (Some Regular))))).

Definition raise_code_id : code_id := 3%positive.
Definition raiser_code_id : code_id := 4%positive.
Definition raise_symbol : symbol := 3%positive.
Definition raiser_symbol : symbol := 4%positive.

(* [raiser x] returns [raise]. *)
Definition raiser_code : code :=
  Code [x] my_closure ret exn (make_code_metadata one_value one_value)
    (Apply_cont (Apply_cont_expr ret [Symbol raise_symbol] None)).

Definition raising_bindings : list static_binding :=
  [Bind_code raise_code_id raise_code;
   Bind_code raiser_code_id raiser_code;
   Bind_symbol raise_symbol (Static_const_set_of_closures raise_code_id []);
   Bind_symbol raiser_symbol
     (Static_const_set_of_closures raiser_code_id [])].

(* The callee is given two arguments, of which its code takes one; the
   exception continuation of the call has one extra argument, 9. *)
Definition over_raising (callee : symbol) (first second : Z) : expr :=
  Let_static raising_bindings
    (Apply
       (Apply_expr (Some (Symbol callee)) Indirect_unknown_arity
          [Const (Tagged_immediate first); Const (Tagged_immediate second)]
          done error
          [(Const (Tagged_immediate 9), Value)]
          [Singleton Value; Singleton Value] one_value)).

(* [raise 7 2] raises 7 in the full call, and [raiser 1 5] raises 5 in
   the call of its result: both leave by the exception continuation,
   with the exception followed by the extra argument. *)
Definition over_raises_statement : Prop :=
  behaves
    (State (over_raising raise_symbol 7 2) [] [] empty_static_env empty_heap
       no_reads)
    (Exits error
       [Value_const (Tagged_immediate 7); Value_const (Tagged_immediate 9)]
         empty_heap)
  ∧ behaves
    (State (over_raising raiser_symbol 1 5) [] [] empty_static_env empty_heap
       no_reads)
      (Exits error
         [Value_const (Tagged_immediate 5);
          Value_const (Tagged_immediate 9)] empty_heap).

End Examples.

(* A call whose extra arguments of its exception continuation have no
   value is undefined, even one that would make a partial application
   and so would not use them. *)
Definition apply_extra_undefined_statement : Prop :=
  ∀ (ap : apply_expr) (vars : env) (conts : cont_env) (statics : static_env)
    (hp : heap) (rd : read_record),
    eval_simples vars (exn_extra_simples ap) = None ->
    step (State (Apply ap) vars conts statics hp rd) = Undefined.
