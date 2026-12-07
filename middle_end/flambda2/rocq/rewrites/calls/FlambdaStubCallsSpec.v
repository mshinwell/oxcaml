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

(* Two rewrites that make indirect some direct calls in the code of a stub.

   This file is to be reviewed: the two rewrites and what they are made
   of, against what Simplify does (below), and the statements. Of the
   second rewrite also: the test of a call ([full_call_of_b]), what is
   known in the code of a stub ([demote_full_in_stubs]), and what its
   laws suppose of the static environment ([statics_know_signatures]).
   The last six statements are computed examples.

   What Simplify does (discrepancy C3-11). Unless the flag
   -flambda2-simplify-stubs is given (driver/oxcaml_flags.ml), Simplify
   simplifies the code of a stub only where the code is bound
   (simplify/simplify_static_const.ml), with [my_closure] of unknown type
   (simplify/simplify_set_of_closures.ml, [dacc_inside_function]). There a
   direct call whose callee is projected from [my_closure] becomes an
   indirect call of known arity if it names code of the unit that is
   neither a stub nor a newer version of other code
   (simplify/simplify_apply_expr.ml,
   [simplify_function_call_where_callee's_type_unavailable]).

   [demote_stub_calls] makes calls of unknown arity of the direct calls
   that have a callee and name code that the unit binds and that is not a
   stub; the validation does not apply it. [demote_full_stub_calls] makes
   such a call a call of known arity if the code named is bound in the
   group of bindings of the stub or in a group around it and the call
   passes [full_call_of_b] for that code. The validation applies it to the
   term before. Neither rewrite reads [cm_newer_version_of]; the test tool
   makes no code a newer version of other code. Both rewrites refine under
   all environments, whatever code is marked as a stub, and commute with
   renaming. The laws of the parts of the second assume
   [statics_know_signatures], which a group of bindings provides and a step
   keeps. The README.md of middle_end/flambda2/rocq/ explains the terms
   refines, under all environments and the validation. The proofs are in
   FlambdaStubCallsProofs.v, which needs no review. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaCode
  FlambdaContainerTypesSpec
  FlambdaValueSpec FlambdaSemanticsSpec FlambdaNominalSpec
  FlambdaNormaliseSpec.
Import ListNotations.

(* ======================================================================== *)
(* The rewrite                                                              *)
(* ======================================================================== *)

(* The id of the code that a static binding binds, if it is not a
   stub. *)
Definition binding_non_stub_code (binding : static_binding) : list code_id :=
  match binding with
  | Bind_code id c => if code_is_stub c then [] else [id]
  | Bind_deleted_code _ | Bind_symbol _ _ => []
  end.

(* The ids of the code that an expression binds and that is not a stub,
   in handlers too. It does not look into the body of code: a call cannot
   enter a body that binds statics (FlambdaSemanticsCallSpec.call_code). *)
Fixpoint non_stub_code (e : expr) : list code_id :=
  match e with
  | Let _ _ _ body | Let_set_of_closures _ _ _ body => non_stub_code body
  | Let_static bindings body =>
    flat_map binding_non_stub_code bindings ++ non_stub_code body
  | Let_cont_non_recursive _ h body =>
    handler_non_stub_code h ++ non_stub_code body
  | Let_cont_recursive handlers body =>
    flat_map (fun '(_, h) => handler_non_stub_code h) handlers
    ++ non_stub_code body
  | Apply _ | Apply_cont _ | Switch _ _ | Invalid => []
  end
with handler_non_stub_code (h : continuation_handler) : list code_id :=
  match h with
  | Handler _ _ handler => non_stub_code handler
  end.

(* A direct call that names one of the code ids given, and that has a
   callee, is made indirect; any other call is left. *)
Definition demote_call (ids : list code_id) (ap : apply_expr) : apply_expr :=
  match ap_call_kind ap, ap_callee ap with
  | Direct code, Some _ =>
    if among code ids
    then
      Apply_expr (ap_callee ap) Indirect_unknown_arity (ap_args ap)
        (ap_continuation ap)
        (ap_exn_continuation ap) (ap_exn_extra_args ap) (ap_args_arity ap)
        (ap_return_arity ap)
    else ap
  | Direct _, None | Indirect_unknown_arity, _ | Indirect_known_arity _, _ =>
    ap
  end.

(* [demote_call] at every call of an expression, in handlers too. It
   leaves static bindings as they are. *)
Fixpoint demote_calls (ids : list code_id) (e : expr) : expr :=
  match e with
  | Let x kind d body => Let x kind d (demote_calls ids body)
  | Let_set_of_closures xs decls slots body =>
    Let_set_of_closures xs decls slots (demote_calls ids body)
  | Let_static bindings body => Let_static bindings (demote_calls ids body)
  | Let_cont_non_recursive k h body =>
    Let_cont_non_recursive k (demote_calls_in_handler ids h)
      (demote_calls ids body)
  | Let_cont_recursive handlers body =>
    Let_cont_recursive
      (map (fun '(k, h) => (k, demote_calls_in_handler ids h)) handlers)
      (demote_calls ids body)
  | Apply ap => Apply (demote_call ids ap)
  | Apply_cont _ | Switch _ _ | Invalid => e
  end
with demote_calls_in_handler (ids : list code_id) (h : continuation_handler)
    : continuation_handler :=
  match h with
  | Handler params metadata handler =>
    Handler params metadata (demote_calls ids handler)
  end.

Definition demote_calls_in_code (ids : list code_id) (c : code) : code :=
  match c with
  | Code params my_closure ret exn metadata body =>
    Code params my_closure ret exn metadata (demote_calls ids body)
  end.

(* [demote_calls] in the code of a stub that a static binding binds. Code
   that is not a stub is left. *)
Definition demote_in_stub_binding (ids : list code_id)
    (binding : static_binding) : static_binding :=
  match binding with
  | Bind_code id c =>
    if code_is_stub c then Bind_code id (demote_calls_in_code ids c)
    else binding
  | Bind_deleted_code _ | Bind_symbol _ _ => binding
  end.

(* [demote_calls] in the code of each stub that an expression binds, in
   handlers too. Everything that is not the code of a stub is left. *)
Fixpoint demote_in_stubs (ids : list code_id) (e : expr) : expr :=
  match e with
  | Let x kind d body => Let x kind d (demote_in_stubs ids body)
  | Let_set_of_closures xs decls slots body =>
    Let_set_of_closures xs decls slots (demote_in_stubs ids body)
  | Let_static bindings body =>
    Let_static (map (demote_in_stub_binding ids) bindings)
      (demote_in_stubs ids body)
  | Let_cont_non_recursive k h body =>
    Let_cont_non_recursive k (demote_in_stubs_of_handler ids h)
      (demote_in_stubs ids body)
  | Let_cont_recursive handlers body =>
    Let_cont_recursive
      (map (fun '(k, h) => (k, demote_in_stubs_of_handler ids h)) handlers)
      (demote_in_stubs ids body)
  | Apply _ | Apply_cont _ | Switch _ _ | Invalid => e
  end
with demote_in_stubs_of_handler (ids : list code_id)
    (h : continuation_handler) : continuation_handler :=
  match h with
  | Handler params metadata handler =>
    Handler params metadata (demote_in_stubs ids handler)
  end.

(* In the code of each stub of a unit, the direct calls that have a
   callee and name code that the unit binds and that is not a stub are
   made indirect. *)
Definition demote_stub_calls (e : expr) : expr :=
  demote_in_stubs (non_stub_code e) e.

(* ======================================================================== *)
(* The statements                                                           *)
(* ======================================================================== *)

(* A call that has a step has the same step once demoted, whatever the
   code ids given and the environments. *)
Definition demote_call_step_statement : Prop :=
  ∀ (ids : list code_id) (ap : apply_expr) (vars : env) (conts : cont_env)
    (statics : static_env) (hp : heap) (rd : read_record),
    step (State (Apply ap) vars conts statics hp rd) <> Undefined ->
    step (State (Apply (demote_call ids ap)) vars conts statics hp rd)
    = step (State (Apply ap) vars conts statics hp rd).

(* An expression with its calls demoted refines the expression, under
   all environments, whatever the code ids given. *)
Definition demote_calls_refines_statement : Prop :=
  ∀ (ids : list code_id) (e : expr), expr_refines e (demote_calls ids e).

(* So does an expression with the calls of the code of its stubs
   demoted. *)
Definition demote_in_stubs_refines_statement : Prop :=
  ∀ (ids : list code_id) (e : expr), expr_refines e (demote_in_stubs ids e).

Definition demote_stub_calls_refines_statement : Prop :=
  ∀ e : expr, expr_refines e (demote_stub_calls e).

(* The rewrite commutes with renaming, which renames no code id and
   keeps what code is annotated with. *)
Definition demote_stub_calls_equivariant_statement : Prop :=
  ∀ (r : renaming) (e : expr),
    demote_stub_calls (rename_expr r e) = rename_expr r (demote_stub_calls e).

(* ======================================================================== *)
(* The rewrite that makes a call of known arity                             *)
(* ======================================================================== *)

(* Whether a direct call of the code [c] may be made a call of known
   arity: the code is neither a stub nor tupled, and the arity of the
   arguments of the call has as many groups as the arity of the parameters
   of the code, and one at least. Groups are counted, not arguments or
   parameter variables. *)
Definition full_call_of_b (ap : apply_expr) (c : code) : bool :=
  negb (code_is_stub c)
  && negb (code_is_tupled c)
  && match ap_args_arity ap with [] => false | _ :: _ => true end
  && Nat.eqb (length (ap_args_arity ap)) (length (code_params_arity c)).

(* A direct call that has a callee, names code that is known, and passes
   [full_call_of_b] is made a call of known arity that lists no code. Any
   other call is left. *)
(* CR-someday mshinwell: [demote_full_call] asks nothing of where the callee
   comes from, nor whether the code named is a newer version of other code.
   Where Simplify keeps such a call direct, the validation of the unit may
   fail. *)
Definition demote_full_call (known : list (code_id * code))
    (ap : apply_expr) : apply_expr :=
  match ap_call_kind ap, ap_callee ap with
  | Direct called, Some _ =>
    match lookup called known with
    | Some c =>
      if full_call_of_b ap c
      then
        Apply_expr (ap_callee ap) (Indirect_known_arity None) (ap_args ap)
          (ap_continuation ap) (ap_exn_continuation ap)
          (ap_exn_extra_args ap) (ap_args_arity ap) (ap_return_arity ap)
      else ap
    | None => ap
    end
  | Direct _, None | Indirect_unknown_arity, _ | Indirect_known_arity _, _ =>
    ap
  end.

(* [demote_full_call] at every call of an expression, in handlers too.
   It leaves static bindings as they are. *)
Fixpoint demote_full_calls (known : list (code_id * code)) (e : expr)
    : expr :=
  match e with
  | Let x kind d body => Let x kind d (demote_full_calls known body)
  | Let_set_of_closures xs decls slots body =>
    Let_set_of_closures xs decls slots (demote_full_calls known body)
  | Let_static bindings body =>
    Let_static bindings (demote_full_calls known body)
  | Let_cont_non_recursive k h body =>
    Let_cont_non_recursive k (demote_full_calls_in_handler known h)
      (demote_full_calls known body)
  | Let_cont_recursive handlers body =>
    Let_cont_recursive
      (map (fun '(k, h) => (k, demote_full_calls_in_handler known h))
         handlers)
      (demote_full_calls known body)
  | Apply ap => Apply (demote_full_call known ap)
  | Apply_cont _ | Switch _ _ | Invalid => e
  end
with demote_full_calls_in_handler (known : list (code_id * code))
    (h : continuation_handler) : continuation_handler :=
  match h with
  | Handler params metadata handler =>
    Handler params metadata (demote_full_calls known handler)
  end.

Definition demote_full_calls_in_code (known : list (code_id * code))
    (c : code) : code :=
  match c with
  | Code params my_closure ret exn metadata body =>
    Code params my_closure ret exn metadata (demote_full_calls known body)
  end.

(* [demote_full_calls] in the code of a stub that a static binding
   binds. Code that is not a stub is left. *)
Definition demote_full_in_stub_binding (known : list (code_id * code))
    (binding : static_binding) : static_binding :=
  match binding with
  | Bind_code id c =>
    if code_is_stub c
    then Bind_code id (demote_full_calls_in_code known c)
    else binding
  | Bind_deleted_code _ | Bind_symbol _ _ => binding
  end.

(* [demote_full_calls] in the code of each stub that an expression
   binds, in handlers too. Each group of bindings adds its code to
   [known] (FlambdaNormaliseSpec.codes_of). *)
Fixpoint demote_full_in_stubs (known : list (code_id * code)) (e : expr)
    : expr :=
  match e with
  | Let x kind d body => Let x kind d (demote_full_in_stubs known body)
  | Let_set_of_closures xs decls slots body =>
    Let_set_of_closures xs decls slots (demote_full_in_stubs known body)
  | Let_static bindings body =>
    let known := codes_of bindings known in
    Let_static (map (demote_full_in_stub_binding known) bindings)
      (demote_full_in_stubs known body)
  | Let_cont_non_recursive k h body =>
    Let_cont_non_recursive k (demote_full_in_stubs_of_handler known h)
      (demote_full_in_stubs known body)
  | Let_cont_recursive handlers body =>
    Let_cont_recursive
      (map (fun '(k, h) => (k, demote_full_in_stubs_of_handler known h))
         handlers)
      (demote_full_in_stubs known body)
  | Apply _ | Apply_cont _ | Switch _ _ | Invalid => e
  end
with demote_full_in_stubs_of_handler (known : list (code_id * code))
    (h : continuation_handler) : continuation_handler :=
  match h with
  | Handler params metadata handler =>
    Handler params metadata (demote_full_in_stubs known handler)
  end.

(* In the code of each stub of a unit, a direct call that has a callee is
   made a call of known arity if the code it names is bound in the group
   of the stub or in a group around it and the call passes
   [full_call_of_b]. *)
(* CR-someday mshinwell: [demote_full_stub_calls] leaves direct a call whose
   code is not bound in the group of the stub or a group around it, or that
   fails [full_call_of_b]. Where Simplify demotes such a call, the validation
   of the unit may fail. *)
Definition demote_full_stub_calls (e : expr) : expr :=
  demote_full_in_stubs [] e.

(* ======================================================================== *)
(* What that rewrite supposes of the static environment                     *)
(* ======================================================================== *)

(* What the meaning of a call of known arity asks of the code of its
   callee: the arity of its parameters and whether it is tupled. The
   rewrite also reads whether code is a stub; no call reads it. *)
Definition same_signature (c c' : code) : Prop :=
  code_params_arity c' = code_params_arity c
  ∧ code_is_tupled c' = code_is_tupled c.

(* The static environment binds each code id that is known to code with
   the signature of the code known. *)
Definition statics_know_signatures (known : list (code_id * code))
    (statics : static_env) : Prop :=
  ∀ (id : code_id) (c : code),
    lookup id known = Some c ->
    ∃ c' : code,
      lookup id (static_code statics) = Some c' ∧ same_signature c c'.

(* A step keeps it: a step only adds to the static environment, and a
   code id is bound once. *)
Definition statics_know_signatures_step_statement : Prop :=
  ∀ (known : list (code_id * code)) (s s' : state),
    statics_know_signatures known (state_statics s) ->
    step s = Step s' ->
    statics_know_signatures known (state_statics s').

(* If a group of bindings, evaluated as it is or after the rewrite with
   any [known'] in a static environment that knows the signatures of
   [known], gives a static environment, that one knows those of the group
   too. *)
Definition group_knows_signatures_statement : Prop :=
  ∀ (known known' : list (code_id * code)) (vars : env)
    (bindings : list static_binding) (statics extended : static_env),
    statics_know_signatures known statics ->
    eval_static_bindings vars bindings statics = Some extended
    ∨ eval_static_bindings vars
        (map (demote_full_in_stub_binding known') bindings) statics
      = Some extended ->
    statics_know_signatures (codes_of bindings known) extended.

(* ======================================================================== *)
(* The statements of that rewrite                                           *)
(* ======================================================================== *)

(* A call that has a step has the same step once demoted, where the
   static environment knows the signatures of the code known. *)
Definition demote_full_call_step_statement : Prop :=
  ∀ (known : list (code_id * code)) (ap : apply_expr) (vars : env)
    (conts : cont_env) (statics : static_env) (hp : heap)
    (rd : read_record),
    statics_know_signatures known statics ->
    step (State (Apply ap) vars conts statics hp rd) <> Undefined ->
    step (State (Apply (demote_full_call known ap)) vars conts statics hp rd)
    = step (State (Apply ap) vars conts statics hp rd).

(* An expression with its calls demoted refines the expression, in a
   state whose static environment knows the signatures of the code
   known. *)
Definition demote_full_calls_refines_statement : Prop :=
  ∀ (known : list (code_id * code)) (e : expr) (vars : env)
    (conts : cont_env) (statics : static_env) (hp : heap)
    (rd : read_record),
    statics_know_signatures known statics ->
    refines (State e vars conts statics hp rd)
      (State (demote_full_calls known e) vars conts statics hp rd).

(* So does an expression with the calls of the code of its stubs
   demoted. *)
Definition demote_full_in_stubs_refines_statement : Prop :=
  ∀ (known : list (code_id * code)) (e : expr) (vars : env)
    (conts : cont_env) (statics : static_env) (hp : heap)
    (rd : read_record),
    statics_know_signatures known statics ->
    refines (State e vars conts statics hp rd)
      (State (demote_full_in_stubs known e) vars conts statics hp rd).

(* The rewrite of a unit starts with nothing known, so it refines the
   unit under all environments with no assumption. *)
Definition demote_full_stub_calls_refines_statement : Prop :=
  ∀ e : expr, expr_refines e (demote_full_stub_calls e).

(* The rewrite commutes with renaming, which renames no code id and
   keeps what code is annotated with. *)
Definition demote_full_stub_calls_equivariant_statement : Prop :=
  ∀ (r : renaming) (e : expr),
    demote_full_stub_calls (rename_expr r e)
    = rename_expr r (demote_full_stub_calls e).

(* ======================================================================== *)
(* A unit, and a call                                                       *)
(* ======================================================================== *)

(* Computed examples on a small unit: what a partial application of a
   function of two parameters to one constant becomes
   (from_lambda/closure_conversion.ml, [wrap_partial_application]). It
   has the code [function]; the code [wrapper], a stub, which projects
   the function from a value slot of [my_closure] and calls it with the
   constant and its own parameter; and the two closures, static. *)
Section Examples.

Let x : variable := 1%positive.
Let y : variable := 2%positive.
Let my_closure : variable := 3%positive.
Let callee : variable := 4%positive.
Let ret : continuation := 1%positive.
Let exn : continuation := 2%positive.
Let done : continuation := 3%positive.
Let function : code_id := 1%positive.
Let wrapper : code_id := 2%positive.
Let function_symbol : symbol := 1%positive.
Let wrapper_symbol : symbol := 2%positive.
Let function_slot_kept : value_slot := 1%positive.
Let z : variable := 5%positive.

Definition stub_example_function : code :=
  Code [x; y] my_closure ret exn
    (make_code_metadata [Singleton Value; Singleton Value] [Singleton Value])
    (Apply_cont (Apply_cont_expr ret [Var y] None)).

(* The call of the wrapper, of the kind given. *)
Definition stub_example_call (kind : call_kind) : apply_expr :=
  Apply_expr (Some (Var callee)) kind [Const (Tagged_immediate 1); Var x] ret
    exn [] [Singleton Value; Singleton Value] [Singleton Value].

(* The code of the wrapper, with the metadata and the kind of call
   given. *)
Definition stub_example_wrapper (metadata : code_metadata) (kind : call_kind)
    : code :=
  Code [x] my_closure ret exn metadata
    (Let callee Value (Project_value_slot function_slot_kept (Var my_closure))
       (Apply (stub_example_call kind))).

Definition stub_example_metadata : code_metadata :=
  make_code_metadata [Singleton Value] [Singleton Value].

Definition stub_example (metadata : code_metadata) (kind : call_kind) : expr :=
  Let_static
    [Bind_code function stub_example_function;
     Bind_code wrapper (stub_example_wrapper metadata kind);
     Bind_symbol function_symbol (Static_const_set_of_closures function []);
     Bind_symbol wrapper_symbol
       (Static_const_set_of_closures wrapper
          [(function_slot_kept, Symbol function_symbol)])]
    (Apply_cont (Apply_cont_expr done [Symbol wrapper_symbol] None)).

(* Where the wrapper is a stub, its direct call of the code of the
   function is made indirect. *)
Definition demote_stub_calls_demotes_statement : Prop :=
  demote_stub_calls
    (stub_example (stub_code_metadata stub_example_metadata) (Direct function))
  = stub_example (stub_code_metadata stub_example_metadata)
    Indirect_unknown_arity.

(* Where the wrapper is not marked as a stub, nothing changes. *)
Definition demote_stub_calls_not_a_stub_statement : Prop :=
  demote_stub_calls (stub_example stub_example_metadata (Direct function))
  = stub_example stub_example_metadata (Direct function).

(* A direct call that names the code of the wrapper, where the callee is
   a closure of the code of the function, has no step, and has one once
   made indirect. So the rewrite is not an equivalence. *)
Definition demote_call_defines_statement : Prop :=
  let vars :=
    [(callee, Value_closure function []);
     (x, Value_const (Tagged_immediate 0))]
  in
  let conts := [(ret, Outer ret); (exn, Outer exn)] in
  let statics :=
    {| static_values := [];
       static_code := [(function, stub_example_function)] |}
  in
  step
    (State (Apply (stub_example_call (Direct wrapper))) vars conts statics
       empty_heap no_reads)
  = Undefined
  ∧ step
      (State
         (Apply (demote_call [wrapper] (stub_example_call (Direct wrapper))))
         vars conts statics empty_heap no_reads)
    <> Undefined.

(* Examples of [demote_full_stub_calls]. The wrapper is a stub that
   makes the call given; the code of the function has the metadata
   given. *)
Definition stub_example_wrapper_calling (ap : apply_expr) : static_binding :=
  Bind_code wrapper
    (Code [x] my_closure ret exn (stub_code_metadata stub_example_metadata)
       (Let callee Value
          (Project_value_slot function_slot_kept (Var my_closure))
          (Apply ap))).

Definition stub_example_function_with (metadata : code_metadata)
    : static_binding :=
  Bind_code function
    (Code [x; y] my_closure ret exn metadata
       (Apply_cont (Apply_cont_expr ret [Var y] None))).

Definition stub_example_end : expr :=
  Apply_cont (Apply_cont_expr done [] None).

(* Where the code that the call names is bound. In the group of the
   stub, before the stub or after it, and in a group around that group,
   the call is demoted. In a group that follows, in a handler beside it,
   and where the unit does not bind the code, the call is left. *)
Definition demote_full_stub_calls_scope_statement : Prop :=
  let f := stub_example_function_with
             (make_code_metadata [Singleton Value; Singleton Value]
                [Singleton Value]) in
  let w kind := stub_example_wrapper_calling (stub_example_call kind) in
  let direct := Direct function in
  let known := Indirect_known_arity None in
  demote_full_stub_calls (Let_static [f; w direct] stub_example_end)
  = Let_static [f; w known] stub_example_end
  ∧ demote_full_stub_calls (Let_static [w direct; f] stub_example_end)
    = Let_static [w known; f] stub_example_end
  ∧ demote_full_stub_calls
      (Let_static [f] (Let_static [w direct] stub_example_end))
    = Let_static [f] (Let_static [w known] stub_example_end)
  ∧ (let e := Let_static [w direct] (Let_static [f] stub_example_end) in
     demote_full_stub_calls e = e)
  ∧ (let e :=
       Let_cont_non_recursive done
         (Handler [] (make_handler_metadata [])
            (Let_static [f] stub_example_end))
         (Let_static [w direct] stub_example_end)
     in
     demote_full_stub_calls e = e)
  ∧ (let e := Let_static [w direct] stub_example_end in
     demote_full_stub_calls e = e).

(* What the code named and the call must be. The call is left where the
   code is a stub; where it is tupled; where the arity of the arguments
   has fewer groups than the arity of the parameters; and where both
   arities are empty, though the code has two parameter variables. *)
Definition demote_full_stub_calls_test_statement : Prop :=
  let two := [Singleton Value; Singleton Value] in
  let unit (metadata : code_metadata) (ap : apply_expr) :=
    Let_static
      [stub_example_function_with metadata; stub_example_wrapper_calling ap]
      stub_example_end
  in
  let call (args : list simple) (args_arity : arity) :=
    Apply_expr (Some (Var callee)) (Direct function) args ret exn [] args_arity
      [Singleton Value]
  in
  let full := call [Const (Tagged_immediate 1); Var x] two in
  (let e :=
     unit (stub_code_metadata (make_code_metadata two [Singleton Value])) full
   in
   demote_full_stub_calls e = e)
  ∧ (let e := unit (make_tupled_code_metadata two [Singleton Value]) full in
     demote_full_stub_calls e = e)
  ∧ (let e :=
       unit (make_code_metadata two [Singleton Value])
         (call [Var x] [Singleton Value])
     in
     demote_full_stub_calls e = e)
  ∧ (let e := unit (make_code_metadata [] [Singleton Value]) (call [] []) in
     demote_full_stub_calls e = e).

(* Why the rewrite must know the code. A direct call with two groups of
   arguments, where the static environment binds the code id to code
   of three parameters: the call is a partial application and has a
   step; the call of known arity of the same callee has none. *)
Definition demote_full_call_needs_scope_statement : Prop :=
  let vars :=
    [(callee, Value_closure function []);
     (x, Value_const (Tagged_immediate 0))]
  in
  let conts := [(ret, Outer ret); (exn, Outer exn)] in
  let three := [Singleton Value; Singleton Value; Singleton Value] in
  let statics :=
    {| static_values := [];
       static_code :=
         [(function,
           Code [x; y; z] my_closure ret exn
             (make_code_metadata three [Singleton Value])
             (Apply_cont (Apply_cont_expr ret [Var z] None)))] |}
  in
  step
    (State (Apply (stub_example_call (Direct function))) vars conts statics
       empty_heap no_reads)
  <> Undefined
  ∧ step
      (State (Apply (stub_example_call (Indirect_known_arity None))) vars
         conts statics empty_heap no_reads)
    = Undefined.

End Examples.
