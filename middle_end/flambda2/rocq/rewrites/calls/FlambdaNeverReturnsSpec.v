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

(* A normalisation of the term before at calls of code that never returns.

   This file is to be reviewed: [never_returns_b], [invalid_params],
   [cut_return], [returns_to_invalid] and [cut_returns], which the
   validation applies to the term before
   (FlambdaValidateSpec.validate_unit, with no code known at the head
   of the unit), and the statements.

   Simplify gives a direct full call no return continuation where the
   result type of the code called is bottom ([Never_returns],
   simplify_apply_expr.ml). The model has no such call: the test tool
   converts it to a call that returns to a continuation bound around it
   and used nowhere else, whose handler is [Invalid]. [cut_returns] gives
   the same shape to such a call in the term before:

       apply f (x) -> k * e
     becomes
       apply f (x) -> k * e   where k (r) = invalid

   [cut_return] does so at a direct call of code bound by a group of
   static bindings above it, when [never_returns_b] holds and
   [invalid_params] gives enough names. It makes no name: it binds the
   call's own return continuation, with binders of the code as
   parameters. A binding of this form that is already there stays as it
   is. [validate_unit] and FlambdaValidateReadingSpec.reading_round apply
   the rewrite before the loops are made.

   The statements: the term refines its result under all environments,
   the rewrite commutes with renaming, and three examples. The README.md
   of middle_end/flambda2/rocq/ explains these terms and the term before.
   The proofs are in FlambdaNeverReturnsProofs.v. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaCode
  FlambdaContainerTypesSpec
  FlambdaSemanticsSpec FlambdaNominalSpec FlambdaNormaliseSpec
  FlambdaUnusedContsSpec.
Import ListNotations.

(* ======================================================================== *)
(* The rewrite                                                              *)
(* ======================================================================== *)

(* Whether the call [ap] of code [c] may be given an [Invalid] return
   handler. The body is tested without the bindings of continuations that
   nothing uses; the test of arities rules out a partial application. *)
Definition never_returns_b (ap : apply_expr) (c : code) : bool :=
  negb
    (cont_free_b (code_return_continuation c)
       (remove_unused_conts (code_body c)))
  && negb (code_is_tupled c)
  && Nat.leb (length (code_params_arity c)) (length (ap_args_arity ap))
  && negb (Pos.eqb (ap_continuation ap) (ap_exn_continuation ap)).

(* The parameters of the handler: the first [count] of the closure
   variable of the code and its parameters, or [None] if there are
   fewer. *)
Definition invalid_params (c : code) (count : nat) : option (list variable) :=
  let names := code_my_closure c :: code_params c in
  if Nat.leb count (length names) then Some (firstn count names) else None.

(* [cut_return] binds the return continuation of a direct call of known
   code to an [Invalid] handler if [never_returns_b] holds and
   [invalid_params] gives the parameters; otherwise it leaves the call.
   The parameters are binders of the code, so the result may bind a name
   that the term binds already. *)
Definition cut_return (known : list (code_id * code)) (ap : apply_expr)
    : expr :=
  match ap_call_kind ap with
  | Direct called =>
    match lookup called known with
    | Some c =>
      let kinds := unarize (ap_return_arity ap) in
      match invalid_params c (length kinds) with
      | Some params =>
        if never_returns_b ap c
        then
          Let_cont_non_recursive (ap_continuation ap)
            (Handler params (make_handler_metadata kinds) Invalid) (Apply ap)
        else Apply ap
      | None => Apply ap
      end
    | None => Apply ap
    end
  | Indirect_unknown_arity | Indirect_known_arity _ => Apply ap
  end.

(* Whether the body of [h] is [Invalid] and [body] is a call that returns
   to [k]. Such a binding is left as it is, so the rewrite applied again
   changes nothing there. *)
Definition returns_to_invalid (k : continuation) (h : continuation_handler)
    (body : expr) : bool :=
  match h, body with
  | Handler _ _ Invalid, Apply ap => Pos.eqb (ap_continuation ap) k
  | _, _ => false
  end.

(* The rewrite. [known] is the code bound by the groups of static bindings
   above; the code of a group is not known inside the group itself. *)
Fixpoint cut_returns (known : list (code_id * code)) (e : expr) : expr :=
  match e with
  | Let x kind d body => Let x kind d (cut_returns known body)
  | Let_set_of_closures xs decls slots body =>
    Let_set_of_closures xs decls slots (cut_returns known body)
  | Let_static bindings body =>
    let bindings := map (cut_returns_in_binding known) bindings in
    Let_static bindings (cut_returns (codes_of bindings known) body)
  | Let_cont_non_recursive k h body =>
    if returns_to_invalid k h body then e
    else
      Let_cont_non_recursive k (cut_returns_in_handler known h)
        (cut_returns known body)
  | Let_cont_recursive handlers body =>
    Let_cont_recursive
      (map (fun '(k, h) => (k, cut_returns_in_handler known h)) handlers)
      (cut_returns known body)
  | Apply ap => cut_return known ap
  | Apply_cont _ | Switch _ _ | Invalid => e
  end
with cut_returns_in_handler (known : list (code_id * code))
    (h : continuation_handler) : continuation_handler :=
  match h with
  | Handler params metadata handler =>
    Handler params metadata (cut_returns known handler)
  end
with cut_returns_in_binding (known : list (code_id * code))
    (binding : static_binding) : static_binding :=
  match binding with
  | Bind_code id c => Bind_code id (cut_returns_in_code known c)
  | Bind_deleted_code _ | Bind_symbol _ _ => binding
  end
with cut_returns_in_code (known : list (code_id * code)) (c : code) : code :=
  match c with
  | Code params my_closure ret exn metadata body =>
    Code params my_closure ret exn metadata (cut_returns known body)
  end.

(* ======================================================================== *)
(* The statements                                                           *)
(* ======================================================================== *)

(* If [cont_free_b] finds the return continuation of [c] not free in its
   body after [remove_unused_conts], two uses of [call_code] that differ
   only in where they return are both undefined, or both step to
   equivalent states. *)
Definition call_code_never_returns_statement : Prop :=
  ∀ (closure : value) (c : code) (vs : list value)
    (args_arity return_arity : arity)
    (return_to return_to' exn_to : cont_value) (statics : static_env)
    (hp : heap) (rd : read_record),
    (* CR-someday mshinwell: This premise leaves out code whose body binds
       its return continuation again in a recursive group and uses it
       there: [cont_free_b] does not see that such a binding shadows the
       continuation (FlambdaUnusedContsSpec.v). *)
    cont_free_b (code_return_continuation c)
      (remove_unused_conts (code_body c))
    = false ->
    match
      call_code closure c vs args_arity return_arity return_to exn_to
        statics hp rd,
      call_code closure c vs args_arity return_arity return_to' exn_to
        statics hp rd
    with
    | Step s, Step s' => equivalent s s'
    | Undefined, Undefined => True
    | _, _ => False
    end.

(* The term refines its result, under all environments. *)
Definition cut_returns_refines_statement : Prop :=
  ∀ e : expr, expr_refines e (cut_returns [] e).

(* The rewrite commutes with renaming, the known code being renamed with
   the term. *)
Definition cut_returns_equivariant_statement : Prop :=
  ∀ (r : renaming) (known : list (code_id * code)) (e : expr),
    cut_returns (map_values (rename_code r) known) (rename_expr r e)
    = rename_expr r (cut_returns known e).

(* ======================================================================== *)
(* Three examples                                                           *)
(* ======================================================================== *)

(* Code that raises its argument, and so never returns. *)
Definition example_fail : code_id := 1%positive.
Definition example_ret : continuation := 1%positive.
Definition example_exn : continuation := 2%positive.
Definition example_return : continuation := 3%positive.
Definition example_error : continuation := 4%positive.
Definition example_closure : variable := 1%positive.
Definition example_param : variable := 2%positive.

Definition example_fail_code : code :=
  Code [example_param] example_closure example_ret example_exn
    (make_code_metadata [Singleton Value] [Singleton Value])
    (Apply_cont
       (Apply_cont_expr example_exn [Var example_param]
          (Some (Pop example_exn (Some Regular))))).

Definition example_call (callee : variable) : apply_expr :=
  Apply_expr (Some (Var callee)) (Direct example_fail)
    [Const (Tagged_immediate 5)] example_return example_error []
    [Singleton Value] [Singleton Value].

(* A call of the code, with the code bound above it, is put under a
   binding of its return continuation to an [Invalid] handler whose
   parameter is the closure variable of the code. *)
Definition cut_returns_example_statement : Prop :=
  ∀ callee : variable,
    cut_returns []
      (Let_static [Bind_code example_fail example_fail_code]
         (Apply (example_call callee)))
    = Let_static [Bind_code example_fail example_fail_code]
        (Let_cont_non_recursive example_return
           (Handler [example_closure] (make_handler_metadata [Value])
              Invalid)
           (Apply (example_call callee))).

(* The rewrite applied to its result changes nothing. *)
Definition cut_returns_example_again_statement : Prop :=
  ∀ callee : variable,
    let once :=
      cut_returns []
        (Let_static [Bind_code example_fail example_fail_code]
           (Apply (example_call callee)))
    in
    cut_returns [] once = once.

(* Code that calls [example_fail] and returns what the call returns:
   let through f = let r = fail 5 in r. Its body mentions its return
   continuation, in the handler that the call returns to. *)
Definition example_through : code_id := 2%positive.
Definition example_through_ret : continuation := 5%positive.
Definition example_outer_return : continuation := 6%positive.
Definition example_outer_error : continuation := 7%positive.
Definition example_through_closure : variable := 3%positive.
Definition example_through_param : variable := 4%positive.
Definition example_result : variable := 5%positive.

Definition example_through_code (body : expr) : code :=
  Code [example_through_param] example_through_closure example_through_ret
    example_error
    (make_code_metadata [Singleton Value] [Singleton Value])
    (Let_cont_non_recursive example_return
       (Handler [example_result] (make_handler_metadata [Value])
          (Apply_cont
             (Apply_cont_expr example_through_ret [Var example_result]
                None)))
       body).

Definition example_outer_call (callee : variable) : apply_expr :=
  Apply_expr (Some (Var callee)) (Direct example_through)
    [Const (Tagged_immediate 5)] example_outer_return example_outer_error
    [] [Singleton Value] [Singleton Value].

(* A call of that code, each code bound by a group of its own. The call
   inside the code is put under a binding of its return continuation, and
   the handler that it returned to stays bound around it, unused. The
   outer call is rewritten too, as the test ignores that handler. *)
Definition cut_returns_example_through_statement : Prop :=
  ∀ callee : variable,
    cut_returns []
      (Let_static [Bind_code example_fail example_fail_code]
         (Let_static
            [Bind_code example_through
               (example_through_code
                  (Apply (example_call example_through_param)))]
            (Apply (example_outer_call callee))))
    = Let_static [Bind_code example_fail example_fail_code]
        (Let_static
           [Bind_code example_through
              (example_through_code
                 (Let_cont_non_recursive example_return
                    (Handler [example_closure] (make_handler_metadata [Value])
                       Invalid)
                    (Apply (example_call example_through_param))))]
           (Let_cont_non_recursive example_outer_return
              (Handler [example_through_closure]
                 (make_handler_metadata [Value]) Invalid)
              (Apply (example_outer_call callee)))).
