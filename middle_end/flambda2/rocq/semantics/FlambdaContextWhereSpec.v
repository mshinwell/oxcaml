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

(* Rewriting inside a handler or the body of code, under a state invariant.

   This file is to be reviewed: [kept_by_step], [handler_refines_from],
   [code_refines_from], [code_refines_from_called] and the statements.

   A rewrite here need only be sound from the states that have a predicate
   [inv] that a step keeps, such as [state_in_range] (FlambdaRangeSpec.v);
   the first four statements assume [inv] of both enclosing states at the
   start. In these four statements the parameters are bound to values of the
   given kinds, under any static environment. A handler may run under any
   continuation environment; the premise for code binds just its return and
   exception continuations, to arbitrary continuation values. For a
   recursive handler or the body of code, the two bodies must also agree on
   whether they bind anything static.

   - [let_cont_handler_refines_from_statement] and
     [let_cont_recursive_handler_refines_from_statement]: a handler of a
     [Let_cont], non-recursive or recursive.
   - [let_static_code_refines_from_statement] and
     [let_static_code_refines_from_called_statement]: the body of code
     bound by a [Let_static].
   - [let_static_code_refines_where_statement]: the body of code, for a
     condition on the static environment that its extensions keep.
   - The statements of the last section: the premises can be met, for the
     predicate that holds of every state and for [state_in_range].

   The README.md of middle_end/flambda2/rocq/ explains the terms refinement
   and under all environments. Nothing is trusted here. *)

From Stdlib Require Import ZArith List.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaBindersSpec.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaCode
  FlambdaValueSpec
  FlambdaSemanticsSpec FlambdaWellFormedSpec FlambdaRangeSpec.
Import ListNotations.

(* ======================================================================== *)
(* Refinement from the states that have a predicate                         *)
(* ======================================================================== *)

(* A step from a state that has [inv] is to a state that has it. *)
Definition kept_by_step (inv : state -> Prop) : Prop :=
  ∀ s s' : state, inv s -> step s = Step s' -> inv s'.

(* With the parameters bound in [def_vars] to values of the kinds [kinds],
   the two bodies agree on [inv], and where it holds the source refines the
   target. *)
Definition handler_refines_from (inv : state -> Prop)
    (params : list variable) (kinds : list flambda_kind) (def_vars : env)
    (source target : expr) : Prop :=
  ∀ (vs : list value) (handler_vars : env) (conts : cont_env)
    (statics : static_env) (hp : heap) (rd : read_record),
    map kind_of_value vs = kinds ->
    bind_params params vs def_vars = Some handler_vars ->
    (inv (State source handler_vars conts statics hp rd)
     <-> inv (State target handler_vars conts statics hp rd))
    ∧ (inv (State source handler_vars conts statics hp rd) ->
       refines (State source handler_vars conts statics hp rd)
         (State target handler_vars conts statics hp rd)).

(* The same, with the parameters and both continuations bound as at a call:
   the arguments have the kinds of the arity, and the callee, of kind
   [Value], is bound to [my_closure] only if the metadata says that it is
   used. *)
Definition code_refines_from (inv : state -> Prop) (params : list variable)
    (my_closure : variable) (ret exn : continuation)
    (metadata : code_metadata) (source target : expr) : Prop :=
  ∀ (vs : list value) (callee : value) (callee_vars : env)
    (return_to exn_to : cont_value) (statics : static_env) (hp : heap)
      (rd : read_record),
    bind_params params vs
      (my_closure_bound (cm_is_my_closure_used metadata) my_closure callee)
    = Some callee_vars ->
    map kind_of_value vs = unarize (cm_params_arity metadata) ->
    kind_of_value callee = Value ->
    (inv
       (State source callee_vars [(ret, return_to); (exn, exn_to)] statics hp
          rd)
     <-> inv
           (State target callee_vars [(ret, return_to); (exn, exn_to)]
              statics hp rd))
    ∧ (inv
         (State source callee_vars [(ret, return_to); (exn, exn_to)] statics hp
            rd)
       ->
       refines
         (State source callee_vars [(ret, return_to); (exn, exn_to)] statics hp
            rd)
         (State target callee_vars [(ret, return_to); (exn, exn_to)]
            statics hp rd)).

(* [code_refines_from] for the body bound to the code id [id], except that,
   where the metadata says that [my_closure] is used, the callee must also
   be a closure whose code is [id] in the static environment of the state. *)
Definition code_refines_from_called (inv : state -> Prop) (id : code_id)
    (params : list variable) (my_closure : variable)
    (ret exn : continuation) (metadata : code_metadata)
    (source target : expr) : Prop :=
  ∀ (vs : list value) (callee : value) (callee_vars : env)
    (return_to exn_to : cont_value) (statics : static_env) (hp : heap)
      (rd : read_record)
    (value_slots : list (value_slot * value)),
    bind_params params vs
      (my_closure_bound (cm_is_my_closure_used metadata) my_closure callee)
    = Some callee_vars ->
    map kind_of_value vs = unarize (cm_params_arity metadata) ->
    kind_of_value callee = Value ->
    (cm_is_my_closure_used metadata = true ->
     closure_of statics callee = Some (id, value_slots)) ->
    (inv
       (State source callee_vars [(ret, return_to); (exn, exn_to)] statics hp
          rd)
     <-> inv
           (State target callee_vars [(ret, return_to); (exn, exn_to)]
              statics hp rd))
    ∧ (inv
         (State source callee_vars [(ret, return_to); (exn, exn_to)] statics hp
            rd)
       ->
       refines
         (State source callee_vars [(ret, return_to); (exn, exn_to)] statics hp
            rd)
         (State target callee_vars [(ret, return_to); (exn, exn_to)]
            statics hp rd)).

(* ======================================================================== *)
(* A handler replaced by one that refines it where it runs                  *)
(* ======================================================================== *)

Definition let_cont_handler_refines_from_statement : Prop :=
  ∀ (inv : state -> Prop) (k : continuation) (params : list variable)
    (metadata : handler_metadata) (handler handler' body : expr)
    (vars : env) (conts : cont_env) (statics : static_env) (hp : heap)
      (rd : read_record),
    kept_by_step inv ->
    inv
      (State
         (Let_cont_non_recursive k (Handler params metadata handler) body)
         vars conts statics hp rd) ->
    inv
      (State
         (Let_cont_non_recursive k (Handler params metadata handler') body)
         vars conts statics hp rd) ->
    handler_refines_from inv params (hm_params_kinds metadata) vars handler
      handler' ->
    refines
      (State
         (Let_cont_non_recursive k (Handler params metadata handler) body)
         vars conts statics hp rd)
      (State
         (Let_cont_non_recursive k (Handler params metadata handler') body)
         vars conts statics hp rd).

Definition let_cont_recursive_handler_refines_from_statement : Prop :=
  ∀ (inv : state -> Prop)
    (before : list (continuation * continuation_handler)) (k : continuation)
    (params : list variable) (metadata : handler_metadata)
    (handler handler' : expr)
    (after : list (continuation * continuation_handler)) (body : expr)
    (vars : env) (conts : cont_env) (statics : static_env) (hp : heap)
      (rd : read_record),
    kept_by_step inv ->
    inv
      (State
         (Let_cont_recursive
            (before ++ (k, Handler params metadata handler) :: after) body)
         vars conts statics hp rd) ->
    inv
      (State
         (Let_cont_recursive
            (before ++ (k, Handler params metadata handler') :: after) body)
         vars conts statics hp rd) ->
    binds_statics handler = binds_statics handler' ->
    handler_refines_from inv params (hm_params_kinds metadata) vars handler
      handler' ->
    refines
      (State
         (Let_cont_recursive
            (before ++ (k, Handler params metadata handler) :: after) body)
         vars conts statics hp rd)
      (State
         (Let_cont_recursive
            (before ++ (k, Handler params metadata handler') :: after) body)
         vars conts statics hp rd).

(* ======================================================================== *)
(* The body of code replaced by one that refines it where it runs           *)
(* ======================================================================== *)

Definition let_static_code_refines_from_statement : Prop :=
  ∀ (inv : state -> Prop) (before : list static_binding) (id : code_id)
    (params : list variable) (my_closure : variable)
    (ret exn : continuation) (metadata : code_metadata)
    (code_body code_body' : expr) (after : list static_binding)
    (body : expr) (vars : env) (conts : cont_env) (statics : static_env)
      (hp : heap) (rd : read_record),
    kept_by_step inv ->
    inv
      (State
         (Let_static
            (before
             ++ Bind_code id
                  (Code params my_closure ret exn metadata code_body)
             :: after)
            body)
         vars conts statics hp rd) ->
    inv
      (State
         (Let_static
            (before
             ++ Bind_code id
                  (Code params my_closure ret exn metadata code_body')
             :: after)
            body)
         vars conts statics hp rd) ->
    binds_statics code_body = binds_statics code_body' ->
    code_refines_from inv params my_closure ret exn metadata code_body
      code_body' ->
    refines
      (State
         (Let_static
            (before
             ++ Bind_code id
                  (Code params my_closure ret exn metadata code_body)
             :: after)
            body)
         vars conts statics hp rd)
      (State
         (Let_static
            (before
             ++ Bind_code id
                  (Code params my_closure ret exn metadata code_body')
             :: after)
            body)
         vars conts statics hp rd).

(* [let_static_code_refines_from_statement] with the premise
   [code_refines_from_called] at [id], the code id that the [Let_static]
   binds the body to. Two bodies that meet [code_refines_from] meet
   [code_refines_from_called] for every code id, so this statement gives
   the one above. *)
Definition let_static_code_refines_from_called_statement : Prop :=
  ∀ (inv : state -> Prop) (before : list static_binding) (id : code_id)
    (params : list variable) (my_closure : variable)
    (ret exn : continuation) (metadata : code_metadata)
    (code_body code_body' : expr) (after : list static_binding)
    (body : expr) (vars : env) (conts : cont_env) (statics : static_env)
      (hp : heap) (rd : read_record),
    kept_by_step inv ->
    inv
      (State
         (Let_static
            (before
             ++ Bind_code id
                  (Code params my_closure ret exn metadata code_body)
             :: after)
            body)
         vars conts statics hp rd) ->
    inv
      (State
         (Let_static
            (before
             ++ Bind_code id
                  (Code params my_closure ret exn metadata code_body')
             :: after)
            body)
         vars conts statics hp rd) ->
    binds_statics code_body = binds_statics code_body' ->
    code_refines_from_called inv id params my_closure ret exn metadata
      code_body code_body' ->
    refines
      (State
         (Let_static
            (before
             ++ Bind_code id
                  (Code params my_closure ret exn metadata code_body)
             :: after)
            body)
         vars conts statics hp rd)
      (State
         (Let_static
            (before
             ++ Bind_code id
                  (Code params my_closure ret exn metadata code_body')
             :: after)
            body)
         vars conts statics hp rd).

(* The theorem assumes that [ok] holds at the start and that extensions of
   the static environment keep it. Its premise compares the bodies with
   their variables bound as in [code_refines_from], under any continuations,
   heap and static environment of which [ok] holds. *)
Definition let_static_code_refines_where_statement : Prop :=
  ∀ (ok : static_env -> Prop) (before : list static_binding) (id : code_id)
    (params : list variable) (my_closure : variable)
    (ret exn : continuation) (metadata : code_metadata)
    (code_body code_body' : expr) (after : list static_binding)
    (body : expr) (vars : env) (conts : cont_env) (statics : static_env)
      (hp : heap) (rd : read_record),
    (∀ statics statics' : static_env,
      ok statics -> statics_extend statics statics' -> ok statics') ->
    ok statics ->
    binds_statics code_body = binds_statics code_body' ->
    (∀ (vs : list value) (callee : value) (callee_vars : env)
       (conts' : cont_env) (statics' : static_env) (hp' : heap)
         (rd' : read_record),
      ok statics' ->
      map kind_of_value vs = unarize (cm_params_arity metadata) ->
      kind_of_value callee = Value ->
      bind_params params vs
        (my_closure_bound (cm_is_my_closure_used metadata) my_closure callee)
      = Some callee_vars ->
      refines (State code_body callee_vars conts' statics' hp' rd')
        (State code_body' callee_vars conts' statics' hp' rd')) ->
    refines
      (State
         (Let_static
            (before
             ++ Bind_code id
                  (Code params my_closure ret exn metadata code_body)
             :: after)
            body)
         vars conts statics hp rd)
      (State
         (Let_static
            (before
             ++ Bind_code id
                  (Code params my_closure ret exn metadata code_body')
             :: after)
            body)
         vars conts statics hp rd).

(* ======================================================================== *)
(* The premises can be met                                                  *)
(* ======================================================================== *)

(* When [inv] always holds, [handler_refines_from] asks only for refinement
   with the parameters bound to values of the given kinds, under any
   continuations, static environment, heap and read record. *)
Definition handler_refines_from_always_statement : Prop :=
  ∀ (params : list variable) (kinds : list flambda_kind) (def_vars : env)
    (source target : expr),
    handler_refines_from (fun _ => True) params kinds def_vars source target
    <-> ∀ (vs : list value) (handler_vars : env) (conts : cont_env)
          (statics : static_env) (hp : heap) (rd : read_record),
          map kind_of_value vs = kinds ->
          bind_params params vs def_vars = Some handler_vars ->
          refines (State source handler_vars conts statics hp rd)
            (State target handler_vars conts statics hp rd).

Definition code_refines_from_always_statement : Prop :=
  ∀ (params : list variable) (my_closure : variable)
    (ret exn : continuation) (metadata : code_metadata)
    (source target : expr),
    expr_refines source target ->
    code_refines_from (fun _ => True) params my_closure ret exn metadata
      source target.

(* For [state_in_range], a predicate that looks at the expression, two
   handlers that pass [numbers_in_range] meet [handler_refines_from] if the
   first refines the second from the states in range. *)
Definition handler_refines_from_in_range_statement : Prop :=
  ∀ (params : list variable) (kinds : list flambda_kind) (def_vars : env)
    (source target : expr),
    numbers_in_range source = true ->
    numbers_in_range target = true ->
    (∀ (vs : list value) (handler_vars : env) (conts : cont_env)
       (statics : static_env) (hp : heap) (rd : read_record),
      map kind_of_value vs = kinds ->
      bind_params params vs def_vars = Some handler_vars ->
      state_in_range (State source handler_vars conts statics hp rd) ->
      refines (State source handler_vars conts statics hp rd)
        (State target handler_vars conts statics hp rd)) ->
    handler_refines_from state_in_range params kinds def_vars source target.

(* So, from a state in range, a handler may be replaced by one that
   passes the check and that it refines from the states in range. *)
Definition let_cont_handler_refines_in_range_statement : Prop :=
  ∀ (k : continuation) (params : list variable)
    (metadata : handler_metadata) (handler handler' body : expr)
    (vars : env) (conts : cont_env) (statics : static_env) (hp : heap)
      (rd : read_record),
    state_in_range
      (State
         (Let_cont_non_recursive k (Handler params metadata handler) body)
         vars conts statics hp rd) ->
    numbers_in_range handler' = true ->
    (∀ (vs : list value) (handler_vars : env) (conts' : cont_env)
       (statics' : static_env) (hp' : heap) (rd' : read_record),
      map kind_of_value vs = hm_params_kinds metadata ->
      bind_params params vs vars = Some handler_vars ->
      state_in_range (State handler handler_vars conts' statics' hp' rd') ->
      refines (State handler handler_vars conts' statics' hp' rd')
        (State handler' handler_vars conts' statics' hp' rd')) ->
    refines
      (State
         (Let_cont_non_recursive k (Handler params metadata handler) body)
         vars conts statics hp rd)
      (State
         (Let_cont_non_recursive k (Handler params metadata handler') body)
         vars conts statics hp rd).
