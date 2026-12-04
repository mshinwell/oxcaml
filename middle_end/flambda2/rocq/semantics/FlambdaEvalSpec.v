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

(* The evaluation of what a [Let] binds: the simples, the named expressions
   and the primitives on the heap, the static constants and the static
   bindings; and the binding of parameters.

   In this order: [eval_simple], [eval_simples] and [eval_value_slots];
   [eval_named], the value of what a [Let] binds, and [exec_named], the
   same on the heap, which runs a primitive by FlambdaHeapSpec.exec_prim;
   the static constants and bindings ([eval_static_const],
   [eval_static_bindings]) and which static names a term binds
   ([binding_binds], [binds_statics], [handlers_bind_statics]);
   [bind_params]; [set_closure_values], the closures that a
   [Let_set_of_closures] binds; and the rules of [Let],
   [Let_set_of_closures] and [Let_static] ([rule_let],
   [rule_let_set_of_closures], [rule_let_static]), the arms of [step] for
   those forms, given names. The compiler has no machine: these are
   the model's own.

   Every definition of this file but the three rules at its end was moved
   here, with its comments and unchanged, from FlambdaSemanticsSpec.v as it
   was before the split (the three CRs above the rules stood before
   [step]), and
   the header above is retained from that file. The account of the whole
   machine is README.md of this folder, section "The machine". The three
   definitions that are written after files of the compiler,
   [tuple_access], [tuple_fields_from] and [detuple], and the attribution
   account that names them are in FlambdaCallSpec.v.

   Read before this file: FlambdaStateSpec.v. Read after it:
   FlambdaCallSpec.v. *)

From Stdlib Require Import ZArith List.
From OxCamlStdlib Require Import OxCamlLogic OxCamlOption OxCamlList.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaMapSpec.
From OxCamlFlambda2 Require Import FlambdaValueSpec FlambdaPrimitiveSpec
  FlambdaHeapSpec FlambdaSubkindSpec.
From OxCamlFlambda2 Require Export FlambdaStateSpec.
Import ListNotations.

#[local] Set Warnings "-register-all".

(* ======================================================================== *)
(* Evaluation                                                               *)
(* ======================================================================== *)

Definition eval_simple (vars : env) (s : simple) : option value :=
  match s with
  | Var x => lookup x vars
  | Symbol sym => Some (Value_symbol sym)
  | Const c => Some (Value_const c)
  end.

Fixpoint eval_simples (vars : env) (args : list simple)
    : option (list value) :=
  match args with
  | [] => Some []
  | s :: args =>
    let* v := eval_simple vars s in
    let* vs := eval_simples vars args in
    Some (v :: vs)
  end.

Fixpoint eval_value_slots (vars : env)
    (value_slots : list (value_slot * simple))
    : option (list (value_slot * value)) :=
  match value_slots with
  | [] => Some []
  | (slot, s) :: value_slots =>
    let* v := eval_simple vars s in
    let* vs := eval_value_slots vars value_slots in
    Some ((slot, v) :: vs)
  end.

(* CR mshinwell: Making a closure at a function slot that is not among
   those of its set is undefined: the first line of the case
   [Closure_of_set] here, and of [Static_const_closure_of_set] in
   [eval_static_const]. No term of the compiler makes one, and
   FlambdaWellFormedSpec.well_formed_unit refuses a unit that would. The
   other choice is to make the value, which nothing then reads as a
   closure ([closure_of] and [closure_in_set] have no value on it), and
   to leave it to well-formedness. Decision D20. *)

(* CR mshinwell: the projection of a value slot from what is not a closure,
   or from a closure that has not got the slot, is undefined (the cases
   [Project_value_slot_any] and [Project_value_slot_from] of [eval_named]).
   Simplify makes such a projection [Invalid] where the type of the
   closure shows it. Not certain: whether a term that the compiler builds
   can project, in code that runs, a slot that the closure has not got.
   Decision D3, which is about function slots; this is the same question
   for value slots. *)
Definition eval_named (statics : static_env) (vars : env)
    (defining_expr : named) : option value :=
  match defining_expr with
  | Simple s => eval_simple vars s
  | Prim p args =>
    let* vs := eval_simples vars args in
    eval_prim statics p vs
  | Closure_of_code code value_slots =>
    let* vs := eval_value_slots vars value_slots in
    Some (Value_closure code vs)
  | Closure_of_set slot function_decls value_slots =>
    let* _ := lookup slot function_decls in
    let* vs := eval_value_slots vars value_slots in
    Some (Value_closure_of_set slot function_decls vs)
  | Project_value_slot_any slot closure =>
    let* v := eval_simple vars closure in
    let* called := closure_of statics v in
    lookup slot (snd called)
  | Project_value_slot_from project_from slot closure =>
    let* v := eval_simple vars closure in
    project_value_slot statics project_from slot v
  | Project_function_slot move_from move_to closure =>
    let* v := eval_simple vars closure in
    project_function_slot statics move_from move_to v
  end.

(* What a named expression does on a heap: its value, and the heap
   after. A primitive is run on the values of its arguments by
   FlambdaHeapSpec.exec_prim: it may read the heap, and a primitive of
   the heap changes it. Anything else has the value that [eval_named]
   gives it, and the heap is as it came. *)
Definition exec_named (statics : static_env) (hp : heap)
    (rd : read_record) (vars : env) (defining_expr : named)
    : option (value * heap * read_record) :=
  match defining_expr with
  | Prim p args =>
    let* vs := eval_simples vars args in
    let* '(v, hp') := exec_prim statics hp p vs in
    Some (v, hp', rd)
  | Simple _ | Closure_of_code _ _ | Closure_of_set _ _ _
  | Project_value_slot_any _ _ | Project_value_slot_from _ _ _
  | Project_function_slot _ _ _ =>
    let* v := eval_named statics vars defining_expr in
    Some (v, hp, rd)
  end.

(* CR mshinwell: As for [Closure_of_set] in [eval_named]: the constant of
   a closure at a function slot that is not among those of its set has
   no value (the first line of the case [Static_const_closure_of_set]),
   so the group that binds it is undefined. Decision D20. *)
Definition eval_static_const (vars : env) (const : static_const)
    : option statically_allocated_value :=
  match const with
  | Static_const_closure_of_code code value_slots =>
    let* vs := eval_value_slots vars value_slots in
    Some (Static_closure code vs)
  | Static_const_closure_of_set slot closure_symbols function_decls
      value_slots =>
    let* _ := lookup slot function_decls in
    let* vs := eval_value_slots vars value_slots in
    Some (Static_closure_of_set slot closure_symbols function_decls vs)
  | Static_const_block tag fields =>
    let* vs := eval_simples vars fields in
    Some (Static_block tag vs)
  | Static_const_boxed_number contents =>
    let* v := eval_simple vars contents in
    Some (Static_boxed_number v)
  | Static_const_immutable_string bytes => Some (Static_string bytes)
  | Static_const_immutable_value_array elements =>
    let* vs := eval_simples vars elements in
    Some (Static_immutable_array vs)
  end.

(* CR mshinwell: binding a code id or a symbol that is bound already is
   undefined (the two cases of [eval_static_bindings] that find the name),
   so that what a name is bound to never changes. A well-formed unit never
   does it (FlambdaWellFormedSpec.v). Not certain that every unit the
   compiler builds is such: nothing there checks, across a unit, that a
   symbol or a code id is bound once. Discrepancy C0-4; no decision is
   asked yet. *)

(* The static environment with a group of bindings added. Deleted code is
   not bound. A code id or a symbol is bound once: binding one that is
   bound already, by this group or by an earlier one, is undefined. So
   what a name is bound to never changes (FlambdaWellFormedSpec.v). *)
Fixpoint eval_static_bindings (vars : env) (bindings : list static_binding)
    (statics : static_env) : option static_env :=
  match bindings with
  | [] => Some statics
  | Bind_code id c :: bindings =>
    match lookup id (static_code statics) with
    | Some _ => None
    | None =>
      eval_static_bindings vars bindings
        (Static_env ((id, c) :: static_code statics) (static_values statics))
    end
  | Bind_deleted_code _ :: bindings =>
    eval_static_bindings vars bindings statics
  | Bind_symbol s const :: bindings =>
    match lookup s (static_values statics) with
    | Some _ => None
    | None =>
      let* allocated := eval_static_const vars const in
      eval_static_bindings vars bindings
        (Static_env (static_code statics)
           ((s, allocated) :: static_values statics))
    end
  end.

(* CR mshinwell: a call of code whose body binds something static is
   undefined, and so is a recursive [Let_cont] one of whose handlers does
   ([call_code] and [step], by [binds_statics]). For a binding of a
   symbol this follows the compiler, which stops on one that is not at
   toplevel. For a group that binds only code the compiler has no such
   check (simplify/simplify_named.ml, the case [Static_consts]). So if a
   pass leaves code bound inside a function or a loop, the model calls
   undefined a term that the compiler runs. Discrepancy C0-3; no decision
   yet. *)

(* Whether an expression has a [Let_static] that binds something, in its
   body or in a handler. The code that a [Let_static] binds is not looked
   into: it is checked when it is called. *)
Definition binding_binds (binding : static_binding) : bool :=
  match binding with
  | Bind_deleted_code _ => false
  | Bind_code _ _ | Bind_symbol _ _ => true
  end.

Fixpoint binds_statics (e : expr) : bool :=
  match e with
  | Let _ _ _ body | Let_set_of_closures _ _ _ body => binds_statics body
  | Let_static bindings body =>
    existsb binding_binds bindings || binds_statics body
  | Let_cont_non_recursive _ h body =>
    handler_binds_statics h || binds_statics body
  | Let_cont_recursive handlers body =>
    existsb (fun '(_, h) => handler_binds_statics h) handlers
    || binds_statics body
  | Apply _ | Apply_cont _ | Switch _ _ | Invalid => false
  end
with handler_binds_statics (h : continuation_handler) : bool :=
  match h with
  | Handler _ _ handler => binds_statics handler
  end.

Definition handlers_bind_statics
    (handlers : list (continuation * continuation_handler)) : bool :=
  existsb (fun '(_, h) => handler_binds_statics h) handlers.

(* Binds parameters to arguments; there must be as many of each. *)
Fixpoint bind_params (params : list variable) (vs : list value) (vars : env)
    : option env :=
  match params, vs with
  | [], [] => Some vars
  | x :: params, v :: vs => bind_params params vs ((x, v) :: vars)
  | _, _ => None
  end.

(* The closures of a set, in the order of its functions: for each
   function slot, the closure of the set at that slot. *)
Definition set_closure_values (function_decls : list (function_slot * code_id))
    (value_slots : list (value_slot * value)) : list value :=
  map
    (fun '(slot, _) => Value_closure_of_set slot function_decls value_slots)
    function_decls.


(* ======================================================================== *)
(* The rules of [Let], [Let_set_of_closures] and [Let_static]              *)
(* ======================================================================== *)

(* The arms of [step] (FlambdaSemanticsSpec.v) for these three forms. *)

(* CR mshinwell: a [Let] of a value of another kind than the one it
   gives its variable is undefined, and so is a handler applied to
   values of other kinds than those of its parameters
   ([apply_cont_value]). It is not certain that this is right. The
   compiler stops on a term in which it sees such a mismatch, so
   Simplify never turns one into [Invalid], and no well-typed program is
   known to produce one: nothing in the compiler says what such a term
   means. The other reading is that the kind a binder gives has no
   effect on execution; then nothing says that a variable holds a value
   of its kind, and the rewrites that remove a binding need not test
   kinds (FlambdaNormaliseSpec.v).
   Not tested under either reading: the kind of a field of a static
   block or of a value slot, where it is stored (the fields of a block
   that a primitive makes are tested, as arguments of the primitive:
   FlambdaPrimitiveSpec.eval_variadic_primitive); the kinds of the
   values that the term itself gives to a way out of it; and the extra
   arguments of the exception continuation of a call, against the
   kinds that the call gives them. The handler that an exception
   reaches with the extra arguments tests them against its own kinds.
   The values that code returns are tested against the return arity of
   the call that runs it ([call_code]; decision D81), which is
   compared with the result arity of the code as two annotations, and
   then by the handler that they return to, against its own kinds.
   Decision D10. *)

(* A [Let]: its defining expression is run on the heap ([exec_named]),
   and its value, which must be of the kind that the [Let] gives its
   variable, is bound to the variable; then the body runs. *)
Definition rule_let (x : variable) (kind : flambda_kind)
    (defining_expr : named) (body : expr) (vars : env) (conts : cont_env)
    (statics : static_env) (hp : heap) (rd : read_record) : step_result :=
  match exec_named statics hp rd vars defining_expr with
  | Some (v, hp', rd') =>
    if kind_eqb (kind_of_value v) kind
    then Step (State body ((x, v) :: vars) conts statics hp' rd')
    else Undefined
  | None => Undefined
  end.

(* CR mshinwell: a [Let_set_of_closures] that has not as many variables
   as its set has functions, or whose set has no function, is undefined
   (in [step], the test that [function_decls] is not empty, and
   [bind_params], which gives nothing where the two lists differ in
   length). The compiler has no check of the number where the [Let] is
   built ([Let_expr.create], terms/flambda.ml, checks the constructors
   only), and pairs the variables with the function slots in order where
   it reads the [Let] ([List.fold_left2] in
   simplify/simplify_set_of_closures.ml and in
   to_cmm/to_cmm_set_of_closures.ml), which fails where the lengths
   differ; a pattern with no variable cannot be built
   ([Bound_pattern.set_of_closures]). The other choice is to bind as many
   variables as there are closures for and to go on.
   FlambdaWellFormedSpec.well_formed_unit refuses a unit that has such a
   binding (row 15 of the table of requests/C0-well-formed.md). Decision
   D82. *)

(* CR mshinwell: a [Let_set_of_closures] that binds one variable twice
   binds it to the later of its closures ([bind_params] binds the
   variables in order, so a later one hides an earlier one), as a handler
   that has one parameter twice binds it to the later argument. The other
   choice is that such a binding is undefined. No term of the compiler is
   known to have one, and nothing in the compiler was found that checks
   it; FlambdaWellFormedSpec.well_formed_unit refuses a unit that has one
   (FlambdaBindersSpec.binders_distinct). Decision D82. *)

(* A [Let_set_of_closures]: the set must have a function; each variable
   is bound to the closure of the set at the function slot of the same
   position ([set_closure_values], [bind_params]); then the body runs. *)
Definition rule_let_set_of_closures (bound_vars : list variable)
    (function_decls : list (function_slot * code_id))
    (value_slots : list (value_slot * simple)) (body : expr) (vars : env)
    (conts : cont_env) (statics : static_env) (hp : heap)
    (rd : read_record) : step_result :=
  match function_decls, eval_value_slots vars value_slots with
  | _ :: _, Some vs =>
    match
      bind_params bound_vars (set_closure_values function_decls vs) vars
    with
    | Some vars' => Step (State body vars' conts statics hp rd)
    | None => Undefined
    end
  | [], _ | _, None => Undefined
  end.

(* A [Let_static]: its bindings are added to the static environment
   ([eval_static_bindings]); then the body runs. *)
Definition rule_let_static (bindings : list static_binding) (body : expr)
    (vars : env) (conts : cont_env) (statics : static_env) (hp : heap)
    (rd : read_record) : step_result :=
  match eval_static_bindings vars bindings statics with
  | Some statics' => Step (State body vars conts statics' hp rd)
  | None => Undefined
  end.
