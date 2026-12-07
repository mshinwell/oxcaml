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

(* A naive model of Flambda types and refinement under typing environments.

   This file is to be reviewed, against middle_end/flambda2/types/: the
   types ([Type_grammar.t]), the environment ([Typing_env.t]), what it
   means for an environment of values to satisfy a typing environment,
   and the statements.

   The simplifier rewrites a term by what it knows of the variables in
   scope, which it keeps in a typing environment. The relation
   [expr_refines_in] is refinement under every environment of values that
   satisfies the typing environment ([env_satisfies]). A type is
   unknown, bottom, an alias to a variable, symbol or constant ([Equals]),
   or the type of the closures of given code whose value slots hold such
   variables, symbols or constants ([Closure_of]). A typing environment is
   a list of variables with types, all of which hold.

   The statements say three things. An alias may be followed in the
   arguments of an [Apply_cont], in a [Let] and at the scrutinee of a
   [Switch]. Nothing has to be preserved where a type is bottom. A rewrite
   under a [Let] or in a handler may use what is known there, with the
   bound variable or the parameters, which must not occur in the typing
   environment. Two examples follow: a constant or a [Simple] propagated to
   its use, and a direct call of the identity function inlined.

   The README.md of middle_end/flambda2/rocq/ explains the term refinement.
   The proofs are in FlambdaTypesProofs.v, which needs no review. *)

From Stdlib Require Import ZArith List.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaBindersSpec.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaContainerTypesSpec
  FlambdaSemanticsSpec FlambdaNominalSpec FlambdaInlineSpec.
Import ListNotations.

(* ======================================================================== *)
(* Types and typing environments                                            *)
(* ======================================================================== *)

(* The four forms of type in this model of [Type_grammar.t]. [Equals s] is
   [alias_type_of] of [s]: the value is that of [s]. *)
Inductive flambda_type : Type :=
  | Unknown
  | Bottom
  | Equals (s : simple)
  | Closure_of (code : code_id) (value_slots : list (value_slot * simple)).

(* [Typing_env.t]: the variables in scope with what is known of each. A
   variable may be listed more than once, and then all its types hold. *)
Definition typing_env : Type := list (variable * flambda_type).

(* A value has a type, under an environment that gives values to the
   variables that the type mentions. *)
Definition type_satisfied (vars : env) (v : value) (t : flambda_type)
    : Prop :=
  match t with
  | Unknown => True
  | Bottom => False
  | Equals s => eval_simple vars s = Some v
  | Closure_of code value_slots =>
    ∃ slot_values : list (value_slot * value),
      eval_value_slots vars value_slots = Some slot_values
      ∧ v = Value_closure code slot_values
  end.

(* An environment of values satisfies a typing environment when it binds
   every variable listed to a value of each of its types. *)
Definition env_satisfies (tenv : typing_env) (vars : env) : Prop :=
  ∀ (x : variable) (t : flambda_type),
    (x, t) ∈ tenv ->
    ∃ v : value, lookup x vars = Some v ∧ type_satisfied vars v t.

Definition var_free_in_type (x : variable) (t : flambda_type) : Prop :=
  match t with
  | Unknown | Bottom => False
  | Equals s => var_free_in_simple x s
  | Closure_of _ value_slots =>
    Exists (fun slot => var_free_in_simple x (snd slot)) value_slots
  end.

(* A variable occurs in a typing environment when it is listed, or when the
   type of a variable listed mentions it. *)
Definition var_in_typing_env (x : variable) (tenv : typing_env) : Prop :=
  ∃ (y : variable) (t : flambda_type),
    (y, t) ∈ tenv ∧ (x = y ∨ var_free_in_type x t).

(* ======================================================================== *)
(* Refinement relative to a typing environment                              *)
(* ======================================================================== *)

(* [target] refines [source] under every environment of values that
   satisfies [tenv], with any environment of continuations, static
   environment, heap and read record. *)
Definition expr_refines_in (tenv : typing_env) (source target : expr)
    : Prop :=
  ∀ (vars : env) (conts : cont_env) (statics : static_env) (hp : heap)
    (rd : read_record),
    env_satisfies tenv vars ->
    refines (State source vars conts statics hp rd)
      (State target vars conts statics hp rd).

Definition expr_equivalent_in (tenv : typing_env) (e e' : expr) : Prop :=
  ∀ (vars : env) (conts : cont_env) (statics : static_env) (hp : heap)
    (rd : read_record),
    env_satisfies tenv vars ->
    equivalent (State e vars conts statics hp rd)
      (State e' vars conts statics hp rd).

(* Refinement relative to the empty typing environment is refinement under
   all environments. *)
Definition expr_refines_in_empty_statement : Prop :=
  ∀ source target : expr,
    expr_refines_in [] source target <-> expr_refines source target.

(* Refinement under all environments implies refinement relative to any
   typing environment. *)
Definition expr_refines_weaken_statement : Prop :=
  ∀ (tenv : typing_env) (source target : expr),
    expr_refines source target -> expr_refines_in tenv source target.

(* Where a variable has the type [Bottom], no environment of values
   satisfies the typing environment, and any two expressions are equivalent
   relative to it. *)
Definition bottom_statement : Prop :=
  ∀ (tenv : typing_env) (x : variable) (e e' : expr),
    (x, Bottom) ∈ tenv -> expr_equivalent_in tenv e e'.

(* ======================================================================== *)
(* Following aliases                                                        *)
(* ======================================================================== *)

(* The first alias that the typing environment gives the variable. *)
Fixpoint find_alias (tenv : typing_env) (x : variable) : option simple :=
  match tenv with
  | [] => None
  | (y, Equals s) :: tenv =>
    if Pos.eqb x y then Some s else find_alias tenv x
  | _ :: tenv => find_alias tenv x
  end.

(* One step of [Typing_env.get_canonical_simple_exn], which follows aliases
   on to the canonical element of the alias class. *)
Definition canonical_simple (tenv : typing_env) (s : simple) : simple :=
  match s with
  | Var x =>
    match find_alias tenv x with
    | Some alias => alias
    | None => s
    end
  | Symbol _ | Const _ => s
  end.

Definition canonical_simple_sound_statement : Prop :=
  ∀ (tenv : typing_env) (vars : env) (s : simple),
    env_satisfies tenv vars ->
    eval_simple vars (canonical_simple tenv s) = eval_simple vars s.

Definition apply_cont_canonical_statement : Prop :=
  ∀ (tenv : typing_env) (k : continuation) (args : list simple),
    expr_equivalent_in tenv (Apply_cont (Apply_cont_expr k args None))
      (Apply_cont (Apply_cont_expr k (map (canonical_simple tenv) args) None)).

Definition let_simple_canonical_statement : Prop :=
  ∀ (tenv : typing_env) (x : variable) (kind : flambda_kind) (s : simple)
    (body : expr),
    expr_equivalent_in tenv (Let x kind (Simple s) body)
      (Let x kind (Simple (canonical_simple tenv s)) body).

(* If the canonical scrutinee is a naked immediate with a matching arm, the
   [Switch] is equivalent to the [Apply_cont] of that arm. *)
Definition switch_known_statement : Prop :=
  ∀ (tenv : typing_env) (scrutinee : simple) (i : Z)
    (arms : list (Z * apply_cont)) (ac : apply_cont),
    canonical_simple tenv scrutinee = Const (Naked_immediate i) ->
    find_arm i arms = Some ac ->
    expr_equivalent_in tenv (Switch scrutinee arms) (Apply_cont ac).

(* ======================================================================== *)
(* Going under binders                                                      *)
(* ======================================================================== *)

(* Under a [Let], the body may use the fact that the variable is bound. The
   variable must not occur in the typing environment: shadowing can make a
   type of the environment false. *)
Definition let_refines_in_statement : Prop :=
  ∀ (tenv : typing_env) (x : variable) (kind : flambda_kind)
    (defining_expr : named) (body body' : expr),
    ~ var_in_typing_env x tenv ->
    expr_refines_in ((x, Unknown) :: tenv) body body' ->
    expr_refines_in tenv (Let x kind defining_expr body)
      (Let x kind defining_expr body').

(* When the variable is bound to a [Simple] in which it does not occur, the
   body may be rewritten knowing that the variable is equal to it. *)
Definition let_simple_refines_in_statement : Prop :=
  ∀ (tenv : typing_env) (x : variable) (kind : flambda_kind) (s : simple)
    (body body' : expr),
    ~ var_in_typing_env x tenv ->
    ~ var_free_in_simple x s ->
    expr_refines_in ((x, Equals s) :: tenv) body body' ->
    expr_refines_in tenv (Let x kind (Simple s) body)
      (Let x kind (Simple s) body').

(* Going into the body of a [Let_cont] changes nothing that is known. *)
Definition let_cont_body_refines_in_statement : Prop :=
  ∀ (tenv : typing_env) (k : continuation) (handler : continuation_handler)
    (body body' : expr),
    expr_refines_in tenv body body' ->
    expr_refines_in tenv (Let_cont_non_recursive k handler body)
      (Let_cont_non_recursive k handler body').

Definition let_cont_recursive_body_refines_in_statement : Prop :=
  ∀ (tenv : typing_env)
    (handlers : list (continuation * continuation_handler))
    (body body' : expr),
    expr_refines_in tenv body body' ->
    expr_refines_in tenv (Let_cont_recursive handlers body)
      (Let_cont_recursive handlers body').

(* [Typing_env.add_definitions_of_params]: the parameters of a handler come
   into scope, with nothing known of them. The types of the arguments at the
   uses of the continuation are not joined. *)
Definition add_definitions_of_params (tenv : typing_env)
    (params : list variable) : typing_env :=
  map (fun param => (param, Unknown)) params ++ tenv.

(* A handler is rewritten knowing what is known where the [Let_cont] is,
   and its parameters. It runs under the variables of that place, whose
   values do not change; what is learnt in the body is not known in it. *)
Definition let_cont_handler_refines_in_statement : Prop :=
  ∀ (tenv : typing_env) (k : continuation) (params : list variable)
    (metadata : handler_metadata) (handler handler' body : expr),
    (∀ param : variable,
      param ∈ params -> ~ var_in_typing_env param tenv) ->
    expr_refines_in (add_definitions_of_params tenv params) handler handler'
    ->
    expr_refines_in tenv
      (Let_cont_non_recursive k (Handler params metadata handler) body)
      (Let_cont_non_recursive k (Handler params metadata handler') body).

(* The same for a handler of a recursive [Let_cont]. Since a recursive
   handler may not bind anything static, the theorem assumes that the two
   handlers agree on whether they do. *)
Definition let_cont_recursive_handler_refines_in_statement : Prop :=
  ∀ (tenv : typing_env)
    (before : list (continuation * continuation_handler)) (k : continuation)
    (params : list variable) (metadata : handler_metadata)
    (handler handler' : expr)
    (after : list (continuation * continuation_handler)) (body : expr),
    (∀ param : variable,
      param ∈ params -> ~ var_in_typing_env param tenv) ->
    binds_statics handler = binds_statics handler' ->
    expr_refines_in (add_definitions_of_params tenv params) handler handler'
    ->
    expr_refines_in tenv
      (Let_cont_recursive
         (before ++ (k, Handler params metadata handler) :: after) body)
      (Let_cont_recursive
         (before ++ (k, Handler params metadata handler') :: after) body).

(* ======================================================================== *)
(* An example: propagating a constant                                       *)
(* ======================================================================== *)

(* The first statement passes the constant that a [Let] binds directly to
   the continuation and removes the [Let]. The second does the same for a
   [Simple] in which the bound variable does not occur. *)
Definition let_const_apply_cont_statement : Prop :=
  ∀ (x : variable) (kind : flambda_kind) (c : const) (k : continuation),
    expr_refines
      (Let x kind (Simple (Const c))
         (Apply_cont (Apply_cont_expr k [Var x] None)))
      (Apply_cont (Apply_cont_expr k [Const c] None)).

Definition let_simple_apply_cont_statement : Prop :=
  ∀ (x : variable) (kind : flambda_kind) (s : simple) (k : continuation),
    ~ var_free_in_simple x s ->
    expr_refines
      (Let x kind (Simple s) (Apply_cont (Apply_cont_expr k [Var x] None)))
      (Apply_cont (Apply_cont_expr k [s] None)).

(* ======================================================================== *)
(* An example: inlining the identity function                               *)
(* ======================================================================== *)

(* The code of the identity: it applies its return continuation to its
   parameter. *)
Definition identity_code (x my_closure : variable) (ret exn : continuation)
    (metadata : code_metadata) : code :=
  Code [x] my_closure ret exn metadata
    (Apply_cont (Apply_cont_expr ret [Var x] None)).

(* Passing the argument to the call's return continuation refines a direct
   call of the identity, under the same binding of its code. Neither the
   parameter nor [my_closure] may occur in the argument
   (FlambdaInlineSpec.v). *)
Definition inline_identity_statement : Prop :=
  ∀ (called : code_id) (x my_closure : variable) (ret exn : continuation)
    (metadata : code_metadata) (callee arg : simple) (k k_exn : continuation)
    (args_arity return_arity : arity),
    (* CR-someday mshinwell: The example leaves out code or calls whose
       return and exception continuations coincide. *)
    ret <> exn ->
    k <> k_exn ->
    ~ var_free_in_simple x arg ->
    ~ var_free_in_simple my_closure arg ->
    (* CR-someday mshinwell: The example leaves out partial applications,
       over-applications and tupled code. It requires the arity of the
       arguments and that of the parameters to have the same number of
       components. *)
    length args_arity = length (cm_params_arity metadata) ->
    cm_is_tupled metadata = false ->
    expr_refines
      (Let_static
         [Bind_code called (identity_code x my_closure ret exn metadata)]
         (Apply
            (Apply_expr (Some callee) (Direct called) [arg] k k_exn []
               args_arity return_arity)))
      (Let_static
         [Bind_code called (identity_code x my_closure ret exn metadata)]
         (Apply_cont (Apply_cont_expr k [arg] None))).
