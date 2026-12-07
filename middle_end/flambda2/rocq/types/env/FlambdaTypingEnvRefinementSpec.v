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


(* Refinement of terms relative to a typing environment.

   This file is to be reviewed: the definitions and the statements. The
   typing environment is FlambdaTypingEnv.v; what it is for the machine
   to satisfy one is FlambdaTypingEnvSpec.v ([env_satisfies_strictly]);
   the invariant is FlambdaTypingEnvInvariantSpec.v; refinement of
   states is FlambdaSemanticsSpec.v.

   [expr_refines_under tenv source target] is refinement under every
   state whose variables and static environment satisfy [tenv] strictly.
   The statements about the meet, the join and the provers assume strict
   satisfaction, so a rewrite that reads a type is justified under it.
   The README.md of middle_end/flambda2/rocq/ explains the terms
   refinement and satisfies.

   The statements are about:
   - how this relates to refinement under all environments, and that it
     holds of any two terms under an environment that is bottom;
   - replacing a [Simple] by its canonical element, and a [Switch] on a
     known naked immediate by its matching arm;
   - the steps by which Simplify's environment follows the term, such as
     defining a variable, which keep strict satisfaction;
   - rewriting under a [Let], in a [Let_cont] and in its handlers;
   - three small terms rewritten from the environment that knows nothing.

   The statements that extend the environment under a binder assume that
   the variables they bind are not bound in it, as Simplify's bound names
   are fresh. Most statements do not read the kinds that binders give: a
   handler is rewritten at every choice of kinds.

   The proofs, in FlambdaTypingEnvRefinementProofs.v, need no review. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaBindersSpec.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaContainerTypesSpec
  FlambdaSemanticsSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaBindingTime FlambdaEnvAliases
  FlambdaEnvAliasesSpec FlambdaTypingEnv FlambdaTypingEnvSpec
  FlambdaTypingEnvInvariantSpec FlambdaTypingEnvKindedSpec
  FlambdaTypingEnvExamplesSpec.
Import ListNotations.

Local Open Scope Z_scope.

(* ======================================================================== *)
(* Refinement relative to a typing environment                              *)
(* ======================================================================== *)

(* CR-someday mshinwell: After variant unboxing, a state may satisfy the
   environment only with poison exempt (decision D26). [expr_refines_under]
   and [expr_equivalent_under] require strict satisfaction, so they do not
   cover such states. *)
Definition expr_refines_under (tenv : Typing_env.t) (source target : expr)
    : Prop :=
  ∀ (vars : env) (conts : cont_env) (statics : static_env) (hp : heap)
    (rd : read_record),
    env_satisfies_strictly tenv statics vars ->
    refines (State source vars conts statics hp rd)
      (State target vars conts statics hp rd).

Definition expr_equivalent_under (tenv : Typing_env.t) (e e' : expr) : Prop :=
  ∀ (vars : env) (conts : cont_env) (statics : static_env) (hp : heap)
    (rd : read_record),
    env_satisfies_strictly tenv statics vars ->
    equivalent (State e vars conts statics hp rd)
      (State e' vars conts statics hp rd).

(* Refinement under all environments is refinement under any typing
   environment. *)
Definition expr_refines_under_weaken_statement : Prop :=
  ∀ (tenv : Typing_env.t) (source target : expr),
    expr_refines source target -> expr_refines_under tenv source target.

(* Under [Typing_env.create], where Simplify starts, it is refinement
   under all environments. *)
Definition expr_refines_under_create_statement : Prop :=
  ∀ source target : expr,
    expr_refines_under Typing_env.create source target
    <-> expr_refines source target.

Definition expr_equivalent_under_refines_statement : Prop :=
  ∀ (tenv : Typing_env.t) (e e' : expr),
    expr_equivalent_under tenv e e' -> expr_refines_under tenv e e'.

Definition expr_refines_under_trans_statement : Prop :=
  ∀ (tenv : Typing_env.t) (e e' e'' : expr),
    expr_refines_under tenv e e' ->
    expr_refines_under tenv e' e'' ->
    expr_refines_under tenv e e''.

(* Nothing satisfies an environment that is bottom. *)
Definition bottom_refines_under_statement : Prop :=
  ∀ (tenv : Typing_env.t) (e e' : expr),
    Typing_env.is_bottom tenv = true -> expr_equivalent_under tenv e e'.

(* ======================================================================== *)
(* Canonical elements                                                       *)
(* ======================================================================== *)

(* The canonical element that the environment answers for a [Simple] of
   a term, at the normal name mode ([Simplify_simple.simplify_simple]). *)
Definition canonical_in_terms (tenv : Typing_env.t) (s canonical : simple)
    : Prop :=
  Typing_env.mem_simple (Some Name_mode.normal) tenv s = true
  ∧ ∃ ty : flambda_type,
      Typing_env.type_simple_in_term_exn tenv (Some Name_mode.normal) s
      = Some (Some (ty, canonical)).

Definition apply_cont_canonical_statement : Prop :=
  ∀ (tenv : Typing_env.t) (k : continuation) (args args' : list simple)
    (action : option trap_action),
    Forall2 (canonical_in_terms tenv) args args' ->
    expr_equivalent_under tenv (Apply_cont (Apply_cont_expr k args action))
      (Apply_cont (Apply_cont_expr k args' action)).

Definition let_simple_canonical_statement : Prop :=
  ∀ (tenv : Typing_env.t) (x : variable) (kind : flambda_kind)
    (s canonical : simple) (body : expr),
    canonical_in_terms tenv s canonical ->
    expr_equivalent_under tenv (Let x kind (Simple s) body)
      (Let x kind (Simple canonical) body).

(* If the canonical element of the scrutinee is the naked immediate [i]
   and [find_arm] finds an arm for it, the [Switch] is equivalent to that
   arm. *)
Definition switch_known_statement : Prop :=
  ∀ (tenv : Typing_env.t) (scrutinee : simple) (i : Z)
    (arms : list (Z * apply_cont)) (ac : apply_cont),
    canonical_in_terms tenv scrutinee (Const (Naked_immediate i)) ->
    find_arm i arms = Some ac ->
    expr_equivalent_under tenv (Switch scrutinee arms) (Apply_cont ac).

(* ======================================================================== *)
(* The environment follows the term                                         *)
(* ======================================================================== *)

(* Defining a variable keeps strict satisfaction, where the machine binds
   it to a value of the kind given. *)
Definition add_variable_definition_env_satisfies_strictly_statement : Prop :=
  ∀ (tenv : Typing_env.t) (statics : static_env) (vars : env) (x : variable)
    (kind : flambda_kind) (v : value),
    typing_env_well_formed tenv = true ->
    Typing_env.mem None tenv (Name_var x) = false ->
    kind_of_value v = kind ->
    env_satisfies_strictly tenv statics vars ->
    env_satisfies_strictly
      (Typing_env.add_variable_definition tenv x kind Name_mode.normal)
      statics ((x, v) :: vars).

(* The same holds for parameters, which the machine binds each to a
   value of its kind. *)
Definition add_definitions_of_params_env_satisfies_strictly_statement : Prop :=
  ∀ (tenv : Typing_env.t) (statics : static_env) (vars vars' : env)
    (params : list (variable * flambda_kind)) (vs : list value),
    typing_env_invariant tenv ->
    distinct (map fst params) = true ->
    (∀ x : variable,
      x ∈ map fst params -> Typing_env.mem None tenv (Name_var x) = false) ->
    Forall2 (fun param v => kind_of_value v = snd param) params vs ->
    bind_params (map fst params) vs vars = Some vars' ->
    env_satisfies_strictly tenv statics vars ->
    env_satisfies_strictly (Typing_env.add_definitions_of_params tenv params)
      statics vars'.

(* Giving a variable in scope a type that its value in the machine has
   keeps strict satisfaction. The type speaks only of variables in scope,
   so it says the same of the machine's values as of the valuation that
   witnesses satisfaction. *)
Definition replace_equation_env_satisfies_strictly_statement : Prop :=
  ∀ (tenv : Typing_env.t) (statics : static_env) (vars : env) (x : variable)
    (ty : flambda_type),
    in_scope_in_terms tenv x ->
    (∀ y : variable, y ∈ free_variables ty -> in_scope_in_terms tenv y) ->
    (∀ v : value, lookup x vars = Some v -> type_satisfied statics vars v ty)
    ->
    env_satisfies_strictly tenv statics vars ->
    env_satisfies_strictly (Typing_env.replace_equation tenv (Name_var x) ty)
      statics vars.

(* Making equal two [Simple]s that have the same value in the machine
   keeps strict satisfaction. Their variables are in scope, so the
   valuation that witnesses satisfaction has the machine's values for
   them. The compiler gives [Typing_env.add_alias] two canonical
   elements; the statement asks only that [add_alias] answers an
   environment. *)
Definition add_alias_env_satisfies_strictly_statement : Prop :=
  ∀ (tenv : Typing_env.t) (statics : static_env) (vars : env)
    (canonical_element1 canonical_element2 : simple)
    (result : Typing_env.add_alias_result),
    (∀ x : variable,
      canonical_element1 = Var x ∨ canonical_element2 = Var x ->
      in_scope_in_terms tenv x) ->
    Typing_env.add_alias tenv canonical_element1 canonical_element2
    = Some (Ok result) ->
    eval_simple vars canonical_element1 = eval_simple vars canonical_element2
    ->
    env_satisfies_strictly tenv statics vars ->
    env_satisfies_strictly (Typing_env.add_alias_result_t result) statics
      vars.

(* The value of a [Simple] of the term is of the kind at which the
   environment has the [Simple]. The satisfaction premise is
   [env_satisfies], which allows the poison exemption. *)
Definition simple_of_kind_value_statement : Prop :=
  ∀ (tenv : Typing_env.t) (statics : static_env) (vars : env) (s : simple)
    (kind : flambda_kind) (v : value),
    env_satisfies tenv statics vars ->
    (∀ x : variable, s = Var x -> in_scope_in_terms tenv x) ->
    simple_of_kind tenv s kind ->
    eval_simple vars s = Some v ->
    kind_of_value v = kind.

(* ======================================================================== *)
(* Going under binders                                                      *)
(* ======================================================================== *)

(* The body of a [Let] is rewritten under the environment with the
   variable defined at [kind]. The theorem assumes that, on any heap and
   read record in a state that satisfies the environment strictly, any
   value that [exec_named] (FlambdaSemanticsLetSpec.v) returns for the defining
   expression has that kind. The kind [declared] is not read. *)
Definition let_refines_under_statement : Prop :=
  ∀ (tenv : Typing_env.t) (x : variable) (declared : flambda_kind)
    (defining_expr : named) (body body' : expr) (kind : flambda_kind),
    typing_env_well_formed tenv = true ->
    Typing_env.mem None tenv (Name_var x) = false ->
    (∀ (statics : static_env) (hp hp' : heap) (rd rd' : read_record)
       (vars : env) (v : value),
      env_satisfies_strictly tenv statics vars ->
      exec_named statics hp rd vars defining_expr = Some (v, hp', rd') ->
      kind_of_value v = kind) ->
    expr_refines_under
      (Typing_env.add_variable_definition tenv x kind Name_mode.normal) body
      body' ->
    expr_refines_under tenv (Let x declared defining_expr body)
      (Let x declared defining_expr body').

(* The same at the kind [declared], with no premise on the defining
   expression: the machine has no step at a [Let] whose value is not of
   that kind (FlambdaWellKindedSpec.v). Simplify defines the variable at
   that kind ([Typing_env.add_variable_definition] is a fatal error
   otherwise). *)
Definition let_declared_refines_under_statement : Prop :=
  ∀ (tenv : Typing_env.t) (x : variable) (declared : flambda_kind)
    (defining_expr : named) (body body' : expr),
    typing_env_well_formed tenv = true ->
    Typing_env.mem None tenv (Name_var x) = false ->
    expr_refines_under
      (Typing_env.add_variable_definition tenv x declared Name_mode.normal)
      body body' ->
    expr_refines_under tenv (Let x declared defining_expr body)
      (Let x declared defining_expr body').

(* The same with a type [ty] that the theorem assumes every value of the
   defining expression has, on any heap; the variable is defined at the
   kind of [ty], which speaks only of variables in scope at the [Let]. *)
Definition let_typed_refines_under_statement : Prop :=
  ∀ (tenv : Typing_env.t) (x : variable) (declared : flambda_kind)
    (defining_expr : named) (body body' : expr) (ty : flambda_type),
    typing_env_well_formed tenv = true ->
    Typing_env.mem None tenv (Name_var x) = false ->
    (∀ y : variable, y ∈ free_variables ty -> in_scope_in_terms tenv y) ->
    (∀ (statics : static_env) (hp hp' : heap) (rd rd' : read_record)
       (vars : env) (v : value),
      env_satisfies_strictly tenv statics vars ->
      exec_named statics hp rd vars defining_expr = Some (v, hp', rd') ->
      type_satisfied statics vars v ty) ->
    expr_refines_under
      (Typing_env.replace_equation
         (Typing_env.add_variable_definition tenv x
            (FlambdaTypeGrammar.kind ty) Name_mode.normal)
         (Name_var x) ty)
      body body' ->
    expr_refines_under tenv (Let x declared defining_expr body)
      (Let x declared defining_expr body').

(* A variable bound to a [Simple] is defined at the kind at which the
   environment has the [Simple], and made equal to it. In
   [Meet_env.add_equation] the compiler then gives the demoted name the
   alias type of the canonical element; for a variable, that step is
   [replace_equation_env_satisfies_strictly]. The statement asks only
   that [Typing_env.add_alias] answers an environment, not that the
   [Simple] is canonical. The kind [declared] is not read. *)
Definition let_simple_refines_under_statement : Prop :=
  ∀ (tenv : Typing_env.t) (x : variable) (declared : flambda_kind)
    (s : simple) (body body' : expr) (kind : flambda_kind)
    (result : Typing_env.add_alias_result),
    typing_env_well_formed tenv = true ->
    Typing_env.mem None tenv (Name_var x) = false ->
    (∀ y : variable, s = Var y -> in_scope_in_terms tenv y) ->
    simple_of_kind tenv s kind ->
    Typing_env.add_alias
      (Typing_env.add_variable_definition tenv x kind Name_mode.normal)
      (Var x) s
    = Some (Ok result) ->
    expr_refines_under (Typing_env.add_alias_result_t result) body body' ->
    expr_refines_under tenv (Let x declared (Simple s) body)
      (Let x declared (Simple s) body').

(* The body of a [Let_cont] runs where the [Let_cont] is. *)
Definition let_cont_body_refines_under_statement : Prop :=
  ∀ (tenv : Typing_env.t) (k : continuation) (handler : continuation_handler)
    (body body' : expr),
    expr_refines_under tenv body body' ->
    expr_refines_under tenv (Let_cont_non_recursive k handler body)
      (Let_cont_non_recursive k handler body').

Definition let_cont_recursive_body_refines_under_statement : Prop :=
  ∀ (tenv : Typing_env.t)
    (handlers : list (continuation * continuation_handler))
    (body body' : expr),
    expr_refines_under tenv body body' ->
    expr_refines_under tenv (Let_cont_recursive handlers body)
      (Let_cont_recursive handlers body').

(* A handler runs later, any number of times, with the variables of the
   place where it is defined unchanged and its parameters bound to the
   arguments of a use. It is rewritten with its parameters defined at
   every choice of kinds: the kinds in [metadata] are not read. *)
Definition let_cont_handler_refines_under_statement : Prop :=
  ∀ (tenv : Typing_env.t) (k : continuation) (params : list variable)
    (metadata : handler_metadata) (handler handler' body : expr),
    typing_env_invariant tenv ->
    distinct params = true ->
    (∀ x : variable,
      x ∈ params -> Typing_env.mem None tenv (Name_var x) = false) ->
    (* CR-someday mshinwell: This premise, like that of
       [let_cont_recursive_handler_refines_under_statement], leaves out a
       handler that refines only at the kinds of its parameters in
       [metadata]. [let_declared_refines_under_statement] has that case for
       a [Let]. *)
    (∀ kinds : list flambda_kind,
      length kinds = length params ->
      expr_refines_under
        (Typing_env.add_definitions_of_params tenv (combine params kinds))
        handler handler') ->
    expr_refines_under tenv
      (Let_cont_non_recursive k (Handler params metadata handler) body)
      (Let_cont_non_recursive k (Handler params metadata handler') body).

(* The same for one handler of a recursive [Let_cont], at every run of
   it. The theorem assumes that the two handlers agree on whether they
   bind something static ([binds_statics]), since a handler of a
   recursive [Let_cont] may not bind anything static. *)
Definition let_cont_recursive_handler_refines_under_statement : Prop :=
  ∀ (tenv : Typing_env.t)
    (before : list (continuation * continuation_handler)) (k : continuation)
    (params : list variable) (metadata : handler_metadata)
    (handler handler' : expr)
    (after : list (continuation * continuation_handler)) (body : expr),
    typing_env_invariant tenv ->
    distinct params = true ->
    (∀ x : variable,
      x ∈ params -> Typing_env.mem None tenv (Name_var x) = false) ->
    binds_statics handler = binds_statics handler' ->
    (∀ kinds : list flambda_kind,
      length kinds = length params ->
      expr_refines_under
        (Typing_env.add_definitions_of_params tenv (combine params kinds))
        handler handler') ->
    expr_refines_under tenv
      (Let_cont_recursive
         (before ++ (k, Handler params metadata handler) :: after) body)
      (Let_cont_recursive
         (before ++ (k, Handler params metadata handler') :: after) body).

(* ======================================================================== *)
(* Examples                                                                 *)
(* ======================================================================== *)

(* The variables are those of FlambdaTypingEnvExamplesSpec.v. Each term
   is closed but for its continuations, so Simplify starts on it with the
   environment that knows nothing. The examples show that the premises of
   the statements above can be met together. *)

(* [let p = 7 in let x = p in apply_cont k x]. At the first [Let], [p]
   is defined and made equal to the constant, its canonical element. At
   the second, [p] is replaced by the constant, and [x] is defined and
   made equal to it; in the body [x] is replaced by the constant. Removing
   the two [Let]s, then unused, is [unused_let_statement]
   (FlambdaUnusedBindingsSpec.v). *)
Definition example_constant_propagated_statement : Prop :=
  ∀ k : continuation,
    expr_refines
      (Let example_p Value (Simple (Const (Tagged_immediate 7)))
         (Let example_x Value (Simple (Var example_p))
            (Apply_cont (Apply_cont_expr k [Var example_x] None))))
      (Let example_p Value (Simple (Const (Tagged_immediate 7)))
         (Let example_x Value (Simple (Const (Tagged_immediate 7)))
            (Apply_cont
               (Apply_cont_expr k [Const (Tagged_immediate 7)] None)))).

(* [let i = 1 in switch i with 0 -> k0 | 1 -> k1]: the scrutinee is
   known to be the constant, so the [Switch] is its arm. *)
Definition example_switch_known_statement : Prop :=
  ∀ k0 k1 : continuation,
    expr_refines
      (Let example_i (Naked_number Kind_naked_immediate)
         (Simple (Const (Naked_immediate 1)))
         (Switch (Var example_i)
            [(0, Apply_cont_expr k0 [] None);
             (1, Apply_cont_expr k1 [] None)]))
      (Let example_i (Naked_number Kind_naked_immediate)
         (Simple (Const (Naked_immediate 1)))
         (Apply_cont (Apply_cont_expr k1 [] None))).

(* A loop:

     let rec k p =
       let x = 7 in
       let_cont j () = apply_cont exit [result] in
       switch p with 0 -> apply_cont k 1 | 1 -> apply_cont j ()
     in
     apply_cont k 0

   For either [result] in the statement below, if the continuations are
   distinct, the loop calls [exit] with the value 7 on its second turn.
   With [result] the variable [x], the handler of the loop is rewritten
   under the environment with [p] defined at any kind; in it [x] is made
   equal to the constant, and under that the handler of [j] is rewritten
   with [x] replaced by the constant. *)
Definition example_loop_handler (k j exit : continuation) (result : simple)
    : continuation_handler :=
  Handler [example_p]
    (make_handler_metadata [Naked_number Kind_naked_immediate])
    (Let example_x Value (Simple (Const (Tagged_immediate 7)))
       (Let_cont_non_recursive j
          (Handler [] (make_handler_metadata [])
             (Apply_cont (Apply_cont_expr exit [result] None)))
          (Switch (Var example_p)
             [(0, Apply_cont_expr k [Const (Naked_immediate 1)] None);
              (1, Apply_cont_expr j [] None)]))).

Definition example_loop_statement : Prop :=
  ∀ k j exit : continuation,
    expr_refines
      (Let_cont_recursive
         [(k, example_loop_handler k j exit (Var example_x))]
         (Apply_cont (Apply_cont_expr k [Const (Naked_immediate 0)] None)))
      (Let_cont_recursive
         [(k, example_loop_handler k j exit (Const (Tagged_immediate 7)))]
         (Apply_cont (Apply_cont_expr k [Const (Naked_immediate 0)] None))).
