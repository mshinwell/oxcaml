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

(* The environment in which Simplify rewrites code that a [Let_static] binds.

   This file is to be reviewed: the definitions and the statements,
   against middle_end/flambda2/types/env/typing_env.ml ([closure_env]),
   middle_end/flambda2/simplify/env/downwards_env.ml
   ([enter_set_of_closures]) and
   middle_end/flambda2/simplify/simplify_set_of_closures.ml
   ([dacc_inside_function]). The types of the symbols are those of
   FlambdaSimplifyStaticsSpec.v.

   [Typing_env.closure_env] keeps the types of the symbols and puts the
   variables bound outside the code out of scope: they stay known to the
   types but may not occur in the term. [code_env_in] starts from the
   environment after the group that binds the code, and
   FlambdaSimplifyPassSpec.v leaves the code unchanged if [code_env_in]
   fails or either body binds something static. The statements cover
   satisfaction at a call, refinement of the body of code and renaming.

   The compiler simplifies code that is not a stub where a set of closures
   uses it, and may know more there. Unless it simplifies stubs as other
   code, [Simplify_static_const.simplify_static_consts] simplifies a stub
   where it is bound
   ([Simplify_set_of_closures.simplify_static_stub_function]). There the
   symbols that the group binds to closures have no types, and of the
   other symbols of the group only those bound before the code have their
   types.

   The compiler defines the parameters, then [my_closure], then region and
   depth variables; it gives [my_closure] the alias type of the closure,
   or an unknown type in a stub simplified on its own. The model's code
   has no stub flag and no region or depth variables. As in
   FlambdaSemanticsCallSpec.call_code, [my_closure] comes first, only where the
   code says that it is used, at the kind [Value] and with no type. The
   checks of [define_variables_checked] are a further difference.

   The README.md of middle_end/flambda2/rocq/ explains the terms
   refinement and commutes with renaming. FlambdaSimplifyCodeEnvProofs.v,
   which has the proofs, needs no review. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaBindersSpec.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaCode FlambdaKind
  FlambdaContainerTypesSpec FlambdaValueSpec FlambdaPrimitive
  FlambdaSemanticsSpec
  FlambdaNominalSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaBindingTime FlambdaTypingEnv
  FlambdaTypingEnvSpec FlambdaTypingEnvInvariantSpec
  FlambdaTypingEnvExamplesSpec FlambdaTypingEnvRefinementSpec
  FlambdaTypeRenameSpec FlambdaEnvRenameSpec FlambdaSimplifyStaticsSpec.
Import ListNotations.

Local Open Scope Z_scope.

(* ======================================================================== *)
(* The environment of the body of code                                      *)
(* ======================================================================== *)

(* Defines the variables in order at their kinds with no types, checking
   first that the environment is well formed and does not bind the
   variable. The compiler, whose variables are fresh, has no such checks. *)
Fixpoint define_variables_checked (tenv : Typing_env.t)
    (definitions : list (variable * flambda_kind)) : option Typing_env.t :=
  match definitions with
  | [] => Some tenv
  | (x, kind) :: definitions =>
    if
      typing_env_well_formed tenv
      && negb (Typing_env.mem None tenv (Name_var x))
    then
      define_variables_checked
        (Typing_env.add_variable_definition tenv x kind Name_mode.normal)
        definitions
    else None
  end.

(* [Typing_env.closure_env tenv], then [my_closure] where the code says
   that it is used, then the parameters; [None] if the number of flattened
   kinds differs from the number of parameters, or a check fails. *)
Definition code_env_in (tenv : Typing_env.t) (params : list variable)
    (my_closure : variable) (metadata : code_metadata)
    : option Typing_env.t :=
  let kinds := unarize (cm_params_arity metadata) in
  if
    Nat.eqb (length kinds) (length params)
    && typing_env_well_formed (Typing_env.closure_env tenv)
  then
    define_variables_checked (Typing_env.closure_env tenv)
      (my_closure_bound (cm_is_my_closure_used metadata) my_closure Value
       ++ combine params kinds)
  else None.

(* Where [code_env_in] answers, it answers this environment. *)
Definition code_env_in_statement : Prop :=
  ∀ (tenv : Typing_env.t) (params : list variable) (my_closure : variable)
    (metadata : code_metadata) (tenv_code : Typing_env.t),
    code_env_in tenv params my_closure metadata = Some tenv_code ->
    tenv_code
    = Typing_env.add_definitions_of_params
        (if cm_is_my_closure_used metadata
         then
           Typing_env.add_variable_definition (Typing_env.closure_env tenv)
             my_closure Value Name_mode.normal
         else Typing_env.closure_env tenv)
        (combine params (unarize (cm_params_arity metadata))).

(* ======================================================================== *)
(* It is satisfied where the code runs                                      *)
(* ======================================================================== *)

(* If [Typing_env.closure_env tenv] is well formed, a static environment
   that strictly satisfies [tenv] with some variables strictly satisfies
   [Typing_env.closure_env tenv] with none. *)
Definition closure_env_env_satisfies_strictly_statement : Prop :=
  ∀ (tenv : Typing_env.t) (statics : static_env) (vars : env),
    typing_env_well_formed (Typing_env.closure_env tenv) = true ->
    env_satisfies_strictly tenv statics vars ->
    env_satisfies_strictly (Typing_env.closure_env tenv) statics [].

(* If [code_env_in] answers and [tenv] is strictly satisfied, so is the
   environment of the code, by the bindings of a call whose callee has kind
   [Value] and whose arguments have the flattened kinds of the parameters. *)
Definition code_env_in_satisfied_statement : Prop :=
  ∀ (tenv : Typing_env.t) (params : list variable) (my_closure : variable)
    (metadata : code_metadata) (tenv_code : Typing_env.t)
    (statics : static_env) (vars : env) (vs : list value) (callee : value)
    (callee_vars : env),
    code_env_in tenv params my_closure metadata = Some tenv_code ->
    env_satisfies_strictly tenv statics vars ->
    map kind_of_value vs = unarize (cm_params_arity metadata) ->
    kind_of_value callee = Value ->
    bind_params params vs
      (my_closure_bound (cm_is_my_closure_used metadata) my_closure callee)
    = Some callee_vars ->
    env_satisfies_strictly tenv_code statics callee_vars.

(* ======================================================================== *)
(* The body of code that a [Let_static] binds                               *)
(* ======================================================================== *)

(* The environment of the body of a [Let_static] does not depend on the
   code that the group binds. *)
Definition add_static_bindings_code_statement : Prop :=
  ∀ (tenv : Typing_env.t) (before : list static_binding) (id : code_id)
    (c c' : code) (after : list static_binding),
    add_static_bindings tenv (before ++ Bind_code id c :: after)
    = add_static_bindings tenv (before ++ Bind_code id c' :: after).

(* If neither body of code binds something static, refinement of the bodies
   under the environment that [code_env_in] answers implies refinement
   under [tenv] of the two [Let_static] terms. *)
Definition let_static_code_typed_statement : Prop :=
  ∀ (tenv : Typing_env.t) (before : list static_binding) (id : code_id)
    (params : list variable) (my_closure : variable)
    (ret exn : continuation) (metadata : code_metadata)
    (code_body code_body' : expr) (after : list static_binding)
    (body : expr) (tenv_code : Typing_env.t),
    code_env_in
      (add_static_bindings tenv
         (before
          ++ Bind_code id (Code params my_closure ret exn metadata code_body)
          :: after))
      params my_closure metadata
    = Some tenv_code ->
    (* CR-someday mshinwell: The premises [binds_statics] leave out code whose
       body binds something static. A call that enters such code is
       undefined ([call_code]). *)
    binds_statics code_body = false ->
    binds_statics code_body' = false ->
    expr_refines_under tenv_code code_body code_body' ->
    expr_refines_under tenv
      (Let_static
         (before
          ++ Bind_code id (Code params my_closure ret exn metadata code_body)
          :: after)
         body)
      (Let_static
         (before
          ++ Bind_code id
               (Code params my_closure ret exn metadata code_body')
          :: after)
         body).

(* ======================================================================== *)
(* Renaming                                                                 *)
(* ======================================================================== *)

(* Renaming [tenv], the parameters and [my_closure] renames the answer of
   [code_env_in]. The metadata has no variable. *)
Definition code_env_in_rename_statement : Prop :=
  ∀ (r : renaming) (tenv : Typing_env.t) (params : list variable)
    (my_closure : variable) (metadata : code_metadata),
    code_env_in (rename_typing_env r tenv) (map (rename_variable r) params)
      (rename_variable r my_closure) metadata
    = option_map (rename_typing_env r)
        (code_env_in tenv params my_closure metadata).

(* ======================================================================== *)
(* An example                                                               *)
(* ======================================================================== *)

(* With the names of FlambdaTypingEnvExamplesSpec.v:
   [let_static s = Block 0 (7) and code f (x) = (let q = Block_load s 0
   in apply_cont ret q) in body]. In the code the type of [s] says that
   field 0 of [s] is 7, so [q] is bound to 7 and its use replaced by 7. *)
Definition example_load_in_code_statement : Prop :=
  ∀ (ret exn : continuation) (body : expr),
    let bindings (code_body : expr) : list static_binding :=
      [Bind_symbol example_s
         (Static_const_block 0 [Const (Tagged_immediate 7)]);
       Bind_code example_f
         (Code [example_x] example_my_closure ret exn
            (make_code_metadata [Singleton Value] [Singleton Value])
            code_body)]
    in
    expr_refines_under Typing_env.create
      (Let_static
         (bindings
            (Let example_q Value
               (Prim
                  (Unary
                     (Block_load
                        (Block_access_values (Some 0) (Some 1) Any_value)
                        Immutable 0))
                  [Symbol example_s])
               (Apply_cont (Apply_cont_expr ret [Var example_q] None))))
         body)
      (Let_static
         (bindings
            (Let example_q Value (Simple (Const (Tagged_immediate 7)))
               (Apply_cont
                  (Apply_cont_expr ret [Const (Tagged_immediate 7)] None))))
         body).

(* A call of [callee] with one argument, that takes one value and
   returns one. *)
Definition example_call (callee : simple) (kind : call_kind) (arg : simple)
    (k exn : continuation) : expr :=
  Apply
    (Apply_expr (Some callee) kind [arg] k exn [] [Singleton Value]
       [Singleton Value]).

(* [let rec f x = f x] at toplevel, and a call of it:
   [let_static s = the closure of the code f and code f (x) = (apply s
   x) in apply s 7]. From the type of [s], the closures of the code [f],
   both indirect calls become direct calls of the code
   (FlambdaSimplifyApplySpec.simplify_apply_refines_under_statement). *)
Definition example_call_of_static_closure_statement : Prop :=
  ∀ (k exn ret exn' : continuation),
    let bindings (kind : call_kind) : list static_binding :=
      [Bind_symbol example_s (Static_const_set_of_closures example_f []);
       Bind_code example_f
         (Code [example_x] example_my_closure ret exn'
            (make_code_metadata [Singleton Value] [Singleton Value])
            (example_call (Symbol example_s) kind (Var example_x) ret exn'))]
    in
    expr_refines_under Typing_env.create
      (Let_static (bindings Indirect_unknown_arity)
         (example_call (Symbol example_s) Indirect_unknown_arity
            (Const (Tagged_immediate 7)) k exn))
      (Let_static (bindings (Direct example_f))
         (example_call (Symbol example_s) (Direct example_f)
            (Const (Tagged_immediate 7)) k exn)).
