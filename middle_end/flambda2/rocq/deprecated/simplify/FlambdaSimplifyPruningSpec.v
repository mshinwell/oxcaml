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


(* A function that simplifies a term by types and prunes [Switch] arms.
   It removes the arms that the type of the scrutinee excludes.

   This file is to be reviewed: every definition and every statement.
   [prune_by_types] is meant to be extracted and run by the validation of
   middle_end/flambda2/tests/semantics/; nothing runs it yet.

   The removal of arms (FlambdaSimplifySwitchSpec.v) rests on the contract
   of the meet, which assumes a valid static environment; a step does not
   keep that, so the theorems here hold from the states that have
   [run_valid], which a step keeps: every value of the state is valid,
   every term that it holds has well-formed sets of closures, and its
   static sets are bound.

   [simplify_expr_pruning prune tenv fit e] is [simplify_expr tenv e] with
   [prune], a rewrite of a [Switch] asked to satisfy [switch_rewrite_sound],
   and a boolean [fit] ([known_to_fit]). Where [fit] is false, or a test
   of this file fails, nothing is pruned. The main statements:
   - [simplify_expr_pruning_refines_statement]: [expr_refines_from_valid]
     holds from the term to the result, given [switch_rewrite_sound prune]
     and [known_to_fit tenv fit];
   - [simplify_by_types_pruning_refines_statement]: from the environment
     that knows nothing, [program_refines] holds from a unit whose sets of
     closures are well formed to the result;
   - [prune_by_types_refines_statement]: [prune_by_types], the function at
     [meet_to_prove] and the join that forgets, applied only where the sets
     of closures are well formed, has [program_refines] with no premise.
   The README.md of middle_end/flambda2/rocq/ explains the terms
   refinement and the join that forgets. The proofs are in
   FlambdaSimplifyPruningProofs.v. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaBindersSpec.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec FlambdaValueSpec FlambdaPrimitive
  FlambdaSemanticsSpec
  FlambdaWellFormedSpec FlambdaClosuresSpec FlambdaContextWhereSpec
  FlambdaUnusedStaticsSpec FlambdaNormaliseSpec FlambdaUnusedContsSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaTypeWellFormedSpec FlambdaBindingTime
  FlambdaEnvAliases FlambdaEnvAliasesSpec FlambdaEnvAliasesInvariantSpec
  FlambdaTypingEnv FlambdaTypingEnvSpec FlambdaTypingEnvInvariantSpec
  FlambdaTypingEnvKindedSpec FlambdaTypingEnvExamplesSpec
  FlambdaTypingEnvRefinementSpec FlambdaMeet FlambdaMeetSpec
  FlambdaSimplifyPrimitivesSpec FlambdaSimplifyApplySpec
  FlambdaSimplifyStaticsSpec FlambdaSimplifyCodeEnvSpec
  FlambdaSimplifyHandlersSpec FlambdaSimplifyPassSpec.
From OxCamlFlambda2Types Require FlambdaMeetExamplesSpec
  FlambdaSimplifySwitchSpec.
From OxCamlFlambda2 Require Import FlambdaPrimitiveLawsSpec.
Import ListNotations.

Local Open Scope Z_scope.

(* ======================================================================== *)
(* The states of a run of a unit whose sets of closures are well formed     *)
(* ======================================================================== *)

(* What holds of every state of the run of a unit whose sets of closures
   are well formed: [sets_inv] (the sets of every term that the state holds
   are well formed, and its static sets are bound) and [state_valid] (every
   value that it holds is valid), both of FlambdaClosuresSpec.v. *)
Definition run_valid (s : state) : Prop := sets_inv s ∧ state_valid s.

(* A step keeps [run_valid]. *)
Definition run_valid_kept_statement : Prop := kept_by_step run_valid.

(* The state that a unit starts in has [run_valid] if the sets of closures
   of the unit are well formed. *)
Definition run_valid_initial_statement : Prop :=
  ∀ e : expr,
    sets_well_formed e = true ->
    run_valid (State e [] [] empty_static_env empty_heap no_reads).

(* The static environment of a state that has [run_valid] is valid. *)
Definition run_valid_statics_statement : Prop :=
  ∀ s : state, run_valid s -> statics_valid (state_statics s).

(* [run_valid] asks of the expression of the state only that its sets are
   well formed: it holds again when the expression is replaced by any whose
   sets are well formed. *)
Definition run_valid_expr_statement : Prop :=
  ∀ (e e' : expr) (vars : env) (conts : cont_env) (statics : static_env)
    (hp : heap) (rd : read_record),
    sets_well_formed e' = true ->
    run_valid (State e vars conts statics hp rd) ->
    run_valid (State e' vars conts statics hp rd).

(* ======================================================================== *)
(* Refinement from those states                                             *)
(* ======================================================================== *)

(* [expr_refines_under] (FlambdaTypingEnvRefinementSpec.v), restricted to
   the states of the source that have [run_valid]. *)
Definition expr_refines_from_valid (tenv : Typing_env.t)
    (source target : expr) : Prop :=
  ∀ (vars : env) (conts : cont_env) (statics : static_env) (hp : heap)
    (rd : read_record),
    run_valid (State source vars conts statics hp rd) ->
    env_satisfies_strictly tenv statics vars ->
    refines (State source vars conts statics hp rd)
      (State target vars conts statics hp rd).

(* Refinement in every state that satisfies the environment, and refinement
   in those whose static environment is also valid
   ([expr_refines_under_valid], FlambdaSimplifySwitchSpec.v), each imply
   [expr_refines_from_valid]. *)
Definition from_valid_weaken_statement : Prop :=
  ∀ (tenv : Typing_env.t) (e e' : expr),
    (expr_refines_under tenv e e' -> expr_refines_from_valid tenv e e')
    ∧ (FlambdaSimplifySwitchSpec.expr_refines_under_valid tenv e e' ->
       expr_refines_from_valid tenv e e').

(* [expr_refines_from_valid] is transitive where the sets of closures of the
   middle term are well formed. *)
Definition expr_refines_from_valid_trans_statement : Prop :=
  ∀ (tenv : Typing_env.t) (e e' e'' : expr),
    sets_well_formed e' = true ->
    expr_refines_from_valid tenv e e' ->
    expr_refines_from_valid tenv e' e'' ->
    expr_refines_from_valid tenv e e''.

(* From the environment that knows nothing ([Typing_env.create]), it gives
   [program_refines] if the sets of closures of the source are well
   formed. *)
Definition from_valid_program_statement : Prop :=
  ∀ e e' : expr,
    sets_well_formed e = true ->
    expr_refines_from_valid Typing_env.create e e' ->
    program_refines e e'.

(* ======================================================================== *)
(* A function that rewrites a [Switch]                                      *)
(* ======================================================================== *)

(* A function that may rewrite a [Switch] under a typing environment, given
   the scrutinee and the arms; [None] means that it does not. *)
Definition switch_rewrite : Type :=
  Typing_env.t -> simple -> list (Z * apply_cont) -> option expr.

(* What is asked of such a function: what it answers has well-formed sets
   of closures, and [expr_refines_under_valid] holds from the [Switch] to
   it where the environment passes [typing_env_fits] and the scrutinee may
   occur in terms: it is a constant, or a name bound in the normal name
   mode. *)
Definition switch_rewrite_sound (prune : switch_rewrite) : Prop :=
  ∀ (tenv : Typing_env.t) (scrutinee : simple)
    (arms : list (Z * apply_cont)) (e : expr),
    prune tenv scrutinee arms = Some e ->
    sets_well_formed e = true
    ∧ (typing_env_fits tenv ->
       Typing_env.mem_simple (Some Name_mode.normal) tenv scrutinee = true ->
       FlambdaSimplifySwitchSpec.expr_refines_under_valid tenv
         (Switch scrutinee arms) e).

(* The function of FlambdaSimplifySwitchSpec.v that removes the arms that a
   meet excludes has [switch_rewrite_sound], for a meet that has
   [meet_bottom_sound]. *)
Definition simplify_switch_rewrite_sound_statement : Prop :=
  ∀ meet : meet_function,
    meet_bottom_sound meet ->
    switch_rewrite_sound (FlambdaSimplifySwitchSpec.simplify_switch meet).

(* The function that rewrites no [Switch]. *)
Definition no_pruning : switch_rewrite := fun _ _ _ => None.

(* ======================================================================== *)
(* Where a meet may be made                                                 *)
(* ======================================================================== *)

(* What the boolean [fit] stands for: where it is true, the environment has
   [typing_env_invariant] and [aliases_kinded], called the two conditions
   below. They include the conditions of [typing_env_fits] that have no
   boolean test, [levels_agree] (part of the invariant) and
   [aliases_kinded]. *)
(* CR mshinwell: the boolean and the tests of this section are not
   Simplify's, as the tests of the first function are not. They are
   the premises of the statements by which the pruning is right,
   tested so that the theorem of the function needs none. That they
   pass on the environments that the function builds is not stated;
   the example at the end is one where they do. The other choice is
   to prove [typing_env_fits] of every environment that the function
   builds, which needs each type that a rewrite gives a variable to
   be shown to fit. *)
Definition known_to_fit (tenv : Typing_env.t) (fit : bool) : Prop :=
  fit = true -> typing_env_invariant tenv ∧ aliases_kinded tenv.

(* A test of the type that the environment gives a name: it is well formed;
   each of its aliases, and each name with an equation inside it, has the
   kind at which the type uses it; it is not obviously bottom; and the type
   of a symbol has the kind [Value]. *)
Definition type_fits_b (tenv : Typing_env.t) (n : name)
    (entry : flambda_type * Binding_time.With_name_mode.t) : bool :=
  type_well_formed (fst entry)
  && forallb (fun alias => simple_of_kind_b tenv (fst alias) (snd alias))
       (aliases_with_kinds (fst entry))
  && forallb
       (fun equation =>
          simple_of_kind_b tenv (simple_of_name (fst equation))
            (snd equation))
       (equation_names_with_kinds (fst entry))
  && negb (is_obviously_bottom (fst entry))
  && match n with
     | Name_var _ => true
     | Name_symbol _ => kind_eqb (kind (fst entry)) Value
     end.

Definition types_fit_b (tenv : Typing_env.t) : bool :=
  Keyed.for_all_bindings_b name_eqb (type_fits_b tenv)
    (Typing_env.names_to_types tenv).

(* With [typing_env_invariant] and [aliases_kinded], the test [types_fit_b]
   gives [typing_env_fits]. *)
Definition types_fit_b_fits_statement : Prop :=
  ∀ tenv : Typing_env.t,
    typing_env_invariant tenv ->
    aliases_kinded tenv ->
    types_fit_b tenv = true ->
    typing_env_fits tenv.

(* A test of two simples before they are made aliases: both are canonical
   and of the kind given, and each that is a name is bound. *)
Definition alias_keeps_fit (tenv : Typing_env.t) (e1 e2 : simple)
    (kind : flambda_kind) : bool :=
  is_canonical_b (Typing_env.aliases tenv) e1
  && is_canonical_b (Typing_env.aliases tenv) e2
  && Typing_env.mem_simple None tenv e1
  && Typing_env.mem_simple None tenv e2
  && simple_of_kind_b tenv e1 kind
  && simple_of_kind_b tenv e2 kind.

(* A test of the name and of its new type before the equation on the name
   is replaced. *)
Definition equation_keeps_fit (tenv : Typing_env.t) (n : name)
    (ty : flambda_type) : bool :=
  Typing_env.mem None tenv n
  && forallb (fun y => Typing_env.mem None tenv (Name_var y))
       (free_variables ty)
  && match Keyed.lookup name_eqb n (Typing_env.names_to_types tenv) with
     | Some entry => kind_eqb (kind ty) (kind (fst entry))
     | None => true
     end
  && match get_alias_opt ty with
     | Some _ =>
       negb (is_canonical_b (Typing_env.aliases tenv) (simple_of_name n))
     | None => true
     end
  && (negb (is_obviously_unknown ty)
      || negb
           (is_some
              (Keyed.lookup name_eqb n
                 (flat_map Typing_env_level.equations
                    (map Typing_env.One_level.level
                       (Typing_env.prev_levels tenv))))))
  && simple_of_kind_b tenv (simple_of_name n) (kind ty).

(* Whether the environment that [simplify_let] answers is known to keep the
   two conditions, by its cases: a variable that is only defined keeps
   them; one that becomes an alias, or is given a type, keeps them if the
   test above passes once the variable is defined. *)
Definition let_keeps_fit (tenv : Typing_env.t) (x : variable)
    (defining_expr : named) : bool :=
  match simplify_named tenv defining_expr with
  | Becomes_simple s =>
    match simplify_simple tenv s with
    | Some (ty, canonical) =>
      alias_keeps_fit
        (Typing_env.add_variable_definition tenv x (kind ty)
           Name_mode.normal)
        (Var x) canonical (kind ty)
    | None => false
    end
  | Stays_with_type ty =>
    equation_keeps_fit
      (Typing_env.add_variable_definition tenv x (kind ty) Name_mode.normal)
      (Name_var x) ty
  | Stays_with_kind _ => true
  | Becomes_invalid | Not_known => false
  end.

Definition let_keeps_fit_sound_statement : Prop :=
  ∀ (tenv tenv' : Typing_env.t) (fit : bool) (x : variable)
    (defining_expr defining_expr' : named),
    known_to_fit tenv fit ->
    simplify_let tenv x defining_expr = Step_let defining_expr' tenv' ->
    known_to_fit tenv' (fit && let_keeps_fit tenv x defining_expr).

(* The same for the symbols of a [Let_static], by the cases of
   [add_static_bindings] (FlambdaSimplifyStaticsSpec.v): a symbol that is
   only defined keeps the two conditions; one given the type of its
   constant keeps them if [equation_keeps_fit] passes once the symbol is
   defined. *)
Fixpoint block_like_bindings_keep_fit (tenv : Typing_env.t)
    (bindings : list static_binding) : bool :=
  match bindings with
  | [] => true
  | Bind_symbol s const :: bindings =>
    if is_closure_const const
    then block_like_bindings_keep_fit tenv bindings
    else
      match static_const_type_in tenv const with
      | Some ty =>
        equation_keeps_fit (Typing_env.add_symbol_definition tenv s)
          (Name_symbol s) ty
        && block_like_bindings_keep_fit (define_symbol_with_type tenv s ty)
             bindings
      | None =>
        block_like_bindings_keep_fit
          (Typing_env.add_symbol_definition tenv s) bindings
      end
  | (Bind_code _ _ | Bind_deleted_code _) :: bindings =>
    block_like_bindings_keep_fit tenv bindings
  end.

(* The same for the last pass of [add_static_bindings], which gives the
   symbols bound to closures their types: each symbol is already defined,
   and the test is made in the environment as it is when the symbol is
   given its type. *)
Fixpoint closure_bindings_keep_fit (prior tenv : Typing_env.t)
    (bindings : list static_binding) : bool :=
  match bindings with
  | [] => true
  | Bind_symbol s const :: bindings =>
    if is_closure_const const
    then
      match static_const_type_in prior const with
      | Some ty =>
        equation_keeps_fit tenv (Name_symbol s) ty
        && closure_bindings_keep_fit prior
             (Typing_env.replace_equation tenv (Name_symbol s) ty) bindings
      | None => closure_bindings_keep_fit prior tenv bindings
      end
    else closure_bindings_keep_fit prior tenv bindings
  | (Bind_code _ _ | Bind_deleted_code _) :: bindings =>
    closure_bindings_keep_fit prior tenv bindings
  end.

Definition statics_keep_fit (tenv : Typing_env.t)
    (bindings : list static_binding) : bool :=
  let defined :=
    Typing_env.add_symbol_definitions tenv (closure_symbols_of bindings)
  in
  let prior := add_block_like_bindings defined bindings in
  block_like_bindings_keep_fit defined bindings
  && closure_bindings_keep_fit prior prior bindings.

Definition statics_keep_fit_sound_statement : Prop :=
  ∀ (tenv : Typing_env.t) (fit : bool) (bindings : list static_binding),
    known_to_fit tenv fit ->
    known_to_fit (add_static_bindings tenv bindings)
      (fit && statics_keep_fit tenv bindings).

(* The environment of the body of code ([code_env_in],
   FlambdaSimplifyCodeEnvSpec.v) has the two conditions if the environment
   that it is made from has them. *)
Definition code_env_in_known_to_fit_statement : Prop :=
  ∀ (tenv : Typing_env.t) (fit : bool) (params : list variable)
    (my_closure : variable) (metadata : code_metadata)
    (tenv_code : Typing_env.t),
    known_to_fit tenv fit ->
    code_env_in tenv params my_closure metadata = Some tenv_code ->
    known_to_fit tenv_code fit.

(* The same for the environment of a handler ([handler_env],
   FlambdaSimplifyHandlersSpec.v). *)
Definition handler_env_known_to_fit_statement : Prop :=
  ∀ (tenv : Typing_env.t) (fit : bool) (params : list variable)
    (metadata : handler_metadata) (tenv_handler : Typing_env.t),
    known_to_fit tenv fit ->
    handler_env tenv params metadata = Some tenv_handler ->
    known_to_fit tenv_handler fit.

(* ======================================================================== *)
(* Where a continuation is applied                                          *)
(* ======================================================================== *)

(* Tests of whether the environments that the functions of the section
   "Where a continuation is applied" of FlambdaSimplifyPassSpec.v answer
   keep the two conditions: each alias that they add passes
   [alias_keeps_fit] where it is added, and each [Let] on the way to the
   application passes [let_keeps_fit]. A test is sufficient, not
   necessary: where its function answers no environment it may still
   answer false, which costs only the pruning under the handler. *)

(* The test for [arm_env]. *)
Definition arm_env_keeps_fit (tenv : Typing_env.t) (scrutinee : simple)
    (d : Z) : bool :=
  match simplify_simple tenv scrutinee with
  | Some (_, Var c) =>
    if simple_in_terms_b tenv (Var c)
       && simple_of_kind_b tenv (Var c) naked_immediate_kind
    then
      match Typing_env.add_alias tenv (Var c) (Const (Naked_immediate d)) with
      | Some (Ok _) =>
        alias_keeps_fit tenv (Var c) (Const (Naked_immediate d))
          naked_immediate_kind
      | Some Unknown | Some Bottom | None => true
      end
    else true
  | Some (_, (Const _ | Symbol _)) | None => true
  end.

(* The test for [bind_params_to_args]. *)
Fixpoint bind_params_to_args_keep_fit (aliased : simple -> bool)
    (tenv : Typing_env.t)
    (bindings : list (variable * flambda_kind * simple)) : bool :=
  match bindings with
  | [] => true
  | (x, kind, canonical) :: bindings =>
    if
      typing_env_well_formed tenv
      && negb (Typing_env.mem None tenv (Name_var x))
    then
      let defined :=
        Typing_env.add_variable_definition tenv x kind Name_mode.normal
      in
      if
        aliased canonical && simple_in_terms_b tenv canonical
        && simple_of_kind_b tenv canonical kind
      then
        match Typing_env.add_alias defined (Var x) canonical with
        | Some (Ok result) =>
          alias_keeps_fit defined (Var x) canonical kind
          && bind_params_to_args_keep_fit aliased
               (Typing_env.add_alias_result_t result) bindings
        | Some Unknown | Some Bottom | None =>
          bind_params_to_args_keep_fit aliased defined bindings
        end
      else bind_params_to_args_keep_fit aliased defined bindings
    else true
  end.

(* The test for [use_env]. *)
Definition use_env_keeps_fit (scope tenv : Typing_env.t)
    (params : list variable) (metadata : handler_metadata)
    (args : list simple) : bool :=
  match simplify_simples tenv args with
  | Some answers =>
    bind_params_to_args_keep_fit
      (fun canonical =>
         simple_in_terms_b scope canonical && not_among params canonical)
      tenv
      (combine (combine params (hm_params_kinds metadata)) (map snd answers))
  | None => true
  end.

(* The test for [leaf_uses]: the environment of each arm that applies [k]. *)
Definition leaf_uses_keep_fit (tenv : Typing_env.t) (k : continuation)
    (e : expr) : bool :=
  match e with
  | Switch scrutinee arms =>
    forallb
      (fun arm =>
         negb (Pos.eqb (ac_continuation (snd arm)) k)
         || arm_env_keeps_fit tenv scrutinee (fst arm))
      arms
  | Let _ _ _ _ | Let_set_of_closures _ _ _ _ | Let_static _ _
  | Let_cont_non_recursive _ _ _ | Let_cont_recursive _ _ | Apply _
  | Apply_cont _ | Invalid =>
    true
  end.

(* The test for [let_env]. *)
Definition let_env_keeps_fit (tenv : Typing_env.t) (x : variable)
    (declared : flambda_kind) (defining_expr : named) : bool :=
  let resolved := resolve_value_slot tenv declared defining_expr in
  match simplify_let tenv x resolved with
  | Step_let _ _ => let_keeps_fit tenv x resolved
  | Step_invalid | Step_stop => true
  end.

(* The test for [find_use]. *)
Fixpoint find_use_keeps_fit (scope tenv : Typing_env.t) (k : continuation)
    (h : continuation_handler) (body : expr) : bool :=
  match body with
  | Let x declared defining_expr rest =>
    match let_env tenv x declared defining_expr with
    | Some tenv' =>
      let_env_keeps_fit tenv x declared defining_expr
      && find_use_keeps_fit scope tenv' k h rest
    | None => true
    end
  | Let_cont_non_recursive _ _ rest => find_use_keeps_fit scope tenv k h rest
  | Apply_cont _ | Switch _ _ =>
    match h, leaf_uses tenv k body with
    | Handler params metadata _, Some [(tenv_use, args)] =>
      leaf_uses_keep_fit tenv k body
      && use_env_keeps_fit scope tenv_use params metadata args
    | Handler _ _ _, (Some ([] | _ :: _ :: _) | None) => true
    end
  | Let_set_of_closures _ _ _ _ | Let_static _ _ | Let_cont_recursive _ _
  | Apply _ | Invalid =>
    true
  end.

(* The environment that [find_use] answers has the two conditions if
   the environment of the body has them and the test passes. *)
Definition find_use_known_to_fit_statement : Prop :=
  ∀ (scope tenv : Typing_env.t) (fit : bool) (k : continuation)
    (h : continuation_handler) (body : expr) (target : Typing_env.t)
    (xs : list variable) (ks : list continuation),
    known_to_fit tenv fit ->
    find_use scope tenv k h body = Some (target, xs, ks) ->
    known_to_fit target (fit && find_use_keeps_fit scope tenv k h body).

(* [find_use_refines_statement] (FlambdaSimplifyPassSpec.v) from the states
   that have [run_valid]: refinement of the handler under the environment
   that [find_use] answers gives refinement of the [Let_cont], if its sets
   are well formed and no binder found is free in the rewritten handler. *)
Definition find_use_refines_from_valid_statement : Prop :=
  ∀ (scope tenv : Typing_env.t) (k : continuation) (params : list variable)
    (metadata : handler_metadata) (handler handler' body : expr)
    (target : Typing_env.t) (xs : list variable) (ks : list continuation),
    find_use scope tenv k (Handler params metadata handler) body
    = Some (target, xs, ks) ->
    binders_not_free xs ks (Handler params metadata handler') = true ->
    sets_well_formed
      (Let_cont_non_recursive k (Handler params metadata handler) body)
    = true ->
    expr_refines_from_valid target handler handler' ->
    expr_refines_from_valid tenv
      (Let_cont_non_recursive k (Handler params metadata handler) body)
      (Let_cont_non_recursive k (Handler params metadata handler') body).

(* The test for [gather_uses]: every [Let] passed, in the body and in the
   handlers it goes into, and every arm there that applies [k]. *)
Fixpoint gather_uses_keeps_fit (tenv : Typing_env.t) (k : continuation)
    (h : continuation_handler) (body : expr) : bool :=
  match body with
  | Let x declared defining_expr rest =>
    match let_env tenv x declared defining_expr with
    | Some tenv' =>
      let_env_keeps_fit tenv x declared defining_expr
      && gather_uses_keeps_fit tenv' k h rest
    | None => true
    end
  | Let_cont_non_recursive _ h' rest =>
    gather_uses_keeps_fit tenv k h rest
    && (if cont_free_in_handler_b k h'
        then
          match h' with
          | Handler params' metadata' body' =>
            match handler_env tenv params' metadata' with
            | Some tenv_handler => gather_uses_keeps_fit tenv_handler k h body'
            | None => true
            end
          end
        else true)
  | Apply_cont _ | Switch _ _ => leaf_uses_keep_fit tenv k body
  | Let_set_of_closures _ _ _ _ | Let_static _ _ | Let_cont_recursive _ _
  | Apply _ | Invalid =>
    true
  end.

(* Each environment gathered has the two conditions if the environment of
   the body has them and the test passes. *)
Definition gather_uses_known_to_fit_statement : Prop :=
  ∀ (tenv : Typing_env.t) (fit : bool) (k : continuation)
    (h : continuation_handler) (body : expr)
    (uses : list (Typing_env.t * list simple)) (xs : list variable)
    (ks : list continuation) (use : Typing_env.t * list simple),
    known_to_fit tenv fit ->
    gather_uses tenv k h body = Some (uses, xs, ks) ->
    use ∈ uses ->
    known_to_fit (fst use) (fit && gather_uses_keeps_fit tenv k h body).

(* If [known_to_fit tenv true] holds and [gather_uses_keeps_fit] passes,
   a valuation that strictly satisfies an environment gathered strictly
   satisfies [tenv], as the contract of a join asks of a use and the
   source. *)
Definition gather_uses_weaken_statement : Prop :=
  ∀ (tenv : Typing_env.t) (k : continuation) (h : continuation_handler)
    (body : expr) (uses : list (Typing_env.t * list simple))
    (xs : list variable) (ks : list continuation)
    (use : Typing_env.t * list simple) (statics : static_env)
    (valuation : env),
    known_to_fit tenv true ->
    gather_uses tenv k h body = Some (uses, xs, ks) ->
    gather_uses_keeps_fit tenv k h body = true ->
    use ∈ uses ->
    typing_env_satisfied_strictly statics valuation (fst use) ->
    typing_env_satisfied_strictly statics valuation tenv.

(* [gather_uses_refines_statement] (FlambdaSimplifyPassSpec.v) from the
   states that have [run_valid], for an environment that every application
   gathered admits. The [Let_cont] and the rewritten handler must have
   well-formed sets, and no binder gathered may be free in that handler. *)
Definition gather_uses_refines_from_valid_statement : Prop :=
  ∀ (tenv : Typing_env.t) (k : continuation) (params : list variable)
    (metadata : handler_metadata) (handler handler' body : expr)
    (target : Typing_env.t) (uses : list (Typing_env.t * list simple))
    (xs : list variable) (ks : list continuation),
    gather_uses tenv k (Handler params metadata handler) body
    = Some (uses, xs, ks) ->
    binders_not_free xs ks (Handler params metadata handler') = true ->
    sets_well_formed
      (Let_cont_non_recursive k (Handler params metadata handler) body)
    = true ->
    sets_well_formed handler' = true ->
    (∀ use : Typing_env.t * list simple,
      use ∈ uses ->
      application_admits params metadata (fst use) (snd use) target) ->
    expr_refines_from_valid target handler handler' ->
    expr_refines_from_valid tenv
      (Let_cont_non_recursive k (Handler params metadata handler) body)
      (Let_cont_non_recursive k (Handler params metadata handler') body).

(* The test for [find_gathered_use]: that of the gathering, and that of
   [use_env] for the one application. *)
Definition find_gathered_use_keeps_fit (tenv : Typing_env.t)
    (k : continuation) (h : continuation_handler) (body : expr) : bool :=
  match h, gather_uses tenv k h body with
  | Handler params metadata _, Some ([(tenv_use, args)], _, _) =>
    gather_uses_keeps_fit tenv k h body
    && use_env_keeps_fit tenv tenv_use params metadata args
  | Handler _ _ _, (Some (([] | _ :: _ :: _), _, _) | None) => true
  end.

(* The test for [find_one_use]. *)
Definition find_one_use_keeps_fit (tenv : Typing_env.t) (k : continuation)
    (h : continuation_handler) (body : expr) : bool :=
  match find_use tenv tenv k h body with
  | Some _ => find_use_keeps_fit tenv tenv k h body
  | None => find_gathered_use_keeps_fit tenv k h body
  end.

(* The environment that [find_one_use] answers has the two conditions
   if the environment of the body has them and the test passes. *)
Definition find_one_use_known_to_fit_statement : Prop :=
  ∀ (tenv : Typing_env.t) (fit : bool) (k : continuation)
    (h : continuation_handler) (body : expr) (target : Typing_env.t)
    (xs : list variable) (ks : list continuation),
    known_to_fit tenv fit ->
    find_one_use tenv k h body = Some (target, xs, ks) ->
    known_to_fit target (fit && find_one_use_keeps_fit tenv k h body).

(* ======================================================================== *)
(* The function                                                             *)
(* ======================================================================== *)

(* What [prune] answers is then given to [simplify_switch] if it is a
   [Switch] and to [simplify_apply_cont] if it is an [Apply_cont]; any
   other answer is left as it is. *)
Definition after_pruning (tenv : Typing_env.t) (e : expr) : expr :=
  match e with
  | Switch scrutinee arms => simplify_switch tenv scrutinee arms
  | Apply_cont ac => Apply_cont (simplify_apply_cont tenv ac)
  | Let _ _ _ _ | Let_set_of_closures _ _ _ _ | Let_static _ _
  | Let_cont_non_recursive _ _ _ | Let_cont_recursive _ _ | Apply _ | Invalid =>
    e
  end.

(* A [Switch]: [prune] is called where [fit] is true, [types_fit_b] passes
   and the scrutinee may occur in terms; where it is not called, or answers
   [None], the [Switch] is treated as [simplify_expr] treats it. *)
Definition simplify_switch_pruning (prune : switch_rewrite)
    (tenv : Typing_env.t) (fit : bool) (scrutinee : simple)
    (arms : list (Z * apply_cont)) : expr :=
  match
    if fit && types_fit_b tenv
       && Typing_env.mem_simple (Some Name_mode.normal) tenv scrutinee
    then prune tenv scrutinee arms
    else None
  with
  | Some e => after_pruning tenv e
  | None => simplify_switch tenv scrutinee arms
  end.

(* [simplify_expr] of FlambdaSimplifyPassSpec.v, with [prune] and the
   boolean [fit]. *)
Fixpoint simplify_expr_pruning (prune : switch_rewrite) (tenv : Typing_env.t)
    (fit : bool) (e : expr) : expr :=
  match e with
  | Let x declared defining_expr body =>
    let resolved := resolve_value_slot tenv declared defining_expr in
    match simplify_let tenv x resolved with
    | Step_invalid => Invalid
    | Step_let defining_expr' tenv' =>
      Let x declared defining_expr'
        (simplify_expr_pruning prune tenv'
           (fit && let_keeps_fit tenv x resolved) body)
    | Step_stop =>
      match declare_variable tenv x declared with
      | Some tenv' =>
        Let x declared defining_expr
          (simplify_expr_pruning prune tenv' fit body)
      | None => e
      end
    end
  | Let_set_of_closures _ _ _ _ => e
  | Let_static bindings body =>
    let tenv' := add_static_bindings tenv bindings in
    let fit' := fit && statics_keep_fit tenv bindings in
    Let_static
      (map (simplify_static_binding_pruning prune tenv' fit') bindings)
      (simplify_expr_pruning prune tenv' fit' body)
  | Let_cont_non_recursive k handler body =>
    let body' := simplify_expr_pruning prune tenv fit body in
    Let_cont_non_recursive k
      (match handler with
       | Handler params metadata handler_body =>
         match find_one_use tenv k handler body' with
         | Some (target, xs, ks) =>
           let rewritten :=
             Handler params metadata
               (simplify_expr_pruning prune target
                  (fit && find_one_use_keeps_fit tenv k handler body')
                  handler_body)
           in
           if binders_not_free xs ks rewritten then rewritten
           else simplify_handler_pruning prune false tenv fit handler
         | None => simplify_handler_pruning prune false tenv fit handler
         end
       end)
      body'
  | Let_cont_recursive handlers body =>
    Let_cont_recursive
      (map (fun '(k, h) => (k, simplify_handler_pruning prune true tenv fit h))
         handlers)
      (simplify_expr_pruning prune tenv fit body)
  | Apply ap => simplify_apply tenv ap
  | Apply_cont ac => Apply_cont (simplify_apply_cont tenv ac)
  | Switch scrutinee arms =>
    simplify_switch_pruning prune tenv fit scrutinee arms
  | Invalid => Invalid
  end

(* A handler, where [tenv] is the environment of its [Let_cont] and [fit]
   the boolean there. *)
with simplify_handler_pruning (prune : switch_rewrite) (recursive : bool)
    (tenv : Typing_env.t) (fit : bool) (h : continuation_handler)
    : continuation_handler :=
  match h with
  | Handler params metadata handler =>
    match handler_env tenv params metadata with
    | Some tenv_handler =>
      let handler' := simplify_expr_pruning prune tenv_handler fit handler in
      if negb recursive
         || Bool.eqb (binds_statics handler) (binds_statics handler')
      then Handler params metadata handler'
      else h
    | None => h
    end
  end

(* The code that a static binding binds, where [tenv] is the environment of
   the body of the [Let_static] and [fit] the boolean there. *)
with simplify_static_binding_pruning (prune : switch_rewrite)
    (tenv : Typing_env.t) (fit : bool) (binding : static_binding)
    : static_binding :=
  match binding with
  | Bind_code id c => Bind_code id (simplify_code_pruning prune tenv fit c)
  | Bind_deleted_code _ | Bind_symbol _ _ => binding
  end

with simplify_code_pruning (prune : switch_rewrite) (tenv : Typing_env.t)
    (fit : bool) (c : code) : code :=
  match c with
  | Code params my_closure ret exn metadata body =>
    match code_env_in tenv params my_closure metadata with
    | Some tenv_code =>
      let body' := simplify_expr_pruning prune tenv_code fit body in
      if negb (binds_statics body) && negb (binds_statics body')
      then Code params my_closure ret exn metadata body'
      else c
    | None => c
    end
  end.

(* The function from the environment that knows nothing, with [fit] true. *)
Definition simplify_by_types_pruning (prune : switch_rewrite) (e : expr)
    : expr :=
  simplify_expr_pruning prune Typing_env.create true e.

(* ======================================================================== *)
(* The statements                                                           *)
(* ======================================================================== *)

(* If the sets of closures of the term are well formed, so are those of
   what the function answers. *)
Definition simplify_expr_pruning_sets_statement : Prop :=
  ∀ (prune : switch_rewrite) (tenv : Typing_env.t) (fit : bool) (e : expr),
    switch_rewrite_sound prune ->
    known_to_fit tenv fit ->
    sets_well_formed e = true ->
    sets_well_formed (simplify_expr_pruning prune tenv fit e) = true.

(* [expr_refines_from_valid] holds from the term to what the function
   answers. *)
Definition simplify_expr_pruning_refines_statement : Prop :=
  ∀ (prune : switch_rewrite) (tenv : Typing_env.t) (fit : bool) (e : expr),
    switch_rewrite_sound prune ->
    known_to_fit tenv fit ->
    expr_refines_from_valid tenv e (simplify_expr_pruning prune tenv fit e).

(* From the environment that knows nothing: [program_refines] holds from a
   unit whose sets of closures are well formed, as source, to what the
   function makes of it. *)
Definition simplify_by_types_pruning_refines_statement : Prop :=
  ∀ (prune : switch_rewrite) (e : expr),
    switch_rewrite_sound prune ->
    sets_well_formed e = true ->
    program_refines e (simplify_by_types_pruning prune e).

(* With [no_pruning] the function is [simplify_expr], whatever the value of
   [fit]. *)
Definition simplify_expr_no_pruning_statement : Prop :=
  ∀ (tenv : Typing_env.t) (fit : bool) (e : expr),
    simplify_expr_pruning no_pruning tenv fit e = simplify_expr tenv e.

(* ======================================================================== *)
(* With the meet of which the contract is proved                            *)
(* ======================================================================== *)

(* The function with the pruning of FlambdaSimplifySwitchSpec.v at the
   transcribed meet [meet_to_prove] (FlambdaMeetSpec.v), given a join and a
   fuel. Where a meet runs out of fuel, nothing is pruned. *)
Definition simplify_by_types_pruning_with (join : join_scoped_envs)
    (fuel : nat) (e : expr) : expr :=
  simplify_by_types_pruning
    (FlambdaSimplifySwitchSpec.simplify_switch (meet_to_prove join fuel)) e.

(* [program_refines] holds from a unit whose sets of closures are well
   formed to what this function makes of it, for every fuel and every join
   that has the contract of a join ([join_scoped_envs_sound]). *)
Definition simplify_by_types_pruning_with_refines_statement : Prop :=
  ∀ (join : join_scoped_envs) (fuel : nat) (e : expr),
    join_scoped_envs_sound join ->
    sets_well_formed e = true ->
    program_refines e (simplify_by_types_pruning_with join fuel e).

(* What the validation can run: the function at the join that forgets
   ([forgetful_join], FlambdaMeetExamplesSpec.v), applied to a unit whose
   sets of closures pass [sets_well_formed]; any other unit is left as it
   is. *)
Definition prune_by_types (fuel : nat) (e : expr) : expr :=
  if sets_well_formed e
  then
    simplify_by_types_pruning_with FlambdaMeetExamplesSpec.forgetful_join
      fuel e
  else e.

(* [program_refines] holds from every unit to what [prune_by_types] makes of
   it, with no premise. *)
(* CR-someday mshinwell: [prune_by_types] has no statement of [keeps_scope]
   (FlambdaValidatorEquivarianceSpec.v); the validation can run it under
   [guard_scope] (FlambdaGuardScopeSpec.v). *)
Definition prune_by_types_refines_statement : Prop :=
  ∀ (fuel : nat) (e : expr), program_refines e (prune_by_types fuel e).

(* ======================================================================== *)
(* An example                                                               *)
(* ======================================================================== *)

(* [let i = 5 in switch i with 0 -> k0 | 1 -> k1] at fuel 10: the meet of
   the type of [i] with the number of each arm is bottom, so [prune_by_types]
   turns the [Switch] into [Invalid]; [simplify_by_types] leaves the term. *)
Definition example_pruning_no_arm_term (k0 k1 : continuation) : expr :=
  Let example_i naked_immediate_kind (Simple (Const (Naked_immediate 5)))
    (Switch (Var example_i)
       [(0, Apply_cont_expr k0 [] None); (1, Apply_cont_expr k1 [] None)]).

Definition example_pruning_no_arm_statement : Prop :=
  ∀ k0 k1 : continuation,
    prune_by_types 10 (example_pruning_no_arm_term k0 k1)
    = Let example_i naked_immediate_kind
        (Simple (Const (Naked_immediate 5))) Invalid
    ∧ simplify_by_types (example_pruning_no_arm_term k0 k1)
      = example_pruning_no_arm_term k0 k1.

(* [let x = opaque in let i = (x < 7) in switch i with 0 -> k0 | 1 -> k1 |
   2 -> k2], where the comparison is of tagged immediates. It is not
   decided, so [i] is given the type of the two booleans; the meet of that
   type with 2 is bottom, and [prune_by_types] removes the arm for 2.
   [simplify_by_types] keeps the three arms. *)
Definition example_pruning_comparison_term (arms : list (Z * apply_cont))
    : expr :=
  Let example_x Value (example_opaque Value (Tagged_immediate 5))
    (Let example_i naked_immediate_kind
       (Prim
          (Binary
             (Int_comp Standard_tagged_immediate
                (Yielding_bool (Int_lt Signed))))
          [Var example_x; Const (Tagged_immediate 7)])
       (Switch (Var example_i) arms)).

Definition example_pruning_comparison_statement : Prop :=
  ∀ k0 k1 k2 : continuation,
    let arm (i : Z) (k : continuation) := (i, Apply_cont_expr k [] None) in
    prune_by_types 10
      (example_pruning_comparison_term [arm 0 k0; arm 1 k1; arm 2 k2])
    = example_pruning_comparison_term [arm 0 k0; arm 1 k1]
    ∧ simplify_by_types
        (example_pruning_comparison_term [arm 0 k0; arm 1 k1; arm 2 k2])
      = example_pruning_comparison_term [arm 0 k0; arm 1 k1; arm 2 k2].
