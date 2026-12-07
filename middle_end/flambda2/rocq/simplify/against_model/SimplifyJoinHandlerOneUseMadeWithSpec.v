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

(* The theorem here, proved in SimplifyJoinHandlerOneUseMadeWithProofs.v, is
   about [compute_handler_env] (Join_points.v) where the continuation is not
   recursive and has one use, which is inlinable. It extends
   [handler_env_made_of_one_use_statement] of
   SimplifyJoinHandlerOneUseMadeSpec.v. The conclusion of that statement,
   [use_made] (SimplifyJoinUseEnvSpec.v), says that the
   environment of the handler knows only the names of the use and the
   parameters. But the compiler also adds to it, by
   DE.add_lifted_constant_state, the constants lifted after the fork, which
   is the [Let_cont] (Join_points.v 586 to 587; simplify/join_points.ml 358
   to 361). The use need not know their symbols. README.md explains the
   terms reading, contract, model and Rocq text of Simplify, and which join
   and which meet this file means. This file follows no file of the compiler.

   The statement has the premises of that statement, with [one_use_asks]
   replaced by [one_use_asks_symbols], and one more: for every static
   environment at which [good] holds of some typing environment and
   valuation, [symbols_hold] holds in every valuation. Where the type of a
   symbol may be used is the question of the CR at [join_admits_use]
   (FlambdaJoinSpec.v). If the function returns, the typing environment of
   the handler's environment has a reading [target] of which [use_made_with]
   holds: [use_made] with the symbols added, and no extra parameter. When
   [symbols] is empty, the conclusion is that of the other statement. *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec FlambdaValueSpec FlambdaSemanticsSpec FlambdaClosuresSpec
  FlambdaSubkindSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaBindingTime FlambdaTypingEnv
  FlambdaTypingEnvSpec FlambdaMeetSpec FlambdaMeetKeepsSpec.
From Simplify Require Import Port_monad Kit_laws.
Require Simplify.Join_points Simplify.env.Downwards_env
  Simplify.env.One_continuation_use.
From Simplify.decl Require Bound_parameters
  Continuation_extra_params_and_args Continuation_use_kind Downwards_env
  Lifted_constant_state One_continuation_use Replay_history Scope.
From SimplifyAgainstModel Require Import FlambdaModelExitsSpec
  FlambdaModelJoinExitsSpec FlambdaModelTagsSpec SimplifyJoinUseEnvSpec
  SimplifyJoinHandlerOneUseMadeSpec.
Import ListNotations.

(* ======================================================================== *)
(* 1. Symbols added, and their types in a run                               *)
(* ======================================================================== *)

(* [tenv'] keeps [tenv] ([typing_env_kept]). The names of [tenv] keep their
   entries, and a symbol that [tenv] does not know has its listed type. The
   names and the simples that may occur in terms are those of [tenv] and the
   symbols. The aliases and bottomness do not change. *)
Definition symbols_added (tenv tenv' : Typing_env.t)
    (symbols : list (symbol * flambda_type)) : Prop :=
  typing_env_kept tenv tenv'
  /\ (forall n : name,
        Typing_env.mem None tenv n = true ->
        Keyed.lookup name_eqb n (Typing_env.names_to_types tenv')
        = Keyed.lookup name_eqb n (Typing_env.names_to_types tenv))
  /\ (forall n : name,
        Typing_env.mem None tenv' n = true <->
        Typing_env.mem None tenv n = true
        \/ exists (s : symbol) (ty : flambda_type),
             In (s, ty) symbols /\ n = Name_symbol s)
  /\ (forall (s : symbol) (ty : flambda_type),
        In (s, ty) symbols ->
        Typing_env.mem None tenv (Name_symbol s) = false ->
        exists bt : Binding_time.With_name_mode.t,
          Keyed.lookup name_eqb (Name_symbol s)
            (Typing_env.names_to_types tenv')
          = Some (ty, bt))
  /\ Typing_env.aliases tenv' = Typing_env.aliases tenv
  /\ Typing_env.is_bottom tenv' = Typing_env.is_bottom tenv
  /\ (forall s : simple,
        Typing_env.mem_simple (Some FlambdaBindingTime.Name_mode.normal)
          tenv' s
        = true <->
        Typing_env.mem_simple (Some FlambdaBindingTime.Name_mode.normal)
          tenv s
        = true
        \/ exists (sym : symbol) (ty : flambda_type),
             In (sym, ty) symbols /\ s = Symbol sym).

(* In [valuation], each symbol has a value of which its type holds, and no
   name under a [Get_tag] relation in the type holds an immediate
   ([type_tags_of_blocks], FlambdaModelTagsSpec.v). *)
Definition symbols_hold (symbols : list (symbol * flambda_type))
    (statics : static_env) (valuation : env) : Prop :=
  forall (s : symbol) (ty : flambda_type),
    In (s, ty) symbols ->
    (exists v : value,
       value_of_name valuation (Name_symbol s) = Some v
       /\ type_satisfied statics valuation v ty)
    /\ type_tags_of_blocks valuation ty.

(* ======================================================================== *)
(* 2. The environment of the handler, made of the use and the symbols       *)
(* ======================================================================== *)

(* This is [use_made] (SimplifyJoinUseEnvSpec.v), with the extra parameters
   [extra] and the symbols added to the names that [tenv'] knows and to the
   simples that may occur in terms. *)
Definition use_made_with (good : Typing_env.t -> static_env -> env -> Prop)
    (tenv_use : Typing_env.t) (params extra : list variable)
    (kinds : list (flambda_kind * param_subkind)) (args : list simple)
    (symbols : list (symbol * flambda_type)) (tenv' : Typing_env.t) : Prop :=
  typing_env_kept tenv_use tenv'
  /\ (forall n : name,
        Typing_env.mem None tenv' n = true <->
        (exists x : variable, In x (params ++ extra) /\ n = Name_var x)
        \/ (exists (s : symbol) (ty : flambda_type),
              In (s, ty) symbols /\ n = Name_symbol s)
        \/ Typing_env.mem None tenv_use n = true)
  /\ (forall s : simple,
        Typing_env.mem_simple (Some FlambdaBindingTime.Name_mode.normal)
          tenv' s
        = true <->
        (exists x : variable, In x (params ++ extra) /\ s = Var x)
        \/ (exists (sym : symbol) (ty : flambda_type),
              In (sym, ty) symbols /\ s = Symbol sym)
        \/ Typing_env.mem_simple (Some FlambdaBindingTime.Name_mode.normal)
             tenv_use s
           = true)
  /\ forall metadata : handler_metadata,
       hm_params_kinds metadata = map fst kinds ->
       hm_params_subkinds metadata = map snd kinds ->
       use_shown good use_good params metadata (tenv_use, args) tenv'.

(* ======================================================================== *)
(* 3. The premise about the calls                                           *)
(* ======================================================================== *)

(* This is [one_use_asks] (SimplifyJoinHandlerOneUseSpec.v), on the same
   three calls, with another last clause: for each reading [tenv] of the
   typing environment before the addition of the constants lifted after the
   fork, the one after it has a reading [tenv'] with [symbols_added]. *)
Definition one_use_asks_symbols (R : readings) (X : expr_readings)
    (replay : option (Simplify.decl.Replay_history.t * bool))
    (params' : Simplify.decl.Bound_parameters.t)
    (use : Simplify.decl.One_continuation_use.t)
    (lifted : Simplify.decl.Lifted_constant_state.t)
    (symbols : list (symbol * flambda_type)) : Prop :=
  if_returns
    (Simplify.Join_points.compute_use_env_with_ids replay false params'
       use)
    (fun '(T3 denv1 _ _) =>
       if_returns
         (Simplify.decl.Downwards_env.with_typing_env denv1
            (denv_typing_env X denv1))
         (fun denv2 =>
            if_returns
              (Simplify.decl.Downwards_env.add_lifted_constant_state
                 (Some tt) denv2 lifted)
              (fun denv3 =>
                 forall tenv : Typing_env.t,
                   env_reads R (denv_typing_env X denv2) tenv ->
                   exists tenv' : Typing_env.t,
                     env_reads R (denv_typing_env X denv3) tenv'
                     /\ symbols_added tenv tenv' symbols))).

(* ======================================================================== *)
(* 4. The statement                                                         *)
(* ======================================================================== *)

Definition handler_env_made_of_one_use_with_symbols_statement : Prop :=
  forall (R : readings) (X : expr_readings) (J : join_readings),
    environments R (name_of J) (subkind_of X) ->
    parameters R X J ->
    definitions R (name_of J) (var_of J) kind_of ->
    parameter_variables J ->
    denv_texts X ->
    folds ->
    use_texts X ->
    use_denv_texts X ->
    two_lists ->
    typing_env_texts X ->
    setter_texts X ->
    param_definitions J ->
    forall good : Typing_env.t -> static_env -> env -> Prop,
      (forall (tenv : Typing_env.t) (statics : static_env) (valuation : env),
         good tenv statics valuation -> use_good tenv statics valuation) ->
      forall (symbols : list (symbol * flambda_type)),
        (* The witness in [use_shown] agrees with the valuation after
           parameter binding on the variables known at the use and on the
           parameters. This premise gives [symbols_hold] in that valuation
           too, including the condition on the tags. *)
        (forall (tenv : Typing_env.t) (statics : static_env)
           (valuation : env),
           good tenv statics valuation ->
           forall valuation' : env, symbols_hold symbols statics valuation') ->
      forall (replay : option (Simplify.decl.Replay_history.t * bool))
        (cut_after : option Simplify.decl.Scope.t)
        (use : Simplify.decl.One_continuation_use.t)
        (env_at_fork : Simplify.decl.Downwards_env.t)
        (lifted : Simplify.decl.Lifted_constant_state.t)
        (params' : Simplify.decl.Bound_parameters.t)
        (extra : Simplify.decl.Continuation_extra_params_and_args.t)
        (tenv_use : Typing_env.t) (args : list simple)
        (params : list variable)
        (kinds : list (flambda_kind * param_subkind)),
        use_reads R X use (tenv_use, args) ->
        params_read X J params' params kinds ->
        use_inputs_fit R tenv_use params kinds args
          (Simplify.env.One_continuation_use.arg_types (ocu_text X use)) ->
        use_asks R X J replay params' use ->
        use_inlinable use ->
        (* CR-someday mshinwell: This premise leaves out runs in which extra
           parameters are given to the function. *)
        no_extra_params J extra ->
        one_use_asks_symbols R X replay params' use lifted symbols ->
        if_returns
          (Simplify.Join_points.compute_handler_env replay cut_after [use]
             false env_at_fork lifted params' extra)
          (fun result =>
             Simplify.Join_points.is_single_inlinable_use result = true
             /\ Simplify.Join_points.extra_params_and_args result = extra
             /\ exists target : Typing_env.t,
                  env_reads R
                    (denv_typing_env X
                       (Simplify.Join_points.handler_env result))
                    target
                  /\ use_made_with good tenv_use params [] kinds args symbols
                       target).
