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

(* THE ENVIRONMENT OF A HANDLER FOR ONE INLINABLE USE, MADE OF THAT
   USE AND OF THE CONSTANTS LIFTED AFTER THE FORK: the mend of
   [use_made] for the statement of SimplifyJoinHandlerOneUseMadeSpec.v
   ([handler_env_made_of_one_use_statement]). The proof is in
   SimplifyJoinHandlerOneUseMadeWithProofs.v.

   WHY. That statement concludes that the environment of the handler
   reads as a [target] that has [use_made] (SimplifyJoinUseEnvSpec.v
   346 to 366): it knows the names of the use and the parameters, AND
   NO OTHER. The compiler adds to the environment of the use, for the
   handler, the constants lifted after the fork
   (DE.add_lifted_constant_state, Join_points.v 586 to 587; the
   original: simplify/join_points.ml 358 to 361), whose symbols the use
   need not know. By a count at the calls of that case, the handler's
   environment knows a symbol that the use's does not at 45 of 10212
   calls in the standard library and 16 of 2454 in the tests (always
   where the fork is not at the top level of the unit and constants
   are lifted after it; every such symbol is one of those
   constants). The landed statement is not
   false there: its premise [one_use_asks] (the addition keeps every
   earlier reading) fails at those calls, which are OUTSIDE it.

   THE MEND, A NEW DEFINITION ([use_made_with]) beside [use_made],
   which stays (it is right of the environment of a use, and the
   statements of the join take it): the environment knows the names of
   the use, the parameters, the extra parameters given with the use
   ([extra]: none where [no_extra_params], as here), and the symbols of
   the constants lifted after the fork ([symbols]), each at its type;
   and it is shown of the use, where the types of those symbols hold
   in the run.

   THE STATEMENT ([handler_env_made_of_one_use_with_symbols_statement]):
   that of SimplifyJoinHandlerOneUseMadeSpec.v, with [one_use_asks]
   replaced by [one_use_asks_symbols] (the addition answers an
   environment that reads as each earlier reading with the symbols
   added, [symbols_added]) and one more premise ([symbols_hold]: under
   the static environment of every run that is [good], the types of the
   symbols are true of their values, whatever the variables hold; that
   is the question of where the type of a symbol may be used, the CR at
   join_admits_use, FlambdaJoinSpec.v, discrepancy T5-4), and its
   conclusion [use_made_with ... [] symbols]. Where no constant is
   lifted after the fork ([symbols] empty), it is the landed
   statement.

   WHY EVERY VALUATION. [use_shown] is of a valuation of the use that
   the environment of the use gives, which agrees with the run on the
   variables of the use and the parameters, and of which nothing else
   is known. The value of a symbol is the same in every valuation; its
   type, of a constant lifted (which is closed), mentions no variable,
   and is then true in every valuation where it is true in one. And as
   the environment of the handler has the types of the symbols, the
   property [use_good] of it asks that no name under a [Get_tag]
   relation in those types holds an immediate
   (FlambdaModelTagsSpec.tags_of_blocks): that is in [symbols_hold]
   too.

   WHAT MUST BE PROVED AGAIN, of SimplifyJoinHandlerOneUseMadeProofs.v:
   only its last step, after DE.add_lifted_constant_state: the target
   is now the earlier one with the symbols added; [typing_env_kept]
   goes through the addition; the names and the simples in terms gain
   the symbols; and [use_shown] needs that a valuation satisfying the
   earlier target satisfies the new one where the symbols' types hold
   ([symbols_added] says that the names of the earlier target keep
   their types and that the aliases are the same, so that is short).
   The steps before (the environment of the use, the extra parameters,
   the setters of the inlining state) are unchanged. The callers of
   that statement (the way down of an inlined use) would take
   [use_made_with] for [use_made].

   NOT SAID: that the function returns. This file follows no file
   of the compiler; [one_use_asks_symbols] names the calls that
   [one_use_asks] names (SimplifyJoinHandlerOneUseSpec.v), each as a
   property of what a call returns.

   WHICH JOIN AND WHICH MEET are meant in this file: README.md of this
   folder, at those words. *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaMapSpec FlambdaValueSpec FlambdaSemanticsSpec FlambdaClosuresSpec
  FlambdaSubkindSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaBindingTime FlambdaTypingEnv
  FlambdaTypingEnvSpec FlambdaMeetSpec FlambdaMeetKeepsSpec.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Join_points SimplifyPort.env.Downwards_env
  SimplifyPort.env.One_continuation_use.
From SimplifyPort.decl Require Bound_parameters
  Continuation_extra_params_and_args Continuation_use_kind Downwards_env
  Lifted_constant_state One_continuation_use Replay_history Scope.
From SimplifyPortAgainstModel Require Import FlambdaModelExitsSpec
  FlambdaModelJoinExitsSpec FlambdaModelTagsSpec SimplifyJoinUseEnvSpec
  SimplifyJoinHandlerOneUseMadeSpec.
Import ListNotations.

(* ======================================================================== *)
(* 1. Symbols added, and their types in a run                               *)
(* ======================================================================== *)

(* [tenv'] is [tenv] with the symbols added, each at its type: every
   name of [tenv] keeps its type, binding time and mode; the names of
   [tenv'] are those of [tenv] and the symbols; a symbol that [tenv]
   did not know has its type; the aliases and the bottomness are as
   they were; the simples that may occur in terms are those that could
   and the symbols. *)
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

(* In a valuation, the type of each symbol is true of its value, and
   no name under a [Get_tag] relation in the type holds an
   immediate. *)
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

(* [use_made] (SimplifyJoinUseEnvSpec.v) with the extra parameters
   given with the use and the symbols of the constants lifted after
   the fork among the names that the environment knows and the simples
   that may occur in terms. *)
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

(* [one_use_asks] (SimplifyJoinHandlerOneUseSpec.v), but for the
   addition of the constants lifted after the fork: wherever it
   returns, for each environment of the model that the one before read
   as, the one after reads as that one with the symbols added. *)
Definition one_use_asks_symbols (R : readings) (X : expr_readings)
    (replay : option (SimplifyPort.decl.Replay_history.t * bool))
    (params' : SimplifyPort.decl.Bound_parameters.t)
    (use : SimplifyPort.decl.One_continuation_use.t)
    (lifted : SimplifyPort.decl.Lifted_constant_state.t)
    (symbols : list (symbol * flambda_type)) : Prop :=
  if_returns
    (SimplifyPort.Join_points.compute_use_env_with_ids replay false params'
       use)
    (fun '(T3 denv1 _ _) =>
       if_returns
         (SimplifyPort.decl.Downwards_env.with_typing_env denv1
            (denv_typing_env X denv1))
         (fun denv2 =>
            if_returns
              (SimplifyPort.decl.Downwards_env.add_lifted_constant_state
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
        (forall (tenv : Typing_env.t) (statics : static_env)
           (valuation : env),
           good tenv statics valuation ->
           forall valuation' : env, symbols_hold symbols statics valuation') ->
      forall (replay : option (SimplifyPort.decl.Replay_history.t * bool))
        (cut_after : option SimplifyPort.decl.Scope.t)
        (use : SimplifyPort.decl.One_continuation_use.t)
        (env_at_fork : SimplifyPort.decl.Downwards_env.t)
        (lifted : SimplifyPort.decl.Lifted_constant_state.t)
        (params' : SimplifyPort.decl.Bound_parameters.t)
        (extra : SimplifyPort.decl.Continuation_extra_params_and_args.t)
        (tenv_use : Typing_env.t) (args : list simple)
        (params : list variable)
        (kinds : list (flambda_kind * param_subkind)),
        use_reads R X use (tenv_use, args) ->
        params_read X J params' params kinds ->
        use_inputs_fit R tenv_use params kinds args
          (SimplifyPort.env.One_continuation_use.arg_types (ocu_text X use)) ->
        use_asks R X J replay params' use ->
        use_inlinable use ->
        no_extra_params J extra ->
        one_use_asks_symbols R X replay params' use lifted symbols ->
        if_returns
          (SimplifyPort.Join_points.compute_handler_env replay cut_after [use]
             false env_at_fork lifted params' extra)
          (fun result =>
             SimplifyPort.Join_points.is_single_inlinable_use result = true
             /\ SimplifyPort.Join_points.extra_params_and_args result = extra
             /\ exists target : Typing_env.t,
                  env_reads R
                    (denv_typing_env X
                       (SimplifyPort.Join_points.handler_env result))
                    target
                  /\ use_made_with good tenv_use params [] kinds args symbols
                       target).
