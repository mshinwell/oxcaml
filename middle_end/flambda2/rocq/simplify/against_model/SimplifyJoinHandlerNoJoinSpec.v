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

(* The theorem here, proved in SimplifyJoinHandlerNoJoinProofs.v, is about
   [compute_handler_env] (Join_points.v). The function makes the environment
   under which the handler of a continuation is simplified, from the
   environment of the [Let_cont] (the fork) and the uses of the continuation
   in its body. README.md explains the terms reading, contract, model, Rocq
   text of Simplify and [if_returns], and which join and meet are meant.

   The theorem is about the case of two uses or more where the flag for join
   points is off. The compiler then makes no join: it gives each parameter,
   in the environment of the fork, the unknown type of its kind and subkind
   ([DE.add_parameters_with_unknown_types], SimplifyJoinUnknownTypesSpec.v).
   Unless an option sets it, the flag is off with no optimisation level and
   at -Oclassic, and on at -O2, -O3 and -O4 (driver/oxcaml_flags.ml 183 to
   189, 207, 253, 274 to 296 and 303; it is read at ui/flambda_features.ml 21
   to 26 and 40 to 41). [compute_handler_env_at_fork]
   (SimplifyJoinHandlerJoinSpec.v) is stated by cases on the flag.

   If the function returns, its result is not the case of one inlinable use,
   it keeps the extra parameters and arguments given, and [handler_made]
   holds of a reading [target] of the typing environment of its environment
   for the handler. The theorem assumes nine groups of contracts;
   that [tenv] is a reading of the typing environment of the fork and fits
   ([typing_env_fits]); that the parameters have the readings [params] and
   [kinds], are distinct and are not bound in [tenv]; and [join_flag_off],
   [no_extra_params] and [no_join_asks]. *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec FlambdaValueSpec FlambdaSemanticsSpec FlambdaClosuresSpec
  FlambdaSubkindSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaBindingTime FlambdaTypingEnv
  FlambdaTypingEnvSpec FlambdaMeetSpec FlambdaMeetKeepsSpec.
From Simplify Require Import Port_monad Kit_laws.
Require Simplify.Join_points Simplify.env.Downwards_env.
From Simplify.decl Require Bound_parameters
  Continuation_extra_params_and_args Downwards_env Flambda_features
  Lifted_constant_state One_continuation_use Replay_history Scope
  Target_system.
From SimplifyAgainstModel Require Export SimplifyJoinUnknownTypesSpec
  SimplifyJoinHandlerContractsSpec.
Import ListNotations.

(* ======================================================================== *)
(* 1. The premises about the calls                                          *)
(* ======================================================================== *)

(* The flag for join points is off: wherever the function that reads it
   returns (Join_points.v 489; simplify/join_points.ml 400), at every fuel and
   from every state, it answers [false]. The options -flambda2-join-points and
   -no-flambda2-join-points set the flag (driver/oxcaml_args.ml 679 to 693,
   2001 to 2002 and 2227 to 2228). *)
(* CR mshinwell: this premise is false of the compiler: it asks that
   [Flambda_features.join_points] answer false wherever it returns, at every
   state and with no guard, but the function answers true at a state in which
   the flag for join points has been set to true. The flag is true by default at
   -O2, -O3 and -O4 unless it is overridden (README.md, section "Claims that do
   not hold of the compiler"). *)
Definition join_flag_off : Prop :=
  if_returns (Simplify.decl.Flambda_features.join_points tt)
    (fun flag => flag = false).

(* Wherever the getter of the extra parameters of [extra] returns, its
   answer has no parameter under [params_of] (Join_points.v 514;
   simplify/join_points.ml 419). *)
Definition no_extra_params (J : join_readings)
    (extra : Simplify.decl.Continuation_extra_params_and_args.t) : Prop :=
  if_returns
    (Simplify.decl.Continuation_extra_params_and_args.extra_params extra)
    (fun extra_params => params_of J extra_params = []).

(* Both [if_returns] premises range over every fuel and state. The call
   that adds lifted constants takes each result of setting the replay history
   (Join_points.v 483 and 485; simplify/join_points.ml 397 and 398). *)
Definition no_join_asks (R : readings) (X : expr_readings)
    (J : join_readings)
    (replay : option (Simplify.decl.Replay_history.t * bool))
    (env_at_fork : Simplify.decl.Downwards_env.t)
    (lifted : Simplify.decl.Lifted_constant_state.t)
    (params' : Simplify.decl.Bound_parameters.t) : Prop :=
  if_returns
    (Simplify.decl.Downwards_env.with_replay_history replay env_at_fork)
    (fun denv1 =>
       if_returns
         (Simplify.decl.Downwards_env.add_lifted_constant_state None
            denv1 lifted)
         (fun denv2 =>
            (* CR-someday mshinwell: This conjunct leaves out runs in which
               adding the constants lifted after the fork loses a reading of
               the typing environment. *)
            (* CR-someday mshinwell: Adding a lifted constant with a new symbol
               loses every earlier reading where the readings bind exactly the
               names that the compiler knows. *)
            (forall tenv : Typing_env.t,
               env_reads R (denv_typing_env X denv1) tenv ->
               env_reads R (denv_typing_env X denv2) tenv)
            (* CR-someday mshinwell: This conjunct leaves out runs with a
               parameter on a machine whose width is not 64 bits. *)
            /\ (params_of J params' <> [] ->
                Simplify.env.Downwards_env.machine_width
                  (de_text X denv2)
                = Simplify.decl.Target_system.Machine_width.mk_Sixty_four)
            /\ unknown_types_asks R X J denv2 params')).

(* ======================================================================== *)
(* 2. What the function gives                                               *)
(* ======================================================================== *)

(* [target] keeps [tenv]. Its known names are those of [tenv] plus the
   parameters, and likewise for the simples that may occur in terms.
   For all handler metadata with kinds and subkinds [kinds], [target_shown]
   holds from [use_good] at [tenv] to [use_good] at [target]
   (FlambdaModelJoinExitsSpec.v and SimplifyJoinUseEnvSpec.v). *)
Definition handler_made (tenv : Typing_env.t) (params : list variable)
    (kinds : list (flambda_kind * param_subkind)) (target : Typing_env.t)
    : Prop :=
  typing_env_kept tenv target
  /\ (forall n : name,
        Typing_env.mem None target n = true <->
        (exists x : variable, In x params /\ n = Name_var x)
        \/ Typing_env.mem None tenv n = true)
  /\ (forall s : simple,
        Typing_env.mem_simple (Some FlambdaBindingTime.Name_mode.normal)
          target s
        = true <->
        (exists x : variable, In x params /\ s = Var x)
        \/ Typing_env.mem_simple (Some FlambdaBindingTime.Name_mode.normal)
             tenv s
           = true)
  /\ forall metadata : handler_metadata,
       hm_params_kinds metadata = map fst kinds ->
       hm_params_subkinds metadata = map snd kinds ->
       target_shown (use_good tenv) (use_good target) tenv params metadata
         target.

(* ======================================================================== *)
(* 3. The statement                                                         *)
(* ======================================================================== *)

(* [env_at_fork] is the environment of the fork, [lifted] the constants
   lifted after it, and [extra] the extra parameters and arguments given. *)
Definition compute_handler_env_no_join_statement : Prop :=
  forall (R : readings) (X : expr_readings) (J : join_readings),
    environments R (name_of J) (subkind_of X) ->
    parameters R X J ->
    definitions R (name_of J) (var_of J) kind_of ->
    parameter_variables J ->
    unknown_types_texts X ->
    two_lists ->
    use_denv_texts X ->
    handler_texts X ->
    maps ->
    forall (replay : option (Simplify.decl.Replay_history.t * bool))
      (cut_after : option Simplify.decl.Scope.t)
      (uses : list Simplify.decl.One_continuation_use.t)
      (is_recursive : bool)
      (env_at_fork : Simplify.decl.Downwards_env.t)
      (lifted : Simplify.decl.Lifted_constant_state.t)
      (params' : Simplify.decl.Bound_parameters.t)
      (extra : Simplify.decl.Continuation_extra_params_and_args.t)
      (tenv : Typing_env.t) (params : list variable)
      (kinds : list (flambda_kind * param_subkind)),
      env_reads R (denv_typing_env X env_at_fork) tenv ->
      params_read X J params' params kinds ->
      typing_env_fits tenv ->
      NoDup params ->
      Forall (fun x => Typing_env.mem None tenv (Name_var x) = false) params ->
      2 <= Datatypes.length uses ->
      join_flag_off ->
      (* CR-someday mshinwell: This premise leaves out extra parameters when
         the getter returns a list that is nonempty under [params_of]. *)
      no_extra_params J extra ->
      no_join_asks R X J replay env_at_fork lifted params' ->
      if_returns
        (Simplify.Join_points.compute_handler_env replay cut_after uses
           is_recursive env_at_fork lifted params' extra)
        (fun result =>
           Simplify.Join_points.is_single_inlinable_use result = false
           /\ Simplify.Join_points.extra_params_and_args result = extra
           /\ exists target : Typing_env.t,
                env_reads R
                  (denv_typing_env X
                     (Simplify.Join_points.handler_env result))
                  target
                /\ handler_made tenv params kinds target).
