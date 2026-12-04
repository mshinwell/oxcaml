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

(* THE ENTRIES OF THE HANDLERS OF A RECURSIVE [Let_cont], SHOWN FROM
   THE EXITS THAT THE WAY DOWN SHOWS, FOR AN ENVIRONMENT OF A HANDLER
   THAT HOLDS THROUGH ANOTHER VALUATION ([target_shown]).

   THIS FILE NAMES THE MODEL ONLY, and no file of Simplify in Rocq. It
   stands beside FlambdaModelEntriesSpec.v and changes nothing there.
   The definitions are of FlambdaModelExitsSpec.v ([starts], [within],
   [exits_shown], [exits_admit_outside], [entries_admit]) and of
   FlambdaModelJoinExitsSpec.v ([target_shown], [agrees_at_use]).

   WHY. FlambdaModelEntriesSpec.v takes [source_shown] of the
   environment of a handler: the valuation of the entry itself, with
   the parameters bound, satisfies it. An environment that is made
   with meets (in Simplify, the parameters at the unknown types of
   their subkinds, and what an unboxing decision adds) is not shown
   so: what is shown of it is [target_shown], where the environment
   holds through SOME valuation that agrees with the first, parameters
   bound, on what the environment of the [Let_cont] knows and on the
   parameters. The landed [unjoined_exits_admit_statement]
   (FlambdaModelJoinExitsSpec.v) uses that form for the exits of a
   body at its own environment. The two statements here use it for a
   term that runs with variables bound over the place of a handler's
   definition, and for the entries of a group.

   WHAT IS STATED.
   1. [exits_admit_outside_target_statement]. As
      [exits_admit_outside_shown_statement] of
      FlambdaModelEntriesSpec.v, with [target_shown] in the place of
      [source_shown], and two premises on the properties in the place
      of [entry_good]: a valuation that is [good] at a use of the
      list has [good_start] ([use_good_start]); and the valuation
      through which the target holds, which has [good_target], is
      [good] at the target ([target_good]).
   2. [entries_admit_target_statement]. As
      [entries_admit_shown_statement], with those premises for each
      handler that has an environment.

   WHAT IS NOT SAID.
   - Nothing says that [target_shown] holds of an environment that
     Simplify makes for a handler of a recursive group, nor for which
     [good_start] and [good_target]. The landed statements on
     [target_shown] are of an environment made for a [Let_cont] that
     is not recursive.
   - [use_good_start] and [target_good] are premises. Both hold where
     the three properties are the ones that every valuation has
     ([target_good_always_statement], [use_good_start_always_statement]);
     for other properties nothing here shows them.
   - Nothing is said of a handler that is entered with other values
     than those of an exit that [exits_admit_outside] counts.

   PROVED: FlambdaModelEntriesTargetProofs.v.

   WHICH JOIN AND WHICH MEET are meant in this file: README.md of this
   folder, at those words. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaMapSpec FlambdaValueSpec FlambdaHeapSpec FlambdaSemanticsSpec
  FlambdaExitWorldSpec FlambdaBindersSpec FlambdaRangeSpec.
From OxCamlFlambda2 Require Import FlambdaPrimitiveLawsSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaBindingTime FlambdaTypingEnv
  FlambdaTypingEnvSpec FlambdaTypingEnvInvariantSpec.
From SimplifyPortAgainstModel Require Import FlambdaModelExitsSpec
  FlambdaModelJoinExitsSpec.
Import ListNotations.

(* ======================================================================== *)
(* 1. The two premises on the properties of valuations                      *)
(* ======================================================================== *)

(* A VALUATION THAT IS [good] AT A USE HAS [good_start]: where it
   satisfies the environment of a use of the list strictly and is
   [good] there. *)
Definition use_good_start
    (good : Typing_env.t -> static_env -> env -> Prop)
    (good_start : static_env -> env -> Prop)
    (uses : list (Typing_env.t * list simple)) : Prop :=
  forall (use : Typing_env.t * list simple) (statics : static_env)
    (valuation : env),
    In use uses ->
    typing_env_satisfied_strictly statics valuation (fst use) ->
    good (fst use) statics valuation ->
    good_start statics valuation.

(* THE VALUATION THROUGH WHICH THE TARGET HOLDS IS [good] THERE: where
   a valuation satisfies the environment of a use of the list
   strictly and is [good] there, the static environment is in range,
   and a valuation that agrees with it, the parameters bound to
   values in range, on what [tenv] knows and on the parameters
   satisfies [target] strictly and has [good_target], that valuation
   is [good] at [target]. *)
Definition target_good (good : Typing_env.t -> static_env -> env -> Prop)
    (good_target : static_env -> env -> Prop) (tenv : Typing_env.t)
    (params : list variable) (uses : list (Typing_env.t * list simple))
    (target : Typing_env.t) : Prop :=
  forall (use : Typing_env.t * list simple) (statics : static_env)
    (valuation valuation' valuation_target : env) (vs : list value),
    In use uses ->
    typing_env_satisfied_strictly statics valuation (fst use) ->
    good (fst use) statics valuation ->
    statics_in_range statics ->
    forallb value_in_range vs = true ->
    bind_params params vs valuation = Some valuation' ->
    agrees_at_use tenv params valuation' valuation_target ->
    typing_env_satisfied_strictly statics valuation_target target ->
    good_target statics valuation_target ->
    good target statics valuation_target.

(* Both hold of the properties that every valuation has. *)
Definition use_good_start_always_statement : Prop :=
  forall uses : list (Typing_env.t * list simple),
    use_good_start good_always (fun _ _ => True) uses.

Definition target_good_always_statement : Prop :=
  forall (good_target : static_env -> env -> Prop) (tenv : Typing_env.t)
    (params : list variable) (uses : list (Typing_env.t * list simple))
    (target : Typing_env.t),
    target_good good_always good_target tenv params uses target.

(* ======================================================================== *)
(* 2. An exit of a term run with variables bound over a place               *)
(* ======================================================================== *)

(* EVERY EXIT OF THE TERM BY [k] STARTS THE HANDLER UNDER [target],
   the term run under [tenv_from] with the variables [bound] bound
   over the variables of the place of the handler's definition, whose
   environment is [tenv]; [target] holds through a valuation that
   agrees with that of the use, parameters bound, on what [tenv] knows
   and on the parameters. *)
Definition exits_admit_outside_target_statement : Prop :=
  forall (good : Typing_env.t -> static_env -> env -> Prop)
    (good_start good_target : static_env -> env -> Prop)
    (tenv tenv_from : Typing_env.t) (bound : list variable) (e : expr)
    (k : continuation) (params : list variable) (metadata : handler_metadata)
    (uses : list (Typing_env.t * list simple)) (target : Typing_env.t),
    typing_env_well_formed tenv = true ->
    (forall x : variable,
      In x bound -> Typing_env.mem None tenv (Name_var x) = false) ->
    (forall x : variable,
      In x params -> Typing_env.mem None tenv (Name_var x) = false) ->
    (forall x : variable,
      in_scope_in_terms tenv x -> in_scope_in_terms tenv_from x) ->
    target_shown good_start good_target tenv params metadata target ->
    use_good_start good good_start uses ->
    target_good good good_target tenv params uses target ->
    (forall def_vars : env,
      exits_shown (within good tenv def_vars) tenv_from e k metadata uses) ->
    exits_admit_outside (within good tenv) tenv_from bound e k params metadata
      (Some target).

(* ======================================================================== *)
(* 3. The entries of a group                                                *)
(* ======================================================================== *)

(* THE ENTRIES OF THE HANDLERS OF A GROUP, as
   [entries_admit_shown_statement] of FlambdaModelEntriesSpec.v, each
   handler that has an environment having [target_shown] of it, at
   properties [good_start k] and [good_target k] of its own, with
   [use_good_start] and [target_good] for its uses in the body and in
   each handler. *)
Definition entries_admit_target_statement : Prop :=
  forall (good : Typing_env.t -> static_env -> env -> Prop)
    (good_start good_target : continuation -> static_env -> env -> Prop)
    (tenv : Typing_env.t) (target : continuation -> option Typing_env.t)
    (handlers : list (continuation * continuation_handler)) (body : expr)
    (uses_of_body : continuation -> list (Typing_env.t * list simple))
    (uses_of_handler :
      continuation -> continuation -> list (Typing_env.t * list simple)),
    typing_env_well_formed tenv = true ->
    (forall (k : continuation) (params : list variable)
       (metadata : handler_metadata) (handler : expr)
       (target_env : Typing_env.t),
      lookup k handlers = Some (Handler params metadata handler) ->
      target k = Some target_env ->
      (forall x : variable,
        In x params -> Typing_env.mem None tenv (Name_var x) = false)
      /\ (forall x : variable,
          in_scope_in_terms tenv x -> in_scope_in_terms target_env x)
      /\ target_shown (good_start k) (good_target k) tenv params metadata
           target_env
      /\ use_good_start good (good_start k) (uses_of_body k)
      /\ target_good good (good_target k) tenv params (uses_of_body k)
           target_env
      /\ forall k_from : continuation,
          use_good_start good (good_start k) (uses_of_handler k_from k)
          /\ target_good good (good_target k) tenv params
               (uses_of_handler k_from k) target_env) ->
    (forall (k : continuation) (params : list variable)
       (metadata : handler_metadata) (handler : expr) (def_vars : env),
      lookup k handlers = Some (Handler params metadata handler) ->
      exits_shown (within good tenv def_vars) tenv body k metadata
        (uses_of_body k)) ->
    (forall (k_from : continuation) (params_from : list variable)
       (metadata_from : handler_metadata) (handler_from : expr)
       (target_from : Typing_env.t) (k : continuation)
       (params : list variable) (metadata : handler_metadata)
       (handler : expr) (def_vars : env),
      lookup k_from handlers
      = Some (Handler params_from metadata_from handler_from) ->
      target k_from = Some target_from ->
      lookup k handlers = Some (Handler params metadata handler) ->
      exits_shown (within good tenv def_vars) target_from handler_from k
        metadata (uses_of_handler k_from k)) ->
    (forall (k : continuation) (params : list variable)
       (metadata : handler_metadata) (handler : expr),
      lookup k handlers = Some (Handler params metadata handler) ->
      target k = None ->
      uses_of_body k = []
      /\ forall (k_from : continuation) (params_from : list variable)
          (metadata_from : handler_metadata) (handler_from : expr)
          (target_from : Typing_env.t),
          lookup k_from handlers
          = Some (Handler params_from metadata_from handler_from) ->
          target k_from = Some target_from ->
          uses_of_handler k_from k = []) ->
    entries_admit good tenv target handlers body.
