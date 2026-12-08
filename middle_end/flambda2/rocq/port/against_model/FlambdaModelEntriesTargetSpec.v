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

(* This file states two theorems about the model alone, proved in
   FlambdaModelEntriesTargetProofs.v, on the entries into the handlers of a
   recursive [Let_cont]. They are the statements of FlambdaModelEntriesSpec.v
   for a handler whose environment holds through another valuation
   ([target_shown], FlambdaModelJoinExitsSpec.v): one that agrees with the
   valuation of the entry, parameters bound, on what the environment of the
   [Let_cont] knows and on the parameters. FlambdaModelEntriesSpec.v takes
   [source_shown] instead: the valuation of the entry itself, parameters
   bound, satisfies the environment. The statements here assume
   [target_shown] of the target. A use is a typing environment and a list of
   arguments, as in [exits_shown]. README.md explains the terms model,
   [good], [exits_shown] and strictly satisfies, and says which join and
   which meet are meant.

   - [exits_admit_outside_target_statement] is
     [exits_admit_outside_shown_statement] with [target_shown]: from
     [exits_shown] and the premises on the target, it gives
     [exits_admit_outside] for a term run with variables bound over the
     place where the handler is defined.
   - [entries_admit_target_statement] is [entries_admit_shown_statement]
     with [target_shown] for each handler that has an environment.

   In the place of [entry_good], both assume [use_good_start] and
   [target_good], which carry [good] from a use to the handler. Both hold
   when the properties are those that every valuation has. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec FlambdaValueSpec FlambdaHeapSpec FlambdaSemanticsSpec
  FlambdaExitWorldSpec FlambdaBindersSpec FlambdaRangeSpec.
From OxCamlFlambda2 Require Import FlambdaPrimitiveLawsSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaBindingTime FlambdaTypingEnv
  FlambdaTypingEnvSpec FlambdaTypingEnvInvariantSpec.
From SimplifyAgainstModel Require Import FlambdaModelExitsSpec
  FlambdaModelJoinExitsSpec.
Import ListNotations.

(* ======================================================================== *)
(* 1. The two premises on the properties of valuations                      *)
(* ======================================================================== *)

(* A valuation that satisfies the environment of a use of [uses] strictly
   and is [good] there has [good_start]. *)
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

(* Take a valuation that satisfies the environment of a use of the list
   strictly and is [good] there, a static environment in range, and the
   parameters bound to values in range. A valuation that agrees with the
   first, parameters bound ([agrees_at_use]), satisfies [target] strictly
   and has [good_target] is then [good] at [target]. *)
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

(* [use_good_start] holds when [good] and [good_start] are true of every
   valuation, and [target_good] when [good] is. *)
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

(* For the starts in [exits_admit_outside], an exit of [e] by [k] admits
   a start under [target] if its values have the handler's kinds and subkinds
   and can be bound to [params] where the handler is defined. *)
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

(* This is [entries_admit_shown_statement] with [target_shown] in the
   place of [source_shown]: each handler that has an environment has
   [target_shown] of it, at its own [good_start] and [good_target], with
   [use_good_start] and [target_good] for its uses in the body and in each
   handler. *)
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
