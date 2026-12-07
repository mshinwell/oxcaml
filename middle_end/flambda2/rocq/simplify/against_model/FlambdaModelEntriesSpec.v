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

(* The entries of the handlers of a recursive [Let_cont], in the model only.
   README.md explains the term model. [source_shown] is in
   FlambdaModelJoinExitsSpec.v and the proofs in FlambdaModelEntriesProofs.v.
   A use of a continuation pairs a typing environment with its arguments.

   The rules of a recursive [Let_cont] in FlambdaModelExitsSpec.v assume
   [entries_admit]: each exit that [exits_admit_outside] counts, to a handler
   of the group from the body or from a handler that has an environment,
   starts a run under the environment of its destination; a handler without
   an environment has no such exit.
   - [exits_admit_outside_shown_statement] uses [exits_shown],
     [source_shown] and [entry_good] among its premises to establish
     [exits_admit_outside] for one term;
   - [entries_admit_shown_statement] gives [entries_admit] for a group;
   - [entry_good_always_statement]: [entry_good] holds of [good_always]. *)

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
(* 1. An exit of a term run with variables bound over a place               *)
(* ======================================================================== *)

(* Take a valuation that satisfies the environment of a use of the list
   strictly and is [good] there, with the static environment in range. If
   binding the parameters to values in range gives a valuation that
   satisfies [target] strictly, that valuation is [good] at [target]. No
   statement of this folder gives [entry_good] for a property other than
   [good_always]. *)
Definition entry_good (good : Typing_env.t -> static_env -> env -> Prop)
    (params : list variable) (uses : list (Typing_env.t * list simple))
    (target : Typing_env.t) : Prop :=
  forall (use : Typing_env.t * list simple) (statics : static_env)
    (valuation valuation' : env) (vs : list value),
    In use uses ->
    typing_env_satisfied_strictly statics valuation (fst use) ->
    good (fst use) statics valuation ->
    statics_in_range statics ->
    forallb value_in_range vs = true ->
    bind_params params vs valuation = Some valuation' ->
    typing_env_satisfied_strictly statics valuation' target ->
    good target statics valuation'.

(* [entry_good] holds of [good_always], the property that every valuation
   has. *)
Definition entry_good_always_statement : Prop :=
  forall (params : list variable) (uses : list (Typing_env.t * list simple))
    (target : Typing_env.t),
    entry_good good_always params uses target.

(* Each exit of [e] by [k] that [exits_admit_outside] counts starts the
   handler under [target]. The term runs under [tenv_from] with the
   variables [bound] bound over the variables of the place of the handler's
   definition, whose environment is [tenv]. *)
Definition exits_admit_outside_shown_statement : Prop :=
  forall (good : Typing_env.t -> static_env -> env -> Prop)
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
    (* CR-someday mshinwell: [source_shown] here and in
       [entries_admit_shown_statement] leaves out a target that rejects some
       binding of the parameters to values of their kinds and subkinds from a
       valuation that satisfies [tenv]. No application need pass such
       values. *)
    source_shown tenv params metadata target ->
    entry_good good params uses target ->
    (forall def_vars : env,
      exits_shown (within good tenv def_vars) tenv_from e k metadata uses) ->
    exits_admit_outside (within good tenv) tenv_from bound e k params metadata
      (Some target).

(* ======================================================================== *)
(* 2. The entries of a group                                                *)
(* ======================================================================== *)

(* The group of [handlers] and its body satisfy [entries_admit].
   [uses_of_body k] is a list of uses of [k] in the body, and
   [uses_of_handler k_from k] a list of uses of [k] in the handler of
   [k_from]. The body and each handler that has an environment satisfy
   [exits_shown] for each handler of the group. For each destination with a
   target environment, [entry_good] must hold there for the body's list of
   uses and for the list from each source continuation. The lists of uses of
   a handler that has no environment, in the body and in each handler that
   has an environment, are empty. *)
Definition entries_admit_shown_statement : Prop :=
  forall (good : Typing_env.t -> static_env -> env -> Prop)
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
      /\ source_shown tenv params metadata target_env
      /\ entry_good good params (uses_of_body k) target_env
      /\ forall k_from : continuation,
          entry_good good params (uses_of_handler k_from k) target_env) ->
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
