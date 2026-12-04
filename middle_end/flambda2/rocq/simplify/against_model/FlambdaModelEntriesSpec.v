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
   THE EXITS THAT THE WAY DOWN SHOWS: an exit of a term by a
   continuation, where the term runs with variables bound over the
   place of a handler's definition, starts that handler under an
   environment ([exits_admit_outside] at bound variables and an
   environment); and, from that, the entries of a whole group
   ([entries_admit]).

   THIS FILE NAMES THE MODEL ONLY, and no file of Simplify in Rocq. It
   continues FlambdaModelExitsSpec.v, which holds the definitions
   ([starts], [within], [exits_shown], [exits_admit_outside],
   [entries_admit]) and the two statements that conclude
   [exits_admit_outside] there: one at no bound variable
   ([exits_admit_outside_here_statement]) and one at no environment
   ([exits_admit_outside_none_statement]). [source_shown] is of
   FlambdaModelJoinExitsSpec.v. THAT FILE AND FlambdaModelExitsSpec.v
   ARE NOT EDITED.

   WHY. The rules of a recursive [Let_cont]
   ([let_cont_rec_rebuilt_statement],
   [let_cont_rec_exits_shown_statement]) take [entries_admit]: every
   entry into a handler that has an environment starts a run under
   that environment. An entry FROM A HANDLER of the group is an exit
   of that handler's term, which runs with the handler's parameters
   bound over the variables of the place of the [Let_cont]. The first
   statement here is of such an exit; the second puts the entries of
   a group together.

   WHAT IS STATED.
   1. [exits_admit_outside_shown_statement]. A term is run under an
      environment [tenv_from] with the variables [bound] bound over
      the variables of a place whose environment is [tenv]. If
      - the exits of the term by [k] are shown of a list of uses, at
        the property that keeps what the place knew ([exits_shown] at
        [within good tenv], for every variables of the place);
      - [target] holds where a handler with the parameters [params]
        is entered from the place ([source_shown]: with the
        parameters bound to values of the kinds and of what the
        handler states, over a valuation that satisfies [tenv]
        strictly through the variables of the place);
      - [tenv] is well formed and knows no variable of [bound] and no
        parameter;
      - every variable that may occur in terms under [tenv] may under
        [tenv_from];
      - the property [good] goes from the valuation of a use to that
        valuation with the parameters bound ([entry_good]),
      then every exit of the term by [k] starts a handler with those
      parameters, defined at the place, under [target].
   2. [entries_admit_shown_statement]. For a group of handlers, a
      body, and for each continuation of the group a list of uses in
      the body and a list of uses in each handler: if each handler
      that has an environment has the premises of the first statement
      (from the body and from each handler that has an environment),
      and a handler that has no environment has no use, in the body
      or in a handler that has an environment, then
      [entries_admit].

   WHAT IS NOT SAID.
   - Nothing says how an environment of a handler is made, nor that
     [source_shown] holds of an environment that Simplify makes. An
     environment that says of a parameter more than its kind and what
     the handler states is not given [source_shown] by anything here.
   - Nothing is said of a handler that has an environment and is
     entered with other values than those of an exit that
     [exits_admit_outside] counts.
   - [entry_good] is a premise. It holds of the property that every
     valuation has ([entry_good_always_statement]); for another
     property nothing here shows it.
   - The valuation with which the handler starts is the valuation of
     a use with the parameters bound, and no other is tried.

   PROVED: FlambdaModelEntriesProofs.v. The proof of the first
   statement: at an exit, [exits_shown] gives a use and a valuation
   that starts under the environment of the use and keeps what the
   place knew; the variables of the place bind what may occur in
   terms under [tenv] (they are those of the start but for [bound],
   which [tenv] does not know, and the start binds what may occur
   under [tenv_from]); [source_shown] at that valuation, with the
   parameters bound to the values of the exit, gives the target; what
   the place knew is kept where the parameters are bound
   ([within_extended_statement]: the valuation with the parameters
   bound gives what [tenv] knows the same values); the values of the
   exit are in range ([exit_in_range_statement]), and [entry_good]
   gives the property. *)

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
(* 1. An exit of a term run with variables bound over a place               *)
(* ======================================================================== *)

(* THE PROPERTY OF VALUATIONS GOES TO THE ENTRY: where a valuation
   satisfies the environment of a use of the list strictly and is
   [good] there, the static environment is in range, and the
   valuation with the parameters bound to values in range satisfies
   [target] strictly, that valuation is [good] at [target]. *)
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

(* It holds of the property that every valuation has. *)
Definition entry_good_always_statement : Prop :=
  forall (params : list variable) (uses : list (Typing_env.t * list simple))
    (target : Typing_env.t),
    entry_good good_always params uses target.

(* EVERY EXIT OF THE TERM BY [k] STARTS THE HANDLER UNDER [target],
   the term run under [tenv_from] with the variables [bound] bound
   over the variables of the place of the handler's definition, whose
   environment is [tenv]. *)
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
    source_shown tenv params metadata target ->
    entry_good good params uses target ->
    (forall def_vars : env,
      exits_shown (within good tenv def_vars) tenv_from e k metadata uses) ->
    exits_admit_outside (within good tenv) tenv_from bound e k params metadata
      (Some target).

(* ======================================================================== *)
(* 2. The entries of a group                                                *)
(* ======================================================================== *)

(* THE ENTRIES OF THE HANDLERS OF A GROUP. [uses_of_body k] is a list
   of uses of [k] in the body; [uses_of_handler k_from k] is a list of
   uses of [k] in the handler of [k_from]. The premises, in order:
   the environment of the [Let_cont] is well formed; each handler
   that has an environment has parameters that the environment of the
   [Let_cont] does not know, an environment under which every
   variable may occur in terms that may under the environment of the
   [Let_cont], [source_shown], and [entry_good] for the uses in the
   body and in each handler; the exits of the body by each
   continuation of the group are shown of its uses in the body; the
   exits of each handler that has an environment, by each
   continuation of the group, are shown of its uses in that handler;
   a handler that has no environment has no use in the body and none
   in a handler that has an environment. *)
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
