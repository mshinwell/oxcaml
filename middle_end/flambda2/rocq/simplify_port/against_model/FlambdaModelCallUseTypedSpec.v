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

(* THE ORIGIN OF THIS FILE. The statement [call_use_typed_statement]
   is a statement of the model that the writer of the theorems about
   Simplify's [Apply] stated as a premise owed
   ([typed_call_use_statement], in its file
   SimplifyApplyCorrectSpec.v), WITH ONE PREMISE MORE, which the
   writer of this file found that it needs. The definitions here are
   written after definitions of files of this project that name
   Simplify's Rocq text and so cannot be required by a file about the
   model alone; each has the same body as the one it is written
   after, so that the statement there can be discharged by this one:
   [use_types_fit] after [types_fit] and [typed_use_env] after
   [typed_params_env] (SimplifyApplyClausesSpec.v);
   [good_declares_at_types] after [good_declares_typed] and
   [call_exits_typed] after [exits_satisfy]
   (SimplifyApplyCorrectSpec.v); [use_envs_keep] after [uses_know]
   (SimplifyExprFormsSpec.v); [type_names_nothing] after
   [names_nothing], with its [relations_in] written out
   (SimplifyTypingEnvContractsSpec.v). Those files are by other
   writers of this project and have the same notice. The writer of
   this file read those definitions, the comments on them, and no
   other statement of those files. No file of the compiler was read
   for this file. *)

(* The use of a call at types: where a call exits by a continuation
   with values that have given types, the exit is the use at the
   environment that has variables defined for the values and gives
   each its type, and that environment keeps the environment of the
   call. A statement of the model alone. It is the typed form of
   three landed statements: FlambdaModelCallsSpec.v
   ([results_start_declared_statement], [apply_exits_shown_statement])
   and FlambdaModelParamsKeptSpec.v ([use_env_kept_statement]). This
   file is to be reviewed: the definitions and the two statements.

   THE PREMISE THAT WAS MISSING. As it was first stated, with no
   premise that the types are not obviously bottom, the statement is
   false: the environment that knows nothing, one variable of the
   kind of values, the bottom type of that kind, and a continuation
   that is neither of the two of the call. The bottom type is of its
   kind, is no alias, names nothing and is well formed; the call has
   no exit by that continuation, so every exit has the type; and the
   environment of the use gives a variable an obviously bottom type
   and is not bottom, so it does not fit
   (FlambdaMeetSpec.typing_env_fits, its last part), and an
   environment that keeps another fits
   (FlambdaMeetKeepsSpec.typing_env_kept, its first part). Hence the
   premise that no type given is obviously bottom, which
   FlambdaModelParamsKeptSpec.use_env_kept_statement has too.

   WHAT THE STATEMENT ASKS. The environment fits; the variables are
   all different and the environment knows none of them; they are of
   the kinds that the handler gives its parameters; each type is of
   its kind, is no alias, names nothing and is well formed
   ([use_types_fit]) and is not obviously bottom; the property of
   valuations follows the definition of the variables at the types
   ([good_declares_at_types]); and the values of every exit of the
   call by the continuation, that the handler accepts, have the types
   ([call_exits_typed]).

   WHAT IT GIVES. The exits of the call by the continuation are the
   use at [typed_use_env] with the variables as the arguments, at the
   property with any list of outer places kept
   (FlambdaModelExitsSpec.exits_shown_all); and that environment
   keeps the environment of the call, and every [Simple] that may
   occur in terms under the one may under the other
   ([use_envs_keep]).

   Not here: that the types which Simplify records at a call have
   these properties, or that the exits of a call have them
   ([call_exits_typed] is a premise). A type that names a variable.

   The proofs are in FlambdaModelCallUseTypedProofs.v, which needs no
   review. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaMapSpec FlambdaValueSpec FlambdaPrimitiveSpec FlambdaHeapSpec
  FlambdaSemanticsSpec FlambdaSubkindSpec FlambdaExitWorldSpec
  FlambdaRunUnderSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaTypeWellFormedSpec FlambdaBindingTime
  FlambdaTypingEnv FlambdaTypingEnvSpec FlambdaMeetSpec FlambdaMeetKeepsSpec.
From SimplifyPortAgainstModel Require Import FlambdaModelTagsSpec
  FlambdaModelExitsSpec.
Import ListNotations.

(* A type that names nothing: no variable occurs in it, no relation,
   no equation of an extension, and each alias in it is of a constant
   of the kind at which it stands. *)
Definition type_names_nothing (t : flambda_type) : Prop :=
  free_variables t = []
  ∧ names_in (map snd) t = []
  ∧ tag_names t = []
  ∧ equation_names_with_kinds t = []
  ∧ ∀ (s : simple) (k : flambda_kind),
      (s, k) ∈ aliases_with_kinds t ->
      ∃ c : const, s = Const c ∧ kind (type_for_const c) = k.

(* Types fit to stand for parameters of these kinds: each is of its
   kind, is no alias, names nothing and is well formed. *)
Definition use_types_fit (ts : list flambda_type) (kinds : list flambda_kind)
    : Prop :=
  Forall2
    (fun (t : flambda_type) (k : flambda_kind) =>
       kind t = k
       ∧ get_alias_opt t = None
       ∧ type_names_nothing t
       ∧ type_well_formed t = true)
    ts kinds.

(* The environment of the use: the parameters defined at their kinds,
   and then each given its type, the first first. *)
Definition typed_use_env (tenv : Typing_env.t)
    (params : list (variable * flambda_kind)) (ts : list flambda_type)
    : Typing_env.t :=
  List.fold_left
    (fun (te : Typing_env.t) (pt : variable * flambda_kind * flambda_type) =>
       Typing_env.replace_equation te (Name_var (fst (fst pt))) (snd pt))
    (combine params ts) (Typing_env.add_definitions_of_params tenv params).

(* The property of valuations follows the definition of the variables
   at the types: it holds of the valuation that binds them, as the
   machine binds parameters, to values in range of their kinds that
   have the types. *)
Definition good_declares_at_types
    (good : Typing_env.t -> static_env -> env -> Prop) (tenv : Typing_env.t)
    (params : list (variable * flambda_kind)) (ts : list flambda_type)
    : Prop :=
  ∀ (statics : static_env) (vars valuation valuation' : env)
    (vs : list value),
    starts good tenv statics vars valuation ->
    map kind_of_value vs = map snd params ->
    Forall2
      (fun (v : value) (t : flambda_type) =>
         type_satisfied statics valuation v t)
      vs ts ->
    forallb value_in_range vs = true ->
    bind_params (map fst params) vs valuation = Some valuation' ->
    good (typed_use_env tenv params ts) statics valuation'.

(* The values of every exit of the call by [k], that a handler with
   this metadata accepts, have the types. *)
Definition call_exits_typed (tenv : Typing_env.t) (ap : apply_expr)
    (k : continuation) (metadata : handler_metadata) (ts : list flambda_type)
    : Prop :=
  ∀ (good' : Typing_env.t -> static_env -> env -> Prop) (vars : env)
    (statics : static_env) (hp : heap) (rd : read_record) (w : exit_world)
    (valuation : env),
    starts good' tenv statics vars valuation ->
    static_code_closed statics ->
    start_in_range (Apply ap) vars statics hp ->
    exits_world (alone (Apply ap) vars statics hp rd) w ->
    exit_cont w = k ->
    map kind_of_value (exit_values w) = hm_params_kinds metadata ->
    values_of_subkinds (exit_statics w) (exit_values w)
      (hm_params_subkinds metadata)
    = true ->
    Forall2
      (fun (v : value) (t : flambda_type) =>
         type_satisfied (exit_statics w) valuation v t)
      (exit_values w) ts.

(* The environment of each use keeps [tenv], and every [Simple] that
   may occur in terms under [tenv] may occur in terms under it. *)
Definition use_envs_keep (tenv : Typing_env.t)
    (uses : list (Typing_env.t * list simple)) : Prop :=
  Forall
    (fun use : Typing_env.t * list simple =>
       typing_env_kept tenv (fst use)
       ∧ ∀ s : simple,
           Typing_env.mem_simple (Some Name_mode.normal) tenv s = true ->
           Typing_env.mem_simple (Some Name_mode.normal) (fst use) s = true)
    uses.

(* A type that names nothing and is well formed fits every
   environment. *)
Definition names_nothing_fits_statement : Prop :=
  ∀ (tenv : Typing_env.t) (t : flambda_type),
    type_names_nothing t -> type_well_formed t = true -> type_fits tenv t.

(* THE USE OF A CALL AT TYPES. *)
Definition call_use_typed_statement : Prop :=
  ∀ (good : Typing_env.t -> static_env -> env -> Prop) (tenv : Typing_env.t)
    (ap : apply_expr) (k : continuation) (metadata : handler_metadata)
    (params : list (variable * flambda_kind)) (ts : list flambda_type),
    typing_env_fits tenv ->
    distinct (map fst params) = true ->
    (∀ x : variable,
      x ∈ map fst params -> Typing_env.mem None tenv (Name_var x) = false) ->
    map snd params = hm_params_kinds metadata ->
    use_types_fit ts (map snd params) ->
    Forall (fun t : flambda_type => is_obviously_bottom t = false) ts ->
    good_declares_at_types good tenv params ts ->
    call_exits_typed tenv ap k metadata ts ->
    exits_shown_all good tenv (Apply ap) k metadata
      [(typed_use_env tenv params ts, map Var (map fst params))]
    ∧ use_envs_keep tenv
        [(typed_use_env tenv params ts, map Var (map fst params))].
