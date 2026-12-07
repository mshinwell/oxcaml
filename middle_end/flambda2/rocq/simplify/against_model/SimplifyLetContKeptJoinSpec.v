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

(* These four theorems give the exit premise for a kept [Let_cont]
   (SimplifyLetContKeptClausesSpec.v). SimplifyJoinHandlerJoinSpec.v excludes
   a nonrecursive continuation with one inlinable use. Under its premises, if
   [compute_handler_env] returns, the handler's typing environment has a
   reading [target]. Either [handler_made] holds, or [joined] relates a source,
   the environments made at the uses and [target].
   For [exits_admit] (FlambdaModelExitsSpec.v), the body runs alone from a
   start under [tenv], in range and with closed static code. If it exits by
   the continuation with values of the handler's kinds and subkinds, and they
   bind to the parameters in the starting variables, the resulting variables
   and the exit's statics allow a start under [target]. Both starts are
   at the property [within_all good outers], for every list [outers] of
   well-formed outer typing environments, each paired with its variables, whose
   variables [tenv] binds ([outers_known]). README.md explains the terms model
   and Rocq text of Simplify, and which join and which meet are meant.

   1. [params_defined_source_shown_statement]: an environment with the
      parameters defined is shown as the source of a join ([source_shown]).
   2. [join_of_uses_admits_statement] and its form with the uses reversed:
      the exits allow a [target] that has [join_guarantees_on], the contract
      of a join with an addendum on its analysis, which
      [types_join_guarantees_on_sound] (SimplifyTypesJoinGuaranteesOnSpec.v)
      proves of the n-way join under its premises, one of which,
      [meet_expanded_head_sound], the model's meet fails. The binary join, the
      default ([join_algorithm], driver/oxcaml_flags.ml), is not modelled.
   3. [handler_made_admits_statement]: the same where no join is made. *)

From Stdlib Require Import ZArith List.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec FlambdaValueSpec FlambdaSemanticsSpec FlambdaBindersSpec
  FlambdaSubkindSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaBindingTime FlambdaTypingEnv FlambdaTypingEnvSpec
  FlambdaTypingEnvInvariantSpec FlambdaMeetSpec FlambdaMeetKeepsSpec
  FlambdaJoinEnv FlambdaJoinSpec FlambdaJoinInTermsSpec.
From SimplifyAgainstModel Require Import FlambdaModelJoinOnRunsSpec
  FlambdaModelExitsSpec FlambdaModelJoinExitsSpec.
From SimplifyAgainstModel Require Import SimplifyJoinDefineSpec
  SimplifyJoinUseEnvSpec SimplifyJoinHandlerNoJoinSpec SimplifyExprFormsSpec.
Import ListNotations.

(* ======================================================================== *)
(* 1. The source                                                            *)
(* ======================================================================== *)

(* Where the parameters are distinct and [source] is [tenv] with them defined
   at the kinds of the metadata ([params_defined], SimplifyJoinDefineSpec.v),
   [source] holds where the handler is entered (FlambdaModelJoinExitsSpec.v). *)
Definition params_defined_source_shown_statement : Prop :=
  forall (tenv source : Typing_env.t) (params : list variable)
    (metadata : handler_metadata),
    NoDup params ->
    params_defined tenv params (hm_params_kinds metadata) source ->
    source_shown tenv params metadata source.

(* ======================================================================== *)
(* 2. The exits of a body and a join of the environments of its uses        *)
(* ======================================================================== *)

(* The use at each index is made of the application at that index
   ([use_made]). The theorem assumes [target_good]: under its conditions, [good]
   at an application and [use_good] at its use give [good] at the target. *)
Definition join_of_uses_admits_statement : Prop :=
  forall (good : Typing_env.t -> static_env -> env -> Prop) (A : Type)
    (avoid : list variable) (tenv : Typing_env.t) (k : continuation)
    (params : list variable) (kinds : list (flambda_kind * param_subkind))
    (metadata : handler_metadata) (body : expr)
    (applications : list (Typing_env.t * list simple))
    (inputs : join_inputs A) (target : Typing_env.t)
    (analysis : Analysis.t A) (outers : list (Typing_env.t * env)),
    typing_env_well_formed tenv = true ->
    NoDup params ->
    Forall (fun x => Typing_env.mem None tenv (Name_var x) = false) params ->
    hm_params_kinds metadata = map fst kinds ->
    hm_params_subkinds metadata = map snd kinds ->
    exits_shown_all good tenv body k metadata applications ->
    uses_know tenv applications ->
    params_defined tenv params (map fst kinds) (source inputs) ->
    typing_env_well_formed (source inputs) = true ->
    Forall2
      (fun application use =>
         use_made good (fst application) params kinds (snd application)
           (snd use))
      applications (uses inputs) ->
    join_guarantees_on
      (fun (_ : Index.t) (use : Typing_env.t) => run_with_values use)
      typing_env_invariant avoid inputs target analysis ->
    target_good good use_good good params applications inputs target
      analysis ->
    outers_known tenv outers ->
    exits_admit (within_all good outers) (within_all good outers) tenv body k
      params metadata target.

(* As above, but the uses of the inputs, each with an identifier, are in the
   reverse order of the applications, the order in which
   [join_guarantees_shown] (SimplifyTypesJoinGuaranteesOnSpec.v) gives them. *)
Definition join_of_uses_reversed_admits_statement : Prop :=
  forall (good : Typing_env.t -> static_env -> env -> Prop) (A : Type)
    (avoid : list variable) (tenv : Typing_env.t) (k : continuation)
    (params : list variable) (kinds : list (flambda_kind * param_subkind))
    (metadata : handler_metadata) (body : expr)
    (applications : list (Typing_env.t * list simple)) (ids : list A)
    (use_ms : list Typing_env.t) (inputs : join_inputs A)
    (target : Typing_env.t) (analysis : Analysis.t A)
    (outers : list (Typing_env.t * env)),
    typing_env_well_formed tenv = true ->
    NoDup params ->
    Forall (fun x => Typing_env.mem None tenv (Name_var x) = false) params ->
    hm_params_kinds metadata = map fst kinds ->
    hm_params_subkinds metadata = map snd kinds ->
    exits_shown_all good tenv body k metadata (rev applications) ->
    uses_know tenv applications ->
    params_defined tenv params (map fst kinds) (source inputs) ->
    typing_env_well_formed (source inputs) = true ->
    Forall2
      (fun application use_m =>
         use_made good (fst application) params kinds (snd application)
           use_m)
      applications use_ms ->
    length ids = length use_ms ->
    uses inputs = rev (combine ids use_ms) ->
    join_guarantees_on
      (fun (_ : Index.t) (use : Typing_env.t) => run_with_values use)
      typing_env_invariant avoid inputs target analysis ->
    target_good good use_good good params (rev applications) inputs target
      analysis ->
    outers_known tenv outers ->
    exits_admit (within_all good outers) (within_all good outers) tenv body k
      params metadata target.

(* ======================================================================== *)
(* 3. The exits of a body and an environment made with no join              *)
(* ======================================================================== *)

(* [target] is made with no join ([handler_made]). The theorem assumes that
   [use_good] (SimplifyJoinUseEnvSpec.v) gives [good], and that a valuation
   that is [good] at an application has [use_good] at [tenv]. *)
Definition handler_made_admits_statement : Prop :=
  forall (good : Typing_env.t -> static_env -> env -> Prop)
    (tenv : Typing_env.t) (k : continuation) (params : list variable)
    (kinds : list (flambda_kind * param_subkind))
    (metadata : handler_metadata) (body : expr)
    (applications : list (Typing_env.t * list simple))
    (target : Typing_env.t) (outers : list (Typing_env.t * env)),
    (forall (tenv0 : Typing_env.t) (statics : static_env) (valuation : env),
       use_good tenv0 statics valuation -> good tenv0 statics valuation) ->
    typing_env_well_formed tenv = true ->
    Forall (fun x => Typing_env.mem None tenv (Name_var x) = false) params ->
    hm_params_kinds metadata = map fst kinds ->
    hm_params_subkinds metadata = map snd kinds ->
    exits_shown_all good tenv body k metadata applications ->
    handler_made tenv params kinds target ->
    (forall (application : Typing_env.t * list simple) (statics : static_env)
       (valuation : env),
       In application applications ->
       good (fst application) statics valuation ->
       use_good tenv statics valuation) ->
    outers_known tenv outers ->
    exits_admit (within_all good outers) (within_all good outers) tenv body k
      params metadata target.
