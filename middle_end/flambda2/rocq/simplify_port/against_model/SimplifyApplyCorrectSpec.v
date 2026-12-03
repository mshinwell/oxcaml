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

(* CR mshinwell: this file writes out no text of the compiler, but one
   definition asks calls of a text one after another in the order of
   that text, in a predicate of these proofs (a nest of [later_ok]):
   [call_results_typed] follows the calls by which
   [simplify_function_call_where_callee's_type_unavailable] gets the
   types of its two uses (Simplify_apply_expr.v 1176 to 1200;
   simplify/simplify_apply_expr.ml, lines 913 to 934):
   [Apply.return_arity] and [T.unknown_types_from_arity], and
   [Apply.exn_continuation], [Exn_continuation.arity] and
   [T.unknown_types_from_arity]. The comments of its claims say what
   functions of the compiler do, as claims of these proofs. Are more
   credits owed? *)

(* THE WAY DOWN OF AN [Apply] IN THE INDUCTION OVER A TERM, AT ONE
   CLASS OF CALLS: the premise [down_case .. is_apply] of the induction
   (SimplifyExprInductionSpec.v) where an [Apply] reads, asks and has
   the data of the clauses of SimplifyApplyClausesSpec.v, and the uses
   are read widely ([uses_read_wide]) ([apply_down_general_statement]);
   and so the premise at the one choice, [correct_down_case .. is_apply]
   of SimplifyExprCorrectSpec.v ([simplify_apply_down_correct_statement]).
   Statements only; the proofs are in SimplifyApplyCorrectProofs.v.
   Every reading of the two statements is a family of the state ([Rs],
   [Xs], [Ss], [Us], [Ws], [Is]; [Wks] in the first, [Gs], [Iu], [Ps],
   [PRp], [PRt] in the second); none is fixed.
   AT THE CALLS OF A PREDICATE ([apply_down_at_statement]): the first
   statement with its premises on the reading, the asking and the data
   only at the calls of a predicate [Q], and the case at the [Apply]s
   whose call is of [Q]. At [Q] every call it gives the first statement
   (which is proved from it); the way down of the calls that a record
   of clauses at a direct call does not pick, at the choice at that
   record (SimplifyExprGeneralChoiceSpec.v), whose clauses at an
   [Apply] are the landed ones only there, is to be had from it.

   THE CLASS (the clauses of SimplifyApplyClausesSpec.v: [reads_apply]
   by [call_reads], [asks_apply] by [kept_class]): a call that
   [Expr.descr] answers, read at the state after it as the model's call
   [ap_m] (each part as its getter answers it from every state of
   record after that state that holds the call, read at the state
   after the getter), where
   - its callee and its arguments read as those of [ap_m]
     ([callee_reads], [simple_reads]);
   - its call kind reads as a function call of unknown arity, or of
     known arity with no code ids ([call_kind_reads]): an indirect
     call;
   - its return continuation is [Return k] for a [k] that reads as the
     return continuation of [ap_m] (a call that never returns is not
     in the class), and its exception continuation has a handler and
     extra arguments that read as those of [ap_m];
   - every component of its two arities reads by its kind
     ([arity_reads_kinds]; see NOT COVERED below for an array
     subkind);
   - the callee and the arguments of [ap_m] are simples that the
     environment [tenv] has at the normal mode;
   - [simplify_apply_shared] answers [Ok], not [Invalid]; where it gives
     a type of the callee, [meet_single_closures_entry] of that type,
     in the typing environment of the downwards environment of the
     accumulator that it answers, answers [Need_meet], and so does
     [meet_code_ids] there where the call is of unknown arity
     ([callee_type_gives_nothing]);
   - the arity recorded in the accumulator for [k] reads as the
     metadata [metadata_of k], whose kinds are those of the return
     arity of [ap_m], and the arity recorded for the handler [h] of
     the exception continuation reads as [metadata_of h], whose kinds
     are those of a value and of the extra arguments of [ap_m]
     ([handler_takes]).
   The data of such a call ([apply_kept_data]): the simplified
   expression is a call and nothing around it, whose call reads as a
   call [ap'_m] of the model with the two continuations of [ap_m] and
   [FlambdaModelCallsSpec.call_as good tenv ap_m ap'_m]: from every
   start under [tenv] of [good] where the step of [ap_m] is defined,
   [ap'_m] has the same step.
   THE TEXT WALKED: of [simplify_expr] (Simplify_expr.v) at an
   [Apply]; the declared [simplify_apply], as its text
   (Simplify_apply_expr.v); in it [simplify_apply_shared],
   [simplify_function_call] and
   [simplify_function_call_where_callee's_type_unavailable], which
   records one use of the return continuation and one of the exception
   continuation and hands one simplified call to [down_to_up]. The
   functions [simplify_expr] at the smaller fuel and [rebuild_expr] are
   not run on this path: the hypothesis of the case ([down_below]: the
   way down at every smaller fuel and the way up at every fuel) is not
   used.

   THE PREMISES, beside the clauses:
   - [apply_kept_claims], each field ASSUMED (each says what its
     comment says; the whole is the record): claims on declared
     functions, from the states of record that hold their inputs (eight
     getters of what [Apply.create], [Apply.with_call_kind] and
     [Apply.with_inlined_attribute] answer; [Call_kind]'s two indirect
     kinds; [simplify_simple] and [simplify_simples] at the normal mode,
     the conclusions of the landed SimplifySimpleSpec.v read at the
     state after; [DA.denv]; [T.unknown_types_from_arity] and
     [Exn_continuation.arity]; [DA.record_continuation_use];
     [DA.map_flow_acc]; [SE.simplified_apply]); that the declared
     [simplify_apply] runs as its text; and laws of the readings along
     the states (the uses, the environment and the arities of an
     accumulator held, the reading of a continuation held, of the
     environment of a downwards environment held; no two continuations
     read as one);
   - [readings_follow], the landed group;
   - [good] follows the definition of variables at types
     ([good_declares_typed_fresh]): at an environment that fits,
     variables all different that it does not know, and types fit for
     them, [good] holds, in the environment of their use
     ([typed_params_env]), of the valuation that binds the variables to
     values in range of their kinds that have the types, from a start
     under the environment;
   - THE PREMISE ON THE RUN, ASSUMED ([call_results_typed]): at every
     state, of every call [a] that reads as a call [a_m] of the model,
     of every call [ap] of the model that differs from [a_m] at most in
     the callee and the arguments, and at every typing environment
     [tenv]: the values of every exit of [ap] by its return
     continuation, from every start under [tenv] (of every [good])
     whose static code is closed and that is in range, have, one for
     one, under the statics of the exit and the valuation of the
     start, the types that [T.unknown_types_from_arity] gives of the
     return arity of [a], at every mode and machine width, in every
     reading of them as types of the model; and the values of every
     exit of [ap] by its exception continuation, from those starts,
     have so the types that it gives, at no mode and every machine
     width, of the arity of the exception continuation of [a]. It is
     the open point "subkinds at a return", put to the human; no rule
     of the model gives it;
   - THE RULE OF THE MODEL OF THE USE OF A CALL AT TYPES
     ([typed_call_use_statement], a premise of
     [apply_down_general_statement] only): a statement of the model
     alone, PROVED (FlambdaModelCallUseTypedProofs.call_use_typed, whose
     statement converts to this one), so it is no premise of
     [simplify_apply_down_correct_statement]. Its first form, without
     the premise that no type of [ts] is obviously bottom, was false (a
     bottom type makes an environment that does not fit). AMONG WHAT
     IT ASKS AND GIVES (the whole is the comment above it): where the
     values of the exits by [k] that the handler accepts have the
     types, the exits are the use at the environment with the
     results defined at their kinds and then given those types, and
     that use knows what the environment knows (the typed form of
     FlambdaModelCallsSpec.results_start_declared_statement,
     apply_exits_shown_statement and declared_kept_statement);
   - [kept] holds of every two accumulators (the one choice's).
   THE TYPES OF A USE ARE THOSE THAT THE COMPILER RECORDS: the claims
   [ak_unknown_types] and [ak_exn_arity] say only that the types given
   read as types of the model of the kinds (where the arity reads by
   its kinds, and where the extra arguments read); among what
   [ak_record_use] says (the whole is its field), the use recorded
   reads at types fit for the kinds ([types_fit]), none obviously
   bottom, that hold of every value of the type given and of the
   subkind of the handler ([meet_kept]). In an earlier form
   these claims said that the types read as the unknown types of the
   kinds, which test (4) outside this tree found false at every call (a
   nullable value is read as [unknown_with_subkind], the bucket of an
   exception is not null, a result may have a subkind).
   WHAT OF THE CLAIMS IS TRIED: on a made-up machine with a kept call,
   the like of [ak_record_use] holds in the parts that machine has (the
   uses of each other continuation, the environment and the bindings
   are as they were; the use goes in front of the uses of [k] before;
   its rewrite id is new), and the like of [ak_map_flow_acc] (no use
   changes). By that test (4), against the compiler: of
   [ak_record_use], every field of the accumulator but the uses is the
   value given, the uses of every other continuation are as they were,
   the use of [k] is one new use in front, of the environment given.
   By that test (4) on the standard library (3022 kept calls):
   the types given at the exception continuation read as types of the
   model at every call, those at the return continuation at 3019 calls.
   NOT COVERED: a kept call whose return arity has a component of an
   array subkind (3 calls, in arg.ml): no type of the model reads the
   type given, and the reading of subkinds reads none for an array, so
   the call reads as no call of the model ([arity_reads_kinds]) and is
   not in the class. By test (19) outside this tree, the part of
   [ak_record_use] on the types recorded: [types_fit] holds at every
   place asked, and [meet_kept] holds of every value of the set of that
   test asked (633902 on the standard library, 61689 on its own units),
   with the places where the type recorded is not the type given (69 and
   5) among them; a control that must fail fails. LIMITS: the values of
   that set (no mutable block, no closure of a known code); the test's
   strict reading of subkinds, not the model's [subkind_of];
   one run. THAT NO TYPE RECORDED IS OBVIOUSLY BOTTOM is tested
   outside this tree: it holds at every kept call of the standard
   library at the tree's flags (3022 places of the return
   continuation, 3022 of the exception continuation) and of the
   tree's .fl tests (264 and 265); not run: -O3 on every file, the
   n-way join. TRIED BY NOBODY YET: the arities recorded, read at each
   later state.
   THE EXITS AND [uses_know] ARE NOT PREMISES: they are derived from
   [call_results_typed], the claims and statements of the model
   (FlambdaModelCallsSpec.v, FlambdaModelExitsSpec.v,
   FlambdaModelParamsKeptSpec.v).

   This file follows no file of the compiler: it names functions of the
   Rocq text of Simplify and writes out none of them. *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2 Require FlambdaModel FlambdaKindModel FlambdaMapSpec
  FlambdaExitWorldSpec FlambdaRunUnderSpec FlambdaPrimitiveSpec
  FlambdaSemanticsSpec FlambdaSubkindSpec FlambdaValueSpec.
From OxCamlFlambda2Types Require FlambdaTypeGrammar FlambdaTypingEnv
  FlambdaBindingTime FlambdaMeetSpec FlambdaTypingEnvRefinementSpec
  FlambdaTypeMeaningSpec.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Simplify_apply_expr SimplifyPort.Simplify_expr.
From SimplifyPort.decl Require Continuation Downwards_acc Downwards_env
  Flambda Apply_expr Exn_continuation Call_kind Or_unknown Simplified_expr
  Simple Flambda_arity Flambda_kind Flambda2_types Simplify_apply_expr
  Simplify_simple Name_mode Continuation_use_kind Flow Alloc_mode
  Target_system Apply_cont_rewrite_id Inlined_attribute Inlining_state
  Debuginfo Probe Inlining_history Simplify_common Code_id.
From SimplifyPortAgainstModel Require FlambdaModelCallsSpec.
From SimplifyPortAgainstModel Require Export SimplifyApplyClausesSpec.
From SimplifyPortAgainstModel Require SimplifyExprCorrectSpec.
Import ListNotations.

Local Abbreviation APt := SimplifyPort.decl.Apply_expr.t.
Local Abbreviation Kc := SimplifyPort.decl.Continuation.t.
Module FApply := SimplifyPort.decl.Flambda.Apply.
Local Abbreviation TEm := FlambdaTypingEnv.Typing_env.t.
Local Abbreviation Tt := SimplifyPort.decl.Flambda2_types.t.
Local Abbreviation DEt := SimplifyPort.decl.Downwards_env.t.
Local Abbreviation Smp := SimplifyPort.decl.Simple.t.
Local Abbreviation RC := SimplifyPort.decl.Apply_expr.Result_continuation.t.
Local Abbreviation EC := SimplifyPort.decl.Exn_continuation.t.
Local Abbreviation CArity := SimplifyPort.decl.Flambda_arity.t_Complex.
Local Abbreviation CK := SimplifyPort.decl.Call_kind.t.

(* ======================================================================== *)
(* 1. The premises                                                          *)
(* ======================================================================== *)

(* [good] FOLLOWS THE DEFINITION OF VARIABLES AT TYPES: from a start
   under [tenv], it holds of the valuation that binds the parameters,
   as the machine binds them, to values in range of their kinds that
   have their types of [ts], in the environment of the use of a call
   ([typed_params_env]). The typed form
   of FlambdaModelCallsSpec.good_declares. *)
Definition good_declares_typed (good : good_type) (tenv : TEm)
    (params : list (FlambdaModel.variable * FlambdaKindModel.flambda_kind))
    (ts : list FlambdaTypeGrammar.flambda_type) : Prop :=
  forall statics vars valuation valuation' vs,
    FlambdaModelExitsSpec.starts good tenv statics vars valuation ->
    map FlambdaValueSpec.kind_of_value vs = map snd params ->
    Forall2
      (fun v t => FlambdaTypeMeaningSpec.type_satisfied statics valuation v t)
      vs ts ->
    forallb FlambdaPrimitiveSpec.value_in_range vs = true ->
    FlambdaSemanticsSpec.bind_params (map fst params) vs valuation
    = Some valuation' ->
    good (typed_params_env tenv params ts) statics valuation'.

(* [good] so follows, at an environment that fits, variables all
   different that it does not know, and types fit for them. *)
Definition good_declares_typed_fresh (good : good_type) : Prop :=
  forall (tenv : TEm)
    (params : list (FlambdaModel.variable * FlambdaKindModel.flambda_kind))
    (ts : list FlambdaTypeGrammar.flambda_type),
    FlambdaMeetSpec.typing_env_fits tenv ->
    FlambdaMapSpec.distinct (map fst params) = true ->
    (forall x : FlambdaModel.variable,
       In x (map fst params) ->
       FlambdaTypingEnv.Typing_env.mem None tenv
         (FlambdaTypeGrammar.Name_var x)
       = false) ->
    types_fit ts (map snd params) ->
    good_declares_typed good tenv params ts.

(* The downwards environment [denv] reads as [tenv]: on every run where
   [Downwards_env.typing_env] of it returns, the typing environment
   that it answers reads as [tenv] (as the landed [accumulator_reads]
   of an accumulator, SimplifyReadingsSpec.v). *)
Definition denv_reads (R : readings) (denv : DEt) (tenv : TEm) : Prop :=
  if_returns (SimplifyPort.decl.Downwards_env.typing_env denv)
    (fun te => env_reads R te tenv).

(* Seven getters of [a] (the callee, the arguments, the two
   continuations, the two arities, the probe) answer, from the states
   of record after [s], what those of [a0] answer from the states after
   [s0]; the call kind of [a] is one that [P] says. Of the other parts
   of the call it says nothing. *)
Definition same_parts (St : states) (s0 : ocaml_state) (a0 : APt)
    (s : ocaml_state) (a : APt) (P : CK -> Prop) : Prop :=
  (forall v, later_same St s0 a0 (FApply.callee a0) (eq v) ->
             later_same St s a (FApply.callee a) (eq v))
  /\ (forall v, later_same St s0 a0 (FApply.args a0) (eq v) ->
                later_same St s a (FApply.args a) (eq v))
  /\ (forall v, later_same St s0 a0 (FApply.continuation a0) (eq v) ->
                later_same St s a (FApply.continuation a) (eq v))
  /\ (forall v, later_same St s0 a0 (FApply.exn_continuation a0) (eq v) ->
                later_same St s a (FApply.exn_continuation a) (eq v))
  /\ (forall v, later_same St s0 a0 (FApply.args_arity a0) (eq v) ->
                later_same St s a (FApply.args_arity a) (eq v))
  /\ (forall v, later_same St s0 a0 (FApply.return_arity a0) (eq v) ->
                later_same St s a (FApply.return_arity a) (eq v))
  /\ (forall v, later_same St s0 a0 (FApply.probe a0) (eq v) ->
                later_same St s a (FApply.probe a) (eq v))
  /\ later_same St s a (FApply.call_kind a) P.

(* Uses of [k] read at [s] in [d] as [u] are read at [s'] in [d'] as
   [u]. *)
Definition uses_carried (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings) (s : ocaml_state) (d : DA.t)
    (s' : ocaml_state) (d' : DA.t) (k : Kc) : Prop :=
  forall u : uses_type,
    uses_read_wide (Rs s) (Xs s) d k u -> uses_read_wide (Rs s') (Xs s') d' k u.

(* The types [tys] read as types [ts] of the model of [kinds]. *)
Definition types_read (R : readings) (tys : list Tt)
    (kinds : list FlambdaKindModel.flambda_kind)
    (ts : list FlambdaTypeGrammar.flambda_type) : Prop :=
  Forall2 (type_reads R) tys ts /\ map FlambdaTypeGrammar.kind ts = kinds.

(* THE TYPES RECORDED [ts] HOLD OF EVERY VALUE THAT HAS THE TYPE GIVEN
   [tg] AND THE SUBKIND OF THE HANDLER [sk], one for one (the meet of
   the two). *)
Definition meet_kept (tgs : list FlambdaTypeGrammar.flambda_type)
    (sks : list FlambdaKindModel.param_subkind)
    (ts : list FlambdaTypeGrammar.flambda_type) : Prop :=
  Forall2
    (fun p t =>
       forall statics valuation v,
         FlambdaTypeMeaningSpec.type_satisfied statics valuation v (fst p) ->
         FlambdaSubkindSpec.value_at statics (snd p) v = true ->
         FlambdaTypeMeaningSpec.type_satisfied statics valuation v t)
    (combine tgs sks) ts.

(* THE VALUES OF THE EXITS OF THE CALL [ap] BY [k] HAVE THE TYPES [ts],
   one for one, under the statics of the exit and the valuation of the
   start: from every start under [tenv] (of every [good']) whose
   static code is closed and that is in range, at every exit by [k]. *)
Definition returns_satisfy (tenv : TEm) (ap : FlambdaModel.apply_expr)
    (k : FlambdaModel.continuation)
    (ts : list FlambdaTypeGrammar.flambda_type) : Prop :=
  forall good' vars statics hp rd w valuation,
    FlambdaModelExitsSpec.starts good' tenv statics vars valuation ->
    FlambdaRunUnderSpec.static_code_closed statics ->
    FlambdaModelExitsSpec.start_in_range (FlambdaModel.Apply ap) vars statics
      hp ->
    FlambdaExitWorldSpec.exits_world
      (FlambdaModelExitsSpec.alone (FlambdaModel.Apply ap) vars statics hp rd)
      w ->
    FlambdaExitWorldSpec.exit_cont w = k ->
    Forall2
      (fun v t =>
         FlambdaTypeMeaningSpec.type_satisfied
           (FlambdaExitWorldSpec.exit_statics w) valuation v t)
      (FlambdaExitWorldSpec.exit_values w) ts.

(* The same, of the exits by [k] whose values the handler of metadata
   [md] accepts: values of the kinds and of the subkinds of its
   parameters. *)
Definition exits_satisfy (tenv : TEm) (ap : FlambdaModel.apply_expr)
    (k : FlambdaModel.continuation) (md : FlambdaModel.handler_metadata)
    (ts : list FlambdaTypeGrammar.flambda_type) : Prop :=
  forall good' vars statics hp rd w valuation,
    FlambdaModelExitsSpec.starts good' tenv statics vars valuation ->
    FlambdaRunUnderSpec.static_code_closed statics ->
    FlambdaModelExitsSpec.start_in_range (FlambdaModel.Apply ap) vars statics
      hp ->
    FlambdaExitWorldSpec.exits_world
      (FlambdaModelExitsSpec.alone (FlambdaModel.Apply ap) vars statics hp rd)
      w ->
    FlambdaExitWorldSpec.exit_cont w = k ->
    map FlambdaValueSpec.kind_of_value (FlambdaExitWorldSpec.exit_values w)
    = FlambdaModel.hm_params_kinds md ->
    FlambdaSubkindSpec.values_of_subkinds (FlambdaExitWorldSpec.exit_statics w)
      (FlambdaExitWorldSpec.exit_values w) (FlambdaModel.hm_params_subkinds md)
    = true ->
    Forall2
      (fun v t =>
         FlambdaTypeMeaningSpec.type_satisfied
           (FlambdaExitWorldSpec.exit_statics w) valuation v t)
      (FlambdaExitWorldSpec.exit_values w) ts.

(* Two calls of the model that differ at most in the callee and the
   arguments. *)
Definition same_but_simples (a_m ap : FlambdaModel.apply_expr) : Prop :=
  FlambdaModel.ap_call_kind a_m = FlambdaModel.ap_call_kind ap
  /\ FlambdaModel.ap_continuation a_m = FlambdaModel.ap_continuation ap
  /\ FlambdaModel.ap_exn_continuation a_m
     = FlambdaModel.ap_exn_continuation ap
  /\ FlambdaModel.ap_exn_extra_args a_m = FlambdaModel.ap_exn_extra_args ap
  /\ FlambdaModel.ap_args_arity a_m = FlambdaModel.ap_args_arity ap
  /\ FlambdaModel.ap_return_arity a_m = FlambdaModel.ap_return_arity ap.

(* THE PREMISE ON THE RUN, ASSUMED: at every state [s], of every call
   [a] that reads at [s] as a call [a_m] of the model, of every call
   [ap] of the model that differs from [a_m] at most in the callee and
   the arguments ([same_but_simples]), and at every typing environment
   [tenv]: for every return arity of [a], every mode and every machine
   width, the types that [T.unknown_types_from_arity] gives, read as
   [ts], hold one for one of the values of every exit of [ap] by its
   return continuation from every start under [tenv] whose static code
   is closed and that is in range ([returns_satisfy]); and for the
   exception continuation of [a] and every machine width, the types
   that it gives at no mode of [Exn_continuation.arity], read as [ts],
   hold one for one of the values of every exit of [ap] by its
   exception continuation from those starts. The open point "subkinds
   at a return", before the human. *)
Definition call_results_typed (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings) : Prop :=
  forall (s : ocaml_state) (a : APt) (a_m ap : FlambdaModel.apply_expr)
    (tenv : TEm),
    call_reads St Rs Xs s a a_m -> same_but_simples a_m ap ->
    (forall ra : CArity,
       later_same St s a (FApply.return_arity a) (eq ra) ->
       forall mode w,
         later_ok St s (mode, w, ra)
           (SimplifyPort.decl.Flambda2_types.unknown_types_from_arity mode w
              ra)
           (fun _ tys s2 =>
              forall ts,
                Forall2 (type_reads (Rs s2)) tys ts ->
                returns_satisfy tenv ap (FlambdaModel.ap_continuation ap) ts))
    /\ (forall ec : EC,
          later_same St s a (FApply.exn_continuation a) (eq ec) ->
          later_ok St s ec (SimplifyPort.decl.Exn_continuation.arity ec)
            (fun _ ea s1 =>
               forall w,
                 later_ok St s1
                   (@None SimplifyPort.decl.Alloc_mode.For_types.t, w, ea)
                   (SimplifyPort.decl.Flambda2_types.unknown_types_from_arity
                      None w ea)
                   (fun _ tys s2 =>
                      forall ts,
                        Forall2 (type_reads (Rs s2)) tys ts ->
                        returns_satisfy tenv ap
                          (FlambdaModel.ap_exn_continuation ap) ts))).

(* THE RULE OF THE MODEL OF THE USE OF A CALL AT TYPES: a statement of
   the model alone. At an environment that fits, variables all
   different that it does not know, of the kinds of the handler, and
   types fit for them none of which is obviously bottom, where [good]
   follows their definition at the types
   ([good_declares_typed]: from a start under the environment, [good]
   holds, in the environment of the use ([typed_params_env]), of the
   valuation that binds the variables to values in range of their
   kinds that have the types) and the values of the exits by [k] that
   the handler accepts have the types ([exits_satisfy]: from every
   start under the environment (of every [good']) whose static code is
   closed and that is in range, the values of every exit by [k] that are of the
   kinds and subkinds of the handler's parameters have the types, one
   for one): the exits by [k] are the use at [typed_params_env] with
   the variables as the arguments, and that use knows what the
   environment knows. The form of
   FlambdaModelCallsSpec.results_start_declared_statement with
   apply_exits_shown_statement and declared_kept_statement, at
   types. *)
Definition typed_call_use_statement : Prop :=
  forall (good : good_type) (tenv : TEm) (ap : FlambdaModel.apply_expr)
    (k : FlambdaModel.continuation) (md : FlambdaModel.handler_metadata)
    (params : list (FlambdaModel.variable * FlambdaKindModel.flambda_kind))
    (ts : list FlambdaTypeGrammar.flambda_type),
    FlambdaMeetSpec.typing_env_fits tenv ->
    FlambdaMapSpec.distinct (map fst params) = true ->
    (forall x : FlambdaModel.variable,
       In x (map fst params) ->
       FlambdaTypingEnv.Typing_env.mem None tenv
         (FlambdaTypeGrammar.Name_var x)
       = false) ->
    map snd params = FlambdaModel.hm_params_kinds md ->
    types_fit ts (map snd params) ->
    Forall
      (fun t : FlambdaTypeGrammar.flambda_type =>
         FlambdaTypeGrammar.is_obviously_bottom t = false)
      ts ->
    good_declares_typed good tenv params ts ->
    exits_satisfy tenv ap k md ts ->
    FlambdaModelExitsSpec.exits_shown_all good tenv (FlambdaModel.Apply ap) k
      md
      [(typed_params_env tenv params ts,
        map FlambdaModel.Var (map fst params))]
    /\ uses_know tenv
         [(typed_params_env tenv params ts,
           map FlambdaModel.Var (map fst params))].

(* THE CLAIMS, each ASSUMED. *)
Record apply_kept_claims (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings) : Prop := {
  (* The declared [simplify_apply] runs as its text. *)
  (* ASSUMED. Read: decl/Simplify_apply_expr.v declares the function of
     Simplify_apply_expr.v of the text, which follows
     simplify/simplify_apply_expr.ml 1508 to 1539. *)
  ak_text_simplify_apply :
    forall (se : SimplifyPort.decl.Simplify_common.expr_simplifier
                   SimplifyPort.decl.Flambda.Expr.t)
      (re : SimplifyPort.decl.Simplify_common.rebuild
              SimplifyPort.decl.Simplified_expr.t)
      (dacc : DA.t) (ap : APt)
      (dtu : SimplifyPort.decl.Simplify_common.down_to_up
               SimplifyPort.decl.Simplified_expr.t),
      runs_as_text
        (SimplifyPort.decl.Simplify_apply_expr.simplify_apply se re dacc ap
           dtu)
        (fun x => x)
        (SimplifyPort.Simplify_apply_expr.simplify_apply se re dacc ap dtu);
  (* Eight getters of what [Apply.create] answers (the callee, the
     arguments, the two continuations, the two arities, the probe, the
     call kind) answer the arguments given for them. Of the other parts
     it says nothing. *)
  (* ASSUMED. Read: terms/apply_expr.ml, [create] and the getters. *)
  ak_create :
    forall (c : option Smp) (rc : RC) (ec : EC) (args : list Smp)
      (aa ra : CArity) (ck : CK)
      (rm : SimplifyPort.decl.Alloc_mode.For_applications.t)
      (dbg : SimplifyPort.decl.Debuginfo.t)
      (inl : SimplifyPort.decl.Inlined_attribute.t)
      (ist : SimplifyPort.decl.Inlining_state.t)
      (pr : SimplifyPort.decl.Probe.t)
      (pos : SimplifyPort.decl.Flambda.Apply.Position.t)
      (rh : SimplifyPort.decl.Inlining_history.Relative.t),
      if_returns_ok St (c, rc, ec, args, aa, ra, ck, rm, dbg, inl, ist, pr,
                        pos, rh)
        (FApply.create c rc ec args aa ra ck rm dbg inl ist pr pos rh)
        (fun _ a s' =>
           later_same St s' a (FApply.callee a) (eq c)
           /\ later_same St s' a (FApply.args a) (eq args)
           /\ later_same St s' a (FApply.continuation a) (eq rc)
           /\ later_same St s' a (FApply.exn_continuation a) (eq ec)
           /\ later_same St s' a (FApply.args_arity a) (eq aa)
           /\ later_same St s' a (FApply.return_arity a) (eq ra)
           /\ later_same St s' a (FApply.probe a) (eq pr)
           /\ later_same St s' a (FApply.call_kind a) (eq ck));
  (* [with_call_kind]: the call kind is the one given, and the seven
     other getters of [same_parts] answer as before. Of the other parts
     it says nothing. *)
  (* ASSUMED. Read: terms/apply_expr.ml, [with_call_kind]. *)
  ak_with_call_kind :
    forall (a : APt) (ck : CK),
      if_returns_ok St (a, ck)
        (SimplifyPort.decl.Apply_expr.with_call_kind a ck)
        (fun s a' s' => same_parts St s a s' a' (eq ck));
  (* [with_inlined_attribute] changes none of these parts: from a call
     of call kind [ck], the seven getters of [same_parts] answer as
     before and the call kind is [ck]. *)
  (* ASSUMED. Read: terms/apply_expr.ml, [with_inlined_attribute]. *)
  ak_with_inlined :
    forall (a : APt) (i : SimplifyPort.decl.Inlined_attribute.t),
      if_returns_ok St (a, i)
        (SimplifyPort.decl.Apply_expr.with_inlined_attribute a i)
        (fun s a' s' =>
           forall ck : CK,
             later_same St s a (FApply.call_kind a) (eq ck) ->
             same_parts St s a s' a' (eq ck));
  (* The two indirect call kinds: [indirect_function_call_unknown_arity]
     is the function call of unknown arity, and
     [indirect_function_call_known_arity] of no code ids answers, where
     it returns, the function call of known arity with no code ids. *)
  (* ASSUMED. Read: terms/call_kind.ml. *)
  ak_unknown_arity :
    SimplifyPort.decl.Call_kind.indirect_function_call_unknown_arity
    = SimplifyPort.decl.Call_kind.Function
        SimplifyPort.decl.Call_kind.Function_call.Indirect_unknown_arity;
  ak_known_arity :
    if_returns_ok St
      (@SimplifyPort.decl.Or_unknown.Unknown
         SimplifyPort.decl.Code_id.Set_.t)
      (SimplifyPort.decl.Call_kind.indirect_function_call_known_arity
         SimplifyPort.decl.Or_unknown.Unknown)
      (fun _ ck _ =>
         ck = SimplifyPort.decl.Call_kind.Function
                (SimplifyPort.decl.Call_kind.Function_call.Indirect_known_arity
                   SimplifyPort.decl.Or_unknown.Unknown));
  (* [simplify_simple] at the normal mode: the canonical element. Where
     it returns, at the normal mode, of an accumulator that reads as
     [tenv] and a simple that reads as one that [tenv] has at the normal
     mode: the simple answered reads, at the state after, as a canonical
     element of it in terms. *)
  (* ASSUMED. The conclusion of the landed simplify_simple_correct
     (SimplifySimpleSpec.v), read at the state after. *)
  ak_simplify_simple :
    forall (dacc : DA.t) (smp : Smp)
      (mode : SimplifyPort.decl.Name_mode.t),
      if_returns_ok St (dacc, smp, mode)
        (SimplifyPort.decl.Simplify_simple.simplify_simple dacc smp mode)
        (fun s answer s' =>
           forall (tenv : TEm) (arg_m : FlambdaModel.simple),
             mode = SimplifyPort.decl.Name_mode.normal ->
             accumulator_reads (Rs s) dacc tenv ->
             simple_reads (Rs s) smp arg_m ->
             FlambdaTypingEnv.Typing_env.mem_simple
               (Some FlambdaBindingTime.Name_mode.normal) tenv arg_m
             = true ->
             exists c_m : FlambdaModel.simple,
               simple_reads (Rs s') (snd answer) c_m
               /\ FlambdaTypingEnvRefinementSpec.canonical_in_terms tenv
                    arg_m c_m);
  (* [simplify_simples]: the canonical elements. Where it returns, of
     an accumulator that reads as [tenv] and simples that read as ones
     that [tenv] has at the normal mode: the simples answered read, at
     the state after, one for one as canonical elements of them in
     terms. *)
  (* ASSUMED. The conclusion of the landed simplify_simples_correct
     (SimplifySimpleSpec.v), read at the state after. *)
  ak_simplify_simples :
    forall (dacc : DA.t) (args : list Smp),
      if_returns_ok St (dacc, args)
        (SimplifyPort.decl.Simplify_simple.simplify_simples dacc args)
        (fun s r s' =>
           forall (tenv : TEm) (args_m : list FlambdaModel.simple),
             accumulator_reads (Rs s) dacc tenv ->
             Forall2 (simple_reads (Rs s)) args args_m ->
             Forall
               (fun arg_m =>
                  FlambdaTypingEnv.Typing_env.mem_simple
                    (Some FlambdaBindingTime.Name_mode.normal) tenv arg_m
                  = true)
               args_m ->
             exists cs_m : list FlambdaModel.simple,
               Forall2 (simple_reads (Rs s'))
                 (SimplifyPort.decl.Simplify_simple.simples r) cs_m
               /\ Forall2
                    (FlambdaTypingEnvRefinementSpec.canonical_in_terms tenv)
                    args_m cs_m);
  (* [DA.denv]: its typing environment is that of the accumulator:
     where the accumulator reads as [tenv], the downwards environment
     answered reads as [tenv] at the state after ([denv_reads]). *)
  (* ASSUMED. Read: simplify/env/downwards_acc.ml, [denv] and
     [typing_env]. *)
  ak_denv :
    forall dacc : DA.t,
      if_returns_ok St dacc (SimplifyPort.decl.Downwards_acc.denv dacc)
        (fun s denv s' =>
           forall tenv : TEm,
             accumulator_reads (Rs s) dacc tenv ->
             denv_reads (Rs s') denv tenv);
  (* The unknown types of an arity read as types of the model of its
     kinds: where the arity reads by its kinds as [a_m]
     ([arity_reads_kinds]), at every mode and machine width, at the state
     after. *)
  (* ASSUMED. Read: types/flambda2_types.ml, [unknown_types_from_arity]
     (the unknown type of each component's subkind, with its
     nullability). *)
  ak_unknown_types :
    forall (mode : option SimplifyPort.decl.Alloc_mode.For_types.t)
      (w : SimplifyPort.decl.Target_system.Machine_width.t) (a : CArity),
      if_returns_ok St (mode, w, a)
        (SimplifyPort.decl.Flambda2_types.unknown_types_from_arity mode w a)
        (fun s tys s' =>
           forall a_m : FlambdaModel.arity,
             arity_reads_kinds St Xs s a a_m ->
             exists ts : list FlambdaTypeGrammar.flambda_type,
               types_read (Rs s') tys (FlambdaModel.unarize a_m) ts);
  (* The unknown types of the arity of an exception continuation read as
     types of the model of a value and of the kinds of its extra
     arguments: where the extra arguments read as [extra_m], at no mode
     and every machine width, at the state after. *)
  (* ASSUMED. Read: terms/exn_continuation.ml, [arity]. *)
  ak_exn_arity :
    forall e : EC,
      if_returns_ok St e (SimplifyPort.decl.Exn_continuation.arity e)
        (fun s a s1 =>
           forall extra_m : list (FlambdaModel.simple
                                  * FlambdaKindModel.flambda_kind),
             later_ok St s e (SimplifyPort.decl.Exn_continuation.extra_args e)
               (fun _ xs s' =>
                  Forall2
                    (fun x x_m =>
                       simple_reads (Rs s') (fst x) (fst x_m)
                       /\ kind_only_reads (Xs s') (snd x) (snd x_m))
                    xs extra_m) ->
             forall w : SimplifyPort.decl.Target_system.Machine_width.t,
               later_ok St s1
                 (@None SimplifyPort.decl.Alloc_mode.For_types.t, w, a)
                 (SimplifyPort.decl.Flambda2_types.unknown_types_from_arity
                    None w a)
                 (fun _ tys s2 =>
                    exists ts : list FlambdaTypeGrammar.flambda_type,
                      types_read (Rs s2) tys
                        (FlambdaKindModel.Value :: map snd extra_m) ts));
  (* [DA.record_continuation_use] of a use that is not inlinable: the
     uses of the other continuations and the environment are as they
     were; every arity recorded in the accumulator given, read at each
     later state, is recorded in the one answered (one direction only);
     and the use of [k] at [denv], which reads as [tenv], of types
     [tys] read as [tgs] of [kinds], where the arity recorded for [k]
     reads as metadata of those kinds ([handler_takes]) and the uses
     of [k] before read as [u], at variables of those kinds all
     different that [tenv] does not know,
     reads as the use of the model's rule of a call at types [ts] fit
     for the kinds, none obviously bottom, that hold of every value of
     the type given and of the subkind of the handler ([meet_kept]),
     put in front of the uses before. *)
  (* ASSUMED. Read: simplify/env/downwards_acc.ml and
     continuation_uses_env.ml, [record_continuation_use] (the type
     recorded is the meet of each type given with the unknown type of
     the subkind recorded for the handler). *)
  ak_record_use :
    forall (dacc : DA.t) (k : Kc) (denv : DEt) (tys : list Tt),
      if_returns_ok St
        (dacc, k, SimplifyPort.decl.Continuation_use_kind.Non_inlinable true,
         denv, tys)
        (SimplifyPort.decl.Downwards_acc.record_continuation_use dacc k
           (SimplifyPort.decl.Continuation_use_kind.Non_inlinable true) denv
           tys)
        (fun s r s' =>
           (forall k' : Kc, k' <> k -> uses_carried Rs Xs s dacc s' (fst r) k')
           /\ (forall tenv : TEm,
                 accumulator_reads (Rs s) dacc tenv ->
                 accumulator_reads (Rs s') (fst r) tenv)
           /\ (forall (s'' : ocaml_state) (k' : Kc)
                 (md : FlambdaModel.handler_metadata),
                 ok St s'' -> SimplifyStatesSpec.stays St s' s'' ->
                 arity_recorded_as (Xs s'') dacc k' md ->
                 arity_recorded_as (Xs s'') (fst r) k' md)
           /\ (forall (tenv : TEm) (md : FlambdaModel.handler_metadata)
                 (kinds : list FlambdaKindModel.flambda_kind)
                 (u : uses_type)
                 (params : list (FlambdaModel.variable
                                 * FlambdaKindModel.flambda_kind))
                 (tgs : list FlambdaTypeGrammar.flambda_type),
                 denv_reads (Rs s) denv tenv ->
                 types_read (Rs s) tys kinds tgs ->
                 handler_takes (Xs s) dacc k md kinds ->
                 uses_read_wide (Rs s) (Xs s) dacc k u ->
                 map snd params = kinds ->
                 FlambdaMapSpec.distinct (map fst params) = true ->
                 (forall x : FlambdaModel.variable,
                    In x (map fst params) ->
                    FlambdaTypingEnv.Typing_env.mem None tenv
                      (FlambdaTypeGrammar.Name_var x)
                    = false) ->
                 exists ts : list FlambdaTypeGrammar.flambda_type,
                   types_fit ts kinds
                   /\ Forall
                        (fun t : FlambdaTypeGrammar.flambda_type =>
                           FlambdaTypeGrammar.is_obviously_bottom t = false)
                        ts
                   /\ meet_kept tgs (FlambdaModel.hm_params_subkinds md) ts
                   /\ uses_read_wide (Rs s') (Xs s') (fst r) k
                        ((typed_params_env tenv params ts,
                          map FlambdaModel.Var (map fst params))
                         :: u)));
  (* [DA.map_flow_acc] changes no use: every use of every continuation
     read in the accumulator given is read so in the one answered
     ([uses_carried]). *)
  (* ASSUMED. Read: simplify/env/downwards_acc.ml, [map_flow_acc] (the
     field of the flow only). *)
  ak_map_flow_acc :
    forall (dacc : DA.t)
      (f : SimplifyPort.decl.Flow.Acc.t -> M SimplifyPort.decl.Flow.Acc.t),
      if_returns_ok St dacc
        (SimplifyPort.decl.Downwards_acc.map_flow_acc dacc f)
        (fun s d' s' => forall k : Kc, uses_carried Rs Xs s dacc s' d' k);
  (* [SE.simplified_apply]: a call and nothing around it, whose call is
     the call given. *)
  (* ASSUMED. Read: simplify/simplified_expr.ml, [simplified_apply]. *)
  ak_simplified_apply :
    forall (ra : option CArity) (a : APt)
      (uid : option SimplifyPort.decl.Apply_cont_rewrite_id.t)
      (eid : SimplifyPort.decl.Apply_cont_rewrite_id.t) (cold : bool),
      if_returns_ok St (ra, a, uid, eid, cold)
        (SimplifyPort.decl.Simplified_expr.simplified_apply ra a uid eid cold)
        (fun _ se s' =>
           exists sa : SimplifyPort.decl.Simplified_expr.simplified_apply_,
             fst (fst (se_parts (Xs s') se))
             = (SimplifyPort.decl.Simplified_expr.Simplified_terminator,
                SimplifyPort.decl.Simplified_expr.Simplified_apply sa)
             /\ SimplifyPort.decl.Simplified_expr.apply sa = a);
  (* LAWS OF THE READINGS ALONG THE STATES, of what is held: from a
     state with [ok] that holds it, to every state that it stays to, the
     uses of an accumulator are carried ([uses_carried]), the
     environment that it reads as is read, the arities that it records
     are recorded, the environment of a downwards environment is read,
     and a continuation reads the same. *)
  (* ASSUMED. The readings of the accumulator, of its uses and of a
     continuation are through the texts and the tables of the state
     (SimplifyStatesSpec.v, the head). *)
  ak_uses_follow :
    forall (s s' : ocaml_state) (dacc : DA.t) (k : Kc),
      ok St s -> held St s dacc -> SimplifyStatesSpec.stays St s s' ->
      uses_carried Rs Xs s dacc s' dacc k;
  ak_acc_env_follows :
    forall (s s' : ocaml_state) (dacc : DA.t) (tenv : TEm),
      ok St s -> held St s dacc -> SimplifyStatesSpec.stays St s s' ->
      accumulator_reads (Rs s) dacc tenv ->
      accumulator_reads (Rs s') dacc tenv;
  ak_arity_follows :
    forall (s s' : ocaml_state) (dacc : DA.t) (k : Kc)
      (md : FlambdaModel.handler_metadata),
      ok St s -> held St s dacc -> SimplifyStatesSpec.stays St s s' ->
      arity_recorded_as (Xs s) dacc k md ->
      arity_recorded_as (Xs s') dacc k md;
  ak_denv_env_follows :
    forall (s s' : ocaml_state) (denv : DEt) (tenv : TEm),
      ok St s -> held St s denv -> SimplifyStatesSpec.stays St s s' ->
      denv_reads (Rs s) denv tenv ->
      denv_reads (Rs s') denv tenv;
  ak_cont_follows :
    forall (s s' : ocaml_state) (k : Kc),
      ok St s -> held St s k -> SimplifyStatesSpec.stays St s s' ->
      cont_of (Xs s') k = cont_of (Xs s) k;
  (* No two continuations read as one (the landed [cont_of_injective] of
     [cmaps], SimplifyExprContractsSpec.v, at each state). *)
  ak_cont_injective :
    forall (s : ocaml_state) (k k' : Kc),
      cont_of (Xs s) k = cont_of (Xs s) k' -> k = k'
}.

(* ======================================================================== *)
(* 2. The statement                                                         *)
(* ======================================================================== *)

(* THE WAY DOWN OF AN [Apply] AT THE CLASS: the premise [down_case] of
   the induction at [is_apply], from the claims ([apply_kept_claims]),
   [readings_follow], [good_declares_typed_fresh], the premise on the
   run [call_results_typed] (ASSUMED) and [typed_call_use_statement];
   at every [reads] and [asks] that give, at an [Apply], the clauses
   [reads_apply] and [asks_apply], and data [Wks] that [apply_kept_data]
   gives; with the uses read widely and [kept] every two
   accumulators. *)
Definition apply_down_general_statement : Prop :=
  forall (starts : run_start -> Prop) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Ss : ocaml_state -> switch_readings) (Wks : ocaml_state -> in_work)
    (Us : ocaml_state -> up_readings)
    (Ws : ocaml_state -> rewrite_readings)
    (Is : ocaml_state -> inline_readings) (good : good_type)
    (covered : FlambdaModel.expr -> Prop)
    (kept : ocaml_state -> DA.t -> ocaml_state -> DA.t -> Prop)
    (reads :
       ocaml_state -> SimplifyPort.decl.Flambda.Expr.t ->
       FlambdaModel.expr -> Prop)
    (asks :
       ocaml_state -> DA.t -> TEm -> (Kc -> FlambdaModel.handler_metadata) ->
       SimplifyPort.decl.Flambda.Expr.t -> FlambdaModel.expr -> Prop)
    (answers_of : answers_of_type)
    (answers_ok :
       FlambdaModel.expr -> FlambdaModelExitsSpec.answers -> Prop)
    (asks_up :
       ocaml_state -> SimplifyPort.decl.Upwards_acc.t -> TEm ->
       SimplifyPort.decl.Simplified_expr.t -> FlambdaModel.expr -> Prop)
    (acc_ok : ocaml_state -> SimplifyPort.decl.Upwards_acc.t -> Prop),
    apply_kept_claims (record_states starts) Rs Xs ->
    readings_follow (record_states starts) Rs ->
    good_declares_typed_fresh good ->
    call_results_typed (record_states starts) Rs Xs ->
    typed_call_use_statement ->
    (forall s dacc s' dacc', kept s dacc s' dacc') ->
    (forall s expr ap_m,
       reads s expr (FlambdaModel.Apply ap_m) ->
       reads_apply (record_states starts) Rs Xs s expr ap_m) ->
    (forall s dacc tenv metadata_of expr ap_m,
       asks s dacc tenv metadata_of expr (FlambdaModel.Apply ap_m) ->
       asks_apply (record_states starts) Xs s dacc tenv metadata_of expr
         ap_m) ->
    (forall s tenv ap_m se,
       apply_kept_data (record_states starts) Rs Xs good s tenv ap_m se ->
       apply_data (Wks s) tenv ap_m se) ->
    down_case (record_states starts) Rs Xs Ss Wks Us Ws Is good covered
      (fun s => uses_read_wide (Rs s) (Xs s)) kept reads asks answers_of
      answers_ok asks_up acc_ok is_apply.

(* THE WAY DOWN OF AN [Apply] AT THE CALLS OF [Q]: the statement above
   with its premises on the reading, the asking and the data only at the
   calls of [Q]; the case at the [Apply]s whose call is of [Q]. *)
Definition apply_down_at_statement : Prop :=
  forall (Q : FlambdaModel.apply_expr -> Prop)
    (starts : run_start -> Prop) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Ss : ocaml_state -> switch_readings) (Wks : ocaml_state -> in_work)
    (Us : ocaml_state -> up_readings)
    (Ws : ocaml_state -> rewrite_readings)
    (Is : ocaml_state -> inline_readings) (good : good_type)
    (covered : FlambdaModel.expr -> Prop)
    (kept : ocaml_state -> DA.t -> ocaml_state -> DA.t -> Prop)
    (reads :
       ocaml_state -> SimplifyPort.decl.Flambda.Expr.t ->
       FlambdaModel.expr -> Prop)
    (asks :
       ocaml_state -> DA.t -> TEm -> (Kc -> FlambdaModel.handler_metadata) ->
       SimplifyPort.decl.Flambda.Expr.t -> FlambdaModel.expr -> Prop)
    (answers_of : answers_of_type)
    (answers_ok :
       FlambdaModel.expr -> FlambdaModelExitsSpec.answers -> Prop)
    (asks_up :
       ocaml_state -> SimplifyPort.decl.Upwards_acc.t -> TEm ->
       SimplifyPort.decl.Simplified_expr.t -> FlambdaModel.expr -> Prop)
    (acc_ok : ocaml_state -> SimplifyPort.decl.Upwards_acc.t -> Prop),
    apply_kept_claims (record_states starts) Rs Xs ->
    readings_follow (record_states starts) Rs ->
    good_declares_typed_fresh good ->
    call_results_typed (record_states starts) Rs Xs ->
    typed_call_use_statement ->
    (forall s dacc s' dacc', kept s dacc s' dacc') ->
    (forall s expr ap_m,
       Q ap_m ->
       reads s expr (FlambdaModel.Apply ap_m) ->
       reads_apply (record_states starts) Rs Xs s expr ap_m) ->
    (forall s dacc tenv metadata_of expr ap_m,
       Q ap_m ->
       asks s dacc tenv metadata_of expr (FlambdaModel.Apply ap_m) ->
       asks_apply (record_states starts) Xs s dacc tenv metadata_of expr
         ap_m) ->
    (forall s tenv ap_m se,
       Q ap_m ->
       apply_kept_data (record_states starts) Rs Xs good s tenv ap_m se ->
       apply_data (Wks s) tenv ap_m se) ->
    down_case (record_states starts) Rs Xs Ss Wks Us Ws Is good covered
      (fun s => uses_read_wide (Rs s) (Xs s)) kept reads asks answers_of
      answers_ok asks_up acc_ok
      (fun e_m => exists ap_m, e_m = FlambdaModel.Apply ap_m /\ Q ap_m).

(* THE WAY DOWN OF AN [Apply] AT THE CLASS, AT THE ONE CHOICE: the
   premise [correct_down_case .. is_apply] of SimplifyExprCorrectSpec.v,
   from the claims ([apply_kept_claims]), [readings_follow],
   [good_declares_typed_fresh] and the premise on the run
   [call_results_typed] (ASSUMED). The four other premises of the
   statement above are the choice's: [the_kept] is every two
   accumulators, and the arms of an [Apply] of [reads_clause],
   [asks_clause] and [the_work] are the clauses of
   SimplifyApplyClausesSpec.v; and [typed_call_use_statement] is proved
   (FlambdaModelCallUseTypedProofs.call_use_typed). Every reading is a
   family of the state, and the statement holds at every one; in
   particular at every [Ps], [PRp] and [PRt] (of the uses of a
   continuation whose rewrite adds extra arguments, of a primitive and
   of a term). *)
Definition simplify_apply_down_correct_statement : Prop :=
  forall (starts : run_start -> Prop) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Ss : ocaml_state -> switch_readings)
    (Gs : ocaml_state -> SimplifyLetStaticCaseSpec.static_readings)
    (Us : ocaml_state -> up_readings)
    (Ws : ocaml_state -> rewrite_readings)
    (Is : ocaml_state -> inline_readings)
    (Iu : ocaml_state ->
          SimplifyExprInlineUseReadingsSpec.inline_use_readings)
    (Ps : ocaml_state ->
          SimplifyExprExtraUseReadingsSpec.extra_use_readings)
    (PRp : ocaml_state -> SimplifyPort.decl.Flambda_primitive.t ->
           FlambdaModel.named -> Prop)
    (PRt : ocaml_state -> SimplifyPort.decl.Flambda.Named.t ->
           FlambdaModel.named -> Prop)
    (good : good_type),
    apply_kept_claims (record_states starts) Rs Xs ->
    readings_follow (record_states starts) Rs ->
    good_declares_typed_fresh good ->
    call_results_typed (record_states starts) Rs Xs ->
    SimplifyExprCorrectSpec.correct_down_case starts Rs Xs Ss Gs Us Ws Is Iu
      Ps PRp PRt good is_apply.
