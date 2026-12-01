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

   THE CLASS: an indirect call that Simplify keeps as it is, where the
   callee's type gives nothing ([asks_apply]). The text walked: of
   [simplify_expr] (Simplify_expr.v) at an [Apply]; the declared
   [simplify_apply], as its text (Simplify_apply_expr.v); in it
   [simplify_apply_shared], [simplify_function_call] and
   [simplify_function_call_where_callee's_type_unavailable], which
   records one use of the return continuation and one of the exception
   continuation and hands one simplified call to [down_to_up]. The
   functions [simplify_expr] at the smaller fuel and [rebuild_expr] are
   not run on this path: the hypothesis of the case ([down_below]: the
   way down at every smaller fuel and the way up at every fuel) is not
   used.

   THE PREMISES, beside the clauses:
   - [apply_kept_claims], each field ASSUMED: claims on declared
     functions, from the states of record that hold their inputs (the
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
   - [good] follows the definition of variables at types that an
     environment does not know ([good_declares_typed_fresh]);
   - THE PREMISE ON THE RUN, ASSUMED ([call_results_typed]): every value
     that the call passes to its return continuation has the type that
     [T.unknown_types_from_arity] gives of its return arity, and the
     value that it raises has the type given of the arity of its
     exception continuation (a value that is not null). It is the open
     point "subkinds at a return", put to the human; no rule of the
     model gives it;
   - THE RULE OF THE MODEL OF THE USE OF A CALL AT TYPES
     ([typed_call_use_statement], a premise of
     [apply_down_general_statement] only): a statement of the model
     alone, PROVED by the writer of the model's way up
     (FlambdaModelCallUseTypedProofs.call_use_typed, whose statement
     converts to this one), so it is no premise of
     [simplify_apply_down_correct_statement]. Its first form, without
     the premise that no type of [ts] is obviously bottom, was false (a
     bottom type makes an environment that does not fit). Where the
     values of the exits
     have the types, the exits are the use at the environment with the
     results defined at their kinds and then given those types, and
     that use knows what the environment knows (the typed form of
     FlambdaModelCallsSpec.results_start_declared_statement,
     apply_exits_shown_statement and declared_kept_statement);
   - [kept] holds of every two accumulators (the one choice's).
   THE TYPES OF A USE ARE THOSE THAT THE COMPILER RECORDS: the claims
   [ak_unknown_types] and [ak_exn_arity] say only that the types given
   read as types of the model of the kinds; [ak_record_use] says that
   the types recorded read as types fit for the kinds ([types_fit]),
   none obviously bottom, that hold of every value of the type given
   and of the subkind of
   the handler ([meet_kept]). In an earlier form these claims said that
   the types read as the unknown types of the kinds, which the
   tester's test (4) found false at every call (a nullable value is
   read as [unknown_with_subkind], the bucket of an exception is not
   null, a result may have a subkind).
   WHAT OF THE CLAIMS IS TRIED: on a made-up machine with a kept call,
   the like of [ak_record_use] holds in the parts that machine has (the
   uses of each other continuation, the environment and the bindings
   are as they were; the use goes in front of the uses of [k] before;
   its rewrite id is new), and the like of [ak_map_flow_acc] (no use
   changes). By the tester's test (4), against the compiler: of
   [ak_record_use], every field of the accumulator but the uses is the
   value given, the uses of every other continuation are as they were,
   the use of [k] is one new use in front, of the environment given.
   By the tester's test (4) on the standard library (3022 kept calls):
   the types given at the exception continuation read as types of the
   model at every call, those at the return continuation at 3019 calls.
   NOT COVERED: a kept call whose return arity has a component of an
   array subkind (3 calls, in arg.ml): no type of the model reads the
   type given, and the reading of subkinds reads none for an array, so
   the call reads as no call of the model ([arity_reads_kinds]) and is
   not in the class. By the tester's test (19), the part of
   [ak_record_use] on the types recorded: [types_fit] holds at every
   place asked, and [meet_kept] holds of every value of the tester's set
   asked (633902 on the standard library, 61689 on its own units),
   with the places where the type recorded is not the type given (69 and
   5) among them; a control that must fail fails. LIMITS: the values of
   that set (no mutable block, no closure of a known code); the
   tester's strict reading of subkinds, not the model's [subkind_of];
   one run. THAT NO TYPE RECORDED IS OBVIOUSLY BOTTOM is tested
   outside this tree: it holds at every kept call of the standard
   library at the tree's flags (3022 places of the return
   continuation, 3022 of the exception continuation) and of the
   tree's .fl tests (264 and 265); not run: -O3 on every file, the
   n-way join. TRIED BY NOBODY YET: the arities recorded, read at each
   later state.
   THE EXITS AND [uses_know] ARE NOT PREMISES: they
   are derived from it and from statements of the model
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

(* [good] FOLLOWS THE DEFINITION OF VARIABLES AT TYPES: it holds of
   the valuation that binds the parameters, as the machine binds them,
   to values of their kinds that have their types of [ts], in the
   environment of the use of a call ([typed_params_env]). The typed form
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

(* The downwards environment [denv] reads as [tenv]: on every run, its
   typing environment reads as [tenv] (as the landed [accumulator_reads]
   of an accumulator, SimplifyReadingsSpec.v). *)
Definition denv_reads (R : readings) (denv : DEt) (tenv : TEm) : Prop :=
  if_returns (SimplifyPort.decl.Downwards_env.typing_env denv)
    (fun te => env_reads R te tenv).

(* The getters of [a] answer, from the states of record after [s], what
   those of [a0] answer from the states after [s0], but the call kind,
   which [P] says. *)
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

(* A uses of [k] read at [s] as [u] are read at [s'] as [u'] in [d']. *)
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
   one for one: from every start, at every exit by [k]. *)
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
   [md] accepts. *)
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

(* THE PREMISE ON THE RUN, ASSUMED: of a call [a] that reads as a call
   of the model that differs from [ap] at most in the callee and the
   arguments, every value that [ap] passes to its return continuation
   has the type that [T.unknown_types_from_arity] gives of the return
   arity of [a], and every value that [ap] raises has the type given of
   the arity of the exception continuation of [a]. The open point
   "subkinds at a return", before the human: a call returns values of
   the subkinds of its result arity, and raises a value that is not
   null. *)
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
   types fit for them none of which is obviously bottom, where
   [good] follows their definition at the types and the values of the
   exits by [k] that the handler accepts have the types: the exits by
   [k] are the use at [typed_params_env] with the variables as the
   arguments, and that use knows what the environment knows. The form
   of FlambdaModelCallsSpec.results_start_declared_statement with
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
  (* The getters of what [Apply.create] answers answer its arguments. *)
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
  (* [with_call_kind] changes the call kind only. *)
  (* ASSUMED. Read: terms/apply_expr.ml, [with_call_kind]. *)
  ak_with_call_kind :
    forall (a : APt) (ck : CK),
      if_returns_ok St (a, ck)
        (SimplifyPort.decl.Apply_expr.with_call_kind a ck)
        (fun s a' s' => same_parts St s a s' a' (eq ck));
  (* [with_inlined_attribute] changes none of these parts. *)
  (* ASSUMED. Read: terms/apply_expr.ml, [with_inlined_attribute]. *)
  ak_with_inlined :
    forall (a : APt) (i : SimplifyPort.decl.Inlined_attribute.t),
      if_returns_ok St (a, i)
        (SimplifyPort.decl.Apply_expr.with_inlined_attribute a i)
        (fun s a' s' =>
           forall ck : CK,
             later_same St s a (FApply.call_kind a) (eq ck) ->
             same_parts St s a s' a' (eq ck));
  (* The two indirect call kinds. *)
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
  (* [simplify_simple] at the normal mode: the canonical element. *)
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
  (* [simplify_simples]: the canonical elements. *)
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
  (* [DA.denv]: its typing environment is that of the accumulator. *)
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
     kinds. *)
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
     arguments. *)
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
     were, and the arities recorded, read at each later state, are those
     of the accumulator given; and the use of [k] at [denv], of types
     [tys] read as [tgs] of [kinds], where the handler of [k] takes
     values of those kinds, reads as the use of the model's rule of a
     call at types [ts] fit for the kinds that hold of every value of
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
  (* [DA.map_flow_acc] changes no use. *)
  (* ASSUMED. Read: simplify/env/downwards_acc.ml, [map_flow_acc] (the
     field of the flow only). *)
  ak_map_flow_acc :
    forall (dacc : DA.t)
      (f : SimplifyPort.decl.Flow.Acc.t -> M SimplifyPort.decl.Flow.Acc.t),
      if_returns_ok St dacc
        (SimplifyPort.decl.Downwards_acc.map_flow_acc dacc f)
        (fun s d' s' => forall k : Kc, uses_carried Rs Xs s dacc s' d' k);
  (* [SE.simplified_apply]: a call and nothing around it. *)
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
  (* LAWS OF THE READINGS ALONG THE STATES, of what is held. *)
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
   the induction at [is_apply], at every [reads], [asks] and data of an
   [Apply] that are those of the clauses there, with the uses read
   widely and [kept] every two accumulators. *)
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

(* THE WAY DOWN OF AN [Apply] AT THE CLASS, AT THE ONE CHOICE: the
   premise [correct_down_case .. is_apply] of SimplifyExprCorrectSpec.v,
   from the claims. The four other premises of the statement above are
   the choice's: [the_kept] is every two accumulators, and the arms of
   an [Apply] of [reads_clause], [asks_clause] and [the_work] are the
   clauses of SimplifyApplyClausesSpec.v; and [typed_call_use_statement]
   is proved (FlambdaModelCallUseTypedProofs.call_use_typed). *)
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
    (good : good_type),
    apply_kept_claims (record_states starts) Rs Xs ->
    readings_follow (record_states starts) Rs ->
    good_declares_typed_fresh good ->
    call_results_typed (record_states starts) Rs Xs ->
    SimplifyExprCorrectSpec.correct_down_case starts Rs Xs Ss Gs Us Ws Is Iu
      good is_apply.
