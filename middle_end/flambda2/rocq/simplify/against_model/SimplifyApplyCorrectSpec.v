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

(* This file states the way down of an [Apply] for one class of calls: the
   premise [down_case] of the induction over a term at [is_apply]. The proofs
   are in SimplifyApplyCorrectProofs.v. README.md explains the terms reading,
   contract, the way down, the induction over a term and the choice.

   - [apply_down_at_statement]: the case at the calls that satisfy a predicate
     [Q], where the clauses of SimplifyApplyClausesSpec.v hold.
   - [apply_down_general_statement]: the same at every call.
   - [simplify_apply_down_correct_statement]: the premise [correct_down_case] of
     SimplifyExprCorrectSpec.v at [is_apply], at the choice.

   The calls are indirect, of unknown arity or of known arity with unknown code
   ids, with a [Return k] continuation ([call_reads]). In [kept_class]
   (SimplifyApplyClausesSpec.v), the callee and arguments satisfy [mem_simple]
   at the normal name mode, [callee_type_gives_nothing] holds, and the arities
   recorded for the two handlers have the kinds of the return and exception
   arguments. Simplify keeps such a call
   ([simplify_function_call_where_callee's_type_unavailable]).

   The statements assume the contracts [apply_kept_claims], whose fields are
   unproved claims, and [readings_follow]; the hypothesis
   [good_declares_typed_fresh] on [good]; and the premise on the run
   [call_results_typed]. The first two also assume [typed_call_use_statement],
   which is proved. The readings ([Rs], [Xs] and the others) are functions of
   the state and remain parameters. *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2 Require FlambdaTermLanguage FlambdaKind FlambdaContainerTypesSpec
  FlambdaExitWorldSpec FlambdaRunUnderSpec FlambdaPrimitiveSpec
  FlambdaSemanticsSpec FlambdaSubkindSpec FlambdaValueSpec.
From OxCamlFlambda2Types Require FlambdaTypeGrammar FlambdaTypingEnv
  FlambdaBindingTime FlambdaMeetSpec FlambdaTypingEnvRefinementSpec
  FlambdaTypeMeaningSpec.
From Simplify Require Import Port_monad Kit_laws.
Require Simplify.Simplify_apply_expr Simplify.Simplify_expr.
From Simplify.decl Require Continuation Downwards_acc Downwards_env
  Flambda Apply_expr Exn_continuation Call_kind Or_unknown Simplified_expr
  Simple Flambda_arity Flambda_kind Flambda2_types Simplify_apply_expr
  Simplify_simple Name_mode Continuation_use_kind Flow Alloc_mode
  Target_system Apply_cont_rewrite_id Inlined_attribute Inlining_state
  Debuginfo Probe Inlining_history Simplify_common Code_id.
From SimplifyAgainstModel Require FlambdaModelCallsSpec.
From SimplifyAgainstModel Require Export SimplifyApplyClausesSpec.
From SimplifyAgainstModel Require SimplifyExprCorrectSpec.
Import ListNotations.

Local Abbreviation APt := Simplify.decl.Apply_expr.t.
Local Abbreviation Kc := Simplify.decl.Continuation.t.
Module FApply := Simplify.decl.Flambda.Apply.
Local Abbreviation TEm := FlambdaTypingEnv.Typing_env.t.
Local Abbreviation Tt := Simplify.decl.Flambda2_types.t.
Local Abbreviation DEt := Simplify.decl.Downwards_env.t.
Local Abbreviation Smp := Simplify.decl.Simple.t.
Local Abbreviation RC := Simplify.decl.Apply_expr.Result_continuation.t.
Local Abbreviation EC := Simplify.decl.Exn_continuation.t.
Local Abbreviation CArity := Simplify.decl.Flambda_arity.t_Complex.
Local Abbreviation CK := Simplify.decl.Call_kind.t.

(* ======================================================================== *)
(* 1. The premises                                                          *)
(* ======================================================================== *)

(* [good] is kept by the definition of [params] at the types [ts]: from a start
   under [tenv], it holds in [typed_params_env] ([tenv] with [params] defined
   and given the types [ts]) of the valuation that binds [params], as the
   machine binds parameters, to values in range of their kinds that satisfy
   [ts]. The typed form of [FlambdaModelCallsSpec.good_declares]. *)
Definition good_declares_typed (good : good_type) (tenv : TEm)
    (params : list (FlambdaIdentifiers.variable * FlambdaKind.flambda_kind))
    (ts : list FlambdaTypeGrammar.flambda_type) : Prop :=
  forall statics vars valuation valuation' vs,
    FlambdaModelExitsSpec.starts good tenv statics vars valuation ->
    map FlambdaValueSpec.kind_of_value vs = map snd params ->
    Forall2
      (fun v t => FlambdaTypeMeaningSpec.type_satisfied statics valuation v t)
      vs ts ->
    forallb FlambdaPrimitiveLawsSpec.value_in_range vs = true ->
    FlambdaSemanticsStateSpec.bind_params (map fst params) vs valuation
    = Some valuation' ->
    good (typed_params_env tenv params ts) statics valuation'.

(* [good_declares_typed] at every [tenv] with [typing_env_fits], distinct
   parameters that [tenv] does not bind, and types that satisfy [types_fit]. *)
Definition good_declares_typed_fresh (good : good_type) : Prop :=
  forall (tenv : TEm)
    (params : list (FlambdaIdentifiers.variable * FlambdaKind.flambda_kind))
    (ts : list FlambdaTypeGrammar.flambda_type),
    FlambdaMeetSpec.typing_env_fits tenv ->
    FlambdaContainerTypesSpec.distinct (map fst params) = true ->
    (forall x : FlambdaIdentifiers.variable,
       In x (map fst params) ->
       FlambdaTypingEnv.Typing_env.mem None tenv
         (FlambdaTypeGrammar.Name_var x)
       = false) ->
    types_fit ts (map snd params) ->
    good_declares_typed good tenv params ts.

(* The downwards environment [denv] has [tenv] as a reading: if
   [Downwards_env.typing_env] of it returns, its answer has [tenv] as a reading
   (as [accumulator_reads] says of an accumulator). *)
Definition denv_reads (R : readings) (denv : DEt) (tenv : TEm) : Prop :=
  if_returns (Simplify.decl.Downwards_env.typing_env denv)
    (fun te => env_reads R te tenv).

(* Each of seven getters transfers a fixed answer from [a0] to [a] under
   [later_same]: in later states with [ok] that hold the call, a return gives
   that answer without changing the state. For the call kind of [a], the same
   condition requires the answer to satisfy [P]. *)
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

(* Every reading [u] of the uses of [k] in [d] at [s] ([uses_read_wide]) is a
   reading of the uses of [k] in [d'] at [s']. *)
Definition uses_carried (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings) (s : ocaml_state) (d : DA.t)
    (s' : ocaml_state) (d' : DA.t) (k : Kc) : Prop :=
  forall u : uses_type,
    uses_read_wide (Rs s) (Xs s) d k u -> uses_read_wide (Rs s') (Xs s') d' k u.

(* The types [tys] have the types [ts] of the model as readings, one for one,
   and [ts] have the kinds [kinds]. *)
Definition types_read (R : readings) (tys : list Tt)
    (kinds : list FlambdaKind.flambda_kind)
    (ts : list FlambdaTypeGrammar.flambda_type) : Prop :=
  Forall2 (type_reads R) tys ts /\ map FlambdaTypeGrammar.kind ts = kinds.

(* Each type of [ts] is satisfied by every value that satisfies the matching
   type of [tgs] and has the matching subkind of [sks] (their meet). *)
Definition meet_kept (tgs : list FlambdaTypeGrammar.flambda_type)
    (sks : list FlambdaKind.param_subkind)
    (ts : list FlambdaTypeGrammar.flambda_type) : Prop :=
  Forall2
    (fun p t =>
       forall statics valuation v,
         FlambdaTypeMeaningSpec.type_satisfied statics valuation v (fst p) ->
         FlambdaSubkindSpec.value_at statics (snd p) v = true ->
         FlambdaTypeMeaningSpec.type_satisfied statics valuation v t)
    (combine tgs sks) ts.

(* The values of every exit of the call [ap] by [k] satisfy the types [ts], one
   for one, under the statics of the exit and the valuation of the start: from
   every start under [tenv] (for every [good']) whose static code is closed and
   that is in range. *)
Definition returns_satisfy (tenv : TEm) (ap : FlambdaApplyExpr.apply_expr)
    (k : FlambdaIdentifiers.continuation)
    (ts : list FlambdaTypeGrammar.flambda_type) : Prop :=
  forall good' vars statics hp rd w valuation,
    FlambdaModelExitsSpec.starts good' tenv statics vars valuation ->
    FlambdaRunUnderSpec.static_code_closed statics ->
    FlambdaModelExitsSpec.start_in_range (FlambdaTermLanguage.Apply ap) vars statics
      hp ->
    FlambdaExitWorldSpec.exits_world
      (FlambdaModelExitsSpec.alone (FlambdaTermLanguage.Apply ap) vars statics hp rd)
      w ->
    FlambdaExitWorldSpec.exit_cont w = k ->
    Forall2
      (fun v t =>
         FlambdaTypeMeaningSpec.type_satisfied
           (FlambdaExitWorldSpec.exit_statics w) valuation v t)
      (FlambdaExitWorldSpec.exit_values w) ts.

(* As [returns_satisfy], for the exits by [k] whose values the handler of
   metadata [md] accepts: values of the kinds and subkinds of its parameters. *)
Definition exits_satisfy (tenv : TEm) (ap : FlambdaApplyExpr.apply_expr)
    (k : FlambdaIdentifiers.continuation) (md : FlambdaTermLanguage.handler_metadata)
    (ts : list FlambdaTypeGrammar.flambda_type) : Prop :=
  forall good' vars statics hp rd w valuation,
    FlambdaModelExitsSpec.starts good' tenv statics vars valuation ->
    FlambdaRunUnderSpec.static_code_closed statics ->
    FlambdaModelExitsSpec.start_in_range (FlambdaTermLanguage.Apply ap) vars statics
      hp ->
    FlambdaExitWorldSpec.exits_world
      (FlambdaModelExitsSpec.alone (FlambdaTermLanguage.Apply ap) vars statics hp rd)
      w ->
    FlambdaExitWorldSpec.exit_cont w = k ->
    map FlambdaValueSpec.kind_of_value (FlambdaExitWorldSpec.exit_values w)
    = FlambdaTermLanguage.hm_params_kinds md ->
    FlambdaSubkindSpec.values_of_subkinds (FlambdaExitWorldSpec.exit_statics w)
      (FlambdaExitWorldSpec.exit_values w) (FlambdaTermLanguage.hm_params_subkinds md)
    = true ->
    Forall2
      (fun v t =>
         FlambdaTypeMeaningSpec.type_satisfied
           (FlambdaExitWorldSpec.exit_statics w) valuation v t)
      (FlambdaExitWorldSpec.exit_values w) ts.

(* Two calls of the model that differ at most in the callee and the
   arguments. *)
Definition same_but_simples (a_m ap : FlambdaApplyExpr.apply_expr) : Prop :=
  FlambdaApplyExpr.ap_call_kind a_m = FlambdaApplyExpr.ap_call_kind ap
  /\ FlambdaApplyExpr.ap_continuation a_m = FlambdaApplyExpr.ap_continuation ap
  /\ FlambdaApplyExpr.ap_exn_continuation a_m
     = FlambdaApplyExpr.ap_exn_continuation ap
  /\ FlambdaApplyExpr.ap_exn_extra_args a_m = FlambdaApplyExpr.ap_exn_extra_args ap
  /\ FlambdaApplyExpr.ap_args_arity a_m = FlambdaApplyExpr.ap_args_arity ap
  /\ FlambdaApplyExpr.ap_return_arity a_m = FlambdaApplyExpr.ap_return_arity ap.

(* The premise on the run: [returns_satisfy] holds of every reading of the types
   that [T.unknown_types_from_arity] gives, at every machine width: of the
   return arity of the call at every mode, for the exits by the return
   continuation, and of the arity of its exception continuation at no mode, for
   the exits by the exception continuation. It is asked of every call [a] with a
   reading [a_m] ([call_reads]), every call of the model that differs from [a_m]
   at most in its callee and arguments ([same_but_simples]), and every [tenv].
   No rule of the model gives it: it is the open point "subkinds at a
   return". *)
Definition call_results_typed (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings) : Prop :=
  forall (s : ocaml_state) (a : APt) (a_m ap : FlambdaApplyExpr.apply_expr)
    (tenv : TEm),
    call_reads St Rs Xs s a a_m -> same_but_simples a_m ap ->
    (forall ra : CArity,
       later_same St s a (FApply.return_arity a) (eq ra) ->
       forall mode w,
         later_ok St s (mode, w, ra)
           (Simplify.decl.Flambda2_types.unknown_types_from_arity mode w
              ra)
           (fun _ tys s2 =>
              forall ts,
                Forall2 (type_reads (Rs s2)) tys ts ->
                returns_satisfy tenv ap (FlambdaApplyExpr.ap_continuation ap) ts))
    /\ (forall ec : EC,
          later_same St s a (FApply.exn_continuation a) (eq ec) ->
          later_ok St s ec (Simplify.decl.Exn_continuation.arity ec)
            (fun _ ea s1 =>
               forall w,
                 later_ok St s1
                   (@None Simplify.decl.Alloc_mode.For_types.t, w, ea)
                   (Simplify.decl.Flambda2_types.unknown_types_from_arity
                      None w ea)
                   (fun _ tys s2 =>
                      forall ts,
                        Forall2 (type_reads (Rs s2)) tys ts ->
                        returns_satisfy tenv ap
                          (FlambdaApplyExpr.ap_exn_continuation ap) ts))).

(* The model's rule of the use of a call, at types; it is proved as
   [call_use_typed] (FlambdaModelCallUseTypedProofs.v). Take [tenv] with
   [typing_env_fits], distinct parameters of the kinds of the handler [md] that
   [tenv] does not bind, and types [ts] that satisfy [types_fit], none obviously
   bottom. If [good_declares_typed] holds and the exits by [k] satisfy
   [exits_satisfy], then the exits of [ap] by [k] are shown by the one use at
   [typed_params_env] with the parameters as arguments ([exits_shown_all]), and
   that use knows what [tenv] knows ([uses_know]). *)
Definition typed_call_use_statement : Prop :=
  forall (good : good_type) (tenv : TEm) (ap : FlambdaApplyExpr.apply_expr)
    (k : FlambdaIdentifiers.continuation) (md : FlambdaTermLanguage.handler_metadata)
    (params : list (FlambdaIdentifiers.variable * FlambdaKind.flambda_kind))
    (ts : list FlambdaTypeGrammar.flambda_type),
    FlambdaMeetSpec.typing_env_fits tenv ->
    FlambdaContainerTypesSpec.distinct (map fst params) = true ->
    (forall x : FlambdaIdentifiers.variable,
       In x (map fst params) ->
       FlambdaTypingEnv.Typing_env.mem None tenv
         (FlambdaTypeGrammar.Name_var x)
       = false) ->
    map snd params = FlambdaTermLanguage.hm_params_kinds md ->
    types_fit ts (map snd params) ->
    Forall
      (fun t : FlambdaTypeGrammar.flambda_type =>
         FlambdaTypeGrammar.is_obviously_bottom t = false)
      ts ->
    good_declares_typed good tenv params ts ->
    exits_satisfy tenv ap k md ts ->
    FlambdaModelExitsSpec.exits_shown_all good tenv (FlambdaTermLanguage.Apply ap) k
      md
      [(typed_params_env tenv params ts,
        map FlambdaIdentifiers.Var (map fst params))]
    /\ uses_know tenv
         [(typed_params_env tenv params ts,
           map FlambdaIdentifiers.Var (map fst params))].

(* The contracts that the statements assume. *)
Record apply_kept_claims (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings) : Prop := {
  (* The declared [simplify_apply] (decl/Simplify_apply_expr.v) runs as its text
     in Simplify_apply_expr.v ([runs_as_text]), which follows
     simplify/simplify_apply_expr.ml lines 1508 to 1539. *)
  ak_text_simplify_apply :
    forall (se : Simplify.decl.Simplify_common.expr_simplifier
                   Simplify.decl.Flambda.Expr.t)
      (re : Simplify.decl.Simplify_common.rebuild
              Simplify.decl.Simplified_expr.t)
      (dacc : DA.t) (ap : APt)
      (dtu : Simplify.decl.Simplify_common.down_to_up
               Simplify.decl.Simplified_expr.t),
      runs_as_text
        (Simplify.decl.Simplify_apply_expr.simplify_apply se re dacc ap
           dtu)
        (fun x => x)
        (Simplify.Simplify_apply_expr.simplify_apply se re dacc ap dtu);
  (* Each of eight getters (the callee, the arguments, the two continuations,
     the two arities, the probe and the call kind) answers, of a call that
     [Apply.create] returns, the argument given for it. Evidence:
     terms/apply_expr.ml, [create] and the getters. *)
  ak_create :
    forall (c : option Smp) (rc : RC) (ec : EC) (args : list Smp)
      (aa ra : CArity) (ck : CK)
      (rm : Simplify.decl.Alloc_mode.For_applications.t)
      (dbg : Simplify.decl.Debuginfo.t)
      (inl : Simplify.decl.Inlined_attribute.t)
      (ist : Simplify.decl.Inlining_state.t)
      (pr : Simplify.decl.Probe.t)
      (pos : Simplify.decl.Flambda.Apply.Position.t)
      (rh : Simplify.decl.Inlining_history.Relative.t),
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
  (* [with_call_kind] gives the call kind given and keeps the seven properties
     of [same_parts]. Evidence: terms/apply_expr.ml, [with_call_kind]. *)
  ak_with_call_kind :
    forall (a : APt) (ck : CK),
      if_returns_ok St (a, ck)
        (Simplify.decl.Apply_expr.with_call_kind a ck)
        (fun s a' s' => same_parts St s a s' a' (eq ck));
  (* If the call kind of the old call has a fixed answer by [later_same],
     [with_inlined_attribute] keeps it and the seven properties of [same_parts].
     Evidence: terms/apply_expr.ml, [with_inlined_attribute]. *)
  ak_with_inlined :
    forall (a : APt) (i : Simplify.decl.Inlined_attribute.t),
      if_returns_ok St (a, i)
        (Simplify.decl.Apply_expr.with_inlined_attribute a i)
        (fun s a' s' =>
           forall ck : CK,
             later_same St s a (FApply.call_kind a) (eq ck) ->
             same_parts St s a s' a' (eq ck));
  (* The two indirect call kinds: [indirect_function_call_unknown_arity] is the
     function call of unknown arity, and [indirect_function_call_known_arity] of
     [Unknown] code ids answers, if it returns, the function call of known arity
     with [Unknown] code ids. Evidence: terms/call_kind.ml. *)
  ak_unknown_arity :
    Simplify.decl.Call_kind.indirect_function_call_unknown_arity
    = Simplify.decl.Call_kind.Function
        Simplify.decl.Call_kind.Function_call.Indirect_unknown_arity;
  ak_known_arity :
    if_returns_ok St
      (@Simplify.decl.Or_unknown.Unknown
         Simplify.decl.Code_id.Set_.t)
      (Simplify.decl.Call_kind.indirect_function_call_known_arity
         Simplify.decl.Or_unknown.Unknown)
      (fun _ ck _ =>
         ck = Simplify.decl.Call_kind.Function
                (Simplify.decl.Call_kind.Function_call.Indirect_known_arity
                   Simplify.decl.Or_unknown.Unknown));
  (* [simplify_simple] at the normal name mode, for [tenv] with
     [accumulator_reads] of the accumulator and a simple with a reading [arg_m]
     that satisfies [mem_simple] in [tenv] at the normal mode: if it returns,
     the simple answered has, at the state after, a reading that is a canonical
     element of [arg_m] ([canonical_in_terms]). This is the canonical-element
     part of the conclusion of [simplify_simple_correct_statement]
     (SimplifySimpleSpec.v), at the state after. *)
  ak_simplify_simple :
    forall (dacc : DA.t) (smp : Smp)
      (mode : Simplify.decl.Name_mode.t),
      if_returns_ok St (dacc, smp, mode)
        (Simplify.decl.Simplify_simple.simplify_simple dacc smp mode)
        (fun s answer s' =>
           forall (tenv : TEm) (arg_m : FlambdaIdentifiers.simple),
             mode = Simplify.decl.Name_mode.normal ->
             accumulator_reads (Rs s) dacc tenv ->
             simple_reads (Rs s) smp arg_m ->
             FlambdaTypingEnv.Typing_env.mem_simple
               (Some FlambdaBindingTime.Name_mode.normal) tenv arg_m
             = true ->
             exists c_m : FlambdaIdentifiers.simple,
               simple_reads (Rs s') (snd answer) c_m
               /\ FlambdaTypingEnvRefinementSpec.canonical_in_terms tenv
                    arg_m c_m);
  (* [simplify_simples]: the same for a list of simples, one for one. This is
     the canonical-element part of the conclusion of
     [simplify_simples_correct_statement] (SimplifySimpleSpec.v), at the state
     after. *)
  ak_simplify_simples :
    forall (dacc : DA.t) (args : list Smp),
      if_returns_ok St (dacc, args)
        (Simplify.decl.Simplify_simple.simplify_simples dacc args)
        (fun s r s' =>
           forall (tenv : TEm) (args_m : list FlambdaIdentifiers.simple),
             accumulator_reads (Rs s) dacc tenv ->
             Forall2 (simple_reads (Rs s)) args args_m ->
             Forall
               (fun arg_m =>
                  FlambdaTypingEnv.Typing_env.mem_simple
                    (Some FlambdaBindingTime.Name_mode.normal) tenv arg_m
                  = true)
               args_m ->
             exists cs_m : list FlambdaIdentifiers.simple,
               Forall2 (simple_reads (Rs s'))
                 (Simplify.decl.Simplify_simple.simples r) cs_m
               /\ Forall2
                    (FlambdaTypingEnvRefinementSpec.canonical_in_terms tenv)
                    args_m cs_m);
  (* [DA.denv] keeps the typing environment: for [tenv] with [accumulator_reads]
     of the accumulator, [denv_reads] holds of the downwards environment
     answered and [tenv] at the state after. Evidence:
     simplify/env/downwards_acc.ml, [denv] and [typing_env]. *)
  ak_denv :
    forall dacc : DA.t,
      if_returns_ok St dacc (Simplify.decl.Downwards_acc.denv dacc)
        (fun s denv s' =>
           forall tenv : TEm,
             accumulator_reads (Rs s) dacc tenv ->
             denv_reads (Rs s') denv tenv);
  (* At every mode and machine width, the types that
     [T.unknown_types_from_arity] gives of an arity [a] have, at the state
     after, readings that are types of the model of the kinds of [a_m], for
     every [a_m] that [a] has as a reading by [arity_reads_kinds]. Evidence:
     types/flambda2_types.ml, [unknown_types_from_arity] (the unknown type of
     each component's subkind, with its nullability). *)
  ak_unknown_types :
    forall (mode : option Simplify.decl.Alloc_mode.For_types.t)
      (w : Simplify.decl.Target_system.Machine_width.t) (a : CArity),
      if_returns_ok St (mode, w, a)
        (Simplify.decl.Flambda2_types.unknown_types_from_arity mode w a)
        (fun s tys s' =>
           forall a_m : FlambdaArity.arity,
             arity_reads_kinds St Xs s a a_m ->
             exists ts : list FlambdaTypeGrammar.flambda_type,
               types_read (Rs s') tys (FlambdaArity.unarize a_m) ts);
  (* Of the arity that [Exn_continuation.arity] gives of [e], the types that
     [T.unknown_types_from_arity] gives at no mode and every machine width have
     readings that are types of the model of the kinds of a value and of the
     extra arguments of [e], where those have the readings [extra_m]. Evidence:
     terms/exn_continuation.ml, [arity]. *)
  ak_exn_arity :
    forall e : EC,
      if_returns_ok St e (Simplify.decl.Exn_continuation.arity e)
        (fun s a s1 =>
           forall extra_m : list (FlambdaIdentifiers.simple
                                  * FlambdaKind.flambda_kind),
             later_ok St s e (Simplify.decl.Exn_continuation.extra_args e)
               (fun _ xs s' =>
                  Forall2
                    (fun x x_m =>
                       simple_reads (Rs s') (fst x) (fst x_m)
                       /\ kind_only_reads (Xs s') (snd x) (snd x_m))
                    xs extra_m) ->
             forall w : Simplify.decl.Target_system.Machine_width.t,
               later_ok St s1
                 (@None Simplify.decl.Alloc_mode.For_types.t, w, a)
                 (Simplify.decl.Flambda2_types.unknown_types_from_arity
                    None w a)
                 (fun _ tys s2 =>
                    exists ts : list FlambdaTypeGrammar.flambda_type,
                      types_read (Rs s2) tys
                        (FlambdaKind.Value :: map snd extra_m) ts));
  (* [DA.record_continuation_use] of an escaping non-inlinable use of [k], at
     [denv] with the argument types [tys]. The uses of every other continuation
     and the typing environment of the accumulator keep their readings, and
     every arity recorded in the accumulator given, at a later state with [ok],
     is recorded in the one answered. Last, take [denv_reads] of [tenv],
     readings [tgs] of [tys] of the kinds that the handler of [k] takes
     ([handler_takes]), readings [u] of the uses of [k], and distinct variables
     of those kinds that [tenv] does not bind: the uses of [k] answered have as
     a reading the use at [typed_params_env] of some types [ts], in front of
     [u], where [ts] satisfy [types_fit], none is obviously bottom, and
     [meet_kept] holds of [tgs], the subkinds of the handler and [ts]. Evidence:
     simplify/env/downwards_acc.ml and continuation_uses_env.ml,
     [record_continuation_use] (the type recorded is the meet of each type given
     with the unknown type of the subkind recorded for the handler). *)
  ak_record_use :
    forall (dacc : DA.t) (k : Kc) (denv : DEt) (tys : list Tt),
      if_returns_ok St
        (dacc, k, Simplify.decl.Continuation_use_kind.Non_inlinable true,
         denv, tys)
        (Simplify.decl.Downwards_acc.record_continuation_use dacc k
           (Simplify.decl.Continuation_use_kind.Non_inlinable true) denv
           tys)
        (fun s r s' =>
           (forall k' : Kc, k' <> k -> uses_carried Rs Xs s dacc s' (fst r) k')
           /\ (forall tenv : TEm,
                 accumulator_reads (Rs s) dacc tenv ->
                 accumulator_reads (Rs s') (fst r) tenv)
           /\ (forall (s'' : ocaml_state) (k' : Kc)
                 (md : FlambdaTermLanguage.handler_metadata),
                 ok St s'' -> SimplifyStatesSpec.stays St s' s'' ->
                 arity_recorded_as (Xs s'') dacc k' md ->
                 arity_recorded_as (Xs s'') (fst r) k' md)
           /\ (forall (tenv : TEm) (md : FlambdaTermLanguage.handler_metadata)
                 (kinds : list FlambdaKind.flambda_kind)
                 (u : uses_type)
                 (params : list (FlambdaIdentifiers.variable
                                 * FlambdaKind.flambda_kind))
                 (tgs : list FlambdaTypeGrammar.flambda_type),
                 denv_reads (Rs s) denv tenv ->
                 types_read (Rs s) tys kinds tgs ->
                 handler_takes (Xs s) dacc k md kinds ->
                 uses_read_wide (Rs s) (Xs s) dacc k u ->
                 map snd params = kinds ->
                 FlambdaContainerTypesSpec.distinct (map fst params) = true ->
                 (forall x : FlambdaIdentifiers.variable,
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
                   /\ meet_kept tgs (FlambdaTermLanguage.hm_params_subkinds md) ts
                   /\ uses_read_wide (Rs s') (Xs s') (fst r) k
                        ((typed_params_env tenv params ts,
                          map FlambdaIdentifiers.Var (map fst params))
                         :: u)));
  (* [DA.map_flow_acc] keeps the readings of the uses of every continuation
     ([uses_carried]). Evidence: simplify/env/downwards_acc.ml, [map_flow_acc],
     which changes only the field of the flow. *)
  ak_map_flow_acc :
    forall (dacc : DA.t)
      (f : Simplify.decl.Flow.Acc.t -> M Simplify.decl.Flow.Acc.t),
      if_returns_ok St dacc
        (Simplify.decl.Downwards_acc.map_flow_acc dacc f)
        (fun s d' s' => forall k : Kc, uses_carried Rs Xs s dacc s' d' k);
  (* [SE.simplified_apply] answers a call and nothing around it, whose call is
     the call given. Evidence: simplify/simplified_expr.ml,
     [simplified_apply]. *)
  ak_simplified_apply :
    forall (ra : option CArity) (a : APt)
      (uid : option Simplify.decl.Apply_cont_rewrite_id.t)
      (eid : Simplify.decl.Apply_cont_rewrite_id.t) (cold : bool),
      if_returns_ok St (ra, a, uid, eid, cold)
        (Simplify.decl.Simplified_expr.simplified_apply ra a uid eid cold)
        (fun _ se s' =>
           exists sa : Simplify.decl.Simplified_expr.simplified_apply_,
             fst (fst (se_parts (Xs s') se))
             = (Simplify.decl.Simplified_expr.Simplified_terminator,
                Simplify.decl.Simplified_expr.Simplified_apply sa)
             /\ Simplify.decl.Simplified_expr.apply sa = a);
  (* Laws of the readings along the states, from a state with [ok] that holds
     the value to every state after it: the uses of an accumulator, its typing
     environment and the arities that it records keep their readings, and so do
     the typing environment of a downwards environment and a continuation
     ([cont_of]). Evidence: the readings of the accumulator, of its uses and of
     a continuation go through the texts and the tables of the state (the head
     of SimplifyStatesSpec.v). *)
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
      (md : FlambdaTermLanguage.handler_metadata),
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
  (* No two continuations have the same reading at a state (as
     [cont_of_injective] of [cmaps], SimplifyExprContractsSpec.v). *)
  ak_cont_injective :
    forall (s : ocaml_state) (k k' : Kc),
      cont_of (Xs s) k = cont_of (Xs s) k' -> k = k'
}.

(* ======================================================================== *)
(* 2. The statement                                                         *)
(* ======================================================================== *)

(* The way down of an [Apply] in the class: the premise [down_case] of the
   induction at [is_apply], with the uses read by [uses_read_wide]. It assumes
   [apply_kept_claims], [readings_follow], [good_declares_typed_fresh],
   [call_results_typed] and [typed_call_use_statement], and that [kept] holds of
   every two accumulators. It assumes that at an [Apply], [reads] implies
   [reads_apply], [asks] implies [asks_apply], and [apply_kept_data] implies
   [apply_data] of [Wks]. *)
Definition apply_down_general_statement : Prop :=
  forall (starts : run_start -> Prop) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Ss : ocaml_state -> switch_readings) (Wks : ocaml_state -> in_work)
    (Us : ocaml_state -> up_readings)
    (Ws : ocaml_state -> rewrite_readings)
    (Is : ocaml_state -> inline_readings) (good : good_type)
    (covered : FlambdaTermLanguage.expr -> Prop)
    (kept : ocaml_state -> DA.t -> ocaml_state -> DA.t -> Prop)
    (reads :
       ocaml_state -> Simplify.decl.Flambda.Expr.t ->
       FlambdaTermLanguage.expr -> Prop)
    (asks :
       ocaml_state -> DA.t -> TEm -> (Kc -> FlambdaTermLanguage.handler_metadata) ->
       Simplify.decl.Flambda.Expr.t -> FlambdaTermLanguage.expr -> Prop)
    (answers_of : answers_of_type)
    (answers_ok :
       FlambdaTermLanguage.expr -> FlambdaModelExitsSpec.answers -> Prop)
    (asks_up :
       ocaml_state -> Simplify.decl.Upwards_acc.t -> TEm ->
       Simplify.decl.Simplified_expr.t -> FlambdaTermLanguage.expr -> Prop)
    (acc_ok : ocaml_state -> Simplify.decl.Upwards_acc.t -> Prop),
    apply_kept_claims (record_states starts) Rs Xs ->
    readings_follow (record_states starts) Rs ->
    good_declares_typed_fresh good ->
    call_results_typed (record_states starts) Rs Xs ->
    typed_call_use_statement ->
    (forall s dacc s' dacc', kept s dacc s' dacc') ->
    (forall s expr ap_m,
       reads s expr (FlambdaTermLanguage.Apply ap_m) ->
       reads_apply (record_states starts) Rs Xs s expr ap_m) ->
    (forall s dacc tenv metadata_of expr ap_m,
       asks s dacc tenv metadata_of expr (FlambdaTermLanguage.Apply ap_m) ->
       asks_apply (record_states starts) Xs s dacc tenv metadata_of expr
         ap_m) ->
    (forall s tenv ap_m se,
       apply_kept_data (record_states starts) Rs Xs good s tenv ap_m se ->
       apply_data (Wks s) tenv ap_m se) ->
    down_case (record_states starts) Rs Xs Ss Wks Us Ws Is good covered
      (fun s => uses_read_wide (Rs s) (Xs s)) kept reads asks answers_of
      answers_ok asks_up acc_ok is_apply.

(* As [apply_down_general_statement], with the premises on [reads], [asks] and
   the data only at the calls that satisfy [Q], and the conclusion at the
   [Apply]s whose call satisfies [Q]. At the [Q] that holds of every call it
   gives [apply_down_general_statement]. *)
Definition apply_down_at_statement : Prop :=
  forall (Q : FlambdaApplyExpr.apply_expr -> Prop)
    (starts : run_start -> Prop) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Ss : ocaml_state -> switch_readings) (Wks : ocaml_state -> in_work)
    (Us : ocaml_state -> up_readings)
    (Ws : ocaml_state -> rewrite_readings)
    (Is : ocaml_state -> inline_readings) (good : good_type)
    (covered : FlambdaTermLanguage.expr -> Prop)
    (kept : ocaml_state -> DA.t -> ocaml_state -> DA.t -> Prop)
    (reads :
       ocaml_state -> Simplify.decl.Flambda.Expr.t ->
       FlambdaTermLanguage.expr -> Prop)
    (asks :
       ocaml_state -> DA.t -> TEm -> (Kc -> FlambdaTermLanguage.handler_metadata) ->
       Simplify.decl.Flambda.Expr.t -> FlambdaTermLanguage.expr -> Prop)
    (answers_of : answers_of_type)
    (answers_ok :
       FlambdaTermLanguage.expr -> FlambdaModelExitsSpec.answers -> Prop)
    (asks_up :
       ocaml_state -> Simplify.decl.Upwards_acc.t -> TEm ->
       Simplify.decl.Simplified_expr.t -> FlambdaTermLanguage.expr -> Prop)
    (acc_ok : ocaml_state -> Simplify.decl.Upwards_acc.t -> Prop),
    apply_kept_claims (record_states starts) Rs Xs ->
    readings_follow (record_states starts) Rs ->
    good_declares_typed_fresh good ->
    call_results_typed (record_states starts) Rs Xs ->
    typed_call_use_statement ->
    (forall s dacc s' dacc', kept s dacc s' dacc') ->
    (forall s expr ap_m,
       Q ap_m ->
       reads s expr (FlambdaTermLanguage.Apply ap_m) ->
       reads_apply (record_states starts) Rs Xs s expr ap_m) ->
    (forall s dacc tenv metadata_of expr ap_m,
       Q ap_m ->
       asks s dacc tenv metadata_of expr (FlambdaTermLanguage.Apply ap_m) ->
       asks_apply (record_states starts) Xs s dacc tenv metadata_of expr
         ap_m) ->
    (forall s tenv ap_m se,
       Q ap_m ->
       apply_kept_data (record_states starts) Rs Xs good s tenv ap_m se ->
       apply_data (Wks s) tenv ap_m se) ->
    down_case (record_states starts) Rs Xs Ss Wks Us Ws Is good covered
      (fun s => uses_read_wide (Rs s) (Xs s)) kept reads asks answers_of
      answers_ok asks_up acc_ok
      (fun e_m => exists ap_m, e_m = FlambdaTermLanguage.Apply ap_m /\ Q ap_m).

(* The way down of an [Apply] in the class, at the choice: the premise
   [correct_down_case] of SimplifyExprCorrectSpec.v at [is_apply]. It assumes
   [apply_kept_claims], [readings_follow], [good_declares_typed_fresh] and
   [call_results_typed]. The choice gives four premises of
   [apply_down_general_statement]: [the_kept] holds of every two accumulators,
   the arms at an [Apply] of [reads_clause], [asks_clause] and [the_work] are
   the clauses of SimplifyApplyClausesSpec.v. The model's theorem
   [call_use_typed] gives [typed_call_use_statement]. It holds at every reading,
   including [Ps], [PRp] and [PRt] (of the uses of a continuation whose rewrite
   adds extra arguments, of primitives and of terms). *)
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
    (PRp : ocaml_state -> Simplify.decl.Flambda_primitive.t ->
           FlambdaTermLanguage.named -> Prop)
    (PRt : ocaml_state -> Simplify.decl.Flambda.Named.t ->
           FlambdaTermLanguage.named -> Prop)
    (good : good_type),
    apply_kept_claims (record_states starts) Rs Xs ->
    readings_follow (record_states starts) Rs ->
    good_declares_typed_fresh good ->
    call_results_typed (record_states starts) Rs Xs ->
    SimplifyExprCorrectSpec.correct_down_case starts Rs Xs Ss Gs Us Ws Is Iu
      Ps PRp PRt good is_apply.
