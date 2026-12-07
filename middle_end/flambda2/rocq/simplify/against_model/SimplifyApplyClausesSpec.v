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

(* This file defines the clauses of an [Apply] in the choice of clauses at
   which SimplifyExprCorrectSpec.v states the induction over a term
   (SimplifyExprInductionSpec.v). It states no claim. README.md explains
   the terms reading and Rocq text of Simplify. In [later_ok] and
   [later_same], only returns from [ok] states that hold the specified
   inputs are checked.

   1. [reads_apply]: the call of an [Apply] has the model's call [ap_m] as
      a reading ([call_reads]). Only two call kinds have a reading
      ([call_kind_reads]): indirect calls of unknown arity, and indirect
      calls of known arity with no code ids.
   2. [asks_apply]: what an [Apply] asks of its run on the way down, the
      downwards traversal ([kept_class]). For indirect calls with a callee
      type, [kept_class] tests the meets for the path to
      [simplify_function_call_where_callee's_type_unavailable] in
      Simplify_apply_expr.v.
   3. [apply_kept_data]: the simplified expression is a call and nothing
      around it, whose call does as [ap_m] does, with the same two
      continuations.
   4. [uses_read_wide]: as [uses_read], but a use may also have as a
      reading the use that the model's rule of a call makes
      ([use_reads_declared]).
   5. [asks_up_apply]: what an [Apply] asks on the way up, the upwards
      traversal that rebuilds the term. *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2 Require FlambdaTermLanguage FlambdaKind FlambdaContainerTypesSpec.
From OxCamlFlambda2Types Require FlambdaTypeGrammar FlambdaTypingEnv
  FlambdaBindingTime.
From Simplify Require Import Port_monad Kit_laws.
Require Simplify.Simplify_apply_expr.
From Simplify.decl Require Continuation Downwards_acc Downwards_env
  Flambda Apply_expr Exn_continuation Call_kind Or_unknown Simplified_expr
  Simple Flambda_arity Flambda_kind Flambda2_types One_continuation_use.
From Simplify.decl Require Upwards_acc Removed_operations
  Apply_cont_rewrite_id.
From OxCamlFlambda2Types Require FlambdaTypeWellFormedSpec.
From SimplifyAgainstModel Require FlambdaModelCallsSpec
  SimplifyExprUpReadingsSpec SimplifyExprRewriteUnchangedSpec
  SimplifySwitchUpSpec SimplifyTypingEnvContractsSpec.
From SimplifyAgainstModel Require Export SimplifyExprInductionSpec.
Import ListNotations.

Local Abbreviation APt := Simplify.decl.Apply_expr.t.
Local Abbreviation Kc := Simplify.decl.Continuation.t.
Module FApply := Simplify.decl.Flambda.Apply.
Local Abbreviation KS := Simplify.decl.Flambda_kind.With_subkind.t.
Local Abbreviation CArity := Simplify.decl.Flambda_arity.t_Complex.
Local Abbreviation TEm := FlambdaTypingEnv.Typing_env.t.

(* ======================================================================== *)
(* 1. The reading of a call                                                 *)
(* ======================================================================== *)

(* A component [ks] of an arity has a reading of the kind [k] by
   [subkind_of], whatever its subkind. *)
Definition kind_only_reads (X : expr_readings) (ks : KS)
    (k : FlambdaKind.flambda_kind) : Prop :=
  exists ps : FlambdaKind.param_subkind, subkind_of X ks = Some (k, ps).

(* An arity [a] has [a_m] as a reading parameter by parameter, by the kinds
   of its components only, wherever [unarize_per_parameter] returns from a
   state of [St] after [s] that holds [a] ([later_ok]). *)
(* CR-someday mshinwell: [arity_reads_kinds] leaves out a call if
   [unarize_per_parameter] returns a component for which [subkind_of] gives no
   reading at the return state, as intended for subkinds absent from the model
   (the CR at [arity_reads], SimplifyExprReadingsSpec.v). *)
Definition arity_reads_kinds (St : states)
    (Xs : ocaml_state -> expr_readings) (s : ocaml_state) (a : CArity)
    (a_m : FlambdaArity.arity) : Prop :=
  later_ok St s a (Simplify.decl.Flambda_arity.unarize_per_parameter a)
    (fun _ kss s' =>
       Forall2 (Forall2 (kind_only_reads (Xs s'))) kss
         (FlambdaArity.unarize_per_parameter a_m)).

(* The call kinds that have a reading: a function call of unknown arity,
   or of known arity with no code ids. *)
Definition call_kind_reads (ck : Simplify.decl.Call_kind.t)
    (c_m : FlambdaApplyExpr.call_kind) : Prop :=
  match ck with
  | Simplify.decl.Call_kind.Function
      Simplify.decl.Call_kind.Function_call.Indirect_unknown_arity =>
    c_m = FlambdaApplyExpr.Indirect_unknown_arity
  | Simplify.decl.Call_kind.Function
      (Simplify.decl.Call_kind.Function_call.Indirect_known_arity
         Simplify.decl.Or_unknown.Unknown) =>
    c_m = FlambdaApplyExpr.Indirect_known_arity None
  (* CR-someday mshinwell: Direct calls, calls of known arity with code
     ids, method calls, C calls and effects have no reading. The model has
     no term for the last three, and no reading of a code id is given
     yet. *)
  | _ => False
  end.

(* An optional callee [c] has [c_m] as a reading. *)
Definition callee_reads (R : readings)
    (c : option Simplify.decl.Simple.t)
    (c_m : option FlambdaIdentifiers.simple) : Prop :=
  match c, c_m with
  | Some c', Some c_m' => simple_reads R c' c_m'
  | None, None => True
  | _, _ => False
  end.

(* The call [ap] has [ap_m] as a reading at [s]: wherever each getter of
   [FApply] that it names returns from a state after [s] that holds [ap],
   its answer has the part of [ap_m] as a reading at the state after it. *)
Definition call_reads (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings) (s : ocaml_state) (ap : APt)
    (ap_m : FlambdaApplyExpr.apply_expr) : Prop :=
  later_ok St s ap (FApply.callee ap)
    (fun _ c s' => callee_reads (Rs s') c (FlambdaApplyExpr.ap_callee ap_m))
  /\ later_ok St s ap (FApply.args ap)
       (fun _ args s' =>
          Forall2 (simple_reads (Rs s')) args (FlambdaApplyExpr.ap_args ap_m))
  /\ later_ok St s ap (FApply.continuation ap)
       (fun _ rc s' =>
          exists k : Kc,
            (* CR-someday mshinwell: This reading leaves out a call whose
               result continuation is [Never_returns]: a call of the model
               always has a return continuation. *)
            rc = Simplify.decl.Apply_expr.Result_continuation.Return k
            /\ cont_of (Xs s') k = FlambdaApplyExpr.ap_continuation ap_m)
  /\ later_ok St s ap (FApply.exn_continuation ap)
       (fun _ e s' =>
          later_ok St s' e (Simplify.decl.Exn_continuation.exn_handler e)
            (fun _ h s'' =>
               cont_of (Xs s'') h = FlambdaApplyExpr.ap_exn_continuation ap_m)
          /\ later_ok St s' e
               (Simplify.decl.Exn_continuation.extra_args e)
               (fun _ xs s'' =>
                  Forall2
                    (fun a a_m =>
                       simple_reads (Rs s'') (fst a) (fst a_m)
                       /\ kind_only_reads (Xs s'') (snd a) (snd a_m))
                    xs (FlambdaApplyExpr.ap_exn_extra_args ap_m)))
  /\ later_ok St s ap (FApply.args_arity ap)
       (fun _ a s' =>
          arity_reads_kinds St Xs s' a (FlambdaApplyExpr.ap_args_arity ap_m))
  /\ later_ok St s ap (FApply.return_arity ap)
       (fun _ a s' =>
          arity_reads_kinds St Xs s' a (FlambdaApplyExpr.ap_return_arity ap_m))
  /\ later_ok St s ap (FApply.call_kind ap)
       (fun _ ck _ => call_kind_reads ck (FlambdaApplyExpr.ap_call_kind ap_m)).

(* The reading clause of an [Apply]: if [Expr.descr] returns, its answer is
   an [Apply] whose call has [ap_m] as a reading at the state after it. *)
Definition reads_apply (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings) (s : ocaml_state)
    (expr : Simplify.decl.Flambda.Expr.t)
    (ap_m : FlambdaApplyExpr.apply_expr) : Prop :=
  later_ok St s expr (Simplify.decl.Flambda.Expr.descr expr)
    (fun _ d s1 =>
       exists ap : APt,
         d = Simplify.decl.Flambda.Apply ap
         /\ call_reads St Rs Xs s1 ap ap_m).

(* ======================================================================== *)
(* 2. What an [Apply] asks of its run                                       *)
(* ======================================================================== *)

(* The callee's type gives nothing: wherever [simplify_apply_shared] returns
   from a state after [s], it answers [Ok], and with a callee type the meets
   [meet_single_closures_entry] and, for a call of unknown arity,
   [meet_code_ids] answer [Need_meet] at the same state if they return. *)
Definition callee_type_gives_nothing (St : states) (s : ocaml_state)
    (dacc : DA.t) (ap : APt) (ap_m : FlambdaApplyExpr.apply_expr) : Prop :=
  later_ok St s (dacc, ap)
    (Simplify.Simplify_apply_expr.simplify_apply_shared dacc ap)
    (fun _ r s2 =>
       match r with
       | Simplify.Simplify_apply_expr.Invalid _ => False
       | Simplify.Simplify_apply_expr.Ok (T5 _ None _ _ _) => True
       | Simplify.Simplify_apply_expr.Ok (T5 dacc' (Some cty) _ _ _) =>
         later_ok St s2 dacc' (Simplify.decl.Downwards_acc.denv dacc')
           (fun _ denv s3 =>
              later_ok St s3 denv
                (Simplify.decl.Downwards_env.typing_env denv)
                (fun _ te s4 =>
                   later_same St s4 (te, cty)
                     (Simplify.decl.Flambda2_types
                        .meet_single_closures_entry te cty)
                     (fun r =>
                        r = Simplify.decl.Flambda2_types.Need_meet)
                   /\ (FlambdaApplyExpr.ap_call_kind ap_m
                       = FlambdaApplyExpr.Indirect_unknown_arity ->
                       later_same St s4 (te, cty)
                         (Simplify.decl.Flambda2_types.meet_code_ids te
                            cty)
                         (fun r =>
                            r = Simplify.decl.Flambda2_types.Need_meet))))
       end).

(* The handler of [k] takes what the call gives: the arity recorded for
   [k] in [dacc] has the kinds and subkinds of the handler's parameters
   ([arity_recorded_as]), and those kinds are [kinds]. *)
Definition handler_takes (X : expr_readings) (dacc : DA.t) (k : Kc)
    (metadata : FlambdaTermLanguage.handler_metadata)
    (kinds : list FlambdaKind.flambda_kind) : Prop :=
  arity_recorded_as X dacc k metadata
  /\ FlambdaTermLanguage.hm_params_kinds metadata = kinds.

(* The calls that [asks_apply] admits, for the call [ap] with the reading
   [ap_m], at the state [s] after [Expr.descr]. *)
Definition kept_class (St : states) (Xs : ocaml_state -> expr_readings)
    (s : ocaml_state) (dacc : DA.t) (tenv : TEm)
    (metadata_of : Kc -> FlambdaTermLanguage.handler_metadata) (ap : APt)
    (ap_m : FlambdaApplyExpr.apply_expr) : Prop :=
  (FlambdaApplyExpr.ap_call_kind ap_m = FlambdaApplyExpr.Indirect_unknown_arity
   \/ FlambdaApplyExpr.ap_call_kind ap_m = FlambdaApplyExpr.Indirect_known_arity None)
  /\ Forall
       (fun s_m =>
          FlambdaTypingEnv.Typing_env.mem_simple
            (Some FlambdaBindingTime.Name_mode.normal) tenv s_m
          = true)
       (FlambdaApplyExpr.callee_simples ap_m ++ FlambdaApplyExpr.ap_args ap_m)
  (* CR-someday mshinwell: This clause leaves out the other paths of
     Simplify on a call: a call that is inlined, made direct or specialised,
     a call of a known closure or of a callee known to be invalid, and a
     call with a mismatch of kinds. *)
  /\ callee_type_gives_nothing St s dacc ap ap_m
  /\ later_ok St s ap (FApply.continuation ap)
       (fun _ rc s' =>
          forall k : Kc,
            rc = Simplify.decl.Apply_expr.Result_continuation.Return k ->
            handler_takes (Xs s') dacc k (metadata_of k)
              (FlambdaArity.unarize (FlambdaApplyExpr.ap_return_arity ap_m)))
  /\ later_ok St s ap (FApply.exn_continuation ap)
       (fun _ e s' =>
          later_ok St s' e (Simplify.decl.Exn_continuation.exn_handler e)
            (fun _ h s'' =>
               handler_takes (Xs s'') dacc h (metadata_of h)
                 (FlambdaKind.Value
                  :: map snd (FlambdaApplyExpr.ap_exn_extra_args ap_m)))).

(* The clause of what an [Apply] asks on the way down: [kept_class] of the
   call that [Expr.descr] returns, at the state after it. *)
Definition asks_apply (St : states) (Xs : ocaml_state -> expr_readings)
    (s : ocaml_state) (dacc : DA.t) (tenv : TEm)
    (metadata_of : Kc -> FlambdaTermLanguage.handler_metadata)
    (expr : Simplify.decl.Flambda.Expr.t)
    (ap_m : FlambdaApplyExpr.apply_expr) : Prop :=
  later_ok St s expr (Simplify.decl.Flambda.Expr.descr expr)
    (fun _ d s1 =>
       forall ap : APt,
         d = Simplify.decl.Flambda.Apply ap ->
         kept_class St Xs s1 dacc tenv metadata_of ap ap_m).

(* ======================================================================== *)
(* 3. The data of an [Apply]                                                *)
(* ======================================================================== *)

(* The data of the call [ap_m] under [tenv] at [s]: the simplified
   expression is a call and nothing around it, with the same two
   continuations, whose call has a reading that takes the same step as
   [ap_m] from every [good] start under [tenv] ([starts]) where [ap_m] has a
   step ([FlambdaModelCallsSpec.call_as]). *)
Definition apply_kept_data (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings) (good : good_type)
    (s : ocaml_state) (tenv : TEm) (ap_m : FlambdaApplyExpr.apply_expr)
    (se : Simplify.decl.Simplified_expr.t) : Prop :=
  exists (sa : Simplify.decl.Simplified_expr.simplified_apply_)
    (ap'_m : FlambdaApplyExpr.apply_expr),
    fst (fst (se_parts (Xs s) se))
    = (Simplify.decl.Simplified_expr.Simplified_terminator,
       Simplify.decl.Simplified_expr.Simplified_apply sa)
    /\ call_reads St Rs Xs s (Simplify.decl.Simplified_expr.apply sa)
         ap'_m
    /\ FlambdaModelCallsSpec.call_as good tenv ap_m ap'_m
    /\ FlambdaApplyExpr.ap_continuation ap'_m = FlambdaApplyExpr.ap_continuation ap_m
    /\ FlambdaApplyExpr.ap_exn_continuation ap'_m
       = FlambdaApplyExpr.ap_exn_continuation ap_m.

(* ======================================================================== *)
(* 4. The uses                                                              *)
(* ======================================================================== *)

(* Types of the model that may stand for parameters of the kinds [kinds]:
   each has its kind, is not an alias, names nothing and is well formed. *)
Definition types_fit (ts : list FlambdaTypeGrammar.flambda_type)
    (kinds : list FlambdaKind.flambda_kind) : Prop :=
  Forall2
    (fun t k =>
       FlambdaTypeGrammar.kind t = k
       /\ FlambdaTypeGrammar.get_alias_opt t = None
       /\ SimplifyTypingEnvContractsSpec.names_nothing t
       /\ FlambdaTypeWellFormedSpec.type_well_formed t = true)
    ts kinds.

(* The typing environment of the use of a call: [tenv] with the parameters
   defined at their kinds, then each that [combine] pairs with a type of
   [ts] given that type. *)
Definition typed_params_env (tenv : TEm)
    (params : list (FlambdaIdentifiers.variable * FlambdaKind.flambda_kind))
    (ts : list FlambdaTypeGrammar.flambda_type) : TEm :=
  fold_left
    (fun te pt =>
       FlambdaTypingEnv.Typing_env.replace_equation te
         (FlambdaTypeGrammar.Name_var (fst (fst pt))) (snd pt))
    (combine params ts)
    (FlambdaTypingEnv.Typing_env.add_definitions_of_params tenv params).

(* A use [u] has [use_m] as a reading in the form that the model's rule of
   a call gives. For a reading [tenv] of the use's typing environment and
   distinct variables that [tenv] does not bind, [use_m] pairs
   [typed_params_env] at readings of the use's argument types that satisfy
   [types_fit] with those variables as the arguments. *)
Definition use_reads_declared (R : readings) (X : expr_readings)
    (u : Simplify.decl.One_continuation_use.t)
    (use_m : TEm * list FlambdaIdentifiers.simple) : Prop :=
  exists (tenv : TEm)
    (params : list (FlambdaIdentifiers.variable * FlambdaKind.flambda_kind))
    (ts : list FlambdaTypeGrammar.flambda_type),
    let t := ocu_text X u in
    env_reads R
      (denv_typing_env X (Simplify.env.One_continuation_use.env t)) tenv
    /\ Forall2 (type_reads R)
         (Simplify.env.One_continuation_use.arg_types t) ts
    /\ types_fit ts (map snd params)
    /\ FlambdaContainerTypesSpec.distinct (map fst params) = true
    /\ (forall x : FlambdaIdentifiers.variable,
          In x (map fst params) ->
          FlambdaTypingEnv.Typing_env.mem None tenv
            (FlambdaTypeGrammar.Name_var x)
          = false)
    /\ use_m
       = (typed_params_env tenv params ts,
          map FlambdaIdentifiers.Var (map fst params)).

(* A use has [use_m] as a reading by [use_reads] or [use_reads_declared]. *)
Definition use_reads_wide (R : readings) (X : expr_readings)
    (u : Simplify.decl.One_continuation_use.t)
    (use_m : TEm * list FlambdaIdentifiers.simple) : Prop :=
  use_reads R X u use_m \/ use_reads_declared R X u use_m.

(* The uses recorded for [k] have the readings [uses] by [use_reads_wide],
   in the order of [uses_read]. *)
Definition uses_read_wide (R : readings) (X : expr_readings) (dacc : DA.t)
    (k : Kc) (uses : list (TEm * list FlambdaIdentifiers.simple)) : Prop :=
  match cmap_find X _
          (Simplify.env.Continuation_uses_env.continuation_uses
             (cue_of X dacc)) k with
  | None => uses = []
  | Some cu =>
    Forall2 (use_reads_wide R X)
      (Simplify.env.Continuation_uses.uses (cu_text X cu)) uses
  end.

(* ======================================================================== *)
(* 5. What an [Apply] asks on the way up                                    *)
(* ======================================================================== *)

(* The continuation [k] has no shortcut, is not inlinable or is a return or
   exception continuation, and has no rewrite or one that uses every
   original parameter and no extra parameter. *)
Definition return_stays (X : expr_readings)
    (W : rewrite_readings) (uacc : Simplify.decl.Upwards_acc.t)
    (k : Kc) : Prop :=
  SimplifyExprUpReadingsSpec.stays X uacc k
  \/ SimplifyExprRewriteUnchangedSpec.stays_unchanged X W uacc k.

(* [se] is a call with use id [id], and [uacc] rebuilds terms. Some
   continuation representing the model return continuation satisfies
   [return_stays] and is unspecialised at [id]. Some continuation
   representing the model exception continuation satisfies [stays]. *)
Definition asks_up_apply (Xs : ocaml_state -> expr_readings)
    (Us : ocaml_state -> up_readings)
    (Ws : ocaml_state -> rewrite_readings) (s : ocaml_state)
    (uacc : Simplify.decl.Upwards_acc.t)
    (se : Simplify.decl.Simplified_expr.t)
    (ap_m : FlambdaApplyExpr.apply_expr) : Prop :=
  exists (sa : Simplify.decl.Simplified_expr.simplified_apply_)
    (removed : Simplify.decl.Removed_operations.t) (is_cold : bool)
    (id : Simplify.decl.Apply_cont_rewrite_id.t),
    se_parts (Xs s) se
    = (Simplify.decl.Simplified_expr.Simplified_terminator,
       Simplify.decl.Simplified_expr.Simplified_apply sa, removed,
       is_cold)
    /\ Simplify.decl.Simplified_expr.use_id sa = Some id
    (* CR-someday mshinwell: These premises exclude return-continuation
       shortcuts, specialisation at [id], and rewrites that change which
       parameters are used. They exclude exception-continuation shortcuts
       and rewrites. *)
    /\ (exists k : Kc,
          cont_of (Xs s) k = FlambdaApplyExpr.ap_continuation ap_m
          /\ return_stays (Xs s) (Ws s) uacc k
          /\ SimplifyExprUpReadingsSpec.specialised_to (Xs s) (Us s) uacc k id
             = None)
    /\ (exists h : Kc,
          cont_of (Xs s) h = FlambdaApplyExpr.ap_exn_continuation ap_m
          /\ SimplifyExprUpReadingsSpec.stays (Xs s) uacc h)
    /\ SimplifySwitchUpSpec.rebuilds_terms (Xs s) uacc.
