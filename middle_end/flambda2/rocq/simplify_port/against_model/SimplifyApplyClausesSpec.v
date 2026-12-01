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

(* THE CLAUSES OF AN [Apply] IN THE ONE CHOICE OF THE INDUCTION OVER A
   TERM (SimplifyExprCorrectSpec.v): the reading of a call, what an
   [Apply] asks of its run on the way down, the data of an [Apply], the
   reading of the uses that a call records, and what an [Apply] asks
   of its run on the way up. Definitions only; no claim, no
   statement.

   1. THE READING OF A CALL ([call_reads]), in the form of a nest: the
      getters of [Apply] answer, from every state of record after the
      state of the reading that holds the call, parts that read there
      as the parts of the model's call: the callee and the arguments as
      simples; the result continuation is [Return k] and [k] reads as
      the model's return continuation (the model has no call that never
      returns); the handler of the exception continuation reads as the
      model's exception continuation, and its extra arguments as the
      model's, with their kinds; the two arities, parameter by
      parameter, by the kinds of their components, whatever their
      subkinds ([arity_reads_kinds]); the call kind is a function call
      of unknown arity, or of known arity with no code ids
      ([call_kind_reads]). A DIRECT CALL, A CALL OF KNOWN ARITY WITH
      CODE IDS, A METHOD CALL, A C CALL AND AN EFFECT READ AS NO CALL
      YET: the model has no term for the last three, and no reading of
      a code id is given yet.
   2. WHAT AN [Apply] ASKS ([asks_apply]): THE CLASS OF THE CALLS KEPT
      WHERE THE CALLEE'S TYPE GIVES NOTHING, of an indirect call that
      Simplify keeps as it is
      ([simplify_function_call_where_callee's_type_unavailable] of
      Simplify_apply_expr.v, reached from [simplify_function_call] where
      the meet of the callee's type with a single closures entry needs a
      meet, and, for a call of unknown arity, so does the meet of its
      code ids). At the state after [Expr.descr]: the call kind of the
      model's call is one of those two; the callee and the arguments may
      occur in terms; the text's [simplify_apply_shared] answers [Ok]
      (the kinds of the arguments are those of the arity), and of what
      it answers, the two meets above answer [Need_meet]; the handler
      of each of the two continuations that the getters answer has the
      kinds of what the call gives it, as the arity recorded for it
      reads (of their subkinds nothing is asked). SHUT OUT: every other
      call (inlined, made direct, specialised, of a known closure, of a
      callee known to be invalid, of a mismatch of kinds).
   3. THE DATA OF AN [Apply] ([apply_kept_data]): the simplified
      expression is a call and nothing around it, whose call reads at
      the state as a call that does as the model's call does
      ([FlambdaModelCallsSpec.call_as] at [good]), with the same two
      continuations.
   4. THE USES ([uses_read_wide]): the landed [uses_read], where a use
      reads by [use_reads] OR AS THE USE OF THE MODEL'S RULE OF A CALL
      ([use_reads_declared]): the typing environment recorded with it
      reads as [tenv]; its argument types read as types [ts] of the
      model, each of its kind, no alias, naming nothing, well formed
      ([types_fit]); and the model's use is [tenv] with some variables
      that it does not know, all different, defined at those kinds and
      each then given its type of [ts] ([typed_params_env]), and those
      variables as the arguments. THE TYPES ARE THOSE THAT THE COMPILER
      RECORDS (of a value that is not null, of a subkind), not the
      unknown types of the kinds. A relation: the variables are not
      read from the compiler. Every reading by [uses_read] is one by
      [uses_read_wide].
   5. WHAT AN [Apply] ASKS ON THE WAY UP ([asks_up_apply]): the
      simplified expression is a call and nothing around it, with a use
      [id] of its return continuation; at the accumulator, a
      continuation that reads as the model's return continuation stays
      (SimplifyExprUpReadingsSpec.stays: no shortcut, no rewrite, not
      inlinable) OR HAS A REWRITE THAT KEEPS EVERY PARAMETER AND ADDS
      NONE (SimplifyExprRewriteUnchangedSpec.stays_unchanged: every
      original parameter used, every extra parameter unused), and its
      use [id] is specialised to no continuation; a continuation that
      reads as the model's exception continuation stays; and the
      accumulator rebuilds terms (SimplifySwitchUpSpec.rebuilds_terms).
      So [rebuild_apply] keeps the call with its two continuations (a
      rewrite that keeps every parameter and adds none takes the branch
      of no rewrite in [rewrite_fixed_arity_continuation0]). SHUT OUT: a
      call whose return continuation has another rewrite (the
      wrapper that [rewrite_fixed_arity_continuation] makes), a
      shortcut (an alias) or a specialisation; a call whose exception
      continuation has a rewrite (the extra arguments of
      [update_exn_continuation_extra_args]) or a shortcut.

   This file follows no file of the compiler. *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2 Require FlambdaModel FlambdaKindModel FlambdaMapSpec.
From OxCamlFlambda2Types Require FlambdaTypeGrammar FlambdaTypingEnv
  FlambdaBindingTime.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Simplify_apply_expr.
From SimplifyPort.decl Require Continuation Downwards_acc Downwards_env
  Flambda Apply_expr Exn_continuation Call_kind Or_unknown Simplified_expr
  Simple Flambda_arity Flambda_kind Flambda2_types One_continuation_use.
From SimplifyPort.decl Require Upwards_acc Removed_operations
  Apply_cont_rewrite_id.
From OxCamlFlambda2Types Require FlambdaTypeWellFormedSpec.
From SimplifyPortAgainstModel Require FlambdaModelCallsSpec
  SimplifyExprUpReadingsSpec SimplifyExprRewriteUnchangedSpec
  SimplifySwitchUpSpec SimplifyTypingEnvContractsSpec.
From SimplifyPortAgainstModel Require Export SimplifyExprInductionSpec.
Import ListNotations.

Local Abbreviation APt := SimplifyPort.decl.Apply_expr.t.
Local Abbreviation Kc := SimplifyPort.decl.Continuation.t.
Module FApply := SimplifyPort.decl.Flambda.Apply.
Local Abbreviation KS := SimplifyPort.decl.Flambda_kind.With_subkind.t.
Local Abbreviation CArity := SimplifyPort.decl.Flambda_arity.t_Complex.
Local Abbreviation TEm := FlambdaTypingEnv.Typing_env.t.

(* ======================================================================== *)
(* 1. The reading of a call                                                 *)
(* ======================================================================== *)

(* A component of an arity, with its subkind, read by its kind only. *)
Definition kind_only_reads (X : expr_readings) (ks : KS)
    (k : FlambdaKindModel.flambda_kind) : Prop :=
  exists ps : FlambdaKindModel.param_subkind, subkind_of X ks = Some (k, ps).

(* An arity read parameter by parameter by the kinds of its components:
   from every state of record after [s] that holds it. *)
Definition arity_reads_kinds (St : states)
    (Xs : ocaml_state -> expr_readings) (s : ocaml_state) (a : CArity)
    (a_m : FlambdaModel.arity) : Prop :=
  later_ok St s a (SimplifyPort.decl.Flambda_arity.unarize_per_parameter a)
    (fun _ kss s' =>
       Forall2 (Forall2 (kind_only_reads (Xs s'))) kss
         (FlambdaModel.unarize_per_parameter a_m)).

(* The call kinds read: a function call of unknown arity, or of known
   arity with no code ids. *)
Definition call_kind_reads (ck : SimplifyPort.decl.Call_kind.t)
    (c_m : FlambdaModel.call_kind) : Prop :=
  match ck with
  | SimplifyPort.decl.Call_kind.Function
      SimplifyPort.decl.Call_kind.Function_call.Indirect_unknown_arity =>
    c_m = FlambdaModel.Indirect_unknown_arity
  | SimplifyPort.decl.Call_kind.Function
      (SimplifyPort.decl.Call_kind.Function_call.Indirect_known_arity
         SimplifyPort.decl.Or_unknown.Unknown) =>
    c_m = FlambdaModel.Indirect_known_arity None
  | _ => False
  end.

(* An optional callee read. *)
Definition callee_reads (R : readings)
    (c : option SimplifyPort.decl.Simple.t)
    (c_m : option FlambdaModel.simple) : Prop :=
  match c, c_m with
  | Some c', Some c_m' => simple_reads R c' c_m'
  | None, None => True
  | _, _ => False
  end.

(* THE CALL [ap] READS AT [s] AS [ap_m]: what each getter answers, from
   every state of record after [s] that holds [ap], reads at the state
   after it as the part of [ap_m]. *)
Definition call_reads (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings) (s : ocaml_state) (ap : APt)
    (ap_m : FlambdaModel.apply_expr) : Prop :=
  later_ok St s ap (FApply.callee ap)
    (fun _ c s' => callee_reads (Rs s') c (FlambdaModel.ap_callee ap_m))
  /\ later_ok St s ap (FApply.args ap)
       (fun _ args s' =>
          Forall2 (simple_reads (Rs s')) args (FlambdaModel.ap_args ap_m))
  /\ later_ok St s ap (FApply.continuation ap)
       (fun _ rc s' =>
          exists k : Kc,
            rc = SimplifyPort.decl.Apply_expr.Result_continuation.Return k
            /\ cont_of (Xs s') k = FlambdaModel.ap_continuation ap_m)
  /\ later_ok St s ap (FApply.exn_continuation ap)
       (fun _ e s' =>
          later_ok St s' e (SimplifyPort.decl.Exn_continuation.exn_handler e)
            (fun _ h s'' =>
               cont_of (Xs s'') h = FlambdaModel.ap_exn_continuation ap_m)
          /\ later_ok St s' e
               (SimplifyPort.decl.Exn_continuation.extra_args e)
               (fun _ xs s'' =>
                  Forall2
                    (fun a a_m =>
                       simple_reads (Rs s'') (fst a) (fst a_m)
                       /\ kind_only_reads (Xs s'') (snd a) (snd a_m))
                    xs (FlambdaModel.ap_exn_extra_args ap_m)))
  /\ later_ok St s ap (FApply.args_arity ap)
       (fun _ a s' =>
          arity_reads_kinds St Xs s' a (FlambdaModel.ap_args_arity ap_m))
  /\ later_ok St s ap (FApply.return_arity ap)
       (fun _ a s' =>
          arity_reads_kinds St Xs s' a (FlambdaModel.ap_return_arity ap_m))
  /\ later_ok St s ap (FApply.call_kind ap)
       (fun _ ck _ => call_kind_reads ck (FlambdaModel.ap_call_kind ap_m)).

(* THE CLAUSE OF READING OF AN [Apply]: [Expr.descr] answers an [Apply]
   whose call reads as [ap_m] at the state after it. *)
Definition reads_apply (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings) (s : ocaml_state)
    (expr : SimplifyPort.decl.Flambda.Expr.t)
    (ap_m : FlambdaModel.apply_expr) : Prop :=
  later_ok St s expr (SimplifyPort.decl.Flambda.Expr.descr expr)
    (fun _ d s1 =>
       exists ap : APt,
         d = SimplifyPort.decl.Flambda.Apply ap
         /\ call_reads St Rs Xs s1 ap ap_m).

(* ======================================================================== *)
(* 2. What an [Apply] asks of its run                                       *)
(* ======================================================================== *)

(* The two meets of the callee's type need a meet: of what the text's
   [simplify_apply_shared] answers, from every state of record after
   [s]. Where it answers [Invalid] (a mismatch of kinds) the clause is
   false. *)
Definition callee_type_gives_nothing (St : states) (s : ocaml_state)
    (dacc : DA.t) (ap : APt) (ap_m : FlambdaModel.apply_expr) : Prop :=
  later_ok St s (dacc, ap)
    (SimplifyPort.Simplify_apply_expr.simplify_apply_shared dacc ap)
    (fun _ r s2 =>
       match r with
       | SimplifyPort.Simplify_apply_expr.Invalid _ => False
       | SimplifyPort.Simplify_apply_expr.Ok (T5 _ None _ _ _) => True
       | SimplifyPort.Simplify_apply_expr.Ok (T5 dacc' (Some cty) _ _ _) =>
         later_ok St s2 dacc' (SimplifyPort.decl.Downwards_acc.denv dacc')
           (fun _ denv s3 =>
              later_ok St s3 denv
                (SimplifyPort.decl.Downwards_env.typing_env denv)
                (fun _ te s4 =>
                   later_same St s4 (te, cty)
                     (SimplifyPort.decl.Flambda2_types
                        .meet_single_closures_entry te cty)
                     (fun r =>
                        r = SimplifyPort.decl.Flambda2_types.Need_meet)
                   /\ (FlambdaModel.ap_call_kind ap_m
                       = FlambdaModel.Indirect_unknown_arity ->
                       later_same St s4 (te, cty)
                         (SimplifyPort.decl.Flambda2_types.meet_code_ids te
                            cty)
                         (fun r =>
                            r = SimplifyPort.decl.Flambda2_types.Need_meet))))
       end).

(* THE HANDLER OF [k] TAKES WHAT THE CALL GIVES: the arity recorded for
   [k] in [dacc] reads as the metadata of its handler, which has the
   kinds [kinds]. *)
Definition handler_takes (X : expr_readings) (dacc : DA.t) (k : Kc)
    (metadata : FlambdaModel.handler_metadata)
    (kinds : list FlambdaKindModel.flambda_kind) : Prop :=
  arity_recorded_as X dacc k metadata
  /\ FlambdaModel.hm_params_kinds metadata = kinds.

(* THE CLASS, of the call [ap] read as [ap_m], at the state [s] after
   [Expr.descr]. *)
Definition kept_class (St : states) (Xs : ocaml_state -> expr_readings)
    (s : ocaml_state) (dacc : DA.t) (tenv : TEm)
    (metadata_of : Kc -> FlambdaModel.handler_metadata) (ap : APt)
    (ap_m : FlambdaModel.apply_expr) : Prop :=
  (FlambdaModel.ap_call_kind ap_m = FlambdaModel.Indirect_unknown_arity
   \/ FlambdaModel.ap_call_kind ap_m = FlambdaModel.Indirect_known_arity None)
  /\ Forall
       (fun s_m =>
          FlambdaTypingEnv.Typing_env.mem_simple
            (Some FlambdaBindingTime.Name_mode.normal) tenv s_m
          = true)
       (FlambdaModel.callee_simples ap_m ++ FlambdaModel.ap_args ap_m)
  /\ callee_type_gives_nothing St s dacc ap ap_m
  /\ later_ok St s ap (FApply.continuation ap)
       (fun _ rc s' =>
          forall k : Kc,
            rc = SimplifyPort.decl.Apply_expr.Result_continuation.Return k ->
            handler_takes (Xs s') dacc k (metadata_of k)
              (FlambdaModel.unarize (FlambdaModel.ap_return_arity ap_m)))
  /\ later_ok St s ap (FApply.exn_continuation ap)
       (fun _ e s' =>
          later_ok St s' e (SimplifyPort.decl.Exn_continuation.exn_handler e)
            (fun _ h s'' =>
               handler_takes (Xs s'') dacc h (metadata_of h)
                 (FlambdaKindModel.Value
                  :: map snd (FlambdaModel.ap_exn_extra_args ap_m)))).

(* THE CLAUSE OF WHAT AN [Apply] ASKS: the class, of the call that
   [Expr.descr] answers, at the state after it. *)
Definition asks_apply (St : states) (Xs : ocaml_state -> expr_readings)
    (s : ocaml_state) (dacc : DA.t) (tenv : TEm)
    (metadata_of : Kc -> FlambdaModel.handler_metadata)
    (expr : SimplifyPort.decl.Flambda.Expr.t)
    (ap_m : FlambdaModel.apply_expr) : Prop :=
  later_ok St s expr (SimplifyPort.decl.Flambda.Expr.descr expr)
    (fun _ d s1 =>
       forall ap : APt,
         d = SimplifyPort.decl.Flambda.Apply ap ->
         kept_class St Xs s1 dacc tenv metadata_of ap ap_m).

(* ======================================================================== *)
(* 3. The data of an [Apply]                                                *)
(* ======================================================================== *)

(* THE DATA OF THE CALL [ap_m] UNDER [tenv], at the state [s]: the
   simplified expression is a call and nothing around it, whose call
   reads as one that does as [ap_m] does, with its two
   continuations. *)
Definition apply_kept_data (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings) (good : good_type)
    (s : ocaml_state) (tenv : TEm) (ap_m : FlambdaModel.apply_expr)
    (se : SimplifyPort.decl.Simplified_expr.t) : Prop :=
  exists (sa : SimplifyPort.decl.Simplified_expr.simplified_apply_)
    (ap'_m : FlambdaModel.apply_expr),
    fst (fst (se_parts (Xs s) se))
    = (SimplifyPort.decl.Simplified_expr.Simplified_terminator,
       SimplifyPort.decl.Simplified_expr.Simplified_apply sa)
    /\ call_reads St Rs Xs s (SimplifyPort.decl.Simplified_expr.apply sa)
         ap'_m
    /\ FlambdaModelCallsSpec.call_as good tenv ap_m ap'_m
    /\ FlambdaModel.ap_continuation ap'_m = FlambdaModel.ap_continuation ap_m
    /\ FlambdaModel.ap_exn_continuation ap'_m
       = FlambdaModel.ap_exn_continuation ap_m.

(* ======================================================================== *)
(* 4. The uses                                                              *)
(* ======================================================================== *)

(* Types of the model fit to stand for parameters of [kinds]: each is
   of its kind, is no alias, names nothing and is well formed. *)
Definition types_fit (ts : list FlambdaTypeGrammar.flambda_type)
    (kinds : list FlambdaKindModel.flambda_kind) : Prop :=
  Forall2
    (fun t k =>
       FlambdaTypeGrammar.kind t = k
       /\ FlambdaTypeGrammar.get_alias_opt t = None
       /\ SimplifyTypingEnvContractsSpec.names_nothing t
       /\ FlambdaTypeWellFormedSpec.type_well_formed t = true)
    ts kinds.

(* THE ENVIRONMENT OF THE USE OF A CALL: [tenv] with the parameters
   defined at their kinds, and then each given its type of [ts]. *)
Definition typed_params_env (tenv : TEm)
    (params : list (FlambdaModel.variable * FlambdaKindModel.flambda_kind))
    (ts : list FlambdaTypeGrammar.flambda_type) : TEm :=
  fold_left
    (fun te pt =>
       FlambdaTypingEnv.Typing_env.replace_equation te
         (FlambdaTypeGrammar.Name_var (fst (fst pt))) (snd pt))
    (combine params ts)
    (FlambdaTypingEnv.Typing_env.add_definitions_of_params tenv params).

(* A USE READ AS THE USE OF THE MODEL'S RULE OF A CALL, at the types
   recorded. *)
Definition use_reads_declared (R : readings) (X : expr_readings)
    (u : SimplifyPort.decl.One_continuation_use.t)
    (use_m : TEm * list FlambdaModel.simple) : Prop :=
  exists (tenv : TEm)
    (params : list (FlambdaModel.variable * FlambdaKindModel.flambda_kind))
    (ts : list FlambdaTypeGrammar.flambda_type),
    let t := ocu_text X u in
    env_reads R
      (denv_typing_env X (SimplifyPort.env.One_continuation_use.env t)) tenv
    /\ Forall2 (type_reads R)
         (SimplifyPort.env.One_continuation_use.arg_types t) ts
    /\ types_fit ts (map snd params)
    /\ FlambdaMapSpec.distinct (map fst params) = true
    /\ (forall x : FlambdaModel.variable,
          In x (map fst params) ->
          FlambdaTypingEnv.Typing_env.mem None tenv
            (FlambdaTypeGrammar.Name_var x)
          = false)
    /\ use_m
       = (typed_params_env tenv params ts,
          map FlambdaModel.Var (map fst params)).

(* A use, read by aliases or as the use of a call. *)
Definition use_reads_wide (R : readings) (X : expr_readings)
    (u : SimplifyPort.decl.One_continuation_use.t)
    (use_m : TEm * list FlambdaModel.simple) : Prop :=
  use_reads R X u use_m \/ use_reads_declared R X u use_m.

(* THE USES RECORDED FOR [k], read widely, in the order of
   [uses_read]. *)
Definition uses_read_wide (R : readings) (X : expr_readings) (dacc : DA.t)
    (k : Kc) (uses : list (TEm * list FlambdaModel.simple)) : Prop :=
  match cmap_find X _
          (SimplifyPort.env.Continuation_uses_env.continuation_uses
             (cue_of X dacc)) k with
  | None => uses = []
  | Some cu =>
    Forall2 (use_reads_wide R X)
      (SimplifyPort.env.Continuation_uses.uses (cu_text X cu)) uses
  end.

(* ======================================================================== *)
(* 5. What an [Apply] asks on the way up                                    *)
(* ======================================================================== *)

(* THE CLAUSE OF AN [Apply] OF THE MODEL'S CALL [ap_m] ON THE WAY UP, at
   the state [s] and the accumulator [uacc]: the simplified expression
   is a call and nothing around it, with a use [id] of its return
   continuation; a continuation that reads as the return continuation
   of [ap_m] stays or has a rewrite that keeps every parameter and adds
   none ([return_stays]),
   and its use [id] is specialised to no continuation; a continuation
   that reads as the exception continuation of [ap_m] stays; and the
   accumulator rebuilds terms. *)
(* The continuation stays, or has a rewrite that keeps every parameter
   and adds none. *)
Definition return_stays (X : expr_readings)
    (W : rewrite_readings) (uacc : SimplifyPort.decl.Upwards_acc.t)
    (k : Kc) : Prop :=
  SimplifyExprUpReadingsSpec.stays X uacc k
  \/ SimplifyExprRewriteUnchangedSpec.stays_unchanged X W uacc k.

Definition asks_up_apply (Xs : ocaml_state -> expr_readings)
    (Us : ocaml_state -> up_readings)
    (Ws : ocaml_state -> rewrite_readings) (s : ocaml_state)
    (uacc : SimplifyPort.decl.Upwards_acc.t)
    (se : SimplifyPort.decl.Simplified_expr.t)
    (ap_m : FlambdaModel.apply_expr) : Prop :=
  exists (sa : SimplifyPort.decl.Simplified_expr.simplified_apply_)
    (removed : SimplifyPort.decl.Removed_operations.t) (is_cold : bool)
    (id : SimplifyPort.decl.Apply_cont_rewrite_id.t),
    se_parts (Xs s) se
    = (SimplifyPort.decl.Simplified_expr.Simplified_terminator,
       SimplifyPort.decl.Simplified_expr.Simplified_apply sa, removed,
       is_cold)
    /\ SimplifyPort.decl.Simplified_expr.use_id sa = Some id
    /\ (exists k : Kc,
          cont_of (Xs s) k = FlambdaModel.ap_continuation ap_m
          /\ return_stays (Xs s) (Ws s) uacc k
          /\ SimplifyExprUpReadingsSpec.specialised_to (Xs s) (Us s) uacc k id
             = None)
    /\ (exists h : Kc,
          cont_of (Xs s) h = FlambdaModel.ap_exn_continuation ap_m
          /\ SimplifyExprUpReadingsSpec.stays (Xs s) uacc h)
    /\ SimplifySwitchUpSpec.rebuilds_terms (Xs s) uacc.
