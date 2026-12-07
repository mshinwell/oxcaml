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

(* The proofs of the statements of SimplifyApplyCorrectSpec.v. The walk
   of [simplify_expr] at an [Apply] of the class, through the text of
   [simplify_apply], [simplify_apply_shared], [simplify_function_call]
   and [simplify_function_call_where_callee's_type_unavailable] of
   Simplify_apply_expr.v, by the tactics of SimplifyStatesProofs.v.

   This file follows no file of the compiler: it steps through the Rocq
   text of Simplify by the names of that text, and writes out no function
   of it. *)

From Stdlib Require Import ZArith List Lia.
From OxCamlFlambda2 Require FlambdaTermLanguage FlambdaKind FlambdaContainerTypesSpec
  FlambdaAlphaSpec.
From OxCamlFlambda2Types Require FlambdaTypeGrammar FlambdaTypingEnv
  FlambdaBindingTime FlambdaMeetSpec FlambdaTypingEnvRefinementSpec
  FlambdaSimplifyApplySpec.
From Simplify Require Import Port_monad Kit_laws.
Require Simplify.Simplify_apply_expr Simplify.Simplify_expr.
From Simplify.decl Require Continuation Downwards_acc Downwards_env
  Flambda Apply_expr Exn_continuation Call_kind Or_unknown Simplified_expr
  Simple Flambda_arity Flambda_kind Flambda2_types Simplify_apply_expr
  Simplify_simple Name_mode Continuation_use_kind Flow Alloc_mode
  Target_system Apply_cont_rewrite_id Inlined_attribute Inlining_state
  Debuginfo Probe Inlining_history Inlining_report Are_rebuilding_terms
  Simplify_common Code_id.
From SimplifyAgainstModel Require Import SimplifyCodesSpec
  SimplifyCodesDecl SimplifyReachedSpec SimplifyReachedProofs
  SimplifyHeldLawsSpec SimplifyHeldLawsProofs SimplifyDeclCallsSpec
  SimplifyTextCallsSpec SimplifyListTactics SimplifyStatesProofs
  FlambdaModelExitsSpec FlambdaModelExitsProofs FlambdaModelCallsSpec
  FlambdaModelCallsProofs FlambdaModelParamsKeptSpec
  FlambdaModelParamsKeptProofs SimplifyApplyCorrectSpec.
From SimplifyAgainstModel Require SimplifyExprCorrectSpec
  SimplifyExprCorrectProofs FlambdaModelCallUseTypedProofs
  SimplifyApplyCasesJoinProofs.
Import ListNotations.

Module FApply := Simplify.decl.Flambda.Apply.
Module SAE := Simplify.Simplify_apply_expr.
Module DAd := Simplify.decl.Downwards_acc.
Module DEd := Simplify.decl.Downwards_env.
Module T2 := Simplify.decl.Flambda2_types.
Module CKd := Simplify.decl.Call_kind.
Module ECd := Simplify.decl.Exn_continuation.
Module SSd := Simplify.decl.Simplify_simple.
Module SEd := Simplify.decl.Simplified_expr.

(* ======================================================================== *)
(* 1. Of the monad                                                          *)
(* ======================================================================== *)

(* A claim of the form of every state with [ok], at one run. *)
Lemma ok_wp (St : states) {X A : Type} {CX : SimplifyStatesSpec.dcoded X}
    (x : X) (m : M A) (Q : ocaml_state -> A -> ocaml_state -> Prop)
    (n : nat) (s : ocaml_state) :
  if_returns_ok St x m Q -> ok St s -> held St s x -> wp m (Q s) any_exn n s.
Proof. intros H Hok Hx. exact (H n s Hok Hx). Qed.

(* A claim of the form of a call after another, at one run. *)
Lemma later_wp (St : states) (s0 : ocaml_state) {X A : Type}
    {CX : SimplifyStatesSpec.dcoded X} (x : X) (m : M A)
    (Q : ocaml_state -> A -> ocaml_state -> Prop) (n : nat)
    (s : ocaml_state) :
  later_ok St s0 x m Q -> ok St s -> SimplifyStatesSpec.stays St s0 s ->
  held St s x -> wp m (Q s) any_exn n s.
Proof. intros H Hok Hst Hx. exact (H n s Hok Hst Hx). Qed.

(* The same of a call that answers at the same state. *)
Lemma same_wp (St : states) (s0 : ocaml_state) {X A : Type}
    {CX : SimplifyStatesSpec.dcoded X} (x : X) (m : M A) (P : A -> Prop)
    (n : nat) (s : ocaml_state) :
  later_same St s0 x m P -> ok St s -> SimplifyStatesSpec.stays St s0 s ->
  held St s x -> wp m (fun a s' => P a /\ s' = s) any_exn n s.
Proof. intros H Hok Hst Hx. exact (H n s Hok Hst Hx). Qed.

(* A call asked after [s0] is asked after every later state. *)
Lemma later_same_later (St : states) (L : stays_laws St)
    (s0 s1 : ocaml_state) {X A : Type} {CX : SimplifyStatesSpec.dcoded X}
    (x : X) (m : M A) (P : A -> Prop) :
  SimplifyStatesSpec.stays St s0 s1 ->
  later_same St s0 x m P -> later_same St s1 x m P.
Proof.
  intros H01 H n s Hok H1s Hx.
  exact (H n s Hok (stays_trans St L _ _ _ H01 H1s) Hx).
Qed.

Lemma later_ok_later' (St : states) (L : stays_laws St)
    (s0 s1 : ocaml_state) {X A : Type} {CX : SimplifyStatesSpec.dcoded X}
    (x : X) (m : M A) (Q : ocaml_state -> A -> ocaml_state -> Prop) :
  SimplifyStatesSpec.stays St s0 s1 ->
  later_ok St s0 x m Q -> later_ok St s1 x m Q.
Proof.
  intros H01 H n s Hok H1s Hx.
  exact (H n s Hok (stays_trans St L _ _ _ H01 H1s) Hx).
Qed.

(* Whatever the rest does, where it ends as [Q] at every state. *)
Lemma wp_bind_any {A B : Type} (m : M A) (k : A -> M B)
    (Q : B -> ocaml_state -> Prop) (n : nat) (s : ocaml_state) :
  (forall (a : A) (s' : ocaml_state), wp (k a) Q any_exn n s') ->
  wp (bind m k) Q any_exn n s.
Proof.
  intro H. unfold wp, ends. rewrite run_bind.
  destruct (run m n s) as [a s1 | e s1 | ]; [exact (H a s1) | exact I |
    exact I].
Qed.

Lemma wp_ret_at {A : Type} (a : A) (Q : A -> ocaml_state -> Prop)
    (n : nat) (s : ocaml_state) :
  Q a s -> wp (ret a) Q any_exn n s.
Proof. intro H. unfold wp, ends. rewrite run_ret. exact H. Qed.

Lemma wp_out_of_fuel {A : Type} (Q : A -> ocaml_state -> Prop) (n : nat)
    (s : ocaml_state) :
  wp out_of_fuel Q any_exn n s.
Proof. unfold wp, ends. exact I. Qed.

(* The run of [m] followed by [ret] is the run of [m]. *)
Lemma run_bind_ret {A : Type} (m : M A) (n : nat) (s : ocaml_state) :
  run (bind m (fun a => ret a)) n s = run m n s.
Proof.
  rewrite run_bind. destruct (run m n s); reflexivity.
Qed.

(* A declared call that runs as its text, read by the identity. *)
Lemma wp_of_text {A : Type} (m text : M A) (Q : A -> ocaml_state -> Prop)
    (n : nat) (s : ocaml_state) :
  runs_as_text m (fun x => x) text -> wp text Q any_exn n s ->
  wp m Q any_exn n s.
Proof.
  intros H W. unfold wp, ends in *. specialize (H n s).
  rewrite run_bind_ret in H. rewrite H. exact W.
Qed.

(* A fatal error never returns. *)
Lemma wp_fatal {A : Type} (format : string) (args : fmt_args)
    (Q : A -> ocaml_state -> Prop) (n : nat) (s : ocaml_state) :
  wp (fatal_errorf_args format args) Q any_exn n s.
Proof.
  apply wp_never_returns.
  - intros a s'. apply fatal_errorf_args_never_returns.
  - intros e s'. exact I.
Qed.

Lemma wp_fatal_bind {A B : Type} (format : string) (args : fmt_args)
    (k : A -> M B) (Q : B -> ocaml_state -> Prop) (n : nat)
    (s : ocaml_state) :
  wp (bind (fatal_errorf_args format args) k) Q any_exn n s.
Proof. apply wp_bind. apply wp_fatal. Qed.

(* ======================================================================== *)
(* 2. The calls of the walk keep the states of record                       *)
(* ======================================================================== *)

Ltac kd f x P := keeps_by (mk_call _ _ f) x using (in_list P).
Ltac kv f x P := keeps_by (mk_call _ _ f) x using (in_values P).

Section Keeps.
  Variable starts : run_start -> Prop.
  #[local] Abbreviation St := (record_states starts).

  Lemma k_descr (e : Simplify.decl.Flambda.Expr.t) :
    call_keeps St e (Simplify.decl.Flambda.Expr.descr e).
  Proof. kd (fun p => Simplify.decl.Flambda.Expr.descr p) e calls_Flambda.
  Qed.

  Lemma k_callee (a : FApply.t) : call_keeps St a (FApply.callee a).
  Proof. kd (fun p => FApply.callee p) a calls_Flambda. Qed.
  Lemma k_args (a : FApply.t) : call_keeps St a (FApply.args a).
  Proof. kd (fun p => FApply.args p) a calls_Flambda. Qed.
  Lemma k_args_arity (a : FApply.t) : call_keeps St a (FApply.args_arity a).
  Proof. kd (fun p => FApply.args_arity p) a calls_Flambda. Qed.
  Lemma k_return_arity (a : FApply.t) :
    call_keeps St a (FApply.return_arity a).
  Proof. kd (fun p => FApply.return_arity p) a calls_Flambda. Qed.
  Lemma k_call_kind (a : FApply.t) : call_keeps St a (FApply.call_kind a).
  Proof. kd (fun p => FApply.call_kind p) a calls_Flambda. Qed.
  Lemma k_return_mode (a : FApply.t) :
    call_keeps St a (FApply.return_mode a).
  Proof. kd (fun p => FApply.return_mode p) a calls_Flambda. Qed.
  Lemma k_continuation (a : FApply.t) :
    call_keeps St a (FApply.continuation a).
  Proof. kd (fun p => FApply.continuation p) a calls_Flambda. Qed.
  Lemma k_exn_continuation (a : FApply.t) :
    call_keeps St a (FApply.exn_continuation a).
  Proof. kd (fun p => FApply.exn_continuation p) a calls_Flambda. Qed.
  Lemma k_dbg (a : FApply.t) : call_keeps St a (FApply.dbg a).
  Proof. kd (fun p => FApply.dbg p) a calls_Flambda. Qed.
  Lemma k_inlined (a : FApply.t) : call_keeps St a (FApply.inlined a).
  Proof. kd (fun p => FApply.inlined p) a calls_Flambda. Qed.
  Lemma k_position (a : FApply.t) : call_keeps St a (FApply.position a).
  Proof. kd (fun p => FApply.position p) a calls_Flambda. Qed.
  Lemma k_probe (a : FApply.t) : call_keeps St a (FApply.probe a).
  Proof. kd (fun p => FApply.probe p) a calls_Flambda. Qed.
  Lemma k_inlining_state (a : FApply.t) :
    call_keeps St a (FApply.inlining_state a).
  Proof. kd (fun p => FApply.inlining_state p) a calls_Flambda. Qed.
  Lemma k_relative_history (a : FApply.t) :
    call_keeps St a (FApply.relative_history a).
  Proof. kd (fun p => FApply.relative_history p) a calls_Flambda. Qed.

  Lemma k_create c rc ec args aa ra ck rm dbg inl ist pr pos rh :
    call_keeps St (c, rc, ec, args, aa, ra, ck, rm, dbg, inl, ist, pr, pos, rh)
      (FApply.create c rc ec args aa ra ck rm dbg inl ist pr pos rh).
  Proof.
    kd (fun p =>
         FApply.create
           (F (F (F (F (F (F (F (F (F (F (F (F (F p)))))))))))))
           (S (F (F (F (F (F (F (F (F (F (F (F (F p)))))))))))))
           (S (F (F (F (F (F (F (F (F (F (F (F p))))))))))))
           (S (F (F (F (F (F (F (F (F (F (F p)))))))))))
           (S (F (F (F (F (F (F (F (F (F p))))))))))
           (S (F (F (F (F (F (F (F (F p)))))))))
           (S (F (F (F (F (F (F (F p))))))))
           (S (F (F (F (F (F (F p)))))))
           (S (F (F (F (F (F p))))))
           (S (F (F (F (F p)))))
           (S (F (F (F p))))
           (S (F (F p)))
           (S (F p))
           (S p))
      (c, rc, ec, args, aa, ra, ck, rm, dbg, inl, ist, pr, pos, rh)
      calls_Flambda.
  Qed.

  Lemma k_simplify_simple d smp m :
    call_keeps St (d, smp, m) (SSd.simplify_simple d smp m).
  Proof.
    kd (fun p => SSd.simplify_simple (F (F p)) (S (F p)) (S p)) (d, smp, m)
      calls_Simplify_simple.
  Qed.
  Lemma k_simplify_simples d args :
    call_keeps St (d, args) (SSd.simplify_simples d args).
  Proof.
    kd (fun p => SSd.simplify_simples (F p) (S p)) (d, args)
      calls_Simplify_simple.
  Qed.

  Lemma k_unarize (a : Simplify.decl.Flambda_arity.t) :
    call_keeps St a (Simplify.decl.Flambda_arity.unarize a).
  Proof.
    kd (fun p => Simplify.decl.Flambda_arity.unarize p) a
      calls_Flambda_arity.
  Qed.

  Lemma k_da_denv (d : DA.t) : call_keeps St d (DAd.denv d).
  Proof. kd (fun p => DAd.denv p) d calls_Downwards_acc. Qed.
  Lemma k_get_inlining_state (e : DEd.t) :
    call_keeps St e (DEd.get_inlining_state e).
  Proof. kd (fun p => DEd.get_inlining_state p) e calls_Downwards_env. Qed.
  Lemma k_inlined_attribute_to_forward (e : DEd.t) :
    call_keeps St e (DEd.inlined_attribute_to_forward e).
  Proof.
    kd (fun p => DEd.inlined_attribute_to_forward p) e calls_Downwards_env.
  Qed.
  Lemma k_de_relative_history (e : DEd.t) :
    call_keeps St e (DEd.relative_history e).
  Proof. kd (fun p => DEd.relative_history p) e calls_Downwards_env. Qed.
  Lemma k_add_inlined_debuginfo e dbg :
    call_keeps St (e, dbg) (DEd.add_inlined_debuginfo e dbg).
  Proof.
    kd (fun p => DEd.add_inlined_debuginfo (F p) (S p)) (e, dbg)
      calls_Downwards_env.
  Qed.
  Lemma k_de_typing_env (e : DEd.t) : call_keeps St e (DEd.typing_env e).
  Proof. kd (fun p => DEd.typing_env p) e calls_Downwards_env. Qed.
  Lemma k_de_are_rebuilding_terms (e : DEd.t) :
    call_keeps St e (DEd.are_rebuilding_terms e).
  Proof. kd (fun p => DEd.are_rebuilding_terms p) e calls_Downwards_env. Qed.
  Lemma k_inlining_history_tracker (e : DEd.t) :
    call_keeps St e (DEd.inlining_history_tracker e).
  Proof.
    kd (fun p => DEd.inlining_history_tracker p) e calls_Downwards_env.
  Qed.
  Lemma k_machine_width (e : DEd.t) : call_keeps St e (DEd.machine_width e).
  Proof. kd (fun p => DEd.machine_width p) e calls_Downwards_env. Qed.

  Lemma k_combine a b :
    call_keeps St (a, b) (Simplify.decl.Inlining_state.combine a b).
  Proof.
    kd (fun p => Simplify.decl.Inlining_state.combine (F p) (S p)) (a, b)
      calls_Inlining_state.
  Qed.
  Lemma k_concat a b :
    call_keeps St (a, b)
      (Simplify.decl.Inlining_history.Relative.concat a b).
  Proof.
    kd (fun p => Simplify.decl.Inlining_history.Relative.concat (F p)
                   (S p)) (a, b) calls_Inlining_history.
  Qed.

  Lemma k_meet_closures te ty :
    call_keeps St (te, ty) (T2.meet_single_closures_entry te ty).
  Proof.
    kd (fun p => T2.meet_single_closures_entry (F p) (S p)) (te, ty)
      calls_Flambda2_types.
  Qed.
  Lemma k_meet_code_ids te ty :
    call_keeps St (te, ty) (T2.meet_code_ids te ty).
  Proof.
    kd (fun p => T2.meet_code_ids (F p) (S p)) (te, ty) calls_Flambda2_types.
  Qed.
  Lemma k_unknown_types m w a :
    call_keeps St (m, w, a) (T2.unknown_types_from_arity m w a).
  Proof.
    kd (fun p => T2.unknown_types_from_arity (F (F p)) (S (F p)) (S p))
      (m, w, a) calls_Flambda2_types.
  Qed.

  Lemma k_do_rebuild_terms a :
    call_keeps St a
      (Simplify.decl.Are_rebuilding_terms.do_rebuild_terms a).
  Proof.
    kd (fun p => Simplify.decl.Are_rebuilding_terms.do_rebuild_terms p) a
      calls_Are_rebuilding_terms.
  Qed.
  Lemma k_record_unknown tr a ps u :
    call_keeps St (tr, a, ps, u)
      (Simplify.decl.Inlining_report
         .record_decision_at_call_site_for_unknown_function tr a ps u).
  Proof.
    kd (fun p =>
          Simplify.decl.Inlining_report
            .record_decision_at_call_site_for_unknown_function
            (F (F (F p))) (S (F (F p))) (S (F p)) (S p))
      (tr, a, ps, u) calls_Inlining_report.
  Qed.
  Lemma k_as_type a :
    call_keeps St a
      (Simplify.decl.Alloc_mode.For_applications.as_type a).
  Proof.
    kd (fun p => Simplify.decl.Alloc_mode.For_applications.as_type p) a
      calls_Alloc_mode.
  Qed.
  Lemma k_record_use d k kind e tys :
    call_keeps St (d, k, kind, e, tys)
      (DAd.record_continuation_use d k kind e tys).
  Proof.
    kd (fun p =>
          DAd.record_continuation_use (F (F (F (F p)))) (S (F (F (F p))))
            (S (F (F p))) (S (F p)) (S p))
      (d, k, kind, e, tys) calls_Downwards_acc.
  Qed.
  Lemma k_exn_arity e : call_keeps St e (ECd.arity e).
  Proof. kd (fun p => ECd.arity p) e calls_Exn_continuation. Qed.
  Lemma k_exn_handler e : call_keeps St e (ECd.exn_handler e).
  Proof. kd (fun p => ECd.exn_handler p) e calls_Exn_continuation. Qed.
  Lemma k_known_arity o :
    call_keeps St o (CKd.indirect_function_call_known_arity o).
  Proof.
    kd (fun p => CKd.indirect_function_call_known_arity p) o calls_Call_kind.
  Qed.
  Lemma k_with_call_kind a ck :
    call_keeps St (a, ck) (Simplify.decl.Apply_expr.with_call_kind a ck).
  Proof.
    kd (fun p => Simplify.decl.Apply_expr.with_call_kind (F p) (S p))
      (a, ck) calls_Apply_expr.
  Qed.
  Lemma k_with_inlined a i :
    call_keeps St (a, i)
      (Simplify.decl.Apply_expr.with_inlined_attribute a i).
  Proof.
    kd (fun p =>
          Simplify.decl.Apply_expr.with_inlined_attribute (F p) (S p))
      (a, i) calls_Apply_expr.
  Qed.
  Lemma k_with_use_info i u :
    call_keeps St (i, u)
      (Simplify.decl.Inlined_attribute.with_use_info i u).
  Proof.
    kd (fun p => Simplify.decl.Inlined_attribute.with_use_info (F p) (S p))
      (i, u) calls_Inlined_attribute.
  Qed.
  Lemma k_simplified_apply ra a uid eid cold :
    call_keeps St (ra, a, uid, eid, cold)
      (SEd.simplified_apply ra a uid eid cold).
  Proof.
    kd (fun p =>
          SEd.simplified_apply (F (F (F (F p)))) (S (F (F (F p))))
            (S (F (F p))) (S (F p)) (S p))
      (ra, a, uid, eid, cold) calls_Simplified_expr.
  Qed.
  Lemma k_mk_ref (b : bool) : call_keeps St b (mk_ref b).
  Proof. kd (fun p => @mk_ref bool p) b calls_Port_monad. Qed.
  Lemma k_get (r : ref bool) : call_keeps St r (get r).
  Proof. kd (fun p => @get bool p) r calls_Port_monad. Qed.
End Keeps.

(* ======================================================================== *)
(* 3. The parts of a call                                                   *)
(* ======================================================================== *)

Local Abbreviation Smp := Simplify.decl.Simple.t.
Local Abbreviation RC := Simplify.decl.Apply_expr.Result_continuation.t.
Local Abbreviation EC := Simplify.decl.Exn_continuation.t.
Local Abbreviation CArity := Simplify.decl.Flambda_arity.t_Complex.
Local Abbreviation CK := Simplify.decl.Call_kind.t.
Local Abbreviation PR := Simplify.decl.Probe.t.
Local Abbreviation Kc := Simplify.decl.Continuation.t.
Local Abbreviation TEm := FlambdaTypingEnv.Typing_env.t.

(* The values of the parts of a call. *)
Definition parts : Type :=
  (option Smp * list Smp * RC * EC * CArity * CArity * PR * CK)%type.

(* Eight getters of [a] (the callee, the arguments, the two
   continuations, the two arities, the probe, the call kind) answer the
   parts of [v], from the states of record after [s]. *)
Definition parts_are (St : states) (s : ocaml_state) (a : FApply.t)
    (v : parts) : Prop :=
  let '(c, args, rc, ec, aa, ra, pr, ck) := v in
  later_same St s a (FApply.callee a) (eq c)
  /\ later_same St s a (FApply.args a) (eq args)
  /\ later_same St s a (FApply.continuation a) (eq rc)
  /\ later_same St s a (FApply.exn_continuation a) (eq ec)
  /\ later_same St s a (FApply.args_arity a) (eq aa)
  /\ later_same St s a (FApply.return_arity a) (eq ra)
  /\ later_same St s a (FApply.probe a) (eq pr)
  /\ later_same St s a (FApply.call_kind a) (eq ck).

(* The model's call remade with a callee and arguments. *)
Definition remade (ap_m : FlambdaApplyExpr.apply_expr)
    (c_m : option FlambdaIdentifiers.simple) (args_m : list FlambdaIdentifiers.simple)
    : FlambdaApplyExpr.apply_expr :=
  FlambdaApplyExpr.Apply_expr c_m (FlambdaApplyExpr.ap_call_kind ap_m) args_m
    (FlambdaApplyExpr.ap_continuation ap_m)
    (FlambdaApplyExpr.ap_exn_continuation ap_m)
    (FlambdaApplyExpr.ap_exn_extra_args ap_m) (FlambdaApplyExpr.ap_args_arity ap_m)
    (FlambdaApplyExpr.ap_return_arity ap_m).

(* The parts read at [s] as those of [ap_m] (the callee, the arguments,
   the return continuation [Return k] with [k] held, the handler and
   the extra arguments of the exception continuation, the two arities
   by their kinds, the call kind), and the handlers of the two
   continuations take what the call gives them ([handler_takes]). *)
Definition parts_read (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings) (s : ocaml_state) (v : parts)
    (ap_m : FlambdaApplyExpr.apply_expr) (dacc : DA.t)
    (md : Kc -> FlambdaTermLanguage.handler_metadata) : Prop :=
  let '(c, args, rc, ec, aa, ra, pr, ck) := v in
  callee_reads (Rs s) c (FlambdaApplyExpr.ap_callee ap_m)
  /\ Forall2 (simple_reads (Rs s)) args (FlambdaApplyExpr.ap_args ap_m)
  /\ (exists k : Kc,
        rc = Simplify.decl.Apply_expr.Result_continuation.Return k
        /\ held St s k
        /\ cont_of (Xs s) k = FlambdaApplyExpr.ap_continuation ap_m
        /\ handler_takes (Xs s) dacc k (md k)
             (FlambdaArity.unarize (FlambdaApplyExpr.ap_return_arity ap_m)))
  /\ later_ok St s ec (ECd.exn_handler ec)
       (fun _ h s'' =>
          cont_of (Xs s'') h = FlambdaApplyExpr.ap_exn_continuation ap_m
          /\ handler_takes (Xs s'') dacc h (md h)
               (FlambdaKind.Value
                :: map snd (FlambdaApplyExpr.ap_exn_extra_args ap_m)))
  /\ later_ok St s ec (ECd.extra_args ec)
       (fun _ xs s'' =>
          Forall2
            (fun x x_m =>
               simple_reads (Rs s'') (fst x) (fst x_m)
               /\ kind_only_reads (Xs s'') (snd x) (snd x_m))
            xs (FlambdaApplyExpr.ap_exn_extra_args ap_m))
  /\ arity_reads_kinds St Xs s aa (FlambdaApplyExpr.ap_args_arity ap_m)
  /\ arity_reads_kinds St Xs s ra (FlambdaApplyExpr.ap_return_arity ap_m)
  /\ call_kind_reads ck (FlambdaApplyExpr.ap_call_kind ap_m).

Section Parts.
  Variable starts : run_start -> Prop.
  #[local] Abbreviation St := (record_states starts).
  Variables (Rs : ocaml_state -> readings) (Xs : ocaml_state -> expr_readings).
  Hypothesis AK : apply_kept_claims St Rs Xs.
  Hypothesis Fo : readings_follow St Rs.

  Lemma p_Lr : stays_laws St.
  Proof.
    exact
      (reached_stays_laws list_of_record (simplify_start starts)
         (simplify_seed starts)).
  Qed.

  Lemma grows_of_stays (s s' : ocaml_state) :
    ok St s -> SimplifyStatesSpec.stays St s s' -> grows St s s'.
  Proof.
    intros Hok H.
    exact (reached_grows_of_stays list_of_record (simplify_start starts)
             (simplify_seed starts) s s' Hok H).
  Qed.

  Lemma callee_reads_later (s s' : ocaml_state) (c : option Smp)
      (c_m : option FlambdaIdentifiers.simple) :
    callee_reads (Rs s) c c_m -> SimplifyStatesSpec.stays St s s' ->
    held St s c -> callee_reads (Rs s') c c_m.
  Proof.
    destruct c as [c0 |], c_m as [c0_m |]; cbn; try tauto.
    intros H Hst Hh. exact (simple_reads_later St Rs Fo s s' c0 c0_m H Hst Hh).
  Qed.

  Lemma args_reads_later (s s' : ocaml_state) (args : list Smp)
      (args_m : list FlambdaIdentifiers.simple) :
    Forall2 (simple_reads (Rs s)) args args_m ->
    SimplifyStatesSpec.stays St s s' -> held St s args ->
    Forall2 (simple_reads (Rs s')) args args_m.
  Proof.
    intros H Hst. induction H as [| a a_m l l_m Ha Hl IH]; intro Hh.
    - constructor.
    - destruct Hh as [Hha Hhl]. constructor.
      + exact (simple_reads_later St Rs Fo s s' a a_m Ha Hst Hha).
      + exact (IH Hhl).
  Qed.

  Lemma handler_takes_later (s s' : ocaml_state) (dacc : DA.t) (k : Kc)
      (md : FlambdaTermLanguage.handler_metadata)
      (kinds : list FlambdaKind.flambda_kind) :
    ok St s -> held St s dacc -> SimplifyStatesSpec.stays St s s' ->
    handler_takes (Xs s) dacc k md kinds ->
    handler_takes (Xs s') dacc k md kinds.
  Proof.
    intros Hok Hd Hst (H1 & H2). split; [ | assumption].
    exact (ak_arity_follows _ _ _ AK s s' dacc k md Hok Hd Hst H1).
  Qed.

  (* The parts read at a later state. *)
  Lemma parts_read_later (s s' : ocaml_state) (v : parts)
      (ap_m : FlambdaApplyExpr.apply_expr) (dacc : DA.t)
      (md : Kc -> FlambdaTermLanguage.handler_metadata) :
    ok St s -> held St s dacc -> held St s v ->
    SimplifyStatesSpec.stays St s s' ->
    parts_read St Rs Xs s v ap_m dacc md ->
    parts_read St Rs Xs s' v ap_m dacc md.
  Proof.
    pose proof p_Lr as L.
    destruct v as [[[[[[[c args] rc] ec] aa] ra] pr] ck].
    intros Hok Hd Hv Hst (H1 & H2 & (k & -> & Hk & H3 & H3') & H4 & H5 & H6
                           & H7 & H8).
    destruct Hv as [[[[[[[Hc Hargs] Hrc] Hec] Haa] Hra] Hpr] Hck].
    split; [exact (callee_reads_later s s' c _ H1 Hst Hc) |].
    split; [exact (args_reads_later s s' args _ H2 Hst Hargs) |].
    split.
    { exists k. split; [reflexivity |].
      assert (Hkh : held St s k) by exact Hk.
      split; [exact (held_later St s s' k Hkh (grows_of_stays s s' Hok Hst)) |].
      split.
      - rewrite (ak_cont_follows _ _ _ AK s s' k Hok Hkh Hst). exact H3.
      - exact (handler_takes_later s s' dacc k _ _ Hok Hd Hst H3'). }
    split; [exact (later_ok_later' St L s s' ec _ _ Hst H4) |].
    split; [exact (later_ok_later' St L s s' ec _ _ Hst H5) |].
    split; [exact (later_ok_later' St L s s' aa _ _ Hst H6) |].
    split; [exact (later_ok_later' St L s s' ra _ _ Hst H7) |].
    exact H8.
  Qed.
End Parts.
Lemma wp_ret_bind {A B : Type} (a : A) (k : A -> M B)
    (Q : B -> ocaml_state -> Prop) (E : exn -> ocaml_state -> Prop)
    (n : nat) (s : ocaml_state) :
  wp (k a) Q E n s -> wp (bind (ret a) k) Q E n s.
Proof. intro H. unfold wp in *. rewrite run_bind, run_ret. exact H. Qed.

Tactic Notation "go" constr(L) open_constr(K) "as" ident(a) ident(s') :=
  cbv beta; walk L K as a s'.

Tactic Notation "go" constr(L) open_constr(K) "with" open_constr(C)
    "as" ident(a) ident(s') ident(H) :=
  cbv beta; walk L K with C as a s' H.

Tactic Notation "go2" constr(L) open_constr(K) "with" open_constr(C1)
    "and" open_constr(C2) "as" ident(a) ident(s') ident(H1) ident(H2) :=
  cbv beta; walk2 L K with C1 and C2 as a s' H1 H2.

Ltac skip_ret := cbv beta; walk_assoc; apply wp_ret_bind; cbv beta.

(* Split each fact [held] of a [Some] in the context. *)
Ltac held_unsome :=
  repeat match goal with
  | H : held ?St ?s (Some ?a) |- _ =>
      let ta := type of a in let ca := decl_code ta in
      apply (proj1 (held_some_at St ca s a)) in H
  end.

Ltac hs L := held_split L; held_unsome; held_solve L.

(* ======================================================================== *)
(* 4. More of the walk                                                      *)
(* ======================================================================== *)

Lemma later_ok_conj (St : states) (s0 : ocaml_state) {X A : Type}
    {CX : SimplifyStatesSpec.dcoded X} (x : X) (m : M A)
    (Q1 Q2 : ocaml_state -> A -> ocaml_state -> Prop) :
  later_ok St s0 x m Q1 -> later_ok St s0 x m Q2 ->
  later_ok St s0 x m (fun s a s' => Q1 s a s' /\ Q2 s a s').
Proof.
  intros H1 H2 n s Hok Hst Hx.
  exact (wp_and m _ _ n s (H1 n s Hok Hst Hx) (H2 n s Hok Hst Hx)).
Qed.

Section Sites.
  Variable starts : run_start -> Prop.
  #[local] Abbreviation St := (record_states starts).

  Lemma k_kind_check (a : FApply.t) (km : ref bool)
      (ks : list Simplify.decl.Flambda_kind.With_subkind.t)
      (tys : list Simplify.decl.Flambda2_types.t) :
    call_keeps St (a, km, ks, tys)
      (ccall_run Apply_sites.site_kind_check (a, km, ks, tys)).
  Proof.
    exact (reached_call_keeps list_of_record _ _ Apply_sites.site_kind_check
             (a, km, ks, tys) ltac:(in_text Apply_sites.text_calls_apply)).
  Qed.

  Lemma k_flow_site (d : DA.t) (a : FApply.t)
      (uid : option Simplify.decl.Apply_cont_rewrite_id.t)
      (eid : Simplify.decl.Apply_cont_rewrite_id.t) :
    call_keeps St (d, a, uid, eid)
      (ccall_run Apply_sites.site_flow_of_apply (d, a, uid, eid)).
  Proof.
    exact (reached_call_keeps list_of_record _ _
             Apply_sites.site_flow_of_apply (d, a, uid, eid)
             ltac:(in_text Apply_sites.text_calls_apply)).
  Qed.
End Sites.

Section Reads.
  Variable starts : run_start -> Prop.
  #[local] Abbreviation St := (record_states starts).
  Variables (Rs : ocaml_state -> readings) (Xs : ocaml_state -> expr_readings).
  Hypothesis AK : apply_kept_claims St Rs Xs.
  Hypothesis Fo : readings_follow St Rs.

  (* A getter that answers [v] has the reading that [v] has. *)
  Lemma later_of_same {X A : Type} {CX : SimplifyStatesSpec.dcoded X}
      (s : ocaml_state) (x : X) (m : M A) (v : A)
      (Q : ocaml_state -> A -> ocaml_state -> Prop) :
    later_same St s x m (eq v) ->
    (forall s1 : ocaml_state,
       ok St s1 -> SimplifyStatesSpec.stays St s s1 -> Q s1 v s1) ->
    later_ok St s x m Q.
  Proof.
    intros H HQ n s1 Hok Hst Hx.
    eapply wp_weaken; [exact (H n s1 Hok Hst Hx) | | intros; exact I].
    intros a s' [<- ->]. exact (HQ s1 Hok Hst).
  Qed.

  (* THE CALL HAS AS ITS READING THE MODEL'S CALL whose parts its getters
     answer. *)
  Lemma call_reads_of_parts (s : ocaml_state) (a : FApply.t) (v : parts)
      (ap_m : FlambdaApplyExpr.apply_expr) (dacc : DA.t)
      (md : Kc -> FlambdaTermLanguage.handler_metadata) :
    ok St s -> held St s dacc -> held St s v -> parts_are St s a v ->
    parts_read St Rs Xs s v ap_m dacc md -> call_reads St Rs Xs s a ap_m.
  Proof.
    intros Hok Hd Hv Ha Hr.
    assert (Hr' : forall s1, ok St s1 -> SimplifyStatesSpec.stays St s s1 ->
                    parts_read St Rs Xs s1 v ap_m dacc md)
      by (intros s1 Hok1 Hst1;
          exact (parts_read_later starts Rs Xs AK Fo s s1 v ap_m dacc md Hok
                   Hd Hv Hst1 Hr)).
    destruct v as [[[[[[[c args] rc] ec] aa] ra] pr] ck].
    destruct Ha as (Hc & Hargs & Hrc & Hec & Haa & Hra & Hpr & Hck).
    unfold call_reads.
    split; [apply (later_of_same s a _ c _ Hc); intros s1 Hok1 Hst1;
            exact (proj1 (Hr' s1 Hok1 Hst1)) |].
    split; [apply (later_of_same s a _ args _ Hargs); intros s1 Hok1 Hst1;
            exact (proj1 (proj2 (Hr' s1 Hok1 Hst1))) |].
    split; [apply (later_of_same s a _ rc _ Hrc); intros s1 Hok1 Hst1;
            destruct (Hr' s1 Hok1 Hst1) as (_ & _ & (k & Hk & _ & Hk2 & _) & _);
            exists k; split; assumption |].
    split; [apply (later_of_same s a _ ec _ Hec); intros s1 Hok1 Hst1;
            destruct (Hr' s1 Hok1 Hst1) as (_ & _ & _ & H4 & H5 & _);
            split;
            [ intros n s2 Hok2 Hst2 Hx2;
              eapply wp_weaken; [exact (H4 n s2 Hok2 Hst2 Hx2) | | ];
              [ intros h s3 [Hh _]; exact Hh | intros; exact I ]
            | exact H5 ] |].
    split; [apply (later_of_same s a _ aa _ Haa); intros s1 Hok1 Hst1;
            destruct (Hr' s1 Hok1 Hst1) as (_ & _ & _ & _ & _ & H6 & _);
            exact H6 |].
    split; [apply (later_of_same s a _ ra _ Hra); intros s1 Hok1 Hst1;
            destruct (Hr' s1 Hok1 Hst1) as (_ & _ & _ & _ & _ & _ & H7 & _);
            exact H7 |].
    apply (later_of_same s a _ ck _ Hck); intros s1 Hok1 Hst1;
      destruct (Hr' s1 Hok1 Hst1) as (_ & _ & _ & _ & _ & _ & _ & H8);
      exact H8.
  Qed.
End Reads.

(* ======================================================================== *)
(* 5. The walk of [simplify_apply_shared]                                   *)
(* ======================================================================== *)

(* The callee and the simple it is simplified to. *)
Definition callee_as (good : good_type) (tenv : TEm)
    (c c' : option FlambdaIdentifiers.simple) : Prop :=
  match c, c' with
  | Some a, Some b => FlambdaModelExitsSpec.simple_as good tenv a b
  | None, None => True
  | _, _ => False
  end.

(* WHAT [simplify_apply_shared] ANSWERS, at the state [s2] after it.
   Where it answers [Invalid], nothing. Where it answers [Ok]: the
   accumulator given; [s2] a state with [ok] that [s0] stays to, which
   holds the call answered and the type of the callee; parts of that
   call held, which its getters answer and which read as those of
   [ap_m] with the callee and the arguments replaced by simples that
   have their values ([callee_as], [simple_as]); and a type of the
   callee only where [ap_m] has a callee. *)
Definition shared_post (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings) (good : good_type)
    (s0 : ocaml_state) (dacc : DA.t) (ap_m : FlambdaApplyExpr.apply_expr)
    (tenv : TEm) (md : Kc -> FlambdaTermLanguage.handler_metadata)
    (r : SAE.simplify_apply_shared_result
           (tuple5 DA.t (option Simplify.decl.Flambda2_types.t) FApply.t
              (list Simplify.decl.Flambda2_types.t)
              (option Simplify.decl.Inlined_debuginfo.t))
           Simplify.decl.Flambda_arity.t_Unarized)
    (s2 : ocaml_state) : Prop :=
  match r with
  | SAE.Invalid _ => True
  | SAE.Ok (T5 d cty a1 _ _) =>
    d = dacc /\ ok St s2 /\ SimplifyStatesSpec.stays St s0 s2
    /\ held St s2 a1 /\ held St s2 cty
    /\ exists (v : parts) (c'_m : option FlambdaIdentifiers.simple)
         (args'_m : list FlambdaIdentifiers.simple),
         parts_are St s2 a1 v /\ held St s2 v
         /\ parts_read St Rs Xs s2 v (remade ap_m c'_m args'_m) dacc md
         /\ callee_as good tenv (FlambdaApplyExpr.ap_callee ap_m) c'_m
         /\ Forall2 (FlambdaModelExitsSpec.simple_as good tenv)
              (FlambdaApplyExpr.ap_args ap_m) args'_m
         /\ (forall t, cty = Some t -> FlambdaApplyExpr.ap_callee ap_m <> None)
  end.

Lemma canonical_as (good : good_type) (tenv : TEm) :
  forall (l l' : list FlambdaIdentifiers.simple),
    Forall2 (FlambdaTypingEnvRefinementSpec.canonical_in_terms tenv) l l' ->
    Forall2 (FlambdaModelExitsSpec.simple_as good tenv) l l'.
Proof.
  intros l l' H. induction H; constructor; [ | exact IHForall2].
  exact (simple_as_canonical good tenv _ _ H).
Qed.

Section Shared.
  Variable starts : run_start -> Prop.
  #[local] Abbreviation St := (record_states starts).
  Variables (Rs : ocaml_state -> readings) (Xs : ocaml_state -> expr_readings).
  Hypothesis AK : apply_kept_claims St Rs Xs.
  Hypothesis Fo : readings_follow St Rs.
  Variable good : good_type.

  Lemma held_normal (s : ocaml_state) :
    ok St s -> held St s Simplify.decl.Name_mode.normal.
  Proof.
    intro Hok.
    exact (held_of_constant list_of_record (simplify_start starts)
             (simplify_seed starts) (dcode_of Simplify.decl.Name_mode.t)
             Simplify.decl.Name_mode.normal s
             ltac:(in_values values_Name_mode) Hok).
  Qed.

  Lemma held_simples (s : ocaml_state) (r : SSd.simplify_simples_result) :
    ok St s -> held St s r -> held St s (SSd.simples r).
  Proof.
    intros Hok H.
    exact (held_of_ret_call list_of_record (simplify_start starts)
             (simplify_seed starts) (dcode_of SSd.simplify_simples_result)
             (dcode_of (list Simplify.decl.Simple.t))
             (fun r => SSd.simples r) r s
             ltac:(in_values values_Simplify_simple) Hok H).
  Qed.

  Lemma held_simple_tys (s : ocaml_state) (r : SSd.simplify_simples_result) :
    ok St s -> held St s r -> held St s (SSd.simple_tys r).
  Proof.
    intros Hok H.
    exact (held_of_ret_call list_of_record (simplify_start starts)
             (simplify_seed starts) (dcode_of SSd.simplify_simples_result)
             (dcode_of (list Simplify.decl.Flambda2_types.t))
             (fun r => SSd.simple_tys r) r s
             ltac:(in_values values_Simplify_simple) Hok H).
  Qed.

  Lemma held_forwarded (s : ocaml_state) a b :
    ok St s -> held St s (DEd.Forwarded_from_tuple a b) -> held St s (a, b).
  Proof.
    intros Hok H.
    exact (held_of_inverse list_of_record (simplify_start starts)
             (simplify_seed starts) (dcode_of DEd.forwarded_from_tuple)
             ltac:(let T := type of (a, b) in exact (dcode_of T))
             (fun r => match r with
                       | DEd.Forwarded_from_tuple x1 x2 => Some (x1, x2)
                       end)
             (DEd.Forwarded_from_tuple a b) (a, b) s
             ltac:(in_values values_Downwards_env) Hok H eq_refl).
  Qed.
End Shared.

Section Shared_walk.
  Variable starts : run_start -> Prop.
  #[local] Abbreviation St := (record_states starts).
  Variables (Rs : ocaml_state -> readings) (Xs : ocaml_state -> expr_readings).
  Hypothesis AK : apply_kept_claims St Rs Xs.
  Hypothesis Fo : readings_follow St Rs.
  Variable good : good_type.

  Lemma held_return (s : ocaml_state) (k : Kc) :
    ok St s ->
    held St s (Simplify.decl.Apply_expr.Result_continuation.Return k) ->
    held St s k.
  Proof.
    intros Hok H.
    exact (held_of_inverse list_of_record (simplify_start starts)
             (simplify_seed starts)
             (dcode_of Simplify.decl.Apply_expr.Result_continuation.t)
             (dcode_of Kc)
             (fun r => match r with
                       | Simplify.decl.Apply_expr.Result_continuation.Return
                           x1 => Some x1
                       | _ => None
                       end)
             (Simplify.decl.Apply_expr.Result_continuation.Return k) k s
             ltac:(in_values values_Apply_expr) Hok H eq_refl).
  Qed.

  Lemma shared_wp (dacc : DA.t) (ap : FApply.t)
      (ap_m : FlambdaApplyExpr.apply_expr) (tenv : TEm)
      (md : Kc -> FlambdaTermLanguage.handler_metadata) (s1 s0 : ocaml_state)
      (n : nat) :
    ok St s0 -> SimplifyStatesSpec.stays St s1 s0 -> held St s0 (dacc, ap) ->
    call_reads St Rs Xs s1 ap ap_m ->
    kept_class St Xs s1 dacc tenv md ap ap_m ->
    accumulator_reads (Rs s0) dacc tenv ->
    wp (SAE.simplify_apply_shared dacc ap)
      (shared_post St Rs Xs good s0 dacc ap_m tenv md) any_exn n s0.
  Proof.
    intros Hok0 H10 Hh0 CR KC Hacc0.
    pose proof (p_Lr starts) as L.
    destruct CR as (Rc & Ra & Rk & Re & Raa & Rra & Rck).
    destruct KC as (Kck & Kmem & _ & Kret & Kexn).
    held_split L.
    assert (Hnm : held St s0 Simplify.decl.Name_mode.normal)
      by exact (held_normal starts s0 Hok0).
    assert (Hacc : forall sx, SimplifyStatesSpec.stays St s0 sx ->
                     accumulator_reads (Rs sx) dacc tenv)
      by (intros sx Hst;
          exact (ak_acc_env_follows _ _ _ AK s0 sx dacc tenv Hok0
                   ltac:(assumption) Hst Hacc0)).
    unfold SAE.simplify_apply_shared. cbv beta iota zeta.
    go L (k_callee starts ap) with (later_wp _ _ _ _ _ _ _ Rc) as c sa Hc.
    match goal with
    | |- wp (bind _ ?k) ?Q _ _ _ =>
        assert (Hrest :
          forall (p : option Simplify.decl.Flambda2_types.t
                      * option Simplify.decl.Simple.t)
            (sx : ocaml_state) (c'_m : option FlambdaIdentifiers.simple),
            ok St sx -> SimplifyStatesSpec.stays St s0 sx ->
            held St sx p -> callee_reads (Rs sx) (snd p) c'_m ->
            callee_as good tenv (FlambdaApplyExpr.ap_callee ap_m) c'_m ->
            (forall t, fst p = Some t -> FlambdaApplyExpr.ap_callee ap_m <> None)
            -> wp (k p) Q any_exn n sx)
    end.
    { intros [cty_o c'_o] sx c'_m Hokx Hstx Hhp Hcr Hca Hcty.
      cbv beta iota. cbn [fst snd] in Hcr, Hcty.
      assert (Hgx : grows St s0 sx)
        by exact (grows_of_stays starts s0 sx Hok0 Hstx).
      pose proof Hhp as Hhp'. held_split L.
      go L (k_args starts ap) with (later_wp _ _ _ _ _ _ _ Ra)
        as args sc Hargs.
      assert (Hma : Forall
                      (fun s_m =>
                         FlambdaTypingEnv.Typing_env.mem_simple
                           (Some FlambdaBindingTime.Name_mode.normal) tenv s_m
                         = true)
                      (FlambdaApplyExpr.ap_args ap_m))
        by exact (proj2 (proj1 (Forall_app _ _ _) Kmem)).
      go L (k_simplify_simples starts dacc args)
        with (ok_wp _ _ _ _ _ _ (ak_simplify_simples _ _ _ AK dacc args))
        as r sd Hr.
      destruct (Hr tenv (FlambdaApplyExpr.ap_args ap_m)
                  (Hacc sc ltac:(stays_chain L)) Hargs Hma)
        as (cs_m & Hcs & Hcan).
      assert (Hhs : held St sd (SSd.simples r))
        by (apply held_simples; assumption).
      assert (Hht : held St sd (SSd.simple_tys r))
        by (apply held_simple_tys; assumption).
      destruct r as [simples tys]. cbn [SSd.simples SSd.simple_tys] in *.
      cbv beta iota.
      go L (k_mk_ref starts false) as km se.
      unfold seq. walk_assoc.
      go L (k_args_arity starts ap) as aa0 sf.
      go L (k_unarize starts aa0) as ks sg.
      go L (k_kind_check starts ap km ks tys) as u sh.
      go L (k_get starts km) as b si.
      destruct b.
      { cbv iota.
        repeat (apply wp_bind_any; intros ? ?).
        apply wp_ret_at. exact I. }
      cbv iota.
      walk_assoc.
      go L (k_inlining_state starts ap) as ist0 sj.
      go L (k_da_denv starts dacc) as denv0 sk.
      go L (k_get_inlining_state starts denv0) as ist1 sl.
      go L (k_combine starts ist1 ist0) as ist sm.
      go L (k_inlined starts ap) as inl so.
      match goal with
      | |- wp (bind _ ?k) ?Q _ _ _ =>
          assert (Hrest2 :
            forall (q : Simplify.decl.Inlined_attribute.t
                        * option Simplify.decl.Inlined_debuginfo.t)
              (sy : ocaml_state),
              ok St sy -> SimplifyStatesSpec.stays St so sy ->
              held St sy q -> wp (k q) Q any_exn n sy)
      end.
      { intros [inl' iff] sy Hoky Hsty Hhq. cbv beta iota.
        assert (Hgy : grows St so sy)
          by exact (grows_of_stays starts so sy ltac:(assumption) Hsty).
        held_split L.
        walk_assoc.
        go L (k_relative_history starts ap) as rh0 ta.
        go L (k_da_denv starts dacc) as denv2 tb.
        go L (k_de_relative_history starts denv2) as rh1 tc.
        go L (k_concat starts rh1 rh0) as rh td.
        go L (k_position starts ap) as pos te.
        go L (k_probe starts ap) as pr tf.
        go L (k_dbg starts ap) as dbg0 tg.
        go L (k_da_denv starts dacc) as denv3 th.
        go L (k_add_inlined_debuginfo starts denv3 dbg0) as dbg ti.
        go L (k_return_mode starts ap) as rm tj.
        go L (k_call_kind starts ap) with (later_wp _ _ _ _ _ _ _ Rck)
          as ck tk Hck.
        go L (k_return_arity starts ap) with (later_wp _ _ _ _ _ _ _ Rra)
          as ra tl Hra.
        go L (k_args_arity starts ap) with (later_wp _ _ _ _ _ _ _ Raa)
          as aa tm Haa.
        go2 L (k_exn_continuation starts ap)
          with (later_wp _ _ _ _ _ _ _ Re) and (later_wp _ _ _ _ _ _ _ Kexn)
          as ec tn He1 He2.
        go2 L (k_continuation starts ap)
          with (later_wp _ _ _ _ _ _ _ Rk) and (later_wp _ _ _ _ _ _ _ Kret)
          as rc to Hk1 Hk2.
        go L (k_create starts c'_o rc ec simples aa ra ck rm dbg inl' ist pr
                pos rh)
          with (ok_wp _ _ _ _ _ _
                  (ak_create _ _ _ AK c'_o rc ec simples aa ra ck rm dbg inl'
                     ist pr pos rh))
          as a1 tz Hcp.
        apply wp_ret_at. cbn [shared_post].
        destruct Hk1 as (k & -> & Hk1c).
        destruct He1 as [He1a He1b].
        assert (Hkh : held St to k)
          by (apply held_return; [assumption | hs L]).
        split; [reflexivity |].
        split; [assumption |].
        split; [stays_chain L |].
        split; [hs L |].
        split; [hs L |].
        exists (c'_o, simples,
                Simplify.decl.Apply_expr.Result_continuation.Return k,
                ec, aa, ra, pr, ck), c'_m, cs_m.
        split; [exact Hcp |].
        split; [hs L |].
        split.
        { unfold parts_read, remade. cbn [FlambdaApplyExpr.ap_callee
            FlambdaApplyExpr.ap_args FlambdaApplyExpr.ap_continuation
            FlambdaApplyExpr.ap_exn_continuation FlambdaApplyExpr.ap_exn_extra_args
            FlambdaApplyExpr.ap_args_arity FlambdaApplyExpr.ap_return_arity
            FlambdaApplyExpr.ap_call_kind].
          split.
          { apply (callee_reads_later starts Rs Fo sx tz c'_o c'_m Hcr);
              [stays_chain L | hs L]. }
          split.
          { apply (args_reads_later starts Rs Fo sd tz simples cs_m Hcs);
              [stays_chain L | hs L]. }
          split.
          { exists k. split; [reflexivity |].
            split; [hs L |].
            split.
            - rewrite (ak_cont_follows _ _ _ AK to tz k ltac:(assumption) Hkh
                         ltac:(stays_chain L)).
              exact Hk1c.
            - apply (handler_takes_later starts Rs Xs AK to tz dacc k);
                [assumption | hs L | stays_chain L | exact (Hk2 k eq_refl)]. }
          split.
          { exact (later_ok_later' St L tn tz ec _ _ ltac:(stays_chain L)
                     (later_ok_conj St tn ec _ _ _ He1a He2)). }
          split.
          { exact (later_ok_later' St L tn tz ec _ _ ltac:(stays_chain L)
                     He1b). }
          split.
          { exact (later_ok_later' St L tm tz aa _ _ ltac:(stays_chain L)
                     Haa). }
          split.
          { exact (later_ok_later' St L tl tz ra _ _ ltac:(stays_chain L)
                     Hra). }
          exact Hck. }
        split; [exact Hca |].
        split; [exact (canonical_as good tenv _ _ Hcan) |].
        exact Hcty. }
      destruct inl; cbv iota;
        try (match goal with
             | |- wp (bind (ret ?q) _) _ _ _ _ =>
                 apply wp_ret_bind; apply (Hrest2 q);
                 [ assumption | stays_chain L | hs L ]
             end).
      walk_assoc.
      go L (k_da_denv starts dacc) as denv1 sp.
      go L (k_inlined_attribute_to_forward starts denv1) as o sq.
      destruct o as [[a b] |]; cbv iota;
        match goal with
        | |- wp (bind (ret ?q) _) _ _ _ _ =>
            apply wp_ret_bind; apply (Hrest2 q);
            try (assumption || stays_chain L)
        end.
      - held_unsome.
        match goal with
        | H : held St sq (DEd.Forwarded_from_tuple a b) |- _ =>
            pose proof (held_forwarded starts sq a b ltac:(assumption) H)
        end.
        hs L.
      - hs L. }
    destruct c as [callee |].
    - held_unsome.
      destruct (FlambdaApplyExpr.ap_callee ap_m) as [c_m |] eqn:Ecm;
        [ | contradiction].
      assert (Hmc : FlambdaTypingEnv.Typing_env.mem_simple
                      (Some FlambdaBindingTime.Name_mode.normal) tenv c_m
                    = true).
      { unfold FlambdaApplyExpr.callee_simples in Kmem. rewrite Ecm in Kmem.
        exact (Forall_inv Kmem). }
      go L (k_simplify_simple starts dacc callee
              Simplify.decl.Name_mode.normal)
        with (ok_wp _ _ _ _ _ _
                (ak_simplify_simple _ _ _ AK dacc callee
                   Simplify.decl.Name_mode.normal))
        as x sb Hx.
      destruct (Hx tenv c_m eq_refl (Hacc sa ltac:(stays_chain L)) Hc Hmc)
        as (c0'_m & Hr1 & Hcan).
      destruct x as [cty callee']. cbv beta iota. apply wp_ret_bind.
      apply (Hrest (Some cty, Some callee') sb (Some c0'_m));
        [ assumption | stays_chain L | hs L | exact Hr1 | | ].
      + cbn. exact (simple_as_canonical good tenv _ _ Hcan).
      + intros t _. discriminate.
    - destruct (FlambdaApplyExpr.ap_callee ap_m) as [c_m |] eqn:Ecm;
        [ contradiction | ].
      cbv beta iota. apply wp_ret_bind.
      apply (Hrest (None, None) sa None);
        [ assumption | stays_chain L | hs L | exact I | exact I | ].
      intros t Ht. discriminate.
  Qed.
End Shared_walk.

(* ======================================================================== *)
(* 6. The walk of the call kept                                             *)
(* ======================================================================== *)

(* THE USE OF THE MODEL'S RULE OF A CALL [ap_m] AT TYPES, by its
   continuation [c], for a handler with this metadata: at variables all
   different that [tenv] does not know, of the kinds of the handler,
   and types fit for them ([types_fit]) none obviously bottom, which
   the values of the exits by [c] that the handler accepts have
   ([exits_satisfy]), the use at [typed_params_env] with the variables
   as the arguments. *)
Definition declared_use (tenv : TEm) (ap_m : FlambdaApplyExpr.apply_expr)
    (c : FlambdaIdentifiers.continuation)
    (metadata : FlambdaTermLanguage.handler_metadata)
    (use : TEm * list FlambdaIdentifiers.simple) : Prop :=
  exists (params : list (FlambdaIdentifiers.variable
                         * FlambdaKind.flambda_kind))
    (ts : list FlambdaTypeGrammar.flambda_type),
    FlambdaContainerTypesSpec.distinct (map fst params) = true
    /\ (forall x : FlambdaIdentifiers.variable,
          In x (map fst params) ->
          FlambdaTypingEnv.Typing_env.mem None tenv
            (FlambdaTypeGrammar.Name_var x)
          = false)
    /\ map snd params = FlambdaTermLanguage.hm_params_kinds metadata
    /\ types_fit ts (map snd params)
    /\ Forall
         (fun t : FlambdaTypeGrammar.flambda_type =>
            FlambdaTypeGrammar.is_obviously_bottom t = false)
         ts
    /\ exits_satisfy tenv ap_m c metadata ts
    /\ use
       = (typed_params_env tenv params ts,
          map FlambdaIdentifiers.Var (map fst params)).

(* WHAT IS HANDED TO [down_to_up], at the state [sF], of the call kept
   walked from [st]: [sF] a state with [ok] that [st] stays to, which
   holds the accumulator [d] and the simplified expression [se]; two
   continuations held there that read as the two of [ap_m]; for every
   continuation, its uses read at [st] read in [d] at [sF] with new
   uses in front, each a [declared_use], at least one for each of the
   two; and [se] has the data [apply_kept_data]. *)
Definition handed (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings) (good : good_type)
    (st : ocaml_state) (dacc : DA.t) (ap_m : FlambdaApplyExpr.apply_expr)
    (tenv : TEm) (md : Kc -> FlambdaTermLanguage.handler_metadata)
    (d : DA.t) (se : Simplify.decl.Simplified_expr.t) (sF : ocaml_state)
    : Prop :=
  ok St sF /\ SimplifyStatesSpec.stays St st sF /\ held St sF (d, se)
  /\ (exists kr ke : Kc,
        held St sF kr /\ held St sF ke
        /\ cont_of (Xs sF) kr = FlambdaApplyExpr.ap_continuation ap_m
        /\ cont_of (Xs sF) ke = FlambdaApplyExpr.ap_exn_continuation ap_m
        /\ forall (k : Kc) (u : uses_type),
             uses_read_wide (Rs st) (Xs st) dacc k u ->
             exists new : uses_type,
               uses_read_wide (Rs sF) (Xs sF) d k (new ++ u)
               /\ Forall (declared_use tenv ap_m (cont_of (Xs sF) k) (md k))
                    new
               /\ (k = kr -> new <> [])
               /\ (k = ke -> new <> []))
  /\ apply_kept_data St Rs Xs good sF tenv ap_m se.

Section Kept_walk.
  Variable starts : run_start -> Prop.
  #[local] Abbreviation St := (record_states starts).
  Variables (Rs : ocaml_state -> readings) (Xs : ocaml_state -> expr_readings).
  Hypothesis AK : apply_kept_claims St Rs Xs.
  Hypothesis Fo : readings_follow St Rs.
  Variable good : good_type.

  (* Two continuations are one or two: by their readings at a state. *)
  Lemma k_dec (s : ocaml_state) (k k' : Kc) : k = k' \/ k <> k'.
  Proof.
    destruct (Pos.eq_dec (cont_of (Xs s) k) (cont_of (Xs s) k')) as [E | E].
    - left. exact (ak_cont_injective _ _ _ AK s k k' E).
    - right. intro H. apply E. rewrite H. reflexivity.
  Qed.

  Lemma types_reads_later (s s' : ocaml_state)
      (tys : list Simplify.decl.Flambda2_types.t)
      (ts : list FlambdaTypeGrammar.flambda_type) :
    Forall2 (type_reads (Rs s)) tys ts -> SimplifyStatesSpec.stays St s s' ->
    held St s tys -> Forall2 (type_reads (Rs s')) tys ts.
  Proof.
    intros H Hst. induction H as [| t k l ks Ht Hl IH]; intro Hh.
    - constructor.
    - destruct Hh as [Hht Hhl]. constructor.
      + exact (type_reads_later St Rs Fo s s' t _ Ht Hst Hht).
      + exact (IH Hhl).
  Qed.

  Lemma types_read_later (s s' : ocaml_state)
      (tys : list Simplify.decl.Flambda2_types.t)
      (kinds : list FlambdaKind.flambda_kind)
      (ts : list FlambdaTypeGrammar.flambda_type) :
    types_read (Rs s) tys kinds ts -> SimplifyStatesSpec.stays St s s' ->
    held St s tys -> types_read (Rs s') tys kinds ts.
  Proof.
    intros [H Hk] Hst Hh. split; [| exact Hk].
    exact (types_reads_later s s' tys ts H Hst Hh).
  Qed.

  (* The parts that [same_parts] carries. *)
  Lemma parts_are_moved (s0 s s' : ocaml_state) (a a' : FApply.t)
      (v : parts) (ck : Simplify.decl.Call_kind.t) :
    parts_are St s0 a v -> SimplifyStatesSpec.stays St s0 s ->
    same_parts St s a s' a' (eq ck) ->
    (let '(_, _, _, _, _, _, _, ck0) := v in ck0 = ck) ->
    parts_are St s' a' v.
  Proof.
    pose proof (p_Lr starts) as L.
    destruct v as [[[[[[[c args] rc] ec] aa] ra] pr] ck0].
    intros (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8) H0s
      (G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8) Eck.
    subst ck0.
    split; [exact (G1 _ (later_same_later St L s0 s a _ _ H0s H1)) |].
    split; [exact (G2 _ (later_same_later St L s0 s a _ _ H0s H2)) |].
    split; [exact (G3 _ (later_same_later St L s0 s a _ _ H0s H3)) |].
    split; [exact (G4 _ (later_same_later St L s0 s a _ _ H0s H4)) |].
    split; [exact (G5 _ (later_same_later St L s0 s a _ _ H0s H5)) |].
    split; [exact (G6 _ (later_same_later St L s0 s a _ _ H0s H6)) |].
    split; [exact (G7 _ (later_same_later St L s0 s a _ _ H0s H7)) |].
    exact G8.
  Qed.
End Kept_walk.

Section Tu.
  Variable starts : run_start -> Prop.
  #[local] Abbreviation St := (record_states starts).
  Variables (Rs : ocaml_state -> readings) (Xs : ocaml_state -> expr_readings).
  Hypothesis AK : apply_kept_claims St Rs Xs.
  Hypothesis Fo : readings_follow St Rs.
  Hypothesis RT : call_results_typed St Rs Xs.
  Variable good : good_type.

  (* The types recorded hold of the values of the exits that the
     handler accepts: of values that have the types given and are of
     the subkinds, as many as the types recorded ([meet_kept]). *)
  Lemma meet_kept_values (statics : FlambdaValueSpec.static_env)
      (valuation : FlambdaSemanticsStateSpec.env) :
    forall vs tgs sks ts,
      Forall2
        (fun v t => FlambdaTypeMeaningSpec.type_satisfied statics valuation v t)
        vs tgs ->
      FlambdaSubkindSpec.values_of_subkinds statics vs sks = true ->
      meet_kept tgs sks ts -> length ts = length vs ->
      Forall2
        (fun v t => FlambdaTypeMeaningSpec.type_satisfied statics valuation v t)
        vs ts.
  Proof.
    induction vs as [| v vs IH]; intros tgs sks ts Hvt Hsub Hmk Hlen.
    - destruct ts; [constructor | discriminate].
    - inversion Hvt as [| ? tg ? tgs' Hv Hvs]; subst.
      destruct sks as [| sk sks].
      + unfold meet_kept in Hmk. cbn in Hmk. inversion Hmk; subst.
        discriminate.
      + cbn in Hsub. apply andb_prop in Hsub. destruct Hsub as [Hs1 Hs2].
        unfold meet_kept in Hmk. cbn in Hmk.
        inversion Hmk as [| ? t ? ts' Ht Hts]; subst.
        constructor.
        * exact (Ht statics valuation v Hv Hs1).
        * apply (IH tgs' sks ts' Hvs Hs2 Hts). cbn in Hlen. lia.
  Qed.

  Lemma exits_satisfy_of (tenv : TEm) (ap : FlambdaApplyExpr.apply_expr)
      (k : FlambdaIdentifiers.continuation) (md : FlambdaTermLanguage.handler_metadata)
      (tgs ts : list FlambdaTypeGrammar.flambda_type) :
    returns_satisfy tenv ap k tgs ->
    meet_kept tgs (FlambdaTermLanguage.hm_params_subkinds md) ts ->
    length ts = length (FlambdaTermLanguage.hm_params_kinds md) ->
    exits_satisfy tenv ap k md ts.
  Proof.
    intros Hr Hmk Hlen good' vars statics hp rd w valuation Hst Hcl Hrange
      Hex Ek Hkinds Hsub.
    apply (meet_kept_values _ _ _ tgs (FlambdaTermLanguage.hm_params_subkinds md));
      [exact (Hr good' vars statics hp rd w valuation Hst Hcl Hrange Hex Ek)
      | exact Hsub | exact Hmk | ].
    rewrite Hlen, <- Hkinds, length_map. reflexivity.
  Qed.

  Lemma types_fit_length (ts : list FlambdaTypeGrammar.flambda_type)
      (kinds : list FlambdaKind.flambda_kind) :
    types_fit ts kinds -> length ts = length kinds.
  Proof. intro H. exact (Forall2_length H). Qed.

  Lemma held_non_inlinable (s : ocaml_state) :
    ok St s ->
    held St s (Simplify.decl.Continuation_use_kind.Non_inlinable true).
  Proof.
    intro Hok.
    exact (held_of_ret_call list_of_record (simplify_start starts)
             (simplify_seed starts) (dcode_of bool)
             (dcode_of Simplify.decl.Continuation_use_kind.t)
             (fun p => Simplify.decl.Continuation_use_kind.Non_inlinable p)
             true s ltac:(in_values values_Continuation_use_kind) Hok I).
  Qed.

  Lemma held_before_simplify (s : ocaml_state) :
    ok St s -> held St s Simplify.decl.Inlining_report.Pass.Before_simplify.
  Proof.
    intro Hok.
    exact (held_of_constant list_of_record (simplify_start starts)
             (simplify_seed starts)
             (dcode_of Simplify.decl.Inlining_report.Pass.t)
             Simplify.decl.Inlining_report.Pass.Before_simplify s
             ltac:(in_values values_Inlining_report) Hok).
  Qed.

  Lemma held_unused_unknown (s : ocaml_state) :
    ok St s ->
    held St s
      Simplify.decl.Inlined_attribute.Use_info
        .Unused_because_function_unknown.
  Proof.
    intro Hok.
    exact (held_of_constant list_of_record (simplify_start starts)
             (simplify_seed starts)
             (dcode_of Simplify.decl.Inlined_attribute.Use_info.t)
             Simplify.decl.Inlined_attribute.Use_info
               .Unused_because_function_unknown s
             ltac:(in_values values_Inlined_attribute) Hok).
  Qed.

  Lemma held_ck_unknown_arity (s : ocaml_state) :
    ok St s ->
    held St s Simplify.decl.Call_kind.indirect_function_call_unknown_arity.
  Proof.
    intro Hok.
    exact (held_of_constant list_of_record (simplify_start starts)
             (simplify_seed starts) (dcode_of Simplify.decl.Call_kind.t)
             Simplify.decl.Call_kind.indirect_function_call_unknown_arity s
             ltac:(in_values values_Call_kind) Hok).
  Qed.

  Lemma held_or_unknown (s : ocaml_state) :
    ok St s ->
    held St s
      (@Simplify.decl.Or_unknown.Unknown Simplify.decl.Code_id.Set_.t).
  Proof.
    intro Hok.
    exact (held_of_constant list_of_record (simplify_start starts)
             (simplify_seed starts)
             (dcode_of (Simplify.decl.Or_unknown.t
                          Simplify.decl.Code_id.Set_.t))
             Simplify.decl.Or_unknown.Unknown s
             ltac:(in_values values_Or_unknown) Hok).
  Qed.

  Lemma parts_are_later (s s' : ocaml_state) (a : FApply.t) (v : parts) :
    SimplifyStatesSpec.stays St s s' -> parts_are St s a v ->
    parts_are St s' a v.
  Proof.
    pose proof (p_Lr starts) as L.
    destruct v as [[[[[[[c args] rc] ec] aa] ra] pr] ck].
    intros Hst (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8).
    repeat split; eapply later_same_later; eassumption.
  Qed.

  Lemma tu_wp (dacc : DA.t) (a1 : FApply.t)
      (call : Simplify.decl.Call_kind.Function_call.t)
      (dtu : Simplify.decl.Simplify_common.down_to_up
               Simplify.decl.Simplified_expr.t)
      (Q : Simplify.decl.Simplified_expr.t * DA.t -> ocaml_state -> Prop)
      (v : parts) (ap_m : FlambdaApplyExpr.apply_expr)
      (c_m c0_m : FlambdaIdentifiers.simple)
      (args'_m : list FlambdaIdentifiers.simple) (tenv : TEm)
      (md : Kc -> FlambdaTermLanguage.handler_metadata) (st : ocaml_state)
      (n : nat) :
    ok St st -> held St st (dacc, a1) -> held St st v -> parts_are St st a1 v ->
    parts_read St Rs Xs st v (remade ap_m (Some c0_m) args'_m) dacc md ->
    FlambdaApplyExpr.ap_callee ap_m = Some c_m ->
    FlambdaModelExitsSpec.simple_as good tenv c_m c0_m ->
    Forall2 (FlambdaModelExitsSpec.simple_as good tenv)
      (FlambdaApplyExpr.ap_args ap_m) args'_m ->
    accumulator_reads (Rs st) dacc tenv ->
    (let '(_, _, _, _, _, _, _, ck) := v in
     ck = Simplify.decl.Call_kind.Function call) ->
    (forall d se sF,
       handed St Rs Xs good st dacc ap_m tenv md d se sF ->
       wp (dtu d se) Q any_exn n sF) ->
    wp (SAE.simplify_function_call_where_callee's_type_unavailable dacc a1
          call dtu) Q any_exn n st.
  Proof.
    intros Hok Hh Hv Hpa Hpr Ecm Hc0 Hargs Hacc Eck Hdtu.
    pose proof (p_Lr starts) as L.
    pose proof (call_reads_of_parts starts Rs Xs AK Fo st a1 v _ dacc md Hok
                  ltac:(hs L) Hv Hpa Hpr) as CRa.
    destruct (RT st a1 _ ap_m tenv CRa
                ltac:(repeat split; reflexivity)) as [RTr RTe].
    pose proof Hv as Hv0.
    destruct v as [[[[[[[c args] rc] ec] aa] ra] pr] ck].
    cbn in Eck. subst ck.
    destruct Hpa as (Pc & Pargs & Prc & Pec & Paa & Pra & Ppr & Pck).
    destruct Hpr as (Rc & Rargs & (kr & -> & Hkr & Ckr & Tkr) & Rexh & Rexa
                     & Raa & Rra & Rck).
    held_split L.
    unfold SAE.simplify_function_call_where_callee's_type_unavailable,
      SAE.fail_if_probe.
    cbv beta iota zeta. unfold seq. walk_assoc.
    (* The probe. *)
    go L (k_probe starts a1) with (same_wp _ _ _ _ _ _ _ Ppr)
      as p0 sa Hp0.
    destruct Hp0 as [<- ->].
    destruct pr as [pr0 |].
    { cbv iota. unfold fatal_errorf2. apply wp_fatal_bind. }
    cbv iota. apply wp_ret_bind.
    (* The environment. *)
    go L (k_da_denv starts dacc)
      with (ok_wp _ _ _ _ _ _ (ak_denv _ _ _ AK dacc)) as denv sb Hdenv.
    specialize (Hdenv tenv Hacc).
    (* The report of the decision. *)
    walk_assoc.
    go L (k_de_are_rebuilding_terms starts denv) as art sc.
    go L (k_do_rebuild_terms starts art) as b sd.
    match goal with
    | |- wp (bind _ ?k) _ _ _ _ =>
        assert (HR : forall (u : unit) (sx : ocaml_state),
                  ok St sx -> SimplifyStatesSpec.stays St sd sx ->
                  wp (k u) Q any_exn n sx)
    end.
    2: { destruct b; cbv iota.
         - assert (Hbs : held St sd
                           Simplify.decl.Inlining_report.Pass
                             .Before_simplify)
             by (apply held_before_simplify; assumption).
           go L (k_inlining_history_tracker starts denv) as tr se.
           go L (k_record_unknown starts tr a1
                   Simplify.decl.Inlining_report.Pass.Before_simplify tt)
             as u sx.
           apply (HR u); [assumption | stays_chain L].
         - apply wp_ret_bind. apply (HR tt); [assumption | stays_chain L]. }
    intros u0 sx Hokx Hstx. cbv beta.
    assert (Hgx : grows St sd sx)
      by exact (grows_of_stays starts sd sx ltac:(assumption) Hstx).
    walk_assoc.
    (* The use of the return continuation. *)
    go L (k_continuation starts a1) with (same_wp _ _ _ _ _ _ _ Prc)
      as rc0 se Hrc0.
    destruct Hrc0 as [<- ->]. cbv iota. walk_assoc.
    go L (k_return_arity starts a1) with (same_wp _ _ _ _ _ _ _ Pra)
      as ra0 sf Hra0.
    destruct Hra0 as [<- ->].
    go L (k_machine_width starts denv) as w sg.
    go L (k_return_mode starts a1) as rm sh.
    go L (k_as_type starts rm) as mode si.
    go2 L (k_unknown_types starts (Some mode) w ra)
      with (ok_wp _ _ _ _ _ _ (ak_unknown_types _ _ _ AK (Some mode) w ra))
      and (later_wp _ _ _ _ _ _ _ (RTr ra Pra (Some mode) w))
      as tys sj Htys Hret.
    specialize (Htys _ (later_ok_later' St L st si ra _ _ ltac:(stays_chain L)
                          Rra)).
    destruct Htys as [tgs Htys].
    pose proof (Hret tgs (proj1 Htys)) as Hrs.
    cbn [remade FlambdaApplyExpr.ap_return_arity] in Htys, Tkr.
    assert (Hni : held St sj
                    (Simplify.decl.Continuation_use_kind.Non_inlinable
                       true))
      by (apply held_non_inlinable; assumption).
    go L (k_record_use starts dacc kr
            (Simplify.decl.Continuation_use_kind.Non_inlinable true) denv
            tys)
      with (ok_wp _ _ _ _ _ _ (ak_record_use _ _ _ AK dacc kr denv tys))
      as r1 sk HR1.
    destruct HR1 as (HR1o & HR1e & HR1a & HR1k).
    assert (Hu1 :
      forall (k : Kc) (u : uses_type),
        uses_read_wide (Rs st) (Xs st) dacc k u ->
        exists new : uses_type,
          uses_read_wide (Rs sk) (Xs sk) (fst r1) k (new ++ u)
          /\ (forall use, In use new ->
                k = kr
                /\ declared_use tenv ap_m (FlambdaApplyExpr.ap_continuation ap_m)
                     (md k) use)
          /\ (k = kr -> new <> [])).
    { intros k u Hu.
      pose proof (ak_uses_follow _ _ _ AK st sj dacc k ltac:(assumption)
                    ltac:(hs L) ltac:(stays_chain L) u Hu) as Hu'.
      destruct (k_dec starts Rs Xs AK sj k kr) as [-> | Hne].
      - destruct (fresh_params_exist tenv
                    (FlambdaArity.unarize
                       (FlambdaApplyExpr.ap_return_arity ap_m)))
          as (params & Hsnd & Hdis & Hfr).
        destruct (HR1k tenv (md kr) _ u params tgs
                   (ak_denv_env_follows _ _ _ AK sb sj denv tenv
                      ltac:(assumption) ltac:(assumption)
                      ltac:(stays_chain L) Hdenv)
                   Htys
                   (handler_takes_later starts Rs Xs AK st sj dacc kr _ _
                      Hok ltac:(assumption) ltac:(stays_chain L) Tkr)
                   Hu' Hsnd Hdis Hfr)
          as (ts & Hfit & Hnb & Hmk & Hnu).
        exists [(typed_params_env tenv params ts,
                 map FlambdaIdentifiers.Var (map fst params))].
        split; [exact Hnu |].
        split; [ | intros _; discriminate].
        intros use [<- | []]. split; [reflexivity |].
        destruct Tkr as (_ & Tk).
        exists params, ts.
        split; [exact Hdis |]. split; [exact Hfr |].
        split; [rewrite Hsnd; symmetry; exact Tk |].
        split; [rewrite Hsnd; exact Hfit |].
        split; [exact Hnb |].
        split; [ | reflexivity].
        apply (exits_satisfy_of tenv ap_m _ (md kr) tgs ts Hrs Hmk).
        rewrite (types_fit_length _ _ Hfit), Tk. reflexivity.
      - exists []. split; [exact (HR1o k Hne u Hu') |].
        split; [intros use [] | intro E; contradiction]. }
    destruct r1 as [d1 uid]. cbn [fst snd] in *. cbv beta iota.
    held_split L.
    apply wp_ret_bind. cbv beta iota. walk_assoc.
    (* The use of the exception continuation. *)
    go L (k_exn_continuation starts a1) with (same_wp _ _ _ _ _ _ _ Pec)
      as ec0 sl Hec0.
    destruct Hec0 as [<- ->].
    go2 L (k_exn_arity starts ec)
      with (ok_wp _ _ _ _ _ _ (ak_exn_arity _ _ _ AK ec))
      and (later_wp _ _ _ _ _ _ _ (RTe ec Pec)) as ea sm Hea Hre1.
    specialize (Hea (FlambdaApplyExpr.ap_exn_extra_args ap_m)
                  (later_ok_later' St L st sk ec _ _ ltac:(stays_chain L)
                     Rexa)).
    assert (Hacc1 : accumulator_reads (Rs sk) d1 tenv)
      by exact (HR1e tenv (ak_acc_env_follows _ _ _ AK st sj dacc tenv Hok
                             ltac:(assumption) ltac:(stays_chain L) Hacc)).
    go L (k_da_denv starts d1)
      with (ok_wp _ _ _ _ _ _ (ak_denv _ _ _ AK d1)) as denv1 so Hd1.
    go L (k_machine_width starts denv1) as w1 sp.
    go2 L (k_unknown_types starts None w1 ea)
      with (later_wp _ _ _ _ _ _ _ (Hea w1))
      and (later_wp _ _ _ _ _ _ _ (Hre1 w1)) as tys_e sq Htye Hrete.
    destruct Htye as [tge Htye].
    pose proof (Hrete tge (proj1 Htye)) as Hrse.
    go L (k_da_denv starts d1)
      with (ok_wp _ _ _ _ _ _ (ak_denv _ _ _ AK d1)) as denv2 sr Hd2.
    specialize (Hd2 tenv (ak_acc_env_follows _ _ _ AK sk sq d1 tenv
                            ltac:(assumption) ltac:(assumption)
                            ltac:(stays_chain L) Hacc1)).
    go L (k_exn_continuation starts a1) with (same_wp _ _ _ _ _ _ _ Pec)
      as ec1 ss Hec1.
    destruct Hec1 as [<- ->].
    go L (k_exn_handler starts ec)
      with (later_wp _ _ _ _ _ _ _ Rexh) as h stt Hh1.
    destruct Hh1 as [Ch Th].
    cbn [remade FlambdaApplyExpr.ap_exn_continuation
           FlambdaApplyExpr.ap_exn_extra_args] in Ch, Th.
    assert (Hni2 : held St stt
                     (Simplify.decl.Continuation_use_kind.Non_inlinable
                        true))
      by (apply held_non_inlinable; assumption).
    go L (k_record_use starts d1 h
            (Simplify.decl.Continuation_use_kind.Non_inlinable true)
            denv2 tys_e)
      with (ok_wp _ _ _ _ _ _ (ak_record_use _ _ _ AK d1 h denv2 tys_e))
      as r2 su HR2.
    destruct HR2 as (HR2o & HR2e & HR2a & HR2k).
    assert (Hu2 :
      forall (k : Kc) (u : uses_type),
        uses_read_wide (Rs st) (Xs st) dacc k u ->
        exists new : uses_type,
          uses_read_wide (Rs su) (Xs su) (fst r2) k (new ++ u)
          /\ (forall use, In use new ->
                (k = kr
                 /\ declared_use tenv ap_m (FlambdaApplyExpr.ap_continuation ap_m)
                      (md k) use)
                \/ (k = h
                    /\ declared_use tenv ap_m
                         (FlambdaApplyExpr.ap_exn_continuation ap_m) (md k) use))
          /\ (k = kr -> new <> [])
          /\ (k = h -> new <> [])).
    { intros k u Hu.
      destruct (Hu1 k u Hu) as (new1 & Hn1 & Fn1 & Kn1).
      pose proof (ak_uses_follow _ _ _ AK sk stt d1 k ltac:(assumption)
                    ltac:(hs L) ltac:(stays_chain L) _ Hn1) as Hn1'.
      destruct (k_dec starts Rs Xs AK stt k h) as [-> | Hne].
      - destruct (fresh_params_exist tenv
                    (FlambdaKind.Value
                     :: map snd (FlambdaApplyExpr.ap_exn_extra_args ap_m)))
          as (params & Hsnd & Hdis & Hfr).
        destruct (HR2k tenv (md h) _ _ params tge
                   (ak_denv_env_follows _ _ _ AK sr stt denv2 tenv
                      ltac:(assumption) ltac:(assumption)
                      ltac:(stays_chain L) Hd2)
                   (types_read_later starts Rs Fo sq stt tys_e _ _ Htye
                      ltac:(stays_chain L) ltac:(assumption))
                   (match Th with
                    | conj Ta Tb =>
                        conj (HR1a stt h (md h) ltac:(assumption)
                                ltac:(stays_chain L) Ta) Tb
                    end)
                   Hn1' Hsnd Hdis Hfr)
          as (ts & Hfit & Hnb & Hmk & Hnu).
        exists ((typed_params_env tenv params ts,
                 map FlambdaIdentifiers.Var (map fst params)) :: new1).
        split; [exact Hnu |].
        split; [ | split; intros _; discriminate].
        intros use [<- | Hin].
        * right. split; [reflexivity |].
          destruct Th as (_ & Tk).
          exists params, ts.
          split; [exact Hdis |]. split; [exact Hfr |].
          split; [rewrite Hsnd; symmetry; exact Tk |].
          split; [rewrite Hsnd; exact Hfit |].
          split; [exact Hnb |].
          split; [ | reflexivity].
          apply (exits_satisfy_of tenv ap_m _ (md h) tge ts Hrse Hmk).
          rewrite (types_fit_length _ _ Hfit), Tk. reflexivity.
        * left. exact (Fn1 use Hin).
      - exists new1. split; [exact (HR2o k Hne _ Hn1') |].
        split; [intros use Hin; left; exact (Fn1 use Hin) |].
        split; [exact Kn1 | intro E; contradiction]. }
    destruct r2 as [d2 eid]. cbn [fst snd] in *. cbv beta iota.
    held_split L.
    (* The call kind, as it was. *)
    match goal with
    | |- wp (bind _ ?k) _ _ _ _ =>
        assert (HR3 : forall (ck' : Simplify.decl.Call_kind.t)
                  (sx : ocaml_state),
                  ck' = Simplify.decl.Call_kind.Function call ->
                  ok St sx -> SimplifyStatesSpec.stays St su sx ->
                  held St sx ck' -> wp (k ck') Q any_exn n sx)
    end.
    2: { cbn in Rck.
         destruct call as [cid | | [ids |]]; try contradiction; cbv iota.
         - apply wp_ret_bind.
           apply HR3;
             [ exact (ak_unknown_arity _ _ _ AK) | assumption
             | stays_chain L | apply held_ck_unknown_arity; assumption ].
         - assert (Hou : held St su
                           (@Simplify.decl.Or_unknown.Unknown
                              Simplify.decl.Code_id.Set_.t))
             by (apply held_or_unknown; assumption).
           go L (k_known_arity starts Simplify.decl.Or_unknown.Unknown)
             with (ok_wp _ _ _ _ _ _ (ak_known_arity _ _ _ AK))
             as ck' sv Hck'.
           apply HR3; [exact Hck' | assumption | stays_chain L | hs L]. }
    intros ck' sw Eck' Hokw Hstw Hhw. subst ck'. cbv beta.
    assert (Hgw : grows St su sw)
      by exact (grows_of_stays starts su sw ltac:(assumption) Hstw).
    walk_assoc.
    go L (k_with_call_kind starts a1
            (Simplify.decl.Call_kind.Function call))
      with (ok_wp _ _ _ _ _ _ (ak_with_call_kind _ _ _ AK a1 _))
      as a2 sx2 Hs2.
    walk_assoc.
    go L (k_inlined starts a2) as inl sy.
    assert (Hun : held St sy
                    Simplify.decl.Inlined_attribute.Use_info
                      .Unused_because_function_unknown)
      by (apply held_unused_unknown; assumption).
    go L (k_with_use_info starts inl
            Simplify.decl.Inlined_attribute.Use_info
              .Unused_because_function_unknown) as inl' sz.
    go L (k_with_inlined starts a2 inl')
      with (ok_wp _ _ _ _ _ _ (ak_with_inlined _ _ _ AK a2 inl'))
      as a3 s3 Hs3.
    assert (Hpa2 : parts_are St sx2 a2
                     (c, args,
                      Simplify.decl.Apply_expr.Result_continuation.Return
                        kr, ec, aa, ra, None,
                      Simplify.decl.Call_kind.Function call)).
    { apply (parts_are_moved starts st sw sx2 a1 a2
               (c, args,
                Simplify.decl.Apply_expr.Result_continuation.Return kr,
                ec, aa, ra, None,
                Simplify.decl.Call_kind.Function call)
               (Simplify.decl.Call_kind.Function call)
               (conj Pc (conj Pargs (conj Prc (conj Pec (conj Paa (conj Pra
                  (conj Ppr Pck)))))))
               ltac:(stays_chain L) Hs2 eq_refl). }
    assert (Hpa3 : parts_are St s3 a3
                     (c, args,
                      Simplify.decl.Apply_expr.Result_continuation.Return
                        kr, ec, aa, ra, None,
                      Simplify.decl.Call_kind.Function call)).
    { pose proof Hpa2 as (_ & _ & _ & _ & _ & _ & _ & Hck2).
      apply (parts_are_moved starts sx2 sz s3 a2 a3
               (c, args,
                Simplify.decl.Apply_expr.Result_continuation.Return kr,
                ec, aa, ra, None,
                Simplify.decl.Call_kind.Function call)
               (Simplify.decl.Call_kind.Function call) Hpa2
               ltac:(stays_chain L)
               (Hs3 _ (later_same_later St L sx2 sz a2 _ _
                         ltac:(stays_chain L) Hck2))
               eq_refl). }
    (* The free names, and the simplified call. *)
    unfold SAE.record_free_names_of_apply_as_used.
    go L (k_flow_site starts d2 a3 (Some uid) eid)
      with (ok_wp _ _ _ _ _ _
              (ak_map_flow_acc _ _ _ AK d2
                 (SAE.record_free_names_of_apply_as_used0 a3 (Some uid) eid)))
      as d3 s4 HM.
    go L (k_simplified_apply starts None a3 (Some uid) eid false)
      with (ok_wp _ _ _ _ _ _
              (ak_simplified_apply _ _ _ AK None a3 (Some uid) eid false))
      as se s5 Hse.
    apply Hdtu.
    (* What is handed. *)
    split; [assumption |].
    split; [stays_chain L |].
    split; [hs L |].
    split.
    { exists kr, h.
      split; [hs L |]. split; [hs L |].
      split.
      { rewrite (ak_cont_follows _ _ _ AK st s5 kr Hok Hkr
                   ltac:(stays_chain L)).
        exact Ckr. }
      split.
      { rewrite (ak_cont_follows _ _ _ AK stt s5 h ltac:(assumption)
                   ltac:(hs L) ltac:(stays_chain L)).
        exact Ch. }
      intros k u Hu.
      destruct (Hu2 k u Hu) as (new & Hn & Fn & Kn1 & Kn2).
      exists new.
      split.
      { pose proof (ak_uses_follow _ _ _ AK su s3 d2 k ltac:(assumption)
                      ltac:(hs L) ltac:(stays_chain L) _ Hn) as Hn'.
        exact (ak_uses_follow _ _ _ AK s4 s5 d3 k ltac:(assumption)
                 ltac:(hs L) ltac:(stays_chain L) _ (HM k _ Hn')). }
      split; [ | split; [exact Kn1 | exact Kn2]].
      apply Forall_forall. intros use Hin.
      destruct (Fn use Hin) as [[-> D] | [-> D]].
      - rewrite (ak_cont_follows _ _ _ AK st s5 kr Hok Hkr
                   ltac:(stays_chain L)), Ckr.
        exact D.
      - rewrite (ak_cont_follows _ _ _ AK stt s5 h ltac:(assumption)
                   ltac:(hs L) ltac:(stays_chain L)), Ch.
        exact D. }
    destruct Hse as (sa & Hsa & Esa).
    exists sa, (remade ap_m (Some c0_m) args'_m).
    split; [exact Hsa |].
    split.
    { rewrite Esa.
      apply (call_reads_of_parts starts Rs Xs AK Fo s5 a3
               (c, args,
                Simplify.decl.Apply_expr.Result_continuation.Return kr,
                ec, aa, ra, None,
                Simplify.decl.Call_kind.Function call)
               (remade ap_m (Some c0_m) args'_m) dacc md);
        [ assumption | hs L | hs L
        | exact (parts_are_later s3 s5 a3 _ ltac:(stays_chain L) Hpa3) | ].
      apply (parts_read_later starts Rs Xs AK Fo st s5); [assumption | hs L
        | hs L | stays_chain L | ].
      exact (conj Rc (conj Rargs
               (conj (ex_intro _ kr (conj eq_refl (conj Hkr (conj Ckr Tkr))))
                  (conj Rexh (conj Rexa (conj Raa (conj Rra Rck))))))). }
    split.
    { exact (call_as_simples good tenv ap_m c_m c0_m args'_m Ecm Hc0 Hargs). }
    split; reflexivity.
  Qed.
End Tu.

(* ======================================================================== *)
(* 7. The walk of [simplify_function_call] and of [simplify_apply]          *)
(* ======================================================================== *)

Section Fc.
  Variable starts : run_start -> Prop.
  #[local] Abbreviation St := (record_states starts).
  Variables (Rs : ocaml_state -> readings) (Xs : ocaml_state -> expr_readings).
  Hypothesis AK : apply_kept_claims St Rs Xs.
  Hypothesis Fo : readings_follow St Rs.
  Hypothesis RT : call_results_typed St Rs Xs.
  Variable good : good_type.

  (* What is handed of a walk from a later state is handed of the walk
     from an earlier one. *)
  Lemma handed_earlier (s st : ocaml_state) (dacc : DA.t)
      (ap_m : FlambdaApplyExpr.apply_expr) (tenv : TEm)
      (md : Kc -> FlambdaTermLanguage.handler_metadata) (d : DA.t)
      (se : Simplify.decl.Simplified_expr.t) (sF : ocaml_state) :
    ok St s -> held St s dacc -> SimplifyStatesSpec.stays St s st ->
    handed St Rs Xs good st dacc ap_m tenv md d se sF ->
    handed St Rs Xs good s dacc ap_m tenv md d se sF.
  Proof.
    pose proof (p_Lr starts) as L.
    intros Hok Hd Hst (H1 & H2 & H3 & (kr & ke & K1 & K2 & K3 & K4 & K5) & H5).
    split; [exact H1 |].
    split; [exact (stays_trans St L _ _ _ Hst H2) |].
    split; [exact H3 |].
    split; [ | exact H5].
    exists kr, ke.
    split; [exact K1 |]. split; [exact K2 |]. split; [exact K3 |].
    split; [exact K4 |].
    intros k u Hu.
    exact (K5 k u (ak_uses_follow _ _ _ AK s st dacc k Hok Hd Hst u Hu)).
  Qed.

  Lemma fc_wp (se_f : Simplify.decl.Simplify_common.expr_simplifier
                        Simplify.decl.Flambda.Expr.t)
      (re_f : Simplify.decl.Simplify_common.rebuild
                Simplify.decl.Simplified_expr.t)
      (dacc : DA.t) (a1 : FApply.t)
      (cty_o : option Simplify.decl.Flambda2_types.t)
      (call : Simplify.decl.Call_kind.Function_call.t)
      (dtu : Simplify.decl.Simplify_common.down_to_up
               Simplify.decl.Simplified_expr.t)
      (iff : option Simplify.decl.Inlined_debuginfo.t)
      (Q : Simplify.decl.Simplified_expr.t * DA.t -> ocaml_state -> Prop)
      (v : parts) (ap_m : FlambdaApplyExpr.apply_expr)
      (c'_m : option FlambdaIdentifiers.simple)
      (args'_m : list FlambdaIdentifiers.simple) (tenv : TEm)
      (md : Kc -> FlambdaTermLanguage.handler_metadata) (st : ocaml_state)
      (n : nat) :
    ok St st -> held St st (dacc, a1, cty_o) -> held St st v ->
    parts_are St st a1 v ->
    parts_read St Rs Xs st v (remade ap_m c'_m args'_m) dacc md ->
    callee_as good tenv (FlambdaApplyExpr.ap_callee ap_m) c'_m ->
    Forall2 (FlambdaModelExitsSpec.simple_as good tenv)
      (FlambdaApplyExpr.ap_args ap_m) args'_m ->
    accumulator_reads (Rs st) dacc tenv ->
    (let '(_, _, _, _, _, _, _, ck) := v in
     ck = Simplify.decl.Call_kind.Function call) ->
    (forall t, cty_o = Some t -> FlambdaApplyExpr.ap_callee ap_m <> None) ->
    match cty_o with
    | Some cty =>
      later_ok St st dacc (Simplify.decl.Downwards_acc.denv dacc)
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
    | None => True
    end ->
    (forall d se sF,
       handed St Rs Xs good st dacc ap_m tenv md d se sF ->
       wp (dtu d se) Q any_exn n sF) ->
    wp (SAE.simplify_function_call se_f re_f dacc a1 cty_o call dtu iff) Q
      any_exn n st.
  Proof.
    intros Hok Hh Hv Hpa Hpr Hca Hargs Hacc Eck Hcty Hnest Hdtu.
    pose proof (p_Lr starts) as L.
    held_split L.
    pose proof Hpr as Hpr0.
    destruct v as [[[[[[[c args] rc] ec] aa] ra] pr] ck].
    cbn in Eck. subst ck.
    destruct Hpr0 as (_ & _ & _ & _ & _ & _ & _ & Rck).
    cbn [remade FlambdaApplyExpr.ap_call_kind] in Rck.
    unfold SAE.simplify_function_call. cbv beta iota zeta.
    destruct cty_o as [cty |].
    2: { go L (k_da_denv starts dacc) as denv sa.
         cbv iota.
         destruct call as [cid | | o]; cbn in Rck; try contradiction;
           cbv iota; unfold fatal_errorf2; apply wp_fatal. }
    held_unsome.
    go L (k_da_denv starts dacc) with (later_wp _ _ _ _ _ _ _ Hnest)
      as denv sa HA.
    go L (k_de_typing_env starts denv) with (later_wp _ _ _ _ _ _ _ HA)
      as te sb HB.
    destruct HB as [HB1 HB2].
    go L (k_meet_closures starts te cty) with (same_wp _ _ _ _ _ _ _ HB1)
      as r sc Hr.
    destruct Hr as [-> ->]. cbv iota.
    destruct (FlambdaApplyExpr.ap_callee ap_m) as [c_m |] eqn:Ecm;
      [ | exfalso; exact (Hcty cty eq_refl eq_refl)].
    destruct c'_m as [c0_m |]; [ | contradiction].
    assert (Htu :
      forall sx,
        ok St sx -> SimplifyStatesSpec.stays St st sx ->
        wp (SAE.simplify_function_call_where_callee's_type_unavailable dacc a1
              call dtu) Q any_exn n sx).
    { intros sx Hokx Hstx.
      apply (tu_wp starts Rs Xs AK Fo RT good dacc a1 call dtu Q
               (c, args, rc, ec, aa, ra, pr,
                Simplify.decl.Call_kind.Function call)
               ap_m c_m c0_m args'_m tenv md sx n);
        [ assumption
        | apply (held_later St st sx);
          [ hs L | exact (grows_of_stays starts st sx Hok Hstx) ]
        | apply (held_later St st sx);
          [ exact Hv | exact (grows_of_stays starts st sx Hok Hstx) ]
        | exact (parts_are_later starts st sx a1 _ Hstx Hpa)
        | exact (parts_read_later starts Rs Xs AK Fo st sx _ _ dacc md Hok
                   ltac:(assumption) Hv Hstx Hpr)
        | exact Ecm | exact Hca | exact Hargs
        | exact (ak_acc_env_follows _ _ _ AK st sx dacc tenv Hok
                   ltac:(assumption) Hstx Hacc)
        | reflexivity | ].
      intros d se sF Hhd. apply Hdtu.
      exact (handed_earlier st sx dacc ap_m tenv md d se sF Hok
               ltac:(assumption) Hstx Hhd). }
    destruct call as [cid | | o]; cbn in Rck; try contradiction; cbv iota.
    - go L (k_de_typing_env starts denv) with (later_wp _ _ _ _ _ _ _ HA)
        as te' sd HB'.
      destruct HB' as [_ HB2'].
      go L (k_meet_code_ids starts te' cty)
        with (same_wp _ _ _ _ _ _ _ (HB2' Rck)) as r' se Hr'.
      destruct Hr' as [-> ->]. cbv iota.
      apply Htu; [assumption | stays_chain L].
    - apply Htu; [assumption | stays_chain L].
  Qed.
End Fc.

(* ======================================================================== *)
(* 8. The exits and the uses, of the model                                  *)
(* ======================================================================== *)

Lemma exits_declared (good : good_type) (tenv : TEm)
    (ap_m : FlambdaApplyExpr.apply_expr) (k : FlambdaIdentifiers.continuation)
    (md : FlambdaTermLanguage.handler_metadata) (new : uses_type) :
  good_declares_typed_fresh good -> typed_call_use_statement ->
  FlambdaMeetSpec.typing_env_fits tenv ->
  Forall (declared_use tenv ap_m k md) new -> new <> [] ->
  FlambdaModelExitsSpec.exits_shown_all good tenv (FlambdaTermLanguage.Apply ap_m) k
    md new.
Proof.
  intros Hgood OWE Hfits Hf Hne outers Hout.
  destruct new as [| use rest]; [contradiction |].
  inversion Hf as [| ? ? Hu Hrest]; subst.
  destruct Hu as (params & ts & Hdis & Hfr & Hsnd & Hfit & Hnb & Hex & ->).
  apply (exits_shown_included _ _ _ _ _
           [(typed_params_env tenv params ts,
             map FlambdaIdentifiers.Var (map fst params))] _);
    [ intros u [<- | []]; left; reflexivity | ].
  exact (proj1 (OWE good tenv ap_m k md params ts Hfits Hdis Hfr Hsnd Hfit
                  Hnb (Hgood tenv params ts Hfits Hdis Hfr Hfit) Hex)
           outers Hout).
Qed.

Lemma uses_know_declared (good : good_type) (tenv : TEm)
    (ap_m : FlambdaApplyExpr.apply_expr) (k : FlambdaIdentifiers.continuation)
    (md : FlambdaTermLanguage.handler_metadata) (new : uses_type) :
  good_declares_typed_fresh good -> typed_call_use_statement ->
  FlambdaMeetSpec.typing_env_fits tenv ->
  Forall (declared_use tenv ap_m k md) new -> uses_know tenv new.
Proof.
  intros Hgood OWE Hfits Hf. induction Hf as [| use rest Hu Hrest IH];
    constructor; [ | exact IH].
  destruct Hu as (params & ts & Hdis & Hfr & Hsnd & Hfit & Hnb & Hex & ->).
  pose proof (proj2 (OWE good tenv ap_m k md params ts Hfits Hdis Hfr Hsnd
                       Hfit Hnb (Hgood tenv params ts Hfits Hdis Hfr Hfit)
                       Hex))
    as H.
  inversion H as [| ? ? H1 _]. exact H1.
Qed.

Lemma held_apply_of_descr (starts : run_start -> Prop) (s : ocaml_state)
    (ap : FApply.t) :
  ok (record_states starts) s ->
  held (record_states starts) s (Simplify.decl.Flambda.Apply ap) ->
  held (record_states starts) s ap.
Proof.
  intros Hok H.
  exact (held_of_inverse list_of_record (simplify_start starts)
           (simplify_seed starts)
           (dcode_of Simplify.decl.Flambda.expr_descr) (dcode_of FApply.t)
           (fun r => match r with
                     | Simplify.decl.Flambda.Apply x1 => Some x1
                     | _ => None
                     end)
           (Simplify.decl.Flambda.Apply ap) ap s
           ltac:(in_values values_Flambda) Hok H eq_refl).
Qed.

(* ======================================================================== *)
(* 9. The theorem                                                           *)
(* ======================================================================== *)

Theorem apply_down_at : apply_down_at_statement.
Proof.
  unfold apply_down_at_statement, down_case, down_at.
  intros Q starts Rs Xs Ss Wks Us Ws Is good covered kept reads asks answers_of
    answers_ok asks_up acc_ok AK Fo Hgood RT OWE Hkept Hreads Hasks Hdata f _
    w dacc expr dtu n s out s' Hok Hpre Hrun.
  pose proof (p_Lr starts) as L.
  destruct Hpre as (Hh & [Hcov [ap_m [Heq HQ]]] & Hrd & Hacc & Hfits & Huses
                    & Hask).
  rewrite Heq in Hrd, Hask.
  apply (Hreads _ _ _ HQ) in Hrd. apply (Hasks _ _ _ _ _ _ HQ) in Hask.
  set (tenv := dw_tenv w) in *. set (md := dw_metadata_of w) in *.
  held_split L.
  (* What the [down_to_up] given is handed. *)
  assert (Hend :
    forall (d : DA.t) (se : Simplify.decl.Simplified_expr.t)
      (sF : ocaml_state),
      handed (record_states starts) Rs Xs good s dacc ap_m tenv md d se sF ->
      wp (dtu d se)
        (fun a s2 =>
           a = out -> s2 = s' ->
           exists (s1 : ocaml_state) (dacc1 : DA.t)
             (se1 : Simplify.decl.Simplified_expr.t),
             ok (record_states starts) s1
             /\ SimplifyStatesSpec.stays (record_states starts) s s1
             /\ down_post (record_states starts) Rs Xs Ss Wks good
                  (fun s => uses_read_wide (Rs s) (Xs s)) kept w s dacc expr
                  s1 dacc1 se1
             /\ run (dtu dacc1 se1) n s1 = Returned out s')
        any_exn n sF).
  { intros d se sF (HokF & HstF & HhF & (kr & ke & Hkr & Hke & Ckr & Cke & Hu)
                    & Hdat).
    unfold wp, ends.
    destruct (run (dtu d se) n sF) as [a s2 | e s2 |] eqn:E; [ | exact I
      | exact I].
    intros -> ->. exists sF, d, se.
    split; [exact HokF |]. split; [exact HstF |].
    split; [ | exact E].
    split; [exact HhF |].
    exists (FlambdaTermLanguage.Apply ap_m). rewrite Heq.
    split; [exact (FlambdaAlphaSpec.Alpha_refl _) |].
    split.
    - intros k Hk.
      destruct (Hu k (dw_old w k) (Huses k)) as (new & Hn & Fn & Kr & Ke).
      exists new.
      split; [exact Hn |].
      split.
      + destruct new as [| use rest].
        * assert (Nr : k <> kr) by (intro E1; exact (Kr E1 eq_refl)).
          assert (Ne : k <> ke) by (intro E1; exact (Ke E1 eq_refl)).
          intros outers _.
          apply apply_exits_shown_other.
          -- rewrite <- Ckr. intro E1.
             exact (Nr (ak_cont_injective _ _ _ AK sF k kr E1)).
          -- rewrite <- Cke. intro E1.
             exact (Ne (ak_cont_injective _ _ _ AK sF k ke E1)).
        * apply exits_declared; [exact Hgood | exact OWE | exact Hfits
            | exact Fn | discriminate].
      + exact (uses_know_declared good tenv ap_m _ (md k) new Hgood OWE Hfits
                 Fn).
    - split; [apply Hkept |].
      cbn [term_data]. apply (Hdata _ _ _ _ HQ). exact Hdat. }
  assert (W :
    wp (Simplify.Simplify_expr.simplify_expr f dacc expr dtu)
      (fun a s2 =>
         a = out -> s2 = s' ->
         exists (s1 : ocaml_state) (dacc1 : DA.t)
           (se1 : Simplify.decl.Simplified_expr.t),
           ok (record_states starts) s1
           /\ SimplifyStatesSpec.stays (record_states starts) s s1
           /\ down_post (record_states starts) Rs Xs Ss Wks good
                (fun s => uses_read_wide (Rs s) (Xs s)) kept w s dacc expr
                s1 dacc1 se1
           /\ run (dtu dacc1 se1) n s1 = Returned out s')
      any_exn n s).
  { destruct f as [| f0]; [apply wp_out_of_fuel |].
    cbn [Simplify.Simplify_expr.simplify_expr].
    go2 L (k_descr starts expr)
      with (later_wp _ _ _ _ _ _ _ Hrd) and (later_wp _ _ _ _ _ _ _ Hask)
      as d s1 Hd1 Hd2.
    destruct Hd1 as (ap & -> & CR).
    pose proof (Hd2 ap eq_refl) as KC.
    match goal with
    | H : held _ s1 (Simplify.decl.Flambda.Apply ap) |- _ =>
        pose proof (held_apply_of_descr starts s1 ap ltac:(assumption) H)
    end.
    cbv iota. unfold papp1. skip_ret. skip_ret.
    apply (wp_of_text _ _ _ _ _ (ak_text_simplify_apply _ _ _ AK _ _ _ _ _)).
    unfold SAE.simplify_apply.
    assert (Hacc1 : accumulator_reads (Rs s1) dacc tenv)
      by exact (ak_acc_env_follows _ _ _ AK s s1 dacc tenv Hok
                  ltac:(assumption) ltac:(stays_chain L) Hacc).
    pose proof KC as (_ & _ & Kshared & _).
    apply wp_bind.
    eapply wp_weaken;
      [ exact (wp_and _ _ _ n s1
                 (shared_wp starts Rs Xs AK Fo good dacc ap ap_m tenv md s1 s1
                    n ltac:(assumption) ltac:(stays_chain L) ltac:(hs L) CR KC
                    Hacc1)
                 (later_wp _ _ _ _ _ n s1 Kshared ltac:(assumption)
                    ltac:(stays_chain L) ltac:(hs L)))
      | | intros; exact I ].
    intros r s2 [Hpost Hnest].
    destruct r as [[d cty a1 tys iff] | x]; [ | contradiction].
    destruct Hpost as (-> & Hok2 & Hst2 & Hha1 & Hhc & v & c'_m & args'_m
                       & Hpa & Hv & Hpr & Hca & Hargs & Hcty).
    assert (Hg12 : grows (record_states starts) s1 s2)
      by exact (grows_of_stays starts s1 s2 ltac:(assumption) Hst2).
    cbv beta iota.
    pose proof Hpa as Hpa0.
    pose proof Hpr as Hpr0.
    destruct v as [[[[[[[c args] rc] ec] aa] ra] pr] ck].
    destruct Hpa0 as (_ & _ & _ & _ & _ & _ & _ & Pck).
    destruct Hpr0 as (_ & _ & _ & _ & _ & _ & _ & Rck).
    go L (k_call_kind starts a1) with (same_wp _ _ _ _ _ _ _ Pck)
      as ck0 s3 Hck0.
    destruct Hck0 as [<- ->].
    cbn [remade FlambdaApplyExpr.ap_call_kind] in Rck.
    destruct ck as [call | | | ]; cbn in Rck;
      try (destruct call; contradiction); try contradiction.
    cbv iota.
    apply (fc_wp starts Rs Xs AK Fo RT good _ _ dacc a1 cty call dtu iff _
             (c, args, rc, ec, aa, ra, pr,
              Simplify.decl.Call_kind.Function call)
             ap_m c'_m args'_m tenv md s2 n);
      [ assumption | hs L | exact Hv | exact Hpa | exact Hpr | exact Hca
      | exact Hargs
      | exact (ak_acc_env_follows _ _ _ AK s1 s2 dacc tenv ltac:(assumption)
                 ltac:(hs L) Hst2 Hacc1)
      | reflexivity | exact Hcty | | ].
    - destruct cty as [cty |]; [exact Hnest | exact I].
    - intros d se sF Hhd. apply Hend.
      exact (handed_earlier starts Rs Xs AK good s s2 dacc ap_m tenv md d se
               sF Hok ltac:(assumption) ltac:(stays_chain L) Hhd). }
  unfold wp, ends in W. rewrite Hrun in W. exact (W eq_refl eq_refl).
Qed.

(* The statement at every call: [apply_down_at] at [fun _ => True]. *)
Theorem apply_down_general : apply_down_general_statement.
Proof.
  intros starts Rs Xs Ss Wks Us Ws Is good covered kept reads asks answers_of
    answers_ok asks_up acc_ok AK Fo Hgood RT OWE Hkept Hreads Hasks Hdata.
  apply (SimplifyApplyCasesJoinProofs.down_case_weaken
           _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
           (fun e_m => exists ap_m, e_m = FlambdaTermLanguage.Apply ap_m /\ True)).
  { intros e_m [ap ->]. exists ap. split; [reflexivity | exact I]. }
  exact (apply_down_at (fun _ => True) starts Rs Xs Ss Wks Us Ws Is good
           covered kept reads asks answers_of answers_ok asks_up acc_ok AK Fo
           Hgood RT OWE Hkept (fun s e a _ => Hreads s e a)
           (fun s d t m e a _ => Hasks s d t m e a)
           (fun s t a se _ => Hdata s t a se)).
Qed.

Theorem simplify_apply_down_correct : simplify_apply_down_correct_statement.
Proof.
  unfold simplify_apply_down_correct_statement,
    SimplifyExprCorrectSpec.correct_down_case.
  intros starts Rs Xs Ss Gs Us Ws Is Iu Ps PRp PRt good AK RF GD RT.
  exact (apply_down_general starts Rs Xs Ss
           (SimplifyExprCorrectSpec.the_work (record_states starts) Rs Xs
              Gs good)
           Us Ws Is good SimplifyExprCorrectSpec.the_covered
           SimplifyExprCorrectBaseSpec.the_kept
           (SimplifyExprCorrectSpec.the_reads (record_states starts) Rs Xs Ss
              Gs)
           (SimplifyExprCorrectSpec.the_asks (record_states starts) Rs Xs Ss
              Gs good)
           (SimplifyExprCorrectSpec.the_answers_of Rs Xs Us Ws Is Iu Ps good)
           SimplifyExprCorrectBaseSpec.the_answers_ok
           (SimplifyExprCorrectSpec.the_asks_up (record_states starts) Rs Xs
              Ss Gs Us Ws Is Iu Ps PRp PRt good)
           (SimplifyExprCorrectBaseSpec.the_acc_ok Xs) AK RF GD RT
           FlambdaModelCallUseTypedProofs.call_use_typed
           (fun _ _ _ _ => I)
           (fun s expr ap_m H =>
              SimplifyExprCorrectProofs.gfp_unfold _ _
                (SimplifyExprCorrectProofs.reads_step_monotone
                   (record_states starts) Rs Xs Ss Gs)
                (s, expr, FlambdaTermLanguage.Apply ap_m) H)
           (fun s dacc tenv metadata_of expr ap_m H =>
              SimplifyExprCorrectProofs.gfp_unfold _ _
                (SimplifyExprCorrectProofs.asks_step_monotone
                   (record_states starts) Rs Xs Ss Gs good)
                (s, dacc, tenv, metadata_of, expr, FlambdaTermLanguage.Apply ap_m) H)
           (fun s tenv ap_m se H => H)).
Qed.
