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


(* THE PROOFS OF THE STATEMENTS OF SimplifyRecordUseStatesSpec.v: THE
   RECORD OF THE USE OF A CONTINUATION, IN THE FORM OF THE STATES.

   WHAT IS PROVED. Three theorems, each the statement of its name in
   SimplifyRecordUseStatesSpec.v, whose head says each premise and what
   the statements do not say.
   - [record_use_states]: [DA.record_continuation_use] in the form of
     the states.
   - [environments_give_subkind_claims]: the group [environments] gives
     [subkind_claims], at a reading that is the same at each state.
   - [environments_give_record_use_calls]: at such a reading, the group
     [environments], with [meet_alias_left_calls] at every call, gives
     [record_use_calls].

   HOW.
   - [record_use_states]: the declared [DA.record_continuation_use] and
     [CUE.record_continuation_use] run as their texts
     ([text_da_record_continuation_use],
     [text_cue_record_continuation_use] of [texts]); the walk of the text
     of [add_continuation_use] ([add_use_wp]), call by call, each a call
     of the list of record (section 2) but the update of the uses,
     which keeps by [cue_update_keeps]. At each call what is asked of
     it is taken from [record_use_calls]; the fold of the meets is
     [fold_meets_at_calls] (SimplifyFoldMeetsAtCallsProofs.v), whose
     keeps is [fold_meets_keeps]; the readings are carried from state
     to state by [type_env_follow]. The maps of the record of the uses
     are held by [cue_parts_held]; what the update answers is the
     landed proof of [text_add_continuation_use]
     (SimplifyApplyContProofs.v).
   - [environments_give_subkind_claims]: the fields
     [subkind_type_reads] and [subkind_type_ok] at the same call.
   - [environments_give_record_use_calls]: [fold_meets_calls] by
     [environments_give_fold_meets_calls]
     (SimplifyFoldMeetsStatesProofs.v); [fold_meets_claims_calls] by
     the proof of [claims_give_fold_meets_claims_calls]
     (SimplifyFoldMeetsAtCallsProofs.v) with [meet_alias_left_calls]
     in the place of the group [meet_kept_claims], the groups
     [subkind_claims] and [meet_claims] being given by the group
     [environments].

   WHAT IS ASSUMED: the premises of the three statements. What Print
   Assumptions prints for them are names that the port declares.

   This file follows no file of the compiler. *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaMapSpec FlambdaValueSpec FlambdaSemanticsSpec FlambdaClosuresSpec
  FlambdaSubkindSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaBindingTime FlambdaTypingEnv
  FlambdaTypingEnvSpec FlambdaMeetSpec FlambdaMeetKeepsSpec.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.env.Downwards_acc SimplifyPort.env.Continuation_uses_env
  SimplifyPort.env.Downwards_env SimplifyPort.env.One_continuation_use
  SimplifyPort.env.Continuation_uses.
From SimplifyPort.decl Require Apply_cont_rewrite_id Continuation
  Continuation_uses Continuation_use_kind Downwards_acc Downwards_env
  Flambda2_types Flambda_arity Misc One_continuation_use Target_system.
From SimplifyPortAgainstModel Require Import FlambdaPortIntArithInvalidSpec
  FlambdaPortIntArithInvalidProofs SimplifyExprReadingsSpec
  SimplifyExprContractsSpec SimplifyTypingEnvContractsSpec
  SimplifyApplyContSpec SimplifyApplyContProofs SimplifyTactics
  SimplifyCodesSpec SimplifyCodesDecl SimplifyStatesSpec SimplifyStatesProofs
  SimplifyReachedSpec SimplifyReachedProofs SimplifyHeldLawsSpec
  SimplifyHeldLawsProofs SimplifyDeclCallsSpec SimplifyTextCallsSpec
  SimplifyListTactics SimplifyFoldLeftMap2TextSpec
  SimplifyFoldMeetsStatesSpec SimplifyFoldMeetsStatesProofs
  SimplifyFoldMeetsAtCallsSpec SimplifyFoldMeetsAtCallsProofs
  SimplifyEnvironmentsPortSpec SimplifyMeetClaimsCallsPortSpec
  SimplifyMeetClaimsCallsPortProofs SimplifyArmMeetCallsPortSpec
  SimplifyArmMeetCallsPortProofs SimplifyAliasSubkindCallsPortSpec
  SimplifyAliasSubkindCallsPortProofs SimplifyRecordUseStatesSpec.
Import ListNotations.

(* ======================================================================== *)
(* 1. Small laws                                                            *)
(* ======================================================================== *)

(* A projection: where it returns, at the same state, the value of the
   text. *)
Lemma text_ret_wp {A C : Type} (m : M A) (read : A -> C) (c : C) (n : nat)
    (s : ocaml_state) :
  runs_as_text m read (ret c) ->
  wp m (fun a s' => read a = c /\ s' = s) any_exn n s.
Proof.
  intros H. specialize (H n s). rewrite run_bind, run_ret in H.
  unfold wp, ends.
  destruct (run m n s) as [a s' | e s' | ]; [ | exact I | exact I].
  rewrite run_ret in H. injection H as E1 E2. split; assumption.
Qed.

Lemma wp_bind_ret {A B : Type} (a : A) (k : A -> M B)
    (Q : B -> ocaml_state -> Prop) (E : exn -> ocaml_state -> Prop)
    (n : nat) (s : ocaml_state) :
  wp (k a) Q E n s -> wp (bind (ret a) k) Q E n s.
Proof. unfold wp. rewrite run_bind, run_ret. exact (fun x => x). Qed.

(* WHAT A PROJECTION THAT KEEPS RETURNS IS HELD AT THE STATE: it returns
   at every fuel, at the state of the call. *)
Lemma held_of_projection (St : states) {X A C : Type} {CX : dcoded X}
    {CA : dcoded A} (x : X) (m : M A) (read : A -> C) (c : C)
    (s : ocaml_state) :
  call_keeps St x m -> runs_as_text m read (ret c) -> ok St s ->
  held St s x -> exists a : A, read a = c /\ held St s a.
Proof.
  intros K H Hok Hx.
  destruct (rat_ret_returns m read c 0 s H) as (a & Hrun & Hread).
  specialize (K 0 s Hok Hx). unfold wp, ends in K. rewrite Hrun in K.
  exists a. split; [exact Hread | exact (proj1 (proj2 K))].
Qed.

(* ======================================================================== *)
(* 2. The calls of the list that the record of a use makes                 *)
(* ======================================================================== *)

Section Keeps.
Variable starts : run_start -> Prop.

Lemma keeps_find_opt_arity (k : SimplifyPort.decl.Continuation.t)
    (m : SimplifyPort.decl.Continuation.Map.t
           SimplifyPort.decl.Flambda_arity.t_Unarized) :
  call_keeps (record_states starts) (k, m)
    (SimplifyPort.decl.Continuation.Map.find_opt k m).
Proof.
  keeps_by
    (mk_call _ _
       (fun p =>
          @SimplifyPort.decl.Continuation.Map.find_opt
            SimplifyPort.decl.Flambda_arity.t_Unarized (F p) (S p)))
    (k, m) using (in_list calls_Continuation).
Qed.

Lemma keeps_de_typing_env (denv : SimplifyPort.decl.Downwards_env.t) :
  call_keeps (record_states starts) denv
    (SimplifyPort.decl.Downwards_env.typing_env denv).
Proof.
  keeps_by
    (mk_call _ _ (fun p => SimplifyPort.decl.Downwards_env.typing_env p))
    denv using (in_list calls_Downwards_env).
Qed.

Lemma keeps_de_with_typing_env (denv : SimplifyPort.decl.Downwards_env.t)
    (te : SimplifyPort.decl.Flambda2_types.Typing_env.t) :
  call_keeps (record_states starts) (denv, te)
    (SimplifyPort.decl.Downwards_env.with_typing_env denv te).
Proof.
  keeps_by
    (mk_call _ _
       (fun p =>
          SimplifyPort.decl.Downwards_env.with_typing_env (F p) (S p)))
    (denv, te) using (in_list calls_Downwards_env).
Qed.

Lemma keeps_machine_width
    (te : SimplifyPort.decl.Flambda2_types.Typing_env.t) :
  call_keeps (record_states starts) te
    (SimplifyPort.decl.Flambda2_types.Typing_env.machine_width te).
Proof.
  keeps_by
    (mk_call _ _
       (fun p =>
          SimplifyPort.decl.Flambda2_types.Typing_env.machine_width p))
    te using (in_list calls_Flambda2_types).
Qed.

Lemma keeps_unarized_components
    (arity : SimplifyPort.decl.Flambda_arity.t_Unarized) :
  call_keeps (record_states starts) arity
    (SimplifyPort.decl.Flambda_arity.unarized_components arity).
Proof.
  keeps_by
    (mk_call _ _
       (fun p => SimplifyPort.decl.Flambda_arity.unarized_components p))
    arity using (in_list calls_Flambda_arity).
Qed.

Lemma keeps_ocu_create (kind : SimplifyPort.decl.Continuation_use_kind.t)
    (denv : SimplifyPort.decl.Downwards_env.t)
    (id : SimplifyPort.decl.Apply_cont_rewrite_id.t)
    (tys : list SimplifyPort.decl.Flambda2_types.t) :
  call_keeps (record_states starts) (kind, denv, id, tys)
    (SimplifyPort.decl.One_continuation_use.create kind denv id tys).
Proof.
  keeps_by
    (mk_call _ _
       (fun p =>
          SimplifyPort.decl.One_continuation_use.create (F (F (F p)))
            (S (F (F p))) (S (F p)) (S p)))
    (kind, denv, id, tys) using (in_list calls_One_continuation_use).
Qed.

Lemma keeps_rewrite_id_create (u : unit) :
  call_keeps (record_states starts) u
    (SimplifyPort.decl.Apply_cont_rewrite_id.create u).
Proof.
  keeps_by
    (mk_call _ _ (fun p => SimplifyPort.decl.Apply_cont_rewrite_id.create p))
    u using (in_list calls_Apply_cont_rewrite_id).
Qed.

End Keeps.

(* ======================================================================== *)
(* 3. The text of the addition of a use                                     *)
(* ======================================================================== *)

(* [record_use_calls], of the record of the uses [t] of the text in the
   place of the record of an accumulator. *)
Definition add_use_calls (St : states) (Rs : ocaml_state -> readings)
    (X : expr_readings) (t : SimplifyPort.env.Continuation_uses_env.t)
    (cont : SimplifyPort.decl.Continuation.t)
    (denv : SimplifyPort.decl.Downwards_env.t)
    (tys : list SimplifyPort.decl.Flambda2_types.t) (s0 : ocaml_state)
    : Prop :=
  later_ok St s0 denv (SimplifyPort.decl.Downwards_env.typing_env denv)
    (fun _ te s1 =>
       later_ok St s1 te (T.Typing_env.machine_width te)
         (fun _ width s2 =>
            width
            = SimplifyPort.decl.Target_system.Machine_width.mk_Sixty_four
            /\ forall arity : SimplifyPort.decl.Flambda_arity.t_Unarized,
                 cmap_find X _
                   (SimplifyPort.env.Continuation_uses_env
                    .continuation_arities t) cont
                 = Some arity ->
                 later_ok St s2 arity
                   (SimplifyPort.decl.Flambda_arity.unarized_components arity)
                   (fun _ kss s3 =>
                      fold_meets_calls St Rs te tys kss s3
                      /\ fold_meets_claims_calls St Rs (subkind_of X) te tys
                           kss s3))).

Lemma record_use_calls_add (St : states) (Rs : ocaml_state -> readings)
    (X : expr_readings) (dacc : SimplifyPort.decl.Downwards_acc.t)
    (cont : SimplifyPort.decl.Continuation.t)
    (denv : SimplifyPort.decl.Downwards_env.t)
    (tys : list SimplifyPort.decl.Flambda2_types.t) (s0 : ocaml_state) :
  record_use_calls St Rs X dacc cont denv tys s0
  -> add_use_calls St Rs X (cue_of X dacc) cont denv tys s0.
Proof. exact (fun H => H). Qed.

Lemma add_use_wp (starts : run_start -> Prop) (Rs : ocaml_state -> readings)
    (X : expr_readings) (good : good_type) :
  texts X -> cmaps X -> library ->
  type_env_follow (record_states starts) Rs ->
  fold_left_map2_text_claim -> list_rev_claim ->
  good_meet_valued good -> good_kept_by_meets good ->
  cue_update_keeps (record_states starts) ->
  forall (t : SimplifyPort.env.Continuation_uses_env.t)
    (cont : SimplifyPort.decl.Continuation.t)
    (ukind : SimplifyPort.decl.Continuation_use_kind.t)
    (id : SimplifyPort.decl.Apply_cont_rewrite_id.t)
    (denv : SimplifyPort.decl.Downwards_env.t)
    (tys : list SimplifyPort.decl.Flambda2_types.t)
    (tenv : Typing_env.t) (args_m : list simple)
    (arity : SimplifyPort.decl.Flambda_arity.t_Unarized)
    (kinds : list (flambda_kind * param_subkind))
    (s0 : ocaml_state) (n : nat) (s : ocaml_state),
    ok (record_states starts) s -> stays (record_states starts) s0 s ->
    held (record_states starts) s (cont, ukind, id, denv, tys) ->
    held (record_states starts) s
      (SimplifyPort.env.Continuation_uses_env.continuation_arities t) ->
    held (record_states starts) s
      (SimplifyPort.env.Continuation_uses_env.continuation_uses t) ->
    add_use_calls (record_states starts) Rs X t cont denv tys s0 ->
    env_reads (Rs s) (denv_typing_env X denv) tenv ->
    typing_env_fits tenv ->
    Forall2 (alias_read (Rs s)) tys args_m ->
    Forall2
      (fun ty k =>
         exists t : flambda_type,
           type_reads (Rs s) ty t /\ type_fits tenv t /\ kind t = k)
      tys (map fst kinds) ->
    Forall
      (fun c =>
         Typing_env.mem_simple (Some FlambdaBindingTime.Name_mode.normal)
           tenv c
         = true)
      args_m ->
    cmap_find X _
      (SimplifyPort.env.Continuation_uses_env.continuation_arities t) cont
    = Some arity ->
    arity_reads X arity kinds ->
    wp (SimplifyPort.env.Continuation_uses_env.add_continuation_use t cont
          ukind id denv tys)
      (fun t' s' =>
         let m := SimplifyPort.env.Continuation_uses_env.continuation_uses
                    t in
         let m' := SimplifyPort.env.Continuation_uses_env.continuation_uses
                     t' in
         (forall k, k <> cont -> cmap_find X _ m' k = cmap_find X _ m k)
         /\ exists cu' u tenv_u,
              cmap_find X _ m' cont = Some cu'
              /\ SimplifyPort.env.Continuation_uses.uses (cu_text X cu')
                 = u :: old_uses X m cont
              /\ use_reads (Rs s') X u (tenv_u, args_m)
              /\ meets_chain good tenv tenv_u args_m kinds)
      any_exn n s.
Proof.
  intros T C L F Hfl Hrev Hsv Hkept Hupd t cont ukind id denv tys tenv
    args_m arity kinds s0 n s Hok Hs0 Hh Hha Hhu Hcalls Hte Hfits Htys Hfk
    Hmem Harity Hkinds.
  pose proof (fm_stays_laws starts) as SL.
  held_split SL.
  unfold SimplifyPort.env.Continuation_uses_env.add_continuation_use.
  (* the arity *)
  walk SL (keeps_find_opt_arity starts cont _)
    with (text_ret_wp _ _ _ n s (cmap_find_opt X C _ cont _))
    as o s1 Ho.
  destruct Ho as [Ho ->]. rewrite Harity in Ho. subst o.
  match goal with
  | H : held _ _ (Some arity) |- _ =>
      assert (Har : held (record_states starts) s arity) by exact H
  end.
  cbv beta iota. apply wp_bind_ret.
  (* the environment at the use *)
  walk2 SL (keeps_de_typing_env starts denv)
    with (text_ret_wp _ _ _ n s (text_de_typing_env X T denv))
    and Hcalls
    as te s2 Hte_eq Hcalls2.
  destruct Hte_eq as [Hte_eq ->]. subst te.
  (* the width *)
  walk SL (keeps_machine_width starts _) with Hcalls2 as w s3 Hw.
  destruct Hw as [-> Hw].
  (* the kinds of the arity *)
  walk2 SL (keeps_unarized_components starts arity)
    with (Hw arity Harity) and Hkinds
    as kss s4 Hkss Hks.
  destruct Hkss as [Hfm Hfc].
  (* the fold *)
  walk_assoc.
  match goal with
  | |- wp (bind (SimplifyPort.decl.Misc.Stdlib.List.fold_left_map2 ?f _ _ _)
             _) _ _ _ _ =>
      assert (Hf : runs_as_meets_fold_step f)
  end.
  { intros te0 ty ks n0 s5. unfold meets_fold_step.
    rewrite !run_bind.
    destruct (run (T.unknown_with_subkind _ _ ks) n0 s5)
      as [kty s6 | e s6 | ]; [ | reflexivity | reflexivity].
    rewrite !run_bind.
    destruct (run (T.meet te0 ty kty) n0 s6)
      as [r s7 | e s7 | ]; [ | reflexivity | reflexivity].
    destruct r as [[ty' te'] | ]; reflexivity. }
  assert (Hte4 : env_reads (Rs s4) (denv_typing_env X denv) tenv).
  { apply (proj2 (te_env_follows _ _ F s s4 (denv_typing_env X denv) tenv
                    ltac:(stays_chain SL)
                    ltac:(held_solve SL))).
    exact Hte. }
  pose proof (aliases_read_carried _ _ F s s4 tys args_m
                ltac:(stays_chain SL) ltac:(held_solve SL) Htys) as Htys4.
  pose proof (kinded_read_carried _ _ F s s4 tenv tys (map fst kinds)
                ltac:(stays_chain SL) ltac:(held_solve SL) Hfk) as Hfk4.
  walk SL (fold_meets_keeps starts Hfl _ Hf _ _ _)
    with (fold_meets_at_calls starts Rs (subkind_of X) good F Hfl Hrev Hsv
            Hkept _ Hf _ _ _ tenv args_m kinds Hfits Hmem Hks)
    as p s5 Hp.
  destruct (Hp Hte4 Htys4 Hfk4 Hfm Hfc) as (tenv_u & Hu & Hchain & Hrs).
  destruct p as [te_f tys']. cbn [fst snd] in Hu, Hrs.
  cbv beta iota. held_split SL.
  (* the environment of the use *)
  pose proof (text_de_with_typing_env X T denv te_f) as Hwt.
  unfold SimplifyPort.env.Downwards_env.with_typing_env in Hwt.
  walk SL (keeps_de_with_typing_env starts denv te_f)
    with (text_ret_wp _ _ _ n s5 Hwt) as d' s6 Hd'.
  destruct Hd' as [Hd' ->].
  apply wp_bind_ret. cbv beta iota.
  (* the use *)
  pose proof (text_ocu_create X T ukind d' id tys') as Hc.
  unfold SimplifyPort.env.One_continuation_use.create in Hc.
  walk SL (keeps_ocu_create starts ukind d' id tys')
    with (text_ret_wp _ _ _ n s5 Hc) as u s7 Hu'.
  destruct Hu' as [Hu' ->].
  (* the uses of the continuation *)
  assert (HU :
    if_returns
      (Text.cue_update_text cont arity u
         (SimplifyPort.env.Continuation_uses_env.continuation_uses t))
      (fun m' =>
         (forall k, k <> cont ->
            cmap_find X _ m' k
            = cmap_find X _
                (SimplifyPort.env.Continuation_uses_env.continuation_uses t)
                k)
         /\ exists cu' : SimplifyPort.decl.Continuation_uses.t,
              cmap_find X _ m' cont = Some cu'
              /\ SimplifyPort.env.Continuation_uses.uses (cu_text X cu')
                 = u :: old_uses X
                          (SimplifyPort.env.Continuation_uses_env
                             .continuation_uses t) cont)).
  { unfold Text.cue_update_text.
    apply if_returns_conj; [apply (cmap_update_elsewhere X C) | ].
    apply (cmap_update_here X C) with
      (P := fun o =>
              exists cu' : SimplifyPort.decl.Continuation_uses.t,
                o = Some cu'
                /\ SimplifyPort.env.Continuation_uses.uses (cu_text X cu')
                   = u :: old_uses X
                            (SimplifyPort.env.Continuation_uses_env
                               .continuation_uses t) cont).
    unfold old_uses.
    destruct (cmap_find X _
                (SimplifyPort.env.Continuation_uses_env.continuation_uses t)
                cont) as [cu | ].
    - eapply if_returns_bind;
        [exact (rat_if_returns _ _ _ _ (text_cu_add_use X T cu u)
                  (text_add_use L _ u)) | ].
      intros cu' Hcu'. m_ret. exists cu'. split; [reflexivity | exact Hcu'].
    - pose proof (text_cu_create X T cont arity) as Hcr.
      unfold SimplifyPort.env.Continuation_uses.create in Hcr.
      eapply if_returns_bind; [exact (rat_ret _ _ _ Hcr) | ]. intros cu0 Hcu0.
      eapply if_returns_bind;
        [exact (rat_if_returns _ _ _ _ (text_cu_add_use X T cu0 u)
                  (text_add_use L _ u)) | ].
      intros cu' Hcu'. m_ret. exists cu'. split; [reflexivity | ].
      cbv beta in Hcu'. rewrite Hcu', Hcu0. reflexivity. }
  pose proof (Hupd cont arity u
                (SimplifyPort.env.Continuation_uses_env.continuation_uses t))
    as Ku.
  walk SL Ku with (HU n s5) as m' s8 Hm'.
  destruct Hm' as [Helse (cu' & Hm' & Hcu')].
  apply wp_ret. cbn.
  split; [exact Helse | ].
  exists cu', u, tenv_u. split; [exact Hm' | split; [exact Hcu' | split]].
  - unfold use_reads. rewrite Hu'. cbn. split.
    + unfold denv_typing_env. rewrite Hd'. cbn.
      apply (proj2 (te_env_follows _ _ F s5 s8 te_f tenv_u
                      ltac:(stays_chain SL) ltac:(held_solve SL))).
      exact Hu.
    + exact (aliases_read_carried _ _ F s5 s8 tys' args_m
               ltac:(stays_chain SL) ltac:(held_solve SL) Hrs).
  - exact Hchain.
Qed.

(* ======================================================================== *)
(* 4. The record of the uses, and the accumulator                           *)
(* ======================================================================== *)

Lemma cue_record_use_wp (starts : run_start -> Prop)
    (Rs : ocaml_state -> readings) (X : expr_readings) (good : good_type) :
  texts X -> cmaps X -> library ->
  type_env_follow (record_states starts) Rs ->
  fold_left_map2_text_claim -> list_rev_claim ->
  good_meet_valued good -> good_kept_by_meets good ->
  cue_update_keeps (record_states starts) ->
  forall (cue : SimplifyPort.decl.Continuation_uses_env.t)
    (cont : SimplifyPort.decl.Continuation.t)
    (ukind : SimplifyPort.decl.Continuation_use_kind.t)
    (denv : SimplifyPort.decl.Downwards_env.t)
    (tys : list SimplifyPort.decl.Flambda2_types.t)
    (tenv : Typing_env.t) (args_m : list simple)
    (arity : SimplifyPort.decl.Flambda_arity.t_Unarized)
    (kinds : list (flambda_kind * param_subkind))
    (s0 : ocaml_state) (n : nat) (s : ocaml_state),
    ok (record_states starts) s -> stays (record_states starts) s0 s ->
    held (record_states starts) s (cont, ukind, denv, tys) ->
    held (record_states starts) s
      (SimplifyPort.env.Continuation_uses_env.continuation_arities
         (cue_text X cue)) ->
    held (record_states starts) s
      (SimplifyPort.env.Continuation_uses_env.continuation_uses
         (cue_text X cue)) ->
    add_use_calls (record_states starts) Rs X (cue_text X cue) cont denv tys
      s0 ->
    env_reads (Rs s) (denv_typing_env X denv) tenv ->
    typing_env_fits tenv ->
    Forall2 (alias_read (Rs s)) tys args_m ->
    Forall2
      (fun ty k =>
         exists t : flambda_type,
           type_reads (Rs s) ty t /\ type_fits tenv t /\ kind t = k)
      tys (map fst kinds) ->
    Forall
      (fun c =>
         Typing_env.mem_simple (Some FlambdaBindingTime.Name_mode.normal)
           tenv c
         = true)
      args_m ->
    cmap_find X _
      (SimplifyPort.env.Continuation_uses_env.continuation_arities
         (cue_text X cue)) cont
    = Some arity ->
    arity_reads X arity kinds ->
    wp (SimplifyPort.decl.Continuation_uses_env.record_continuation_use cue
          cont ukind denv tys)
      (fun p s' =>
         let m := SimplifyPort.env.Continuation_uses_env.continuation_uses
                    (cue_text X cue) in
         let m' := SimplifyPort.env.Continuation_uses_env.continuation_uses
                     (cue_text X (fst p)) in
         (forall k, k <> cont -> cmap_find X _ m' k = cmap_find X _ m k)
         /\ exists cu' u tenv_u,
              cmap_find X _ m' cont = Some cu'
              /\ SimplifyPort.env.Continuation_uses.uses (cu_text X cu')
                 = u :: old_uses X m cont
              /\ use_reads (Rs s') X u (tenv_u, args_m)
              /\ meets_chain good tenv tenv_u args_m kinds)
      any_exn n s.
Proof.
  intros T C L F Hfl Hrev Hsv Hkept Hupd cue cont ukind denv tys tenv args_m
    arity kinds s0 n s Hok Hs0 Hh Hha Hhu Hcalls Hte Hfits Htys Hfk Hmem
    Harity Hkinds.
  pose proof (fm_stays_laws starts) as SL.
  held_split SL.
  destruct (held_of_projection _ denv _ _ _ s (keeps_de_typing_env starts denv)
              (text_de_typing_env X T denv) Hok ltac:(assumption))
    as (te & Hte_eq & Hhte).
  cbv beta in Hte_eq. subst te.
  eapply wp_weaken;
    [ apply (via_text_wp _ _ _
               (fun (p : SimplifyPort.env.Continuation_uses_env.t
                         * SimplifyPort.decl.Apply_cont_rewrite_id.t) s' =>
                  let m := SimplifyPort.env.Continuation_uses_env
                             .continuation_uses (cue_text X cue) in
                  let m' := SimplifyPort.env.Continuation_uses_env
                              .continuation_uses (fst p) in
                  (forall k, k <> cont ->
                     cmap_find X _ m' k = cmap_find X _ m k)
                  /\ exists cu' u tenv_u,
                       cmap_find X _ m' cont = Some cu'
                       /\ SimplifyPort.env.Continuation_uses.uses
                            (cu_text X cu')
                          = u :: old_uses X m cont
                       /\ use_reads (Rs s') X u (tenv_u, args_m)
                       /\ meets_chain good tenv tenv_u args_m kinds)
               n s
               (text_cue_record_continuation_use X T cue cont ukind denv tys))
    | intros p s' Hq; exact Hq
    | intros e s' _; exact I ].
  unfold SimplifyPort.env.Continuation_uses_env.record_continuation_use.
  walk SL (keeps_rewrite_id_create starts tt) as id s1.
  apply wp_bind.
  eapply wp_weaken;
    [ exact (add_use_wp starts Rs X good T C L F Hfl Hrev Hsv Hkept Hupd
               (cue_text X cue) cont ukind id denv tys tenv args_m arity kinds
               s0 n s1 ltac:(assumption) ltac:(stays_chain SL)
               ltac:(held_solve SL) ltac:(held_solve SL) ltac:(held_solve SL)
               Hcalls
               (proj2 (te_env_follows _ _ F s s1 (denv_typing_env X denv) tenv
                         ltac:(stays_chain SL) Hhte) Hte)
               Hfits
               (aliases_read_carried _ _ F s s1 tys args_m
                  ltac:(stays_chain SL) ltac:(held_solve SL) Htys)
               (kinded_read_carried _ _ F s s1 tenv tys (map fst kinds)
                  ltac:(stays_chain SL) ltac:(held_solve SL) Hfk)
               Hmem Harity Hkinds)
    | intros t' s' Hq; apply wp_ret; exact Hq
    | intros e s' _; exact I ].
Qed.

(* ======================================================================== *)
(* 5. The statement                                                         *)
(* ======================================================================== *)

Theorem record_use_states : record_use_states_statement.
Proof.
  intros starts Rs X good T C L F Hfl Hrev Hsv Hkept Hupd Hparts dacc cont
    use_kind denv tys tenv args_m kinds n s Hok Hcalls Hheld.
  pose proof (fm_stays_laws starts) as SL.
  held_split SL.
  cbv beta.
  apply wp_premise_in; intros Hte.
  apply wp_premise_in; intros Hfits.
  apply wp_premise_in; intros Htys.
  apply wp_premise_in; intros Hfk.
  apply wp_premise_in; intros Hmem.
  apply wp_premise_in; intros (arity & Harity & Hkinds).
  destruct (Hparts s dacc Hok ltac:(assumption)) as [Hha Hhu].
  eapply wp_weaken;
    [ apply (via_text_wp _ _ _
               (fun (p : SimplifyPort.env.Downwards_acc.t
                         * SimplifyPort.decl.Apply_cont_rewrite_id.t) s' =>
                  let m' := SimplifyPort.env.Continuation_uses_env
                              .continuation_uses
                              (cue_text X (SimplifyPort.env.Downwards_acc
                                             .continuation_uses_env (fst p))) in
                  (forall k, k <> cont ->
                     cmap_find X _ m' k = cmap_find X _ (cuses X dacc) k)
                  /\ exists cu' u tenv_u,
                       cmap_find X _ m' cont = Some cu'
                       /\ SimplifyPort.env.Continuation_uses.uses
                            (cu_text X cu')
                          = u :: old_uses X (cuses X dacc) cont
                       /\ use_reads (Rs s') X u (tenv_u, args_m)
                       /\ meets_chain good tenv tenv_u args_m kinds)
               n s
               (text_da_record_continuation_use X T dacc cont use_kind denv
                  tys))
    | intros p s' Hq; exact Hq
    | intros e s' _; exact I ].
  unfold SimplifyPort.env.Downwards_acc.record_continuation_use.
  apply wp_bind.
  eapply wp_weaken;
    [ exact (cue_record_use_wp starts Rs X good T C L F Hfl Hrev Hsv Hkept
               Hupd
               (SimplifyPort.env.Downwards_acc.continuation_uses_env
                  (da_text X dacc))
               cont use_kind denv tys tenv args_m arity kinds s n s Hok
               (stays_refl _ SL s) ltac:(held_solve SL) Hha Hhu
               (record_use_calls_add _ Rs X dacc cont denv tys s Hcalls)
               Hte Hfits Htys Hfk Hmem Harity Hkinds)
    | | intros e s' _; exact I ].
  intros [cue' id] s' Hq. cbv beta iota.
  unfold SimplifyPort.env.Downwards_acc.with_continuation_uses_env.
  apply wp_bind_ret. apply wp_ret. exact Hq.
Qed.

(* ======================================================================== *)
(* 6. From the group [environments]                                         *)
(* ======================================================================== *)

Theorem environments_give_subkind_claims : environments_give_subkind_claims_statement.
Proof.
  intros R name_of subkind_of E St Rs HRs. constructor.
  intros alloc_mode ks k sk Hsk n s _ _.
  pose proof (subkind_type_reads R name_of subkind_of E alloc_mode ks k sk
                Hsk n s) as H1.
  pose proof (subkind_type_ok R name_of subkind_of E alloc_mode ks k sk Hsk
                n s) as H2.
  eapply wp_weaken; [exact (wp_and _ _ _ n s H1 H2) | | intros e s' _; exact I].
  intros ty s' [(t & Ht) H]. rewrite HRs. exists t.
  split; [exact Ht | exact (H t Ht)].
Qed.

(* THE NEST OF THE FOLD, from the two groups and the premise at the
   calls of the meet: [claims_give_fold_meets_claims_calls]
   (SimplifyFoldMeetsAtCallsProofs.v) with [meet_alias_left_calls] in
   the place of the group [meet_kept_claims]. *)
Lemma claims_calls_give_fold_meets_claims_calls (St : states)
    (Rs : ocaml_state -> readings)
    (subkind_of : K.With_subkind.t -> option (flambda_kind * param_subkind))
    (HS : subkind_claims St Rs subkind_of) (HM : meet_claims St Rs)
    (HA : forall (te : T.Typing_env.t) (ty1 ty2 : T.t) (s : ocaml_state),
            meet_alias_left_calls St Rs te ty1 ty2 s) :
  forall (te : T.Typing_env.t) (tys : list T.t)
    (kss : list K.With_subkind.t) (s0 : ocaml_state),
    fold_meets_claims_calls St Rs subkind_of te tys kss s0.
Proof.
  intros te tys. revert te.
  induction tys as [ | ty tys IH]; intros te kss s0;
    destruct kss as [ | ks kss]; cbn [fold_meets_claims_calls]; try exact I.
  split; [exact (subkind_claims_give_calls St Rs subkind_of HS None ks s0) | ].
  intros n s Hok Hst Hheld. unfold wp, ends.
  destruct
    (Port_monad.run
       (T.unknown_with_subkind None
          SimplifyPort.decl.Target_system.Machine_width.mk_Sixty_four ks)
       n s)
    as [kind_ty s1 | e s1 | ]; [ | exact I | exact I].
  split; [exact (proj1 (meet_claims_give_calls St Rs HM te ty kind_ty s1)) | ].
  split; [exact (HA te ty kind_ty s1) | ].
  intros n' s' Hok' Hst' Hh'. unfold wp, ends.
  destruct (Port_monad.run (T.meet te ty kind_ty) n' s')
    as [answer s2 | e s2 | ]; [ | exact I | exact I].
  destruct answer as [[ty' te'] | ].
  - exact (IH te' kss s2).
  - exact (IH te kss s2).
Qed.

Theorem environments_give_record_use_calls : environments_give_record_use_calls_statement.
Proof.
  intros R X name_of T E St Rs HRs dacc cont denv tys s0 W Hmk HA.
  pose proof (environments_give_subkind_claims R name_of (subkind_of X) E St
                Rs HRs) as HS.
  pose proof (environments_give_meet_claims R name_of (subkind_of X) E St Rs
                HRs) as HM.
  intros n s _ _ _.
  eapply wp_weaken;
    [exact (text_ret_wp _ _ _ n s (text_de_typing_env X T denv))
    | | intros e s' _; exact I].
  intros te s1 [Hte _]. cbv beta in Hte. subst te.
  intros n1 s2 _ _ _.
  eapply wp_weaken; [exact (W n1 s2) | | intros e s' _; exact I].
  intros w s3 Hw. split; [exact Hw | ].
  intros arity Harity n2 s4 _ _ _.
  eapply wp_weaken; [exact (Hmk arity Harity n2 s4) | | intros e s' _; exact I].
  intros kss s5 Hkeep. split.
  - exact (environments_give_fold_meets_calls R name_of (subkind_of X) E St
             Rs HRs (denv_typing_env X denv) tys kss s5 Hkeep).
  - exact (claims_calls_give_fold_meets_claims_calls St Rs (subkind_of X) HS
             HM HA (denv_typing_env X denv) tys kss s5).
Qed.

Print Assumptions record_use_states.
Print Assumptions environments_give_record_use_calls.
Print Assumptions environments_give_subkind_claims.
