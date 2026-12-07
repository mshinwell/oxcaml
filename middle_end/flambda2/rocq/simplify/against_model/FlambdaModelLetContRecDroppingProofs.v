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

(* THE ORIGIN OF THIS FILE. The proofs go as the proofs of
   FlambdaModelExitsProofs.v of this folder go, and apply its lemmas by
   name: [group_dropping_ends], [group_dropping_progress] and the
   proof of [let_cont_rec_dropping_rebuilt] are [group_rebuilt_ends],
   [group_rebuilt_progress] and the proof of [let_cont_rec_rebuilt]
   of that file, line for line, with the rebuilt group run from the
   values that the masks keep ([handler_start_masked] and
   [agree_ends] of that file, as in its proof of
   [let_cont_dropping_rebuilt]); the proof of
   [handlers_dropping_in_order] is that of
   [handlers_rebuilt_in_order]. What a recursive group does when it
   is run ([group_ends], [let_cont_recursive_alone], [entered] and
   the lemmas on them) is that file's and is applied as it is. A
   lemma of the model is applied by name, [lookup_none_among] of
   semantics/FlambdaRunUnderProofs.v, a file of this project. No
   file of the compiler was read for this file. *)

(* The proofs of the statements of
   FlambdaModelLetContRecDroppingSpec.v. Nothing here needs review. *)

From Stdlib Require Import ZArith List Bool Lia.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec FlambdaContainerTypesProofs FlambdaValueSpec FlambdaHeapSpec
  FlambdaSemanticsSpec FlambdaSemanticsLawsProofs FlambdaExitWorldSpec
  FlambdaExitWorldProofs FlambdaBindersSpec FlambdaRunUnderSpec
  FlambdaRunUnderProofs FlambdaNominalSpec FlambdaUnusedParamsSpec
  FlambdaWellFormedSpec FlambdaRangeSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaBindingTime FlambdaTypingEnv FlambdaTypingEnvSpec.
From SimplifyAgainstModel Require Import FlambdaModelParamsDroppedSpec
  FlambdaModelTagsSpec FlambdaModelExitsSpec FlambdaModelExitsProofs
  FlambdaModelLetContRecDroppingSpec.
Import ListNotations.

(* ======================================================================== *)
(* The answers at the exits by the continuations of a group                 *)
(* ======================================================================== *)

Theorem dropping_among_parts : dropping_among_parts_statement.
Proof.
  intros mask_at ks after vars w o. unfold answers_dropping_among.
  split; intros H; rewrite H; reflexivity.
Qed.

Theorem dropping_among_none : dropping_among_none_statement.
Proof.
  intros ks after vars w o.
  unfold answers_dropping_among, answers_same_among, world_kept. simpl.
  rewrite world_eta. reflexivity.
Qed.

Theorem dropping_among_avoid : dropping_among_avoid_statement.
Proof.
  intros k mask_at ks after Havoid vars w w' Hne Hafter Hk o.
  unfold answers_dropping_among in Hafter |- *.
  destruct (among (exit_cont w) ks).
  - injection Hafter as ->. contradiction (Hne Hk).
  - exact (Havoid vars w w' Hne Hafter Hk o).
Qed.

Theorem dropping_among_stable : dropping_among_stable_statement.
Proof.
  intros params mask_at ks after Hstable vars handler_vars vs Hbind w o.
  unfold answers_dropping_among.
  destruct (among (exit_cont w) ks); [ reflexivity | ].
  exact (Hstable vars handler_vars vs Hbind w o).
Qed.

Theorem dropping_among_fail_any : dropping_among_fail_any_statement.
Proof.
  intros mask_at ks after Hfail vars w. unfold answers_dropping_among.
  destruct (among (exit_cont w) ks);
    [ intros H; discriminate H | exact (Hfail vars w) ].
Qed.

Theorem apply_cont_dropping_among : apply_cont_dropping_among_statement.
Proof.
  intros good tenv mask_at ks after ac Hamong.
  apply
    (apply_cont_answers_at good tenv
       (answers_dropping (ac_continuation ac) (mask_at (ac_continuation ac))
          (answers_same_at (ac_continuation ac) after))
       (answers_dropping_among mask_at ks after) ac).
  - intros vars w o Hk. unfold answers_dropping_among.
    rewrite Hk, Hamong, dropping_same_at, Hk, Pos.eqb_refl. reflexivity.
  - apply apply_cont_dropping_rebuilt. apply apply_cont_rebuilt_same.
    intros vars w o Hk. unfold answers_same_at. simpl in Hk.
    rewrite Hk, Pos.eqb_refl. reflexivity.
Qed.

(* The answers at an exit by a continuation of the group, and at
   another exit. *)
Lemma dropping_among_in (mask_at : continuation -> option (list bool))
    (handlers : list (continuation * continuation_handler))
    (after : answers) (vars : env) (w : exit_world) (o : ending)
    (h : continuation_handler) :
  lookup (exit_cont w) handlers = Some h ->
  answers_dropping_among mask_at (map fst handlers) after vars w o
  <-> o = Leaves (world_kept (mask_at (exit_cont w)) w).
Proof.
  intros Hlookup. unfold answers_dropping_among.
  assert (Hin : among (exit_cont w) (map fst handlers) = true)
    by exact (lookup_some_among _ _ _ Hlookup).
  rewrite Hin. reflexivity.
Qed.

Lemma dropping_among_out (mask_at : continuation -> option (list bool))
    (handlers : list (continuation * continuation_handler))
    (after : answers) (vars : env) (w : exit_world) (o : ending) :
  lookup (exit_cont w) handlers = None ->
  answers_dropping_among mask_at (map fst handlers) after vars w o
  <-> after vars w o.
Proof.
  intros Hlookup. unfold answers_dropping_among.
  assert (Hout : among (exit_cont w) (map fst handlers) = false)
    by exact (lookup_none_among _ _ Hlookup).
  rewrite Hout. reflexivity.
Qed.

(* ======================================================================== *)
(* The handlers rebuilt, with the parameters that the masks keep            *)
(* ======================================================================== *)

Theorem handlers_dropping_none : handlers_dropping_none_statement.
Proof.
  intros good target after handlers handlers' Hrebuilt k params metadata
    handler target_env Hlookup Htarget.
  destruct (Hrebuilt k params metadata handler target_env Hlookup Htarget)
    as (handler' & Hlookup' & Hhandler).
  exists metadata, handler'. split; [ exact Hlookup' | ].
  split; [ exact I | ]. split; [ | exact Hhandler ].
  split; reflexivity.
Qed.

Theorem handlers_dropping_in_order : handlers_dropping_in_order_statement.
Proof.
  intros good target mask_at after handlers handlers' Hall.
  induction Hall
    as [ | [k [params metadata handler]] [k' [params' metadata' handler']]
           handlers handlers' Hpair Hall [IHrebuilt IHnone]].
  - split;
      [ intros k params metadata handler target_env Hlookup;
        discriminate Hlookup
      | intros k _; reflexivity ].
  - destruct Hpair as (-> & -> & Hfits & Hkept & Hpair). split.
    + intros k0 params0 metadata0 handler0 target_env Hlookup Htarget.
      revert Hlookup. simpl. destruct (Pos.eqb k0 k) eqn:Hk.
      * apply Pos.eqb_eq in Hk. subst k0. intros [= <- <- <-].
        exists metadata', handler'. split; [ reflexivity | ].
        split; [ exact Hfits | ]. split; [ exact Hkept | ].
        exact (Hpair target_env Htarget).
      * intros Hlookup.
        exact (IHrebuilt k0 params0 metadata0 handler0 target_env Hlookup
                 Htarget).
    + intros k0. simpl.
      destruct (Pos.eqb k0 k); [ intros H; discriminate H | exact (IHnone k0) ].
Qed.

(* ======================================================================== *)
(* The way up                                                               *)
(* ======================================================================== *)

(* THE WAY UP, after an exit by a continuation of the group from
   which both groups go on, the rebuilt one from the values that the
   mask keeps: where the rebuilt group ends, the group goes wrong, or
   it leaves and the answers permit how the rebuilt group ended. *)
Lemma group_dropping_ends (good : Typing_env.t -> static_env -> env -> Prop)
    (tenv : Typing_env.t) (target : continuation -> option Typing_env.t)
    (mask_at : continuation -> option (list bool)) (after : answers)
    (handlers handlers' : list (continuation * continuation_handler))
    (body : expr) (def_vars : env) :
  forallb (fun '(_, h) => handler_code_closed h) handlers = true ->
  forallb (fun '(_, h) => handler_numbers_in_range h) handlers = true ->
  env_in_range def_vars ->
  (∀ k : continuation, lookup k handlers = None -> lookup k handlers' = None)
  ->
  (∀ k : continuation, lookup k handlers' <> None -> answers_avoid k after) ->
  (∀ (k : continuation) (params : list variable) (metadata : handler_metadata)
     (handler : expr),
    lookup k handlers = Some (Handler params metadata handler) ->
    target k <> None ->
    answers_stable params after) ->
  entries_admit good tenv target handlers body ->
  handlers_rebuilt_dropping good target mask_at
    (answers_dropping_among mask_at (map fst handlers) after) handlers
    handlers' ->
  ∀ (w' : exit_world) (o' : ending),
    group_ends handlers' def_vars w' o' ->
    ∀ (w : exit_world) (params : list variable) (metadata : handler_metadata)
      (handler : expr),
      w' = world_kept (mask_at (exit_cont w)) w ->
      lookup (exit_cont w) handlers = Some (Handler params metadata handler) ->
      entered good tenv target handlers def_vars w ->
      group_ends handlers def_vars w Fails
      ∨ ∃ wf : exit_world,
          group_ends handlers def_vars w (Leaves wf) ∧ after def_vars wf o'.
Proof.
  intros Hclosed Hnumbers Hvars Hnone Havoid Hstables Hentries Hrebuilt w' o'
    Hgroup'.
  induction Hgroup'
    as [w' Hlookup' | w' params' metadata' handler' Hlookup' Hstart'
        | w' params' metadata' handler' hv' Hlookup' Hstart' Hwrong'
        | w' w1' params' metadata' handler' hv' o' Hlookup' Hstart' Hw1'
            Hgroup1' IH];
    intros w params metadata handler Hw' Hlookup Hentered; subst w';
    (destruct (handler_start params metadata def_vars w) as [hv | ] eqn:Hstart;
     [ | left;
         exact
           (Group_no_start handlers def_vars w params metadata handler Hlookup
              Hstart) ]);
    destruct
      (entered_start good tenv target handlers def_vars w params metadata
         handler hv Hnumbers Hvars Hentered Hlookup Hstart)
      as (target_env & valuation & Htarget & Hstart_h & Hstatics_w
          & Hrange_h);
    destruct
      (Hrebuilt (exit_cont w) params metadata handler target_env Hlookup
         Htarget)
      as (metadata0 & handler0 & Hlookup0 & Hfits & Hkept & Hhandler);
    destruct
      (handler_start_masked (mask_at (exit_cont w)) params metadata metadata0
         handler0 def_vars w hv Hfits Hkept Hstart)
      as (hv0 & Hstart0 & Hagree);
    pose proof
      (fun o : ending =>
         agree_ends handler0 hv hv0 (exit_statics w) (exit_heap w)
           (exit_reads w) o Hagree)
      as Hsame;
    cbn [world_kept exit_cont] in Hlookup'; rewrite Hlookup0 in Hlookup'.
  - discriminate Hlookup'.
  - injection Hlookup' as <- <- <-. rewrite Hstart0 in Hstart'.
    discriminate Hstart'.
  - injection Hlookup' as <- <- <-. rewrite Hstart0 in Hstart'.
    injection Hstart' as <-.
    destruct
      (Hhandler hv (exit_statics w) (exit_heap w) (exit_reads w) valuation
         (starts_weaker _ good _ _ _ _ (fun H => proj1 H) Hstart_h) Hstatics_w
         Hrange_h)
      as [_ Hends].
    destruct (handler_start_some params metadata def_vars w hv Hstart)
      as (_ & _ & Hbind).
    assert (Hhas : target (exit_cont w) <> None)
      by (rewrite Htarget; discriminate).
    pose proof (Hstables _ _ _ _ Hlookup Hhas) as Hstable.
    destruct (Hends Fails (proj2 (Hsame Fails) Hwrong'))
      as [Hwrong | (w1 & Hw1 & HA)].
    + left.
      exact
        (Group_wrong handlers def_vars w params metadata handler hv Hlookup
           Hstart Hwrong).
    + destruct (lookup (exit_cont w1) handlers) as [h1 | ] eqn:Hlookup1.
      * pose proof (proj1 (dropping_among_in mask_at handlers after hv w1 Fails
                             h1 Hlookup1) HA) as Heq.
        discriminate Heq.
      * pose proof (proj1 (dropping_among_out mask_at handlers after hv w1 Fails
                             Hlookup1) HA) as HA'.
        right. exists w1. split.
        -- exact
             (Group_step handlers def_vars w w1 params metadata handler hv
                (Leaves w1) Hlookup Hstart Hw1
                (Group_leaves handlers def_vars w1 Hlookup1)).
        -- exact (proj1 (Hstable def_vars hv (exit_values w) Hbind w1 Fails)
                    HA').
  - injection Hlookup' as <- <- <-. rewrite Hstart0 in Hstart'.
    injection Hstart' as <-.
    destruct
      (Hhandler hv (exit_statics w) (exit_heap w) (exit_reads w) valuation
         (starts_weaker _ good _ _ _ _ (fun H => proj1 H) Hstart_h) Hstatics_w
         Hrange_h)
      as [_ Hends].
    destruct (handler_start_some params metadata def_vars w hv Hstart)
      as (_ & _ & Hbind).
    assert (Hhas : target (exit_cont w) <> None)
      by (rewrite Htarget; discriminate).
    pose proof (Hstables _ _ _ _ Hlookup Hhas) as Hstable.
    destruct (Hends (Leaves w1') (proj2 (Hsame (Leaves w1')) Hw1'))
      as [Hwrong | (w1 & Hw1 & HA)].
    + left.
      exact
        (Group_wrong handlers def_vars w params metadata handler hv Hlookup
           Hstart Hwrong).
    + pose proof
        (entered_next good tenv target handlers body def_vars w params
           metadata handler hv w1 Hentries Hclosed Hnumbers Hvars Hentered
           Hlookup Hstart Hw1)
        as Hentered1.
      destruct (lookup (exit_cont w1) handlers)
        as [[params1 metadata1 handler1] | ] eqn:Hlookup1.
      * pose proof (proj1 (dropping_among_in mask_at handlers after hv w1
                             (Leaves w1') _ Hlookup1) HA) as Heq.
        injection Heq as Heq.
        destruct (IH w1 params1 metadata1 handler1 Heq Hlookup1 Hentered1)
          as [Hfails | (wf & Hgroup & Hafter)].
        -- left.
           exact
             (Group_step handlers def_vars w w1 params metadata handler hv
                Fails Hlookup Hstart Hw1 Hfails).
        -- right. exists wf. split; [ | exact Hafter ].
           exact
             (Group_step handlers def_vars w w1 params metadata handler hv
                (Leaves wf) Hlookup Hstart Hw1 Hgroup).
      * pose proof (proj1 (dropping_among_out mask_at handlers after hv w1
                             (Leaves w1') Hlookup1) HA) as HA'.
        pose proof (proj1 (Hstable def_vars hv (exit_values w) Hbind w1
                             (Leaves w1')) HA') as HA''.
        right. exists w1. split.
        -- exact
             (Group_step handlers def_vars w w1 params metadata handler hv
                (Leaves w1) Hlookup Hstart Hw1
                (Group_leaves handlers def_vars w1 Hlookup1)).
        -- exact
             (group_outside_answers after handlers handlers' def_vars w1 w1'
                o' Hnone Havoid Hlookup1 HA'' Hgroup1').
Qed.

(* THE WAY UP, the other part: where the group leaves, by an exit
   that the answers answer and do not let the rebuilt term fail at,
   the rebuilt group ends, run from the values that the mask keeps. *)
Lemma group_dropping_progress
    (good : Typing_env.t -> static_env -> env -> Prop) (tenv : Typing_env.t)
    (target : continuation -> option Typing_env.t)
    (mask_at : continuation -> option (list bool)) (after : answers)
    (handlers handlers' : list (continuation * continuation_handler))
    (body : expr) (def_vars : env) :
  forallb (fun '(_, h) => handler_code_closed h) handlers = true ->
  forallb (fun '(_, h) => handler_numbers_in_range h) handlers = true ->
  env_in_range def_vars ->
  (∀ k : continuation, lookup k handlers = None -> lookup k handlers' = None)
  ->
  (∀ k : continuation, lookup k handlers' <> None -> answers_avoid k after) ->
  (∀ (k : continuation) (params : list variable) (metadata : handler_metadata)
     (handler : expr),
    lookup k handlers = Some (Handler params metadata handler) ->
    target k <> None ->
    answers_stable params after) ->
  entries_admit good tenv target handlers body ->
  handlers_rebuilt_dropping good target mask_at
    (answers_dropping_among mask_at (map fst handlers) after) handlers
    handlers' ->
  ∀ (w : exit_world) (o : ending),
    group_ends handlers def_vars w o ->
    ∀ (wf : exit_world) (h : continuation_handler),
      o = Leaves wf ->
      lookup (exit_cont w) handlers = Some h ->
      entered good tenv target handlers def_vars w ->
      (∃ o0 : ending, after def_vars wf o0) ->
      ~ after def_vars wf Fails ->
      ∃ o' : ending,
        group_ends handlers' def_vars (world_kept (mask_at (exit_cont w)) w) o'.
Proof.
  intros Hclosed Hnumbers Hvars Hnone Havoid Hstables Hentries Hrebuilt w o
    Hgroup.
  induction Hgroup
    as [w Hlookup | w params metadata handler Hlookup Hstart
        | w params metadata handler hv Hlookup Hstart Hwrong
        | w w1 params metadata handler hv o Hlookup Hstart Hw1 Hgroup1 IH];
    intros wf h Heq Hin Hentered Hsome Hnot.
  - rewrite Hlookup in Hin. discriminate Hin.
  - discriminate Heq.
  - discriminate Heq.
  - subst o. clear h Hin.
    destruct
      (entered_start good tenv target handlers def_vars w params metadata
         handler hv Hnumbers Hvars Hentered Hlookup Hstart)
      as (target_env & valuation & Htarget & Hstart_h & Hstatics_w
          & Hrange_h).
    destruct
      (Hrebuilt (exit_cont w) params metadata handler target_env Hlookup
         Htarget)
      as (metadata' & handler' & Hlookup' & Hfits & Hkept & Hhandler).
    destruct
      (handler_start_masked (mask_at (exit_cont w)) params metadata metadata'
         handler' def_vars w hv Hfits Hkept Hstart)
      as (hv' & Hstart' & Hagree).
    pose proof
      (fun o : ending =>
         agree_ends handler' hv hv' (exit_statics w) (exit_heap w)
           (exit_reads w) o Hagree)
      as Hsame.
    destruct
      (Hhandler hv (exit_statics w) (exit_heap w) (exit_reads w) valuation
         (starts_weaker _ good _ _ _ _ (fun H => proj1 H) Hstart_h) Hstatics_w
         Hrange_h)
      as [Hprogress Hends].
    destruct (handler_start_some params metadata def_vars w hv Hstart)
      as (_ & _ & Hbind).
    assert (Hhas : target (exit_cont w) <> None)
      by (rewrite Htarget; discriminate).
    pose proof (Hstables _ _ _ _ Hlookup Hhas) as Hstable.
    pose proof
      (entered_next good tenv target handlers body def_vars w params metadata
         handler hv w1 Hentries Hclosed Hnumbers Hvars Hentered Hlookup Hstart
         Hw1)
      as Hentered1.
    destruct (lookup (exit_cont w1) handlers) as [h1 | ] eqn:Hlookup1.
    + (* The handler leaves by a continuation of the group. *)
      destruct (Hprogress w1 Hw1) as [oh Hoh].
      { exists (Leaves (world_kept (mask_at (exit_cont w1)) w1)).
        exact (proj2 (dropping_among_in mask_at handlers after hv w1 _ _
                        Hlookup1) eq_refl). }
      { intros HF.
        pose proof (proj1 (dropping_among_in mask_at handlers after hv w1 Fails
                             _ Hlookup1) HF) as H.
        discriminate H. }
      destruct (Hends oh Hoh) as [Hwrong | (w2 & Hw2 & HA)].
      { exfalso.
        pose proof (ends_unique _ (Leaves w1) Fails Hw1 Hwrong) as H.
        discriminate H. }
      rewrite (exits_world_unique _ _ _ Hw2 Hw1) in HA.
      pose proof (proj1 (dropping_among_in mask_at handlers after hv w1 oh _
                           Hlookup1) HA) as ->.
      destruct (IH wf h1 eq_refl eq_refl Hentered1 Hsome Hnot)
        as [o' Hgroup'].
      exists o'.
      exact
        (Group_step handlers' def_vars (world_kept (mask_at (exit_cont w)) w)
           (world_kept (mask_at (exit_cont w1)) w1)
           (keep_all_or (mask_at (exit_cont w)) params) metadata' handler' hv'
           o' Hlookup' Hstart' (proj1 (Hsame _) Hoh) Hgroup').
    + (* The handler leaves the group: that exit is the one of the
         group. *)
      pose proof
        (group_leaves_inv handlers def_vars w1 (Leaves wf) Hgroup1 Hlookup1)
        as Heq.
      injection Heq as ->.
      destruct (Hprogress w1 Hw1) as [oh Hoh].
      { destruct Hsome as [o0 Ho0]. exists o0.
        apply (proj2 (dropping_among_out mask_at handlers after hv w1 o0
                        Hlookup1)).
        exact (proj2 (Hstable def_vars hv (exit_values w) Hbind w1 o0) Ho0). }
      { intros HF. apply Hnot.
        exact
          (proj1 (Hstable def_vars hv (exit_values w) Hbind w1 Fails)
             (proj1 (dropping_among_out mask_at handlers after hv w1 Fails
                       Hlookup1) HF)).
      }
      destruct (Hends oh Hoh) as [Hwrong | (w2 & Hw2 & HA)].
      { exfalso.
        pose proof (ends_unique _ (Leaves w1) Fails Hw1 Hwrong) as H.
        discriminate H. }
      rewrite (exits_world_unique _ _ _ Hw2 Hw1) in HA.
      pose proof
        (proj1 (Hstable def_vars hv (exit_values w) Hbind w1 oh)
           (proj1 (dropping_among_out mask_at handlers after hv w1 oh Hlookup1)
              HA))
        as HA'.
      destruct oh as [w1' | ]; [ | contradiction (Hnot HA') ].
      exists (Leaves w1').
      exact
        (Group_step handlers' def_vars (world_kept (mask_at (exit_cont w)) w)
           w1' (keep_all_or (mask_at (exit_cont w)) params) metadata' handler'
           hv' (Leaves w1') Hlookup' Hstart' (proj1 (Hsame _) Hoh)
           (group_outside_leaves after handlers handlers' def_vars w1 w1'
              Hnone Havoid Hlookup1 HA' Hnot)).
Qed.

Theorem let_cont_rec_dropping_rebuilt : let_cont_rec_dropping_rebuilt_statement.
Proof.
  intros good tenv target mask_at after handlers handlers' body body' Hcode
    Hcode' Hbind Hnone Havoid Hstables Hentries Hbody Hrebuilt vars statics hp
    rd valuation Hstart Hstatics Hrange.
  destruct (handlers_bind_statics handlers) eqn:Hbinds.
  { apply wrong_rebuilt_here.
    exact (let_cont_recursive_statics_wrong handlers body vars statics hp rd
             Hbinds). }
  pose proof
    (let_cont_recursive_alone handlers body vars statics hp rd Hcode Hstatics
       Hbinds)
    as Hsource.
  pose proof
    (let_cont_recursive_alone handlers' body' vars statics hp rd Hcode'
       Hstatics (Hbind eq_refl))
    as Htarget.
  simpl in Hcode. apply andb_true_iff in Hcode.
  destruct Hcode as [Hclosed Hbody_closed].
  destruct Hrange as (He & Hvars & Hstatics_range & Hheap). simpl in He.
  apply andb_true_iff in He. destruct He as [Hnumbers Hbody_numbers].
  pose proof
    (conj Hbody_numbers (conj Hvars (conj Hstatics_range Hheap)))
    as Hrange_body.
  destruct (Hbody vars statics hp rd valuation Hstart Hstatics Hrange_body)
    as [Hbody_progress Hbody_ends].
  pose proof
    (entered_body good tenv target handlers body vars statics hp rd valuation)
    as Hentered.
  split.
  - (* Where the group leaves, the rebuilt group ends. *)
    intros wf Hwf [o0 Ho0] Hnot.
    destruct (proj1 (Hsource (Leaves wf)) Hwf)
      as [[_ Heq] | (w0 & Hw0 & Hgroup)]; [ discriminate Heq | ].
    pose proof
      (Hentered w0 Hentries Hbody_closed Hstart Hstatics Hrange_body Hw0)
      as Hentered0.
    destruct (lookup (exit_cont w0) handlers) as [h0 | ] eqn:Hlookup0.
    + destruct (Hbody_progress w0 Hw0) as [ob Hob].
      { exists (Leaves (world_kept (mask_at (exit_cont w0)) w0)).
        exact (proj2 (dropping_among_in mask_at handlers after vars w0 _ _
                        Hlookup0) eq_refl). }
      { intros HF.
        pose proof (proj1 (dropping_among_in mask_at handlers after vars w0
                             Fails _ Hlookup0) HF) as H.
        discriminate H. }
      destruct (Hbody_ends ob Hob) as [Hwrong | (w & Hw & HA)].
      { exfalso.
        pose proof (ends_unique _ (Leaves w0) Fails Hw0 Hwrong) as H.
        discriminate H. }
      rewrite (exits_world_unique _ _ _ Hw Hw0) in HA.
      pose proof (proj1 (dropping_among_in mask_at handlers after vars w0 ob _
                           Hlookup0) HA) as ->.
      destruct
        (group_dropping_progress good tenv target mask_at after handlers
           handlers' body vars Hclosed Hnumbers Hvars Hnone Havoid Hstables
           Hentries Hrebuilt w0 (Leaves wf) Hgroup wf h0 eq_refl Hlookup0
           Hentered0 (ex_intro _ o0 Ho0) Hnot)
        as [o' Hgroup'].
      exists o'. apply (proj2 (Htarget o')). right.
      exists (world_kept (mask_at (exit_cont w0)) w0).
      split; [ exact Hob | exact Hgroup' ].
    + pose proof
        (group_leaves_inv handlers vars w0 (Leaves wf) Hgroup Hlookup0)
        as Heq.
      injection Heq as ->.
      destruct (Hbody_progress w0 Hw0) as [ob Hob].
      { exists o0.
        exact (proj2 (dropping_among_out mask_at handlers after vars w0 o0
                        Hlookup0) Ho0).
      }
      { intros HF. apply Hnot.
        exact (proj1 (dropping_among_out mask_at handlers after vars w0 Fails
                        Hlookup0) HF). }
      destruct (Hbody_ends ob Hob) as [Hwrong | (w & Hw & HA)].
      { exfalso.
        pose proof (ends_unique _ (Leaves w0) Fails Hw0 Hwrong) as H.
        discriminate H. }
      rewrite (exits_world_unique _ _ _ Hw Hw0) in HA.
      pose proof (proj1 (dropping_among_out mask_at handlers after vars w0 ob
                           Hlookup0) HA) as HA'.
      destruct ob as [w0' | ]; [ | contradiction (Hnot HA') ].
      exists (Leaves w0'). apply (proj2 (Htarget (Leaves w0'))). right.
      exists w0'. split; [ exact Hob | ].
      exact
        (group_outside_leaves after handlers handlers' vars w0 w0' Hnone
           Havoid Hlookup0 HA' Hnot).
  - (* Where the rebuilt group ends, the group goes wrong, or leaves
       and the answers permit that ending. *)
    intros o' Ho'.
    destruct (proj1 (Htarget o') Ho')
      as [[Hwrong' ->] | (w0' & Hw0' & Hgroup')].
    + destruct (Hbody_ends Fails Hwrong') as [Hwrong | (w0 & Hw0 & HA)].
      * left. apply (proj2 (Hsource Fails)). left.
        split; [ exact Hwrong | reflexivity ].
      * destruct (lookup (exit_cont w0) handlers) as [h0 | ] eqn:Hlookup0.
        { pose proof (proj1 (dropping_among_in mask_at handlers after vars w0
                               Fails h0 Hlookup0) HA) as H.
          discriminate H. }
        right. exists w0. split.
        -- apply (proj2 (Hsource (Leaves w0))). right. exists w0.
           split; [ exact Hw0 | exact (Group_leaves handlers vars w0
                                         Hlookup0) ].
        -- exact (proj1 (dropping_among_out mask_at handlers after vars w0 Fails
                           Hlookup0) HA).
    + destruct (Hbody_ends (Leaves w0') Hw0') as [Hwrong | (w0 & Hw0 & HA)].
      * left. apply (proj2 (Hsource Fails)). left.
        split; [ exact Hwrong | reflexivity ].
      * pose proof
          (Hentered w0 Hentries Hbody_closed Hstart Hstatics Hrange_body Hw0)
          as Hentered0.
        destruct (lookup (exit_cont w0) handlers)
          as [[params0 metadata0 handler0] | ] eqn:Hlookup0.
        -- pose proof (proj1 (dropping_among_in mask_at handlers after vars w0
                                (Leaves w0') _ Hlookup0) HA) as Heq.
           injection Heq as Heq.
           destruct
             (group_dropping_ends good tenv target mask_at after handlers
                handlers' body vars Hclosed Hnumbers Hvars Hnone Havoid
                Hstables Hentries Hrebuilt w0' o' Hgroup' w0 params0 metadata0
                handler0 Heq Hlookup0 Hentered0)
             as [Hfails | (wf & Hgroup & Hafter)].
           ++ left. apply (proj2 (Hsource Fails)). right. exists w0.
              split; [ exact Hw0 | exact Hfails ].
           ++ right. exists wf. split; [ | exact Hafter ].
              apply (proj2 (Hsource (Leaves wf))). right. exists w0.
              split; [ exact Hw0 | exact Hgroup ].
        -- pose proof (proj1 (dropping_among_out mask_at handlers after vars w0
                                (Leaves w0') Hlookup0) HA) as HA'.
           right. exists w0. split.
           ++ apply (proj2 (Hsource (Leaves w0))). right. exists w0.
              split; [ exact Hw0 | exact (Group_leaves handlers vars w0
                                            Hlookup0) ].
           ++ exact
                (group_outside_answers after handlers handlers' vars w0 w0' o'
                   Hnone Havoid Hlookup0 HA' Hgroup').
Qed.
