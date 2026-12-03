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

(* CR mshinwell: the lemma [k_map_flow] (lines 543 to 569 at 9e0849ea41)
   writes out, in its statement and its proof, the callback of
   [record_args_for_data_flow] of Simplify_apply_cont_expr.v, lines 263 to
   268 (simplify_apply_cont_expr.ml, lines 189 to 192). That text is
   Simplify_apply_cont_expr.v of the Rocq text, which follows
   middle_end/flambda2/simplify/simplify_apply_cont_expr.ml (Git blob
   2a9c558970ede893ec94b411a7888deb62b1e4de), a file under the compiler's
   licence. The words of its head that this file follows no file of the
   compiler, or writes out no function of it, are of the file as a whole,
   and not of these parts. It is written for these proofs, and is not a
   transcription of that text as a function (PROVENANCE.md has the row).
   This file has the MIT header of an original file: are more credits owed? *)


(* The proofs of the statements of SimplifyApplyContCorrectSpec.v. The
   lemmas [uses_after_wide], [simplify_apply_cont_core_kept_wide] and
   [simplify_apply_cont_within_wide] are the landed [uses_after]
   (SimplifyApplyContProofs.v), [simplify_apply_cont_core_kept] and the
   proof of [simplify_apply_cont_within] (SimplifyApplyContWithinProofs.v),
   their statements and proofs copied with the old uses read by
   [uses_read_wide]. This file follows no file of the compiler. *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaSemanticsSpec.
From OxCamlFlambda2Types Require Import FlambdaTypingEnv FlambdaMeetSpec.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Simplify_apply_cont_expr.
Require SimplifyPort.env.Downwards_acc SimplifyPort.env.Downwards_env
  SimplifyPort.env.Continuation_uses_env SimplifyPort.env.Continuation_uses
  SimplifyPort.env.One_continuation_use.
From SimplifyPortAgainstModel Require Import FlambdaPortIntArithInvalidSpec
  FlambdaPortIntArithInvalidProofs SimplifyTactics SimplifySimpleSpec.
From SimplifyPortAgainstModel Require Import SimplifyExprReadingsSpec
  SimplifyExprContractsSpec SimplifyApplyContSpec SimplifyApplyContProofs
  FlambdaModelExitsSpec FlambdaModelExitsProofs
  SimplifyApplyContWithinSpec SimplifyApplyContWithinProofs
  SimplifyExprFormsSpec.
Import ListNotations.
From SimplifyPortAgainstModel Require SimplifyApplyClausesSpec.
From SimplifyPortAgainstModel Require Import SimplifyExprGeneralChoiceSpec.
From SimplifyPortAgainstModel Require SimplifyExprGeneralChoiceProofs.

Local Abbreviation URW := SimplifyApplyClausesSpec.uses_read_wide.

Lemma uses_after_wide (R : readings) (X : expr_readings) (C : cmaps X)
    (dacc dacc' : DA.t)
    (cont : SimplifyPort.decl.Continuation.t)
    (cu' : SimplifyPort.decl.Continuation_uses.t)
    (u : SimplifyPort.decl.One_continuation_use.t)
    (use_m : FlambdaTypingEnv.Typing_env.t * list FlambdaModel.simple)
    (old : SimplifyPort.decl.Continuation.t ->
           list (FlambdaTypingEnv.Typing_env.t * list FlambdaModel.simple)) :
  (forall k, k <> cont ->
     cmap_find X _ (cuses X dacc') k = cmap_find X _ (cuses X dacc) k) ->
  cmap_find X _ (cuses X dacc') cont = Some cu' ->
  SimplifyPort.env.Continuation_uses.uses (cu_text X cu')
  = u :: old_uses X (cuses X dacc) cont ->
  use_reads R X u use_m ->
  (forall k, URW R X dacc k (old k)) ->
  forall k,
    exists new,
      URW R X dacc' k (new ++ old k)
      /\ (k <> cont -> new = [])
      /\ (k = cont -> new = [use_m]).
Proof.
  intros Helse Hhere Huses Hu Hold k.
  destruct (cont_eq_dec X C k cont) as [-> | Hne].
  - exists [use_m]. split; [ | split; [intros H; contradiction | reflexivity]].
    unfold URW, SimplifyApplyClausesSpec.uses_read_wide.
    fold (cuses X dacc'). rewrite Hhere, Huses. cbn.
    constructor; [left; exact Hu | ].
    specialize (Hold cont).
    unfold URW, SimplifyApplyClausesSpec.uses_read_wide in Hold.
    fold (cuses X dacc) in Hold.
    unfold old_uses. destruct (cmap_find X _ (cuses X dacc) cont).
    + exact Hold.
    + rewrite Hold. constructor.
  - exists []. split; [ | split; [reflexivity | intros H; contradiction]].
    cbn. unfold URW, SimplifyApplyClausesSpec.uses_read_wide.
    fold (cuses X dacc'). rewrite (Helse k Hne).
    exact (Hold k).
Qed.

Lemma simplify_apply_cont_core_kept_wide (R : readings) (X : expr_readings)
    (name_of : SimplifyPort.decl.Name.t -> option FlambdaTypeGrammar.name)
    (good : good_type)
    (Q : SimplifyPort.decl.Simplified_expr.t * DA.t -> Prop) :
  texts X -> cmaps X -> apply_conts X -> simplified X -> accumulator R ->
  simples R -> library -> environments R name_of (subkind_of X) ->
  good_meet_valued good -> good_kept_by_meets good ->
  forall (dacc : DA.t) (ac : SimplifyPort.decl.Apply_cont_expr.t)
    (ac_m : FlambdaModel.apply_cont) (tenv : FlambdaTypingEnv.Typing_env.t)
    (old : SimplifyPort.decl.Continuation.t ->
           list (FlambdaTypingEnv.Typing_env.t * list FlambdaModel.simple))
    (kinds : list (FlambdaKindModel.flambda_kind
                   * FlambdaKindModel.param_subkind))
    (down_to_up :
       SimplifyPort.decl.Simplify_common.down_to_up
         SimplifyPort.decl.Simplified_expr.t)
    (kept : DA.t -> DA.t -> Prop),
    (forall d1 d2 d3 : DA.t, kept d1 d2 -> kept d2 d3 -> kept d1 d3) ->
    (forall (d : DA.t) (cont : SimplifyPort.decl.Continuation.t)
       (kind : SimplifyPort.decl.Continuation_use_kind.t)
       (denv : SimplifyPort.decl.Downwards_env.t)
       (tys : list SimplifyPort.decl.Flambda2_types.t),
       if_returns
         (SimplifyPort.decl.Downwards_acc.record_continuation_use d cont kind
            denv tys)
         (fun r => kept d (fst r))) ->
    (forall (d : DA.t)
       (f : SimplifyPort.decl.Flow.Acc.t -> M SimplifyPort.decl.Flow.Acc.t),
       if_returns (SimplifyPort.decl.Downwards_acc.map_flow_acc d f)
         (fun d' => kept d d')) ->
    accumulator_reads R dacc tenv ->
    use_width_is_64 X dacc ->
    FlambdaMeetSpec.typing_env_fits tenv ->
    apply_cont_reads R X ac ac_m ->
    Forall
      (fun arg_m =>
         FlambdaTypingEnv.Typing_env.mem_simple
           (Some FlambdaBindingTime.Name_mode.normal) tenv arg_m
         = true)
      (FlambdaModel.ac_args ac_m) ->
    (forall k, URW R X dacc k (old k)) ->
    arity_recorded X dacc (fst (fst (ac_parts X ac))) kinds ->
    args_of_kinds tenv (FlambdaModel.ac_args ac_m) (map fst kinds) ->
    fold_meets_keep R X dacc ac ->
    (forall (dacc' : DA.t) (se : SimplifyPort.decl.Simplified_expr.t),
       (forall k,
          exists new,
            URW R X dacc' k (new ++ old k)
            /\ (k <> fst (fst (ac_parts X ac)) -> new = [])
            /\ (k = fst (fst (ac_parts X ac)) ->
                exists tenv_u args_m',
                  new = [(tenv_u, args_m')]
                  /\ Forall2
                       (FlambdaTypingEnvRefinementSpec.canonical_in_terms tenv)
                       (FlambdaModel.ac_args ac_m) args_m'
                  /\ met_chain good tenv tenv_u args_m' kinds)) ->
       kept dacc dacc' ->
       (exists ac' args id,
          is_simplified_apply_cont X se ac' args id
          /\ apply_cont_described R X tenv ac_m ac' args) ->
       if_returns (down_to_up dacc' se) Q) ->
    if_returns
      (SimplifyPort.Simplify_apply_cont_expr.simplify_apply_cont dacc ac
         down_to_up) Q.
Proof.
  intros T C A S AC SI L Ev Hsv Hkept dacc ac ac_m tenv old kinds down_to_up
    kept Htrans Hkrec Hkflow Hacc W Hfits Hac Hmem Hold Harity Hak Hfmk Hdown.
  destruct Harity as (arity & Hcmap & Hkinds).
  specialize (Hfmk arity Hcmap).
  apply if_returns_from_state. intros st.
  pose proof (accumulator_text_env R X T dacc tenv st Hacc) as Henv.
  unfold apply_cont_reads in Hac.
  destruct (ac_parts X ac) as [[cont args0] trap] eqn:Hparts.
  destruct Hac as (Hk & Hargs0 & Htrap).
  cbn [fst snd] in Hcmap, Hfmk, Hdown.
  unfold SimplifyPort.Simplify_apply_cont_expr.simplify_apply_cont.
  repeat m_assoc.
  eapply if_returns_bind; [exact (rat_ret _ _ _ (ac_get_args X A ac)) | ].
  intros a Ha. cbv beta in Ha. rewrite Hparts in Ha. cbn in Ha. subst a.
  eapply if_returns_bind;
    [exact (if_returns_conj _ _ _
              (simplify_simples_read R X T AC SI dacc tenv args0 _
                 (map fst kinds) Hacc Hargs0 Hmem Hak)
              Hfmk) | ].
  intros [args tys] [(args_m' & Hargs & Hcan & Htys & Hfk & Hmemc) Hmk].
  cbn in Hargs, Htys, Hfk, Hmk.
  cbv beta iota.
  repeat m_assoc. m_any use_kind.
  repeat m_assoc.
  eapply if_returns_bind; [exact (rat_ret _ _ _ (text_da_denv X T dacc)) | ].
  intros denv Hd. cbv beta in Hd. subst denv.
  repeat m_assoc.
  eapply if_returns_bind;
    [exact (rat_ret _ _ _ (ac_get_continuation X A ac)) | ].
  intros k0 Hk0. cbv beta in Hk0. rewrite Hparts in Hk0. cbn in Hk0.
  subst k0.
  assert (Hmk' :
            forall arity' : SimplifyPort.decl.Flambda_arity.t_Unarized,
              cmap_find X _
                (SimplifyPort.env.Continuation_uses_env.continuation_arities
                   (cue_of X dacc)) cont
              = Some arity' ->
              if_returns
                (SimplifyPort.decl.Flambda_arity.unarized_components arity')
                (fun kss =>
                   subkind_meets_keep R
                     (denv_typing_env X
                        (SimplifyPort.env.Downwards_acc.denv (da_text X dacc)))
                     tys kss)).
  { intros arity' Hc'. rewrite Hcmap in Hc'. injection Hc' as <-.
    exact Hmk. }
  eapply if_returns_bind;
    [exact (if_returns_conj _ _ _
              (da_record_continuation_use R X name_of good T C L Ev Hsv
                 Hkept dacc cont use_kind _ tys tenv args_m' kinds Henv W
                 Hfits Htys Hfk Hmemc (ex_intro _ arity (conj Hcmap Hkinds))
                 Hmk')
              (Hkrec dacc cont use_kind _ tys))
    | ].
  intros [dacc1 id]
    [(Helse & cu' & u & tenv_u & Hhere & Huses & Hu & Hchain) Hk1].
  cbn [fst snd] in *. cbv beta iota.
  repeat m_assoc.
  eapply if_returns_bind;
    [exact (if_returns_conj _ _ _ (da_map_flow_acc X T dacc1 _)
              (Hkflow dacc1 _)) | ].
  intros dacc2 [Hcu2 Hk2].
  repeat m_assoc. m_any dbg. repeat m_assoc. m_any denv2. m_any dbg2.
  eapply if_returns_bind; [exact (ac_with_debuginfo X A ac dbg2) | ].
  intros ac' Hac'.
  eapply if_returns_bind;
    [exact (se_simplified_apply_cont X S ac' args id) | ].
  intros se Hse.
  apply Hdown.
  - intros k.
    assert (Helse2 : forall k', k' <> cont ->
              cmap_find X _ (cuses X dacc2) k'
              = cmap_find X _ (cuses X dacc) k').
    { intros k' Hk'. rewrite Hcu2. exact (Helse k' Hk'). }
    rewrite <- Hcu2 in Hhere.
    destruct (uses_after_wide R X C dacc dacc2 cont cu' u (tenv_u, args_m') old
                Helse2 Hhere Huses Hu Hold k) as (new & Hnew & Hne & Heq).
    exists new. split; [exact Hnew | split; [exact Hne | ]].
    intros E. exists tenv_u, args_m'. split; [exact (Heq E) | ].
    split; [exact Hcan | exact Hchain].
  - exact (Htrans dacc dacc1 dacc2 Hk1 Hk2).
  - exists ac', args, id. split; [exact Hse | ].
    split.
    + unfold apply_cont_reads. rewrite Hac', Hparts. auto.
    + exists args_m'. auto.
Qed.

Lemma simplify_apply_cont_within_wide :
  forall (R : readings) (X : expr_readings),
    forall name_of : SimplifyPort.decl.Name.t -> option FlambdaTypeGrammar.name,
    texts X -> cmaps X -> apply_conts X -> simplified X -> accumulator R ->
    simples R -> library -> environments R name_of (subkind_of X) ->
    forall (good : FlambdaTypingEnv.Typing_env.t ->
                   FlambdaValueSpec.static_env -> FlambdaSemanticsSpec.env ->
                   Prop),
      good_meet_valued good -> good_kept_by_meets good ->
      forall (Q : SimplifyPort.decl.Simplified_expr.t * DA.t -> Prop)
        (dacc : DA.t) (ac : SimplifyPort.decl.Apply_cont_expr.t)
        (ac_m : FlambdaModel.apply_cont)
        (tenv : FlambdaTypingEnv.Typing_env.t)
        (old : SimplifyPort.decl.Continuation.t ->
               list (FlambdaTypingEnv.Typing_env.t
                     * list FlambdaModel.simple))
        (metadata_of :
           SimplifyPort.decl.Continuation.t -> FlambdaModel.handler_metadata)
        (down_to_up :
           SimplifyPort.decl.Simplify_common.down_to_up
             SimplifyPort.decl.Simplified_expr.t)
        (kept : DA.t -> DA.t -> Prop),
        (forall d1 d2 d3 : DA.t, kept d1 d2 -> kept d2 d3 -> kept d1 d3) ->
        (forall (d : DA.t) (cont : SimplifyPort.decl.Continuation.t)
           (kind : SimplifyPort.decl.Continuation_use_kind.t)
           (denv : SimplifyPort.decl.Downwards_env.t)
           (tys : list SimplifyPort.decl.Flambda2_types.t),
           if_returns
             (SimplifyPort.decl.Downwards_acc.record_continuation_use d cont
                kind denv tys)
             (fun r => kept d (fst r))) ->
        (forall (d : DA.t)
           (f : SimplifyPort.decl.Flow.Acc.t ->
                M SimplifyPort.decl.Flow.Acc.t),
           if_returns (SimplifyPort.decl.Downwards_acc.map_flow_acc d f)
             (fun d' => kept d d')) ->
        accumulator_reads R dacc tenv ->
        use_width_is_64 X dacc ->
        FlambdaMeetSpec.typing_env_fits tenv ->
        apply_cont_reads R X ac ac_m ->
        Forall
          (fun arg_m =>
             FlambdaTypingEnv.Typing_env.mem_simple
               (Some FlambdaBindingTime.Name_mode.normal) tenv arg_m
             = true)
          (FlambdaModel.ac_args ac_m) ->
        (forall k, URW R X dacc k (old k)) ->
        arity_recorded_as X dacc (fst (fst (ac_parts X ac)))
          (metadata_of (fst (fst (ac_parts X ac)))) ->
        args_of_kinds tenv (FlambdaModel.ac_args ac_m)
          (FlambdaModel.hm_params_kinds
             (metadata_of (fst (fst (ac_parts X ac))))) ->
        fold_meets_keep R X dacc ac ->
        (forall (dacc' : DA.t) (se : SimplifyPort.decl.Simplified_expr.t),
           (forall k : SimplifyPort.decl.Continuation.t,
              exists new,
                URW R X dacc' k (new ++ old k)
                /\ FlambdaModelExitsSpec.exits_shown_all good tenv
                     (FlambdaModel.Apply_cont ac_m) (cont_of X k)
                     (metadata_of k) new
                /\ SimplifyExprFormsSpec.uses_know tenv new) ->
           kept dacc dacc' ->
           apply_cont_data R X tenv ac_m se ->
           if_returns (down_to_up dacc' se) Q) ->
        if_returns
          (SimplifyPort.Simplify_apply_cont_expr.simplify_apply_cont dacc ac
             down_to_up)
          Q.

Proof.
  intros R X name_of T C A S AC SI L Ev good Hsv Hkept Q dacc ac ac_m tenv
    old metadata_of down_to_up kept Htrans Hkrec Hkflow Hacc W Hfits Hac Hmem
    Hold Harity Hak Hfmk Hdown.
  destruct Harity as (kinds & Harity & Hmk & Hms).
  rewrite Hmk in Hak.
  apply (simplify_apply_cont_core_kept_wide R X name_of good Q T C A S AC SI L
           Ev
           Hsv Hkept dacc ac ac_m tenv old kinds down_to_up kept Htrans Hkrec
           Hkflow Hacc W Hfits Hac Hmem Hold Harity Hak Hfmk).
  intros dacc' se Huses Hkd Hdata. apply Hdown; [ | exact Hkd | exact Hdata].
  intros k. destruct (Huses k) as (new & Hnew & Hne & Heq).
  exists new. split; [exact Hnew | ].
  assert (Hk : cont_of X (fst (fst (ac_parts X ac)))
               = FlambdaModel.ac_continuation ac_m).
  { unfold apply_cont_reads in Hac.
    destruct (ac_parts X ac) as [[c a] t]. exact (proj1 Hac). }
  destruct (cont_eq_dec X C k (fst (fst (ac_parts X ac)))) as [E | E].
  - destruct (Heq E) as (tenv_u & args' & -> & Hcan & Hchain).
    subst k. split.
    + intros outers Hknown. rewrite Hk.
      exact (apply_cont_recorded_use_shown (within_all good outers) tenv
               tenv_u ac_m args' kinds _ Hcan
               (met_chain_within_all good tenv tenv_u outers args' kinds
                  Hknown Hchain)
               Hmk Hms).
    + constructor; [ | constructor].
      destruct Hchain as [[Hkept_u Hmem_u] _].
      split; [exact Hkept_u | ].
      intros s Hs. rewrite Hmem_u. exact Hs.
  - rewrite (Hne E). split; [ | constructor].
    intros outers _. apply apply_cont_exits_shown_other.
    rewrite <- Hk. intros E'. apply E.
    exact (cont_of_injective X C _ _ E').
Qed.

From SimplifyPort.decl Require Flambda Simplified_expr Simplify_common
  Simplify_simple Downwards_acc Downwards_env Apply_cont_rewrite_id.
From SimplifyPortAgainstModel Require Import SimplifyStatesSpec
  SimplifyCodesSpec SimplifyCodesDecl SimplifyReachedSpec
  SimplifyReachedProofs SimplifyHeldLawsSpec SimplifyHeldLawsProofs
  SimplifyDeclCallsSpec SimplifyTextCallsSpec SimplifyListTactics
  SimplifyStatesProofs SimplifyExprCorrectProofs
  SimplifyApplyContCorrectSpec.
From SimplifyPortAgainstModel Require SimplifyCallSites
  SimplifySwitchContractsSpec.
Require SimplifyPort.Simplify_expr.

(* ======================================================================== *)
(* The text calls [down_to_up] at its end                                   *)
(* ======================================================================== *)

Lemma run_bind_ext {A B : Type} (m : M A) (f g : A -> M B) (n : nat)
    (s : ocaml_state) :
  (forall (a : A) (n' : nat) (s' : ocaml_state),
     run (f a) n' s' = run (g a) n' s') ->
  run (bind m f) n s = run (bind m g) n s.
Proof.
  intros H. rewrite !run_bind. destruct (run m n s); auto.
Qed.

Lemma run_bind_assoc {A B C : Type} (m : M A) (f : A -> M B)
    (g : B -> M C) (n : nat) (s : ocaml_state) :
  run (bind (bind m f) g) n s = run (bind m (fun a => bind (f a) g)) n s.
Proof.
  rewrite !run_bind;
    destruct (run m n s); try reflexivity; rewrite run_bind; reflexivity.
Qed.

Ltac factor_tail :=
  match goal with
  | |- run (bind ?m ?f) ?n ?s = run (bind (bind ?m ?f') ?g) ?n ?s =>
      rewrite (run_bind_assoc m f' g n s); apply run_bind_ext;
      let a := fresh "a" in
      intros a ? ?; try destruct a; cbn beta iota zeta; factor_tail
  | |- run _ ?n ?s = run (bind (ret ?p) ?g) ?n ?s =>
      rewrite run_bind, run_ret; reflexivity
  end.

(* The continuation that answers what it is given. *)
Definition ret_pair (dacc : DA.t) (se : SimplifyPort.decl.Simplified_expr.t)
    : M (SimplifyPort.decl.Simplified_expr.t * DA.t) :=
  ret (se, dacc).

Lemma apply_cont_text_factor :
  forall (dacc : DA.t) (ac : SimplifyPort.decl.Apply_cont_expr.t)
    (k : SimplifyPort.decl.Simplify_common.down_to_up
           SimplifyPort.decl.Simplified_expr.t) (n : nat) (s : ocaml_state),
    run (SimplifyPort.Simplify_apply_cont_expr.simplify_apply_cont dacc ac k)
      n s
    = run (bind
             (SimplifyPort.Simplify_apply_cont_expr.simplify_apply_cont dacc
                ac ret_pair)
             (fun p => k (snd p) (fst p))) n s.
Proof.
  intros dacc ac k n s.
  unfold SimplifyPort.Simplify_apply_cont_expr.simplify_apply_cont, ret_pair.
  factor_tail.
Qed.

(* ======================================================================== *)
(* The calls of the text keep the states of record                          *)
(* ======================================================================== *)

(* One call of the walk: it keeps, and the rest goes on from the state
   after it. Where the call keeps the states of record ([call_keeps]), is
   made from a state with [ok] that holds what it is given, and the rest,
   on every answer, from every state with [ok] that holds the answer,
   [grows] from the first and [stays] after it, has [wp] of [Q] (at
   [any_exn]), the call then the rest has it. *)
Lemma wp_keep (St : states) {X A B : Type} {CX : dcoded X} {CA : dcoded A}
    (x : X) (m : M A) (k : A -> M B) (Q : B -> ocaml_state -> Prop)
    (n : nat) (s : ocaml_state) :
  call_keeps St x m -> ok St s -> held St s x ->
  (forall (a : A) (s1 : ocaml_state),
     ok St s1 -> held St s1 a -> grows St s s1 ->
     SimplifyStatesSpec.stays St s s1 -> wp (k a) Q any_exn n s1) ->
  wp (bind m k) Q any_exn n s.
Proof.
  intros K Hok Hx H. unfold wp, ends. rewrite run_bind.
  specialize (K n s Hok Hx). unfold wp, ends in K.
  destruct (run m n s) as [a s1 | e s1 |]; [| exact I | exact I].
  destruct K as (Hok1 & Ha & G & St1).
  exact (H a s1 Hok1 Ha G St1).
Qed.

Section Keeps.
  Variable starts : run_start -> Prop.
  #[local] Abbreviation St := (record_states starts).

  Lemma ac_Lr : stays_laws St.
  Proof.
    exact
      (reached_stays_laws list_of_record (simplify_start starts)
         (simplify_seed starts)).
  Qed.

  Ltac kl P c x := keeps_by c x using (in_list P).

  Lemma k_descr (expr : SimplifyPort.decl.Flambda.Expr.t) :
    call_keeps St expr (SimplifyPort.decl.Flambda.Expr.descr expr).
  Proof.
    kl calls_Flambda
      (mk_call _ _ (fun p => SimplifyPort.decl.Flambda.Expr.descr p)) expr.
  Qed.

  Lemma h_apply_cont_of_descr (s : ocaml_state)
      (ac : SimplifyPort.decl.Apply_cont_expr.t) :
    ok St s -> held St s (SimplifyPort.decl.Flambda.Apply_cont ac) ->
    held St s ac.
  Proof.
    intros Hok Hh.
    exact
      (held_of_inverse list_of_record (simplify_start starts)
         (simplify_seed starts)
         (dcode_of SimplifyPort.decl.Flambda.expr_descr)
         (dcode_of SimplifyPort.decl.Apply_cont_expr.t)
         (fun r =>
            match r with
            | SimplifyPort.decl.Flambda.Apply_cont x1 => Some x1
            | _ => None
            end)
         (SimplifyPort.decl.Flambda.Apply_cont ac) ac s
         ltac:(in_values values_Flambda) Hok Hh eq_refl).
  Qed.

  Lemma k_ac_args (ac : SimplifyPort.decl.Apply_cont_expr.t) :
    call_keeps St ac (SimplifyPort.decl.Flambda.Apply_cont.args ac).
  Proof.
    kl calls_Flambda
      (mk_call _ _ (fun p => SimplifyPort.decl.Flambda.Apply_cont.args p)) ac.
  Qed.

  Lemma k_simplify_simples (dacc : DA.t)
      (l : list SimplifyPort.decl.Simple.t) :
    call_keeps St (dacc, l)
      (SimplifyPort.decl.Simplify_simple.simplify_simples dacc l).
  Proof.
    kl calls_Simplify_simple
      (mk_call _ _
         (fun p =>
            SimplifyPort.decl.Simplify_simple.simplify_simples (F p) (S p)))
      (dacc, l).
  Qed.

  Lemma k_use_kind (ctx : SimplifyPort.decl.Simplify_common.apply_cont_context)
      (ac : SimplifyPort.decl.Apply_cont_expr.t) :
    call_keeps St (ctx, ac)
      (SimplifyPort.decl.Simplify_common.apply_cont_use_kind ctx ac).
  Proof.
    kl calls_Simplify_common
      (mk_call _ _
         (fun p =>
            SimplifyPort.decl.Simplify_common.apply_cont_use_kind (F p)
              (S p)))
      (ctx, ac).
  Qed.

  Lemma k_denv (dacc : DA.t) :
    call_keeps St dacc (SimplifyPort.decl.Downwards_acc.denv dacc).
  Proof.
    kl calls_Downwards_acc
      (mk_call _ _ (fun p => SimplifyPort.decl.Downwards_acc.denv p)) dacc.
  Qed.

  Lemma k_ac_continuation (ac : SimplifyPort.decl.Apply_cont_expr.t) :
    call_keeps St ac (SimplifyPort.decl.Flambda.Apply_cont.continuation ac).
  Proof.
    kl calls_Flambda
      (mk_call _ _
         (fun p => SimplifyPort.decl.Flambda.Apply_cont.continuation p)) ac.
  Qed.

  Lemma k_record_use (dacc : DA.t) (cont : SimplifyPort.decl.Continuation.t)
      (kind : SimplifyPort.decl.Continuation_use_kind.t)
      (denv : SimplifyPort.decl.Downwards_env.t)
      (tys : list SimplifyPort.decl.Flambda2_types.t) :
    call_keeps St ((((dacc, cont), kind), denv), tys)
      (SimplifyPort.decl.Downwards_acc.record_continuation_use dacc cont kind
         denv tys).
  Proof.
    kl calls_Downwards_acc
      (mk_call _ _
         (fun p =>
            SimplifyPort.decl.Downwards_acc.record_continuation_use
              (F (F (F (F p)))) (S (F (F (F p)))) (S (F (F p))) (S (F p))
              (S p)))
      ((((dacc, cont), kind), denv), tys).
  Qed.

  Lemma k_map_flow (dacc : DA.t) (ac : SimplifyPort.decl.Apply_cont_expr.t)
      (id : SimplifyPort.decl.Apply_cont_rewrite_id.t)
      (args : list SimplifyPort.decl.Simple.t) :
    call_keeps St (((dacc, ac), id), args)
      (SimplifyPort.decl.Downwards_acc.map_flow_acc dacc
         (fun data_flow =>
            let! tmp1 := SimplifyPort.decl.Flambda.Apply_cont.continuation ac in
            SimplifyPort.decl.Flow.Acc.add_apply_cont_args id tmp1 args
              data_flow)).
  Proof.
    keeps_by
      (mk_call _ _
         ((fun p : DA.t * SimplifyPort.decl.Flambda.Apply_cont.t
                     * SimplifyPort.decl.Apply_cont_rewrite_id.t
                     * list SimplifyPort.decl.Simple.t =>
             SimplifyPort.decl.Downwards_acc.map_flow_acc (F (F (F p)))
               (fun data_flow =>
                  let! tmp1 :=
                    SimplifyPort.decl.Flambda.Apply_cont.continuation
                      (S (F (F p)))
                  in
                  SimplifyPort.decl.Flow.Acc.add_apply_cont_args (S (F p))
                    tmp1 (S p) data_flow))
          : _ -> M DA.t))
      (((dacc, ac), id), args)
      using (in_text SimplifyCallSites.Apply_cont_down_sites
                       .text_calls_apply_cont_down).
  Qed.

  Lemma k_ac_debuginfo (ac : SimplifyPort.decl.Apply_cont_expr.t) :
    call_keeps St ac (SimplifyPort.decl.Flambda.Apply_cont.debuginfo ac).
  Proof.
    kl calls_Flambda
      (mk_call _ _
         (fun p => SimplifyPort.decl.Flambda.Apply_cont.debuginfo p)) ac.
  Qed.

  Lemma k_add_debuginfo (denv : SimplifyPort.decl.Downwards_env.t)
      (dbg : SimplifyPort.decl.Debuginfo.t) :
    call_keeps St (denv, dbg)
      (SimplifyPort.decl.Downwards_env.add_inlined_debuginfo denv dbg).
  Proof.
    kl calls_Downwards_env
      (mk_call _ _
         (fun p =>
            SimplifyPort.decl.Downwards_env.add_inlined_debuginfo (F p)
              (S p)))
      (denv, dbg).
  Qed.

  Lemma k_with_debuginfo (ac : SimplifyPort.decl.Apply_cont_expr.t)
      (dbg : SimplifyPort.decl.Debuginfo.t) :
    call_keeps St (ac, dbg)
      (SimplifyPort.decl.Flambda.Apply_cont.with_debuginfo ac dbg).
  Proof.
    kl calls_Flambda
      (mk_call _ _
         (fun p =>
            SimplifyPort.decl.Flambda.Apply_cont.with_debuginfo (F p)
              (S p)))
      (ac, dbg).
  Qed.

  Lemma k_simplified_apply_cont (ac : SimplifyPort.decl.Apply_cont_expr.t)
      (args : list SimplifyPort.decl.Simple.t)
      (id : SimplifyPort.decl.Apply_cont_rewrite_id.t) :
    call_keeps St ((ac, args), id)
      (SimplifyPort.decl.Simplified_expr.simplified_apply_cont ac args id).
  Proof.
    kl calls_Simplified_expr
      (mk_call _ _
         (fun p =>
            SimplifyPort.decl.Simplified_expr.simplified_apply_cont (F (F p))
              (S (F p)) (S p)))
      ((ac, args), id).
  Qed.

  Lemma h_simples (s : ocaml_state)
      (r : SimplifyPort.decl.Simplify_simple.simplify_simples_result) :
    ok St s -> held St s r ->
    held St s (SimplifyPort.decl.Simplify_simple.simples r)
    /\ held St s (SimplifyPort.decl.Simplify_simple.simple_tys r).
  Proof.
    intros Hok Hr. split.
    - exact
        (held_of_ret_call list_of_record (simplify_start starts)
           (simplify_seed starts)
           (dcode_of SimplifyPort.decl.Simplify_simple.simplify_simples_result)
           (dcode_of (list SimplifyPort.decl.Simple.t))
           (fun r => SimplifyPort.decl.Simplify_simple.simples r) r s
           ltac:(in_values values_Simplify_simple) Hok Hr).
    - exact
        (held_of_ret_call list_of_record (simplify_start starts)
           (simplify_seed starts)
           (dcode_of SimplifyPort.decl.Simplify_simple.simplify_simples_result)
           (dcode_of (list SimplifyPort.decl.Flambda2_types.t))
           (fun r => SimplifyPort.decl.Simplify_simple.simple_tys r) r s
           ltac:(in_values values_Simplify_simple) Hok Hr).
  Qed.

  Lemma h_apply_cont_expr (s : ocaml_state) :
    ok St s ->
    held St s SimplifyPort.decl.Simplify_common.Apply_cont_expr.
  Proof.
    intro Hok.
    exact
      (held_of_constant list_of_record (simplify_start starts)
         (simplify_seed starts)
         (dcode_of SimplifyPort.decl.Simplify_common.apply_cont_context)
         SimplifyPort.decl.Simplify_common.Apply_cont_expr s
         ltac:(in_values values_Simplify_common) Hok).
  Qed.
End Keeps.

Lemma wp_bind_assoc_l {A B C : Type} (m : M A) (f : A -> M B)
    (g : B -> M C) (Q : C -> ocaml_state -> Prop)
    (E : exn -> ocaml_state -> Prop) (n : nat) (s : ocaml_state) :
  wp (bind m (fun a => bind (f a) g)) Q E n s ->
  wp (bind (bind m f) g) Q E n s.
Proof. unfold wp. rewrite run_bind_assoc. auto. Qed.

(* Every fact [held St s0 v] is carried to [s1]. *)
Ltac push s0 s1 G :=
  repeat match goal with
         | H : held _ s0 ?v |- _ =>
             let H' := fresh "Hh" in
             pose proof (held_later _ s0 s1 v H G) as H'; clear H
         end.

(* One step of the walk: [K] keeps; the facts held are carried to the
   state after; [S0] says that it comes after [s]. *)
Ltac kstep Lr s K a :=
  eapply (wp_keep _ _ _ _ _ _ _ K); [assumption | | ];
  [ repeat split; assumption
  | let s1 := fresh "s" in
    let Hok1 := fresh "Hok" in
    let Ha := fresh "Hh" in
    let G := fresh "G" in
    let St1 := fresh "St" in
    intros a s1 Hok1 Ha G St1;
    match goal with
    | S0 : SimplifyStatesSpec.stays _ s ?sp |- _ =>
        push sp s1 G;
        let S1 := fresh "S0" in
        pose proof (stays_trans _ Lr s sp s1 S0 St1) as S1; clear S0;
        clear G St1
    end ].

Lemma apply_cont_text_keeps (starts : run_start -> Prop) (dacc : DA.t)
    (ac : SimplifyPort.decl.Apply_cont_expr.t) (n : nat) (s : ocaml_state) :
  ok (record_states starts) s -> held (record_states starts) s (dacc, ac) ->
  wp (SimplifyPort.Simplify_apply_cont_expr.simplify_apply_cont dacc ac
        ret_pair)
    (fun p s1 =>
       ok (record_states starts) s1
       /\ held (record_states starts) s1 (snd p, fst p)
       /\ SimplifyStatesSpec.stays (record_states starts) s s1)
    any_exn n s.
Proof.
  intros Hok [Hd Ha].
  change (held (record_states starts) s dacc) in Hd.
  change (held (record_states starts) s ac) in Ha.
  pose proof (ac_Lr starts) as Lr.
  pose proof (stays_refl _ Lr s) as S0.
  unfold SimplifyPort.Simplify_apply_cont_expr.simplify_apply_cont, ret_pair.
  apply wp_bind_assoc_l.
  kstep Lr s (k_ac_args starts ac) args0.
  kstep Lr s (k_simplify_simples starts dacc args0) r.
  match goal with
  | Hr : held _ ?s2 r, Hok2 : ok _ ?s2 |- _ =>
      destruct (h_simples starts s2 r Hok2 Hr) as [Hargs Htys]; clear Hr
  end.
  destruct r as [args tys].
  match goal with
  | Hok2 : ok _ ?s2 |- _ =>
      change (held (record_states starts) s2 args) in Hargs;
      change (held (record_states starts) s2 tys) in Htys
  end.
  cbn beta iota.
  match goal with
  | Hok2 : ok _ ?s2 |- _ =>
      pose proof (h_apply_cont_expr starts s2 Hok2) as Hace
  end.
  kstep Lr s
    (k_use_kind starts SimplifyPort.decl.Simplify_common.Apply_cont_expr
       ac) uk.
  apply wp_bind_assoc_l.
  kstep Lr s (k_denv starts dacc) denv.
  apply wp_bind_assoc_l.
  kstep Lr s (k_ac_continuation starts ac) cont.
  kstep Lr s (k_record_use starts dacc cont uk denv tys) p.
  destruct p as [dacc1 id].
  match goal with
  | H : held _ ?s6 (dacc1, id) |- _ =>
      destruct H as [Hd1 Hid];
      change (held (record_states starts) s6 dacc1) in Hd1;
      change (held (record_states starts) s6 id) in Hid
  end.
  cbv zeta.
  kstep Lr s (k_map_flow starts dacc1 ac id args) dacc2.
  kstep Lr s (k_ac_debuginfo starts ac) dbg.
  apply wp_bind_assoc_l.
  kstep Lr s (k_denv starts dacc2) denv2.
  kstep Lr s (k_add_debuginfo starts denv2 dbg) dbg2.
  kstep Lr s (k_with_debuginfo starts ac dbg2) ac'.
  kstep Lr s (k_simplified_apply_cont starts ac' args id) se.
  unfold wp, ends. rewrite run_ret. cbn [fst snd].
  split; [assumption |]. split; [split; assumption | assumption].
Qed.

Lemma run_bind_ret {A : Type} (m : M A) (n : nat) (s : ocaml_state) :
  run (bind m (fun a => ret a)) n s = run m n s.
Proof.
  rewrite run_bind;
    destruct (run m n s); try reflexivity; rewrite run_ret; reflexivity.
Qed.

Lemma if_returns_true {A : Type} (m : M A) : if_returns m (fun _ => True).
Proof. intros n s. unfold wp. destruct (run m n s); exact I. Qed.

(* At every choice of the clauses at a direct call: the proof that
   the theorem below had, with the names of the choice at [D]. *)
Theorem simplify_apply_cont_down_correct_gen : simplify_apply_cont_down_correct_gen_statement.
Proof.
  unfold simplify_apply_cont_down_correct_gen_statement, correct_down_case_gen,
    down_case, down_at.
  intros D starts R X S Gs Us Ws Is Iu Ps PRp PRt good name_of T C Ap Sd Acc Sim
    L Ev Sw Hsv
    Hkept f _ w dacc expr k n s out s' Hok Hpre Hrun.
  pose proof (ac_Lr starts) as Lr.
  unfold down_pre in Hpre.
  destruct Hpre as (Hh & [_ Hac] & Hreads & Hacc & Hfit & Huses & Hasks).
  destruct Hh as [Hhd Hhe].
  change (held (record_states starts) s dacc) in Hhd.
  change (held (record_states starts) s expr) in Hhe.
  unfold is_apply_cont in Hac. destruct Hac as [ac_m Hem].
  unfold the_reads_gen in Hreads.
  apply (gfp_unfold _ _ (SimplifyExprGeneralChoiceProofs.reads_step_gen_monotone
    _ _ _ _ _ _)) in Hreads.
  rewrite Hem in Hreads.
  unfold reads_step_gen, reads_clause_gen in Hreads. cbn beta iota zeta in
    Hreads.
  unfold the_asks_gen in Hasks.
  apply (gfp_unfold _ _ (SimplifyExprGeneralChoiceProofs.asks_step_gen_monotone
    _ _ _ _ _ _ _)) in Hasks.
  rewrite Hem in Hasks.
  unfold asks_step_gen, asks_clause_gen, asks_apply_cont in Hasks.
  cbn beta iota zeta in Hasks.
  unfold descr_then, later_ok, if_returns_okp in Hreads, Hasks.
  destruct f as [| f0].
  { cbn in Hrun. discriminate. }
  cbn [SimplifyPort.Simplify_expr.simplify_expr] in Hrun.
  rewrite run_bind in Hrun.
  pose proof (Hreads n s Hok (stays_refl _ Lr s) Hhe) as Hd.
  pose proof (Hasks n s Hok (stays_refl _ Lr s) Hhe) as Ha.
  pose proof (k_descr starts expr n s Hok Hhe) as Kd.
  unfold wp, ends in Hd, Ha, Kd.
  destruct (run (SimplifyPort.decl.Flambda.Expr.descr expr) n s)
    as [d s1 | e1 s1 |] eqn:Ed; try discriminate.
  destruct Hd as (ac & -> & Hacr).
  destruct (Ha ac eq_refl) as (W & Hmem & Har & Hak & Hfmk).
  destruct Kd as (Hok1 & Hdh & G1 & St1).
  pose proof (h_apply_cont_of_descr starts s1 ac Hok1 Hdh) as Hach.
  pose proof (held_later _ s s1 dacc Hhd G1) as Hhd1.
  cbn beta iota in Hrun.
  rewrite <- run_bind_ret in Hrun.
  rewrite (SimplifySwitchContractsSpec.text_simplify_apply_cont _ _ _ Sw
             dacc ac k n s1) in Hrun.
  rewrite apply_cont_text_factor, run_bind in Hrun.
  pose proof (apply_cont_text_keeps starts dacc ac n s1 Hok1
                (conj Hhd1 Hach)) as Kt.
  pose proof
    (simplify_apply_cont_within_wide R X name_of T C Ap Sd Acc Sim L Ev good
       Hsv Hkept
       (fun p =>
          (forall k0 : SimplifyPort.decl.Continuation.t,
             exists new,
               URW R X (snd p) k0 (new ++ dw_old w k0)
               /\ FlambdaModelExitsSpec.exits_shown_all good (dw_tenv w)
                    (FlambdaModel.Apply_cont ac_m) (cont_of X k0)
                    (dw_metadata_of w k0) new
               /\ SimplifyExprFormsSpec.uses_know (dw_tenv w) new)
          /\ apply_cont_data R X (dw_tenv w) ac_m (fst p))
       dacc ac ac_m (dw_tenv w) (dw_old w) (dw_metadata_of w) ret_pair
       (fun _ _ => True) (fun _ _ _ _ _ => I)
       (fun d cont kind denv tys => if_returns_true _)
       (fun d g => if_returns_true _)
       Hacc W Hfit Hacr Hmem Huses Har Hak Hfmk) as Hc.
  assert (Hrest :
            forall (dacc' : DA.t) (se : SimplifyPort.decl.Simplified_expr.t),
              (forall k0 : SimplifyPort.decl.Continuation.t,
                 exists new,
                   URW R X dacc' k0 (new ++ dw_old w k0)
                   /\ FlambdaModelExitsSpec.exits_shown_all good (dw_tenv w)
                        (FlambdaModel.Apply_cont ac_m) (cont_of X k0)
                        (dw_metadata_of w k0) new
                   /\ SimplifyExprFormsSpec.uses_know (dw_tenv w) new) ->
              True ->
              apply_cont_data R X (dw_tenv w) ac_m se ->
              if_returns (ret_pair dacc' se)
                (fun p =>
                   (forall k0 : SimplifyPort.decl.Continuation.t,
                      exists new,
                        URW R X (snd p) k0 (new ++ dw_old w k0)
                        /\ FlambdaModelExitsSpec.exits_shown_all good
                             (dw_tenv w) (FlambdaModel.Apply_cont ac_m)
                             (cont_of X k0) (dw_metadata_of w k0) new
                        /\ SimplifyExprFormsSpec.uses_know (dw_tenv w) new)
                   /\ apply_cont_data R X (dw_tenv w) ac_m (fst p))).
  { intros dacc' se Hu _ Hdat n0 s0. unfold ret_pair, wp, ends.
    rewrite run_ret. split; [exact Hu | exact Hdat]. }
  specialize (Hc Hrest n s1).
  unfold wp, ends in Hc, Kt.
  destruct (run (SimplifyPort.Simplify_apply_cont_expr.simplify_apply_cont
                   dacc ac ret_pair) n s1)
    as [[se dacc1] s2 | e2 s2 |] eqn:Et; try discriminate.
  destruct Kt as (Hok2 & Hh2 & St12).
  destruct Hc as [Hcu Hcd].
  cbn [fst snd] in Hcu, Hcd, Hh2, Hrun.
  exists s2, dacc1, se.
  split; [exact Hok2 |].
  split; [exact (stays_trans _ Lr s s1 s2 St1 St12) |].
  split; [| exact Hrun].
  unfold down_post. split; [exact Hh2 |].
  exists (FlambdaModel.Apply_cont ac_m). rewrite Hem.
  split; [exact (FlambdaAlphaSpec.Alpha_refl _) |].
  split; [| split; [exact I | exact Hcd]].
  intros k0 _. exact (Hcu k0).
Qed.

(* At [D_none], the theorem above. *)
Theorem simplify_apply_cont_down_correct : simplify_apply_cont_down_correct_statement.
Proof. exact (simplify_apply_cont_down_correct_gen D_none). Qed.
