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

(* The proof of the statement (DW) of SimplifySwitchWithinSpec.v.
   Nothing here needs review but that the theorem has the statement of
   its name. Nothing is assumed in this file: the readings, the groups
   of contracts and the premises of the statement are premises of the
   theorem.

   THE PROOF IS THAT OF (D), ADAPTED: [arm_meet_w], [arm_kept_w],
   [others_not_taken_w], [arm_kept_data_w], [switch_inv_w],
   [simplify_arm_step_w] and the proof of the theorem are copies of
   [arm_meet], [arm_kept], [others_not_taken], [arm_kept_data],
   [switch_inv], [simplify_arm_step] and the proof of
   [simplify_switch_down] (SimplifySwitchProofs.v), changed where they
   carry the exits of each arm and of the [Switch] at
   [within_all good outers] for every list that the environment knows,
   and what each environment knows of names, and [kept]: the fold
   carries [kept dacc] of its accumulator ([simplify_arm_kept], from
   the premises on the two calls of [simplify_arm] whose accumulator it
   carries to the pair that it returns), and after the fold each call
   whose accumulator is carried on adds a step, joined by
   transitivity; the branch of one arm reads [arm_env_kept] at the
   environment of its arm, carried through the filter of the arms; the
   branch that specializes is read from [specialized_kept] at the
   accumulator after the arms ([choosing_of_inv], [choosing_flow]).
   The other lemmas of that file, of the model and of
   SimplifyApplyContWithinProofs.v are applied by name. 1. An arm not
   taken, and the meet of one arm; 2. the fold over the arms; 3. (DW);
   4. [fun _ _ => True] has every premise on [kept]
   ([kept_true_has_premises]). NO PIECE OF THE TEXT IS WRITTEN OUT:
   each step is taken from the goal.

   This file follows no file of the compiler. *)

From Stdlib Require Import ZArith List Sorting Lia.
From OxCamlFlambda2 Require FlambdaModel FlambdaKindModel FlambdaValueSpec
  FlambdaSemanticsSpec.
From OxCamlFlambda2Types Require FlambdaTypeGrammar FlambdaTypingEnv
  FlambdaTypingEnvSpec FlambdaBindingTime.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Simplify_switch_expr.
Require SimplifyPort.env.Downwards_acc SimplifyPort.env.Downwards_env
  SimplifyPort.env.Continuation_uses_env.
From SimplifyPort.decl Require Are_lifting_conts Continuation_use_kind
  Flambda_arity Flow.
From SimplifyPortAgainstModel Require Import FlambdaPortIntArithInvalidSpec
  FlambdaPortIntArithInvalidProofs SimplifyTactics SimplifyReadingsSpec
  SimplifyExprReadingsSpec SimplifyExprContractsSpec SimplifyApplyContSpec
  SimplifyApplyContProofs SimplifySwitchReadingsSpec
  SimplifySwitchContractsSpec.
Import ListNotations.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaValueSpec FlambdaSemanticsSpec FlambdaClosuresSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaBindingTime FlambdaTypingEnv
  FlambdaTypingEnvSpec FlambdaTypingEnvKindedSpec FlambdaMeetSpec
  FlambdaSimplifySwitchProofs FlambdaMeetKeepsSpec.
From SimplifyPortAgainstModel Require Import FlambdaModelExitsSpec
  FlambdaModelSwitchArmSpec FlambdaModelSwitchArmProofs
  SimplifyTypingEnvContractsSpec SimplifySwitchSpec.
From SimplifyPortAgainstModel Require Import SimplifyApplyContProofs
  FlambdaModelExitsProofs.
From SimplifyPortAgainstModel Require Import SimplifySimpleProofs
  SimplifySwitchProofs SimplifyApplyContWithinProofs SimplifySwitchWithinSpec.

(* ======================================================================== *)
(* Part 1                                                                   *)
(* ======================================================================== *)

(* An arm not taken from the starts with [good] is not taken from those
   with any list kept. *)
Lemma not_taken_within_all (good : Typing_env.t -> static_env -> env -> Prop)
    (outers : list (Typing_env.t * env)) (tenv : Typing_env.t) (s : simple)
    (d : Z) :
  arm_not_taken good tenv s d ->
  arm_not_taken (within_all good outers) tenv s d.
Proof.
  intros H statics vars valuation (Hb & Hs & Ha & Hg).
  apply (H statics vars valuation).
  exact (conj Hb (conj Hs (conj Ha
           (proj1 (proj1 (within_all_parts good outers tenv statics
                            valuation) Hg))))).
Qed.

(* THE MEET OF ONE ARM, as [arm_meet] of SimplifySwitchProofs.v, with
   the starts of the arm at every list kept and what the environment of
   the arm keeps of the first. *)
Lemma arm_meet_w (R : readings)
    (name_of : SimplifyPort.decl.Name.t -> option name)
    (subkind_of :
       SimplifyPort.decl.Flambda_kind.With_subkind.t ->
       option (flambda_kind * param_subkind))
    (good : Typing_env.t -> static_env -> env -> Prop) :
  environments R name_of subkind_of ->
  good_meet_valued good -> good_kept_by_meets good ->
  forall (te : T.Typing_env.t) (ty sty : T.t) (tenv : Typing_env.t)
    (s_m c_m : simple) (ty_m : flambda_type) (d : Z),
    env_reads R te tenv ->
    typing_env_fits tenv ->
    no_extensions tenv ->
    Typing_env.mem_simple (Some Name_mode.normal) tenv s_m = true ->
    simple_of_kind tenv s_m (Naked_number Kind_naked_immediate) ->
    Typing_env.type_simple_in_term_exn tenv (Some Name_mode.normal) s_m
    = Some (Some (ty_m, c_m)) ->
    type_reads R ty ty_m ->
    type_reads R sty (this_naked_immediate d) ->
    if_returns (T.meet te ty sty)
      (fun r =>
         match r with
         | SimplifyPort.decl.Or_bottom.Bottom =>
           arm_not_taken good tenv s_m d
         | SimplifyPort.decl.Or_bottom.Ok (_, env_d) =>
           exists tenv_d : Typing_env.t,
             env_reads R env_d tenv_d
             /\ (forall outers : list (Typing_env.t * env),
                   outers_known tenv outers ->
                   arm_starts (within_all good outers) (within_all good outers)
                     tenv s_m d tenv_d)
             /\ (forall s : simple,
                   Typing_env.mem_simple (Some Name_mode.normal) tenv_d s
                   = Typing_env.mem_simple (Some Name_mode.normal) tenv s)
             /\ typing_env_fits tenv_d
             /\ typing_env_kept tenv tenv_d
         end).
Proof.
  intros E Hval Hkeep te ty sty tenv s_m c_m ty_m d Hte Hfits Hnoext Hmem
    Hkind Htsit Hty Hsty.
  assert (Hasked : meet_asked R te ty sty tenv ty_m (this_naked_immediate d)).
  { refine (conj Hte (conj Hty (conj Hsty _))).
    exact (switch_arm_meet_inputs tenv s_m c_m ty_m d Hfits Hmem Hkind
             Htsit). }
  destruct (type_simple_in_term_exn_answer tenv _ s_m c_m ty_m Htsit)
    as (k & nm & mm & _ & Ety & _).
  assert (Htags : forall valuation : env,
            type_tags_of_blocks valuation ty_m
            /\ type_tags_of_blocks valuation (this_naked_immediate d)).
  { intros valuation. split; apply no_tag_names_tags;
      [rewrite Ety; apply alias_tags_nil | reflexivity]. }
  pose proof (if_returns_conj _ _ _
                (meet_answer_reads R name_of subkind_of E _ _ _ _ _ _ Hasked)
                (if_returns_conj _ _ _
                   (meet_ok R name_of subkind_of E _ _ _ _ _ _ Hasked)
                   (if_returns_conj _ _ _
                      (meet_bottom R name_of subkind_of E _ _ _ _ _ _ Hasked)
                      (if_returns_conj _ _ _
                         (meet_terms R name_of subkind_of E _ _ _ _ _ _
                            Hasked)
                         (meet_kept R name_of subkind_of E _ _ _ _ _ _
                            Hasked)))))
    as Hall.
  assert (Heq1 : equation_names_with_kinds ty_m = [])
    by (rewrite Ety; destruct k as [| [] | |]; reflexivity).
  assert (Heq2 : equation_names_with_kinds (this_naked_immediate d) = [])
    by reflexivity.
  assert (Hone : one_constant ty_m \/ one_constant (this_naked_immediate d))
    by (right; eexists; reflexivity).
  eapply if_returns_weaken; [exact Hall | ].
  intros r (Hreads & Hok & Hbot & Hterms & Hkept).
  destruct r as [[ty' env_d] | ].
  - destruct (Hreads ty' env_d eq_refl) as ((t & Ht) & (tenv' & Henv')).
    pose proof (Hterms ty' env_d tenv' t eq_refl Henv' Ht) as Hmem'.
    destruct (Hkept ty' env_d tenv' t eq_refl Henv' Ht Hnoext Heq1 Heq2 Hone)
      as (Hkenv & _ & _).
    exists tenv'. split; [exact Henv' | ].
    split; [ | split; [exact Hmem' | split; [exact (proj1 Hkenv) | ]]];
      [ | exact Hkenv].
    intros outers Hknown statics vars valuation Hstart0 Heval.
    pose proof Hstart0 as (Hb & Hsat & Hag & Hg0).
    pose proof (proj1 (proj1 (within_all_parts good outers tenv statics
                                valuation) Hg0)) as Hg.
    assert (Hstart : starts good tenv statics vars valuation)
      by exact (conj Hb (conj Hsat (conj Hag Hg))).
    destruct (Hval _ _ _ Hg) as (Hv & Htb).
    destruct (switch_arm_value good tenv s_m c_m ty_m statics vars valuation
                d Hmem Htsit Hstart Heval) as (H1 & H2).
    destruct (Hok ty' env_d tenv' t eq_refl Henv' Ht statics valuation _
                (conj Hv (conj Hsat (conj Htb (Htags valuation)))) H1 H2)
      as (valuation' & Hext & Hsat' & _ & Htb' & _).
    assert (Hscope : forall x : variable,
              in_scope_in_terms tenv' x -> in_scope_in_terms tenv x).
    { intros x Hx. unfold in_scope_in_terms in *.
      specialize (Hmem' (Var x)). unfold Typing_env.mem_simple in Hmem'.
      rewrite <- Hmem'. exact Hx. }
    exists valuation'.
    split; [intros x Hx; exact (Hb x (Hscope x Hx)) | ].
    split; [exact Hsat' | ].
    split.
    + intros x Hx. pose proof (Hscope x Hx) as Hx0.
      rewrite (Hext x (mem_normal_none_var tenv x Hx0)).
      exact (Hag x Hx0).
    + exact (within_all_extended good good outers tenv tenv' statics
               valuation valuation' Hknown Hext Hg0
               (Hkeep tenv tenv' statics valuation valuation' Hkenv Hmem' Hext
                  Hsat' Htb' Hg)).
  - intros statics vars valuation Hstart Heval.
    pose proof Hstart as (Hb & Hsat & Hag & Hg).
    destruct (Hval _ _ _ Hg) as (Hv & Htb).
    destruct (switch_arm_value good tenv s_m c_m ty_m statics vars valuation
                d Hmem Htsit Hstart Heval) as (H1 & H2).
    exact (Hbot eq_refl statics valuation _
             (conj Hv (conj Hsat (conj Htb (Htags valuation))))
             (conj H1 H2)).
Qed.


(* ======================================================================== *)
(* Part 2                                                                   *)
(* ======================================================================== *)

(* What the function of [filter_map] answers of an arm, as [arm_kept],
   at every list kept. *)
Definition arm_kept_w (R : readings) (X : expr_readings) (S : switch_readings)
    (good : good_type) (tenv : Typing_env.t) (s_m : simple) (dacc0 : DA.t)
    (metadata_of : SimplifyPort.decl.Continuation.t -> handler_metadata)
    (i : SimplifyPort.decl.Target_ocaml_int.t)
    (a : SimplifyPort.decl.Switch_arm.t)
    (o : option (SimplifyPort.decl.Switch_arm.t * T.Typing_env.t)) : Prop :=
  match o with
  | None => arm_not_taken good tenv s_m (ti_value S i)
  | Some p =>
    fst p = a
    /\ exists tenv_d : Typing_env.t,
         env_reads R (snd p) tenv_d
         /\ (forall outers : list (Typing_env.t * env),
               outers_known tenv outers ->
               arm_starts (within_all good outers) (within_all good outers)
                 tenv s_m (ti_value S i) tenv_d)
         /\ (forall s : simple,
               Typing_env.mem_simple (Some Name_mode.normal) tenv_d s
               = Typing_env.mem_simple (Some Name_mode.normal) tenv s)
         /\ typing_env_fits tenv_d
         /\ typing_env_kept tenv tenv_d
         /\ arm_answer_ok R X S dacc0 metadata_of a (snd p)
  end.

Lemma others_not_taken_w (R : readings) (X : expr_readings)
    (S : switch_readings) (good : good_type) (tenv : Typing_env.t)
    (s_m : simple) (dacc0 : DA.t)
    (metadata_of : SimplifyPort.decl.Continuation.t -> handler_metadata)
    (l : list (SimplifyPort.decl.Target_ocaml_int.t
               * SimplifyPort.decl.Switch_arm.t))
    (arms_m : list (Z * apply_cont)) (i : SimplifyPort.decl.Target_ocaml_int.t)
    (b : SimplifyPort.decl.Switch_arm.t * T.Typing_env.t) :
  arms_read R X S l arms_m ->
  filtered_as (arm_kept_w R X S good tenv s_m dacc0 metadata_of) l [(i, b)] ->
  forall (d : Z) (ac : apply_cont),
    find_arm d arms_m = Some ac -> d <> ti_value S i ->
    arm_not_taken good tenv s_m d.
Proof.
  intros Harms Hf d ac Hfind Hne.
  destruct (arms_read_from R X S l arms_m Harms d ac
              (FlambdaSemanticsLawsProofs.find_arm_in d arms_m ac Hfind))
    as (i' & a' & Hin & Hi & _).
  destruct (filtered_in _ l _ Hf i' a' Hin) as [H | (b' & Hb' & _)].
  - rewrite <- Hi. exact H.
  - destruct Hb' as [E | []]. injection E as E1 _.
    rewrite E1, Hi in Hne. destruct (Hne eq_refl).
Qed.

Definition arm_kept_data_w (S : switch_readings) (good : good_type)
    (tenv : Typing_env.t) (s_m : simple) (arms_m : list (Z * apply_cont))
    (e : SimplifyPort.decl.Target_ocaml_int.t
         * (SimplifyPort.decl.Switch_arm.t * T.Typing_env.t))
    (kb : Z * apply_cont * Typing_env.t) : Prop :=
  fst (fst kb) = ti_value S (fst e)
  /\ find_arm (fst (fst kb)) arms_m = Some (snd (fst kb))
  /\ (forall outers : list (Typing_env.t * env),
        outers_known tenv outers ->
        arm_starts (within_all good outers) (within_all good outers) tenv
          s_m (fst (fst kb)) (snd kb))
  /\ typing_env_kept tenv (snd kb).

Definition switch_inv_w (R : readings) (X : expr_readings)
    (S : switch_readings) (good : good_type) (tenv : Typing_env.t)
    (s_m : simple) (arms_m : list (Z * apply_cont))
    (old : SimplifyPort.decl.Continuation.t ->
           list (Typing_env.t * list simple))
    (metadata_of : SimplifyPort.decl.Continuation.t -> handler_metadata)
    (dacc0 : DA.t)
    (seen : list (SimplifyPort.decl.Target_ocaml_int.t
                  * (SimplifyPort.decl.Switch_arm.t * T.Typing_env.t)))
    (p : SimplifyPort.decl.Target_ocaml_int.Map.t
           SimplifyPort.decl.Simplified_expr.arms_tuple * DA.t) : Prop :=
  exists (kept : list (Z * apply_cont * Typing_env.t))
    (newf : SimplifyPort.decl.Continuation.t ->
            list (Typing_env.t * list simple)),
    Forall2
      (fun b kb => data_arm_reads R X S b (fst (fst kb)) (snd (fst kb))
                     (snd kb))
      (ti_bindings S _ (fst p)) kept
    /\ Forall2 (arm_kept_data_w S good tenv s_m arms_m) seen kept
    /\ map fst (ti_bindings S _ (fst p)) = map fst seen
    /\ arities X (snd p) = arities X dacc0
    /\ (exists (cue : SimplifyPort.decl.Continuation_uses_env.t)
         (fa : SimplifyPort.decl.Flow.Acc.t),
         da_text X (snd p)
         = SimplifyPort.env.Downwards_acc.update_flow_acc
             (SimplifyPort.env.Downwards_acc.update_continuation_uses_env
                (da_text X dacc0) cue)
             fa)
    /\ forall k : SimplifyPort.decl.Continuation.t,
         uses_read R X (snd p) k (newf k ++ old k)
         /\ (forall kb, In kb kept ->
              forall outers : list (Typing_env.t * env),
                outers_known (snd kb) outers ->
                exits_shown (within_all good outers) (snd kb)
                  (Apply_cont (snd (fst kb))) (cont_of X k) (metadata_of k)
                  (newf k))
         /\ SimplifyExprFormsSpec.uses_know tenv (newf k).

Lemma simplify_arm_step_w (R : readings) (X : expr_readings)
    (S : switch_readings) (good : good_type) (tenv : Typing_env.t)
    (s_m : simple) (arms_m : list (Z * apply_cont))
    (old : SimplifyPort.decl.Continuation.t ->
           list (Typing_env.t * list simple))
    (metadata_of : SimplifyPort.decl.Continuation.t -> handler_metadata)
    (dacc0 : DA.t)
    (l : list (SimplifyPort.decl.Target_ocaml_int.t
               * SimplifyPort.decl.Switch_arm.t))
    (l' : list (SimplifyPort.decl.Target_ocaml_int.t
                * (SimplifyPort.decl.Switch_arm.t * T.Typing_env.t))) :
  forall name_of : SimplifyPort.decl.Name.t -> option name,
  texts X -> cmaps X -> apply_conts X -> accumulator R -> simples R ->
  library -> switches R X S -> environments R name_of (subkind_of X) ->
  good_meet_valued good -> good_kept_by_meets good ->
  arms_read R X S l arms_m ->
  StronglySorted
    (fun b1 b2 => (ti_value S (fst b1) < ti_value S (fst b2))%Z) l ->
  filtered_as (arm_kept_w R X S good tenv s_m dacc0 metadata_of) l l' ->
  StronglySorted
    (fun b1 b2 => (ti_value S (fst b1) < ti_value S (fst b2))%Z) l' ->
  (forall (d : Z) (ac_m : apply_cont),
     In (d, ac_m) arms_m ->
     Forall
       (fun arg_m =>
          Typing_env.mem_simple (Some Name_mode.normal) tenv arg_m = true)
       (ac_args ac_m)) ->
  (forall arm,
     In arm l ->
     arity_recorded_as X dacc0 (arm_continuation X S (snd arm))
       (metadata_of (arm_continuation X S (snd arm)))) ->
  forall seen e rest p,
    l' = seen ++ e :: rest ->
    switch_inv_w R X S good tenv s_m arms_m old metadata_of dacc0 seen p ->
    if_returns
      (SimplifyPort.Simplify_switch_expr.simplify_arm (fst e) (snd e) p)
      (switch_inv_w R X S good tenv s_m arms_m old metadata_of dacc0
         (seen ++ [e])).
Proof.
  intros name_of T C A AC SM L W E Hval Hkept Harms Hsorted Hf Hsorted'
    Hargs Harity seen e rest p Heq
    (kept & newf & Hdata & Hkd & Hkeys & Har & (cue0 & fa0 & Hdt) & Huses).
  destruct e as [i [arm env]]. destruct p as [arms_c dacc_c].
  cbn [fst snd] in *.
  assert (Hin' : In (i, (arm, env)) l')
    by (rewrite Heq; apply in_or_app; right; left; reflexivity).
  destruct (filtered_from _ l l' Hf i (arm, env) Hin')
    as (a & Hin & Ea & tenv_d & Henv & Hstarts & Hmemd & Hfits_d & Hkept_d
        & Hw & Hak & Hfmk).
  cbn [fst snd] in Ea, Henv, Hw, Hak, Hfmk. subst a.
  destruct (arms_read_in R X S l arms_m Harms i arm Hin)
    as (ac_m & Hin_m & Hac).
  pose proof (Hak tenv_d ac_m Henv Hac) as Hks.
  pose proof (find_arm_of_in R X S l arms_m Hsorted Harms _ _ Hin_m)
    as Hfind.
  destruct (Harity (i, arm) Hin) as (kinds & Hkinds & Hmk & Hms).
  unfold arm_continuation in Hkinds, Hmk, Hms, Hks.
  cbn [snd] in Hkinds, Hmk, Hms.
  assert (Hmem_d :
            Forall
              (fun arg_m =>
                 Typing_env.mem_simple (Some Name_mode.normal) tenv_d arg_m
                 = true)
              (ac_args ac_m)).
  { eapply Forall_impl; [ | exact (Hargs _ _ Hin_m)].
    intros x Hx. rewrite Hmemd. exact Hx. }
  unfold apply_cont_reads in Hac.
  destruct (ac_parts X (arm_action S arm)) as [[cont args0] trap]
    eqn:Hparts.
  destruct Hac as (Hk & Hargs0 & Htrap).
  cbn [fst snd] in Hkinds, Hmk, Hms, Hks, Hfmk.
  assert (Hkinds_c : arity_recorded X dacc_c cont kinds)
    by exact (arity_recorded_same X dacc0 dacc_c cont kinds Har Hkinds).
  pose proof Hkinds_c as (arity0 & Hfind0 & _).
  unfold SimplifyPort.Simplify_switch_expr.simplify_arm.
  m_pure. m_pure.
  m_with (arm_get_action R X S W arm) as ac Hac0. cbv beta in Hac0.
  subst ac.
  m_any annotations.
  eapply if_returns_bind.
  { eapply if_returns_bind;
      [exact (rat_ret _ _ _ (text_da_denv X T dacc_c)) | ].
    intros d0 Hd0. cbv beta in Hd0. subst d0.
    exact (if_returns_conj _ _ _ (de_with_typing_env_text X T _ env)
             (de_with_typing_env_record X T _ env)). }
  intros denv1 (Hdenv1 & Hdt1).
  eapply if_returns_bind;
    [exact (rat_ret _ _ _ (ac_get_args X A (arm_action S arm))) | ].
  intros a0 Ha0. cbv beta in Ha0. rewrite Hparts in Ha0. cbn in Ha0.
  subst a0.
  m_any use_kind.
  eapply if_returns_bind.
  { eapply if_returns_bind;
      [exact (if_returns_conj _ _ _ (da_with_denv_text R X S W dacc_c denv1)
                (da_with_denv_record R X S W dacc_c denv1)) | ].
    intros dacc_u ((Hcu & Hdu) & Hdut).
    assert (Haccu : accumulator_reads R dacc_u tenv_d).
    { apply (accumulator_reads_of_text R X T). rewrite Hdu, Hdenv1.
      exact Henv. }
    unfold da_denv in Hdu.
    assert (Haru :
              SimplifyPort.env.Continuation_uses_env.continuation_arities
                (cue_of X dacc_u)
              = SimplifyPort.env.Continuation_uses_env.continuation_arities
                  (cue_of X dacc0))
      by (rewrite Hcu; exact Har).
    assert (Hra : run_accumulator X dacc0 dacc_u env).
    { exists denv1, cue0, fa0.
      split; [rewrite Hdt1, Hdt; reflexivity | ].
      split; [ | rewrite Hdut, Hdt; reflexivity].
      unfold arities in Har. rewrite <- Har. unfold cue_of. rewrite Hdt.
      reflexivity. }
    pose proof (Hfmk dacc_u Hra arity0
                  ltac:(rewrite Hcu, Hparts; exact Hfind0))
      as Hsub.
    rewrite Hdu, Hdenv1, Hparts in Hsub. cbn [fst snd] in Hsub.
    exact (if_returns_conj _ _ _
             (simplify_simples_read R X T AC SM dacc_u tenv_d args0 _ _ Haccu
                Hargs0 Hmem_d Hks)
             Hsub). }
  intros [args tys] ((args_m' & Hargs' & Hcan & Htys & Hfk & Hmemc) & Hsub).
  cbn in Hargs', Htys, Hfk, Hsub. cbv beta iota.
  apply (if_returns_bind _ _
           (fun d => denv_typing_env X d = denv_typing_env X denv1)).
  { m_any cold. destruct cold;
      [exact (de_mark_as_cold_text R X S W denv1) | m_ret; reflexivity]. }
  intros denv2 Hdenv2.
  assert (Hte2 : env_reads R (denv_typing_env X denv2) tenv_d)
    by (rewrite Hdenv2, Hdenv1; exact Henv).
  assert (Hw2 :
            if_returns (T.Typing_env.machine_width (denv_typing_env X denv2))
              (fun w =>
                 w = SimplifyPort.decl.Target_system.Machine_width
                       .mk_Sixty_four))
    by (rewrite Hdenv2, Hdenv1; exact Hw).
  rewrite Hmk in Hfk.
  assert (Hmk2 :
            forall arity : SimplifyPort.decl.Flambda_arity.t_Unarized,
              cmap_find X _
                (SimplifyPort.env.Continuation_uses_env.continuation_arities
                   (cue_of X dacc_c)) cont
              = Some arity ->
              if_returns
                (SimplifyPort.decl.Flambda_arity.unarized_components arity)
                (fun kss =>
                   subkind_meets_keep R (denv_typing_env X denv2) tys kss)).
  { intros arity Hfa. rewrite Hfind0 in Hfa. injection Hfa as <-.
    rewrite Hdenv2, Hdenv1. exact Hsub. }
  eapply if_returns_bind.
  { eapply if_returns_bind;
      [exact (rat_ret _ _ _ (ac_get_continuation X A (arm_action S arm))) | ].
    intros k0 Hk0. cbv beta in Hk0. rewrite Hparts in Hk0. cbn in Hk0.
    subst k0.
    exact (if_returns_conj _ _ _
             (da_record_continuation_use R X name_of good T C L E Hval Hkept
                dacc_c cont use_kind denv2 tys tenv_d args_m' kinds Hte2 Hw2
                Hfits_d Htys Hfk Hmemc Hkinds_c Hmk2)
             (if_returns_conj _ _ _
                (da_record_arities X T dacc_c cont use_kind denv2 tys)
                (da_record_record X T dacc_c cont use_kind denv2 tys))). }
  intros [dacc1 id]
    ((Helse & cu' & u & tenv_u & Hhere & Huses1 & Hu & Hchain) & Har1
     & (cue1 & Hd1)).
  cbn [fst snd] in *. cbv beta iota.
  m_any arity.
  m_with (ac_update_args R X S W (arm_action S arm) args) as ac1 Hac1.
  cbv beta in Hac1. rewrite Hparts in Hac1. cbn in Hac1.
  m_any dbg. m_any dbg2.
  m_with (ac_with_debuginfo X A ac1 dbg2) as ac2 Hac2. cbv beta in Hac2.
  eapply if_returns_bind.
  { m_any c. m_any f.
    exact (if_returns_conj _ _ _ (da_map_flow_acc_cue X T dacc1 f)
             (da_map_flow_acc_record X T dacc1 f)). }
  intros dacc2 (Hcue2 & (fa2 & Hd2)).
  assert (Hlast :
            forall b,
              In b (ti_bindings S _ arms_c) ->
              (ti_value S (fst b) < ti_value S i)%Z).
  { intros b Hb.
    assert (Hfb : In (fst b) (map fst seen))
      by (rewrite <- Hkeys; apply in_map; exact Hb).
    apply in_map_iff in Hfb as (x & Ex & Hx).
    rewrite Heq in Hsorted'.
    pose proof (sorted_before _ seen (i, (arm, env)) rest Hsorted' x Hx)
      as Hlt.
    cbn [fst] in Hlt. rewrite <- Ex. exact Hlt. }
  m_with (ti_add_last R X S W _ i
            (SimplifyPort.decl.Simplified_expr.Arms_tuple ac2 annotations id
               arity env)
            arms_c Hlast)
    as arms2 Harms2.
  cbv beta in Harms2. m_ret.
  assert (Hcuses2 : cuses X dacc2 = cuses X dacc1)
    by (unfold cuses; rewrite Hcue2; reflexivity).
  assert (Helse2 : forall k', k' <> cont ->
            cmap_find X _ (cuses X dacc2) k'
            = cmap_find X _ (cuses X dacc_c) k')
    by (intros k' Hk'; rewrite Hcuses2; exact (Helse k' Hk')).
  assert (Hhere2 : cmap_find X _ (cuses X dacc2) cont = Some cu')
    by (rewrite Hcuses2; exact Hhere).
  pose (newf' := fun k =>
                   if cont_eq_dec X C k cont
                   then (tenv_u, args_m') :: newf k
                   else newf k).
  exists (kept ++ [(ti_value S i, ac_m, tenv_d)]), newf'.
  cbn [fst snd].
  split.
  { rewrite Harms2. apply Forall2_app; [exact Hdata | ].
    constructor; [ | constructor].
    unfold data_arm_reads. cbn [fst snd].
    split; [reflexivity | split; [exact Henv | ]].
    exists (Apply_cont_expr (ac_continuation ac_m) args_m'
              (ac_trap_action ac_m)).
    split; [ | split; [reflexivity | split; [reflexivity | exact Hcan]]].
    unfold apply_cont_reads. rewrite Hac2, Hac1. cbn.
    split; [exact Hk | split; [exact Hargs' | exact Htrap]]. }
  split.
  { apply Forall2_app; [exact Hkd | ]. constructor; [ | constructor].
    unfold arm_kept_data_w. cbn [fst snd].
    split; [reflexivity | split; [exact Hfind | ]].
    split; [exact Hstarts | exact Hkept_d]. }
  split.
  { rewrite Harms2, !map_app, Hkeys. reflexivity. }
  split.
  { unfold arities. rewrite Hcue2. exact (eq_trans Har1 Har). }
  split.
  { exists cue1, fa2. rewrite Hd2, Hd1, Hdt. reflexivity. }
  intros k.
  destruct (uses_after R X C dacc_c dacc2 cont cu' u (tenv_u, args_m')
              (fun k => newf k ++ old k) Helse2 Hhere2 Huses1 Hu
              (fun k => proj1 (Huses k)) k)
    as (new' & Hnew' & Hne & Heq').
  unfold newf'. destruct (cont_eq_dec X C k cont) as [-> | Hkne].
  - rewrite (Heq' eq_refl) in Hnew'. split; [exact Hnew' | split].
    + intros kb Hkb outers Hknown.
      apply in_app_or in Hkb as [Hkb | [Ekb | []]].
      * apply (exits_shown_included (within_all good outers) _ _ _ _
                 (newf cont)); [intros use Hu0; right; exact Hu0 | ].
        exact (proj1 (proj2 (Huses cont)) kb Hkb outers Hknown).
      * subst kb. cbn [fst snd] in Hknown |- *.
        apply (exits_shown_included (within_all good outers) _ _ _ _
                 [(tenv_u, args_m')]);
          [intros use [<- | []]; left; reflexivity | ].
        rewrite Hk.
        exact (apply_cont_recorded_use_shown (within_all good outers) tenv_d
                 tenv_u ac_m args_m' kinds _ Hcan
                 (met_chain_within_all good tenv_d tenv_u outers _ _ Hknown
                    Hchain)
                 Hmk Hms).
    + unfold SimplifyExprFormsSpec.uses_know.
      constructor; [ | exact (proj2 (proj2 (Huses cont)))].
      cbn [fst]. split.
      * exact (typing_env_kept_trans _ _ _ Hkept_d (proj1 (proj1 Hchain))).
      * intros s Hs. rewrite (proj2 (proj1 Hchain) s), Hmemd. exact Hs.
  - rewrite (Hne Hkne) in Hnew'. split; [exact Hnew' | split].
    + intros kb Hkb outers Hknown.
      apply in_app_or in Hkb as [Hkb | [Ekb | []]].
      * exact (proj1 (proj2 (Huses k)) kb Hkb outers Hknown).
      * subst kb. cbn [fst snd].
        apply (exits_shown_included (within_all good outers) _ _ _ _ []);
          [intros use [] | ].
        apply apply_cont_exits_shown_other. rewrite <- Hk.
        intros E'. apply Hkne. exact (cont_of_injective X C _ _ E').
    + exact (proj2 (proj2 (Huses k))).
Qed.


(* [simplify_arm] KEEPS ANY [kept] that is transitive and that the two
   calls whose accumulator it carries to the pair that it returns keep
   (DA.record_continuation_use and DA.map_flow_acc; the accumulator
   that its DA.with_denv gives is used only to simplify the arguments):
   from [dacc0], if the accumulator given is so related to it, so is the
   one returned. *)
Lemma simplify_arm_kept (kept : DA.t -> DA.t -> Prop) (dacc0 : DA.t) :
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
  forall i e p,
    kept dacc0 (snd p) ->
    if_returns (SimplifyPort.Simplify_switch_expr.simplify_arm i e p)
      (fun p' => kept dacc0 (snd p')).
Proof.
  intros Htr Hrec Hmap i [arm env] [arms_c dacc_c] Hk. cbn [snd] in Hk.
  unfold SimplifyPort.Simplify_switch_expr.simplify_arm.
  m_pure. m_pure.
  m_any action. m_any annotations. m_any denv1. m_any args. m_any use_kind.
  m_any [args' tys]. cbv beta iota.
  m_any denv2.
  eapply if_returns_bind.
  { m_any c. exact (Hrec dacc_c c use_kind denv2 tys). }
  intros [dacc1 id] H1. cbn [fst] in H1. cbv beta iota.
  m_any arity. m_any ac1. m_any dbg. m_any dbg2. m_any ac2.
  eapply if_returns_bind.
  { m_any c. m_any f. exact (Hmap dacc1 f). }
  intros dacc2 H2.
  m_any arms2. m_ret. cbn [snd]. exact (Htr _ _ _ (Htr _ _ _ Hk H1) H2).
Qed.

(* [filtered_as] of a stronger property gives it of a weaker one. *)
Lemma filtered_weaken {K A B : Type} (P P' : K -> A -> option B -> Prop)
    (l : list (K * A)) (l' : list (K * B)) :
  (forall i a o, P' i a o -> P i a o) ->
  filtered_as P' l l' -> filtered_as P l l'.
Proof.
  intros H Hf. induction Hf; constructor; auto.
Qed.

(* The accumulator after the arms is one from which the branch is
   chosen; so is one with its flow changed. *)
Lemma choosing_of_inv (X : expr_readings) (dacc d : DA.t)
    (cue : SimplifyPort.decl.Continuation_uses_env.t)
    (fa : SimplifyPort.decl.Flow.Acc.t) :
  arities X d = arities X dacc ->
  da_text X d
  = SimplifyPort.env.Downwards_acc.update_flow_acc
      (SimplifyPort.env.Downwards_acc.update_continuation_uses_env
         (da_text X dacc) cue)
      fa ->
  choosing_accumulator X dacc d.
Proof.
  intros Ha Hd. exists cue, fa. split; [ | exact Hd].
  unfold arities, cue_of in Ha |- *. rewrite Hd in Ha.
  destruct (da_text X dacc); cbn in Ha |- *; exact Ha.
Qed.

Lemma choosing_flow (X : expr_readings) (dacc d d' : DA.t)
    (fa : SimplifyPort.decl.Flow.Acc.t) :
  choosing_accumulator X dacc d ->
  da_text X d'
  = SimplifyPort.env.Downwards_acc.update_flow_acc (da_text X d) fa ->
  choosing_accumulator X dacc d'.
Proof.
  intros (cue & fa0 & Ha & Hd) Hd'. exists cue, fa. split; [exact Ha | ].
  rewrite Hd', Hd. destruct (da_text X dacc); reflexivity.
Qed.

(* ======================================================================== *)
(* Part 3                                                                   *)
(* ======================================================================== *)

Theorem simplify_switch_down_within : simplify_switch_down_within_statement.
Proof.
  intros R X S T C A SI AC SM L W name_of E good Hval Hkept Q dacc sw s_m
    arms_m tenv old metadata_of down_to_up kp Hrefl Htrans Hrec Hmap Hwd Hspec
    Hacc Hfits Hnoext Hsw Hmem Hkind Hargs Hold Harity Hrun Hdown.
  unfold switch_reads in Hsw.
  destruct (switch_parts S sw) as [scr arms_map] eqn:Hparts.
  destruct Hsw as (Hscr & Harms).
  cbn [snd] in Harity.
  pose proof (ti_sorted R X S W _ arms_map) as Hsorted.
  unfold SimplifyPort.Simplify_switch_expr.simplify_switch.
  m_with (sw_get_scrutinee R X S W sw) as scr0 Hscr0. cbv beta in Hscr0.
  rewrite Hparts in Hscr0. cbn in Hscr0. subst scr0.
  unfold arms_run_ok in Hrun. rewrite Hparts in Hrun. cbn [fst snd] in Hrun.
  unfold specialized_kept in Hspec. rewrite Hparts in Hspec.
  cbn [fst snd] in Hspec.
  unfold arm_env_kept in Hwd. rewrite Hparts in Hwd. cbn [fst snd] in Hwd.
  eapply if_returns_bind.
  { exact (if_returns_conj _ _ _
             (if_returns_conj _ _ _
                (rat_if_returns _ _ _ _
                   (text_simplify_simple R X S W dacc scr
                      SimplifyPort.decl.Name_mode.normal)
                   (simplify_simple_correct R AC SM dacc scr
                      SimplifyPort.decl.Name_mode.normal tenv s_m Hacc Hscr
                      (mem_normal_mem_none tenv s_m Hmem)))
                Hrun)
             (if_returns_conj _ _ _ Hspec Hwd)). }
  intros [sty scr']
    (((ty_m & c_m & Hsty & Hscr' & Htsit & Hnorm) & Hrun1) & Hspec1 & Hwd1).
  cbn [fst snd] in *.
  destruct (Hnorm eq_refl Hmem) as (_ & Hcan).
  rewrite (normal_is_normal R SM) in Htsit. cbn [name_mode_of] in Htsit.
  cbv beta iota zeta.
  m_with (if_returns_conj _ _ _
            (if_returns_conj _ _ _
               (typing_env_of_accumulator R AC dacc tenv Hacc) Hrun1)
            Hwd1)
    as te ((Hte & Hrun2) & Hwd2).
  repeat m_assoc.
  m_with (sw_get_arms R X S W sw) as am Ham. cbv beta in Ham.
  rewrite Hparts in Ham. cbn in Ham. subst am.
  eapply if_returns_bind.
  { apply (ti_filter_map R X S W _ _ _ arms_map
             (fun i a o =>
                arm_kept_w R X S good tenv s_m dacc metadata_of i a o
                /\ match o with
                   | Some p => env_given_kept dacc (snd p) kp
                   | None => True
                   end)).
    intros i a Hin.
    m_with (if_returns_conj _ _ _
              (if_returns_conj _ _ _ (type_this_naked_immediate R X S W i)
                 (Hrun2 (i, a) Hin))
              (Hwd2 (i, a) Hin))
      as shape ((Hshape & Hrun3) & Hwd3).
    eapply if_returns_bind;
      [exact (if_returns_conj _ _ _
                (if_returns_conj _ _ _
                   (arm_meet_w R name_of (subkind_of X) good E Hval Hkept te
                      sty shape tenv s_m c_m ty_m (ti_value S i) Hte Hfits
                      Hnoext Hmem Hkind Htsit Hsty Hshape)
                   Hrun3)
                Hwd3) | ].
    intros r ((Hr & Hr3) & Hr4). destruct r as [[mty env] | ]; m_ret; cbn.
    - split; [ | exact Hr4].
      split; [reflexivity | ].
      destruct Hr as (tenv_d & Henv & Hst & Hmd & Hfd & Hkd).
      exists tenv_d. cbn [snd] in Hr3.
      split; [exact Henv | split; [exact Hst | split; [exact Hmd | ]]].
      split; [exact Hfd | split; [exact Hkd | exact Hr3]].
    - split; [exact Hr | exact I]. }
  intros arms' Hfilt'. cbv beta in Hfilt'.
  pose proof (filtered_weaken _ _ _ _
                (fun i a o (H : _ /\ _) => proj1 H) Hfilt') as Hfilt.
  m_with (ti_get_singleton R X S W _ arms') as g Hg.
  destruct g as [[i [arm env]] | ]; cbv beta iota in Hg.
  - (* ONE ARM LEFT: the [Apply_cont] of that arm. *)
    rewrite Hg in Hfilt, Hfilt'.
    destruct (filtered_from _ _ _ Hfilt' i (arm, env) (or_introl eq_refl))
      as (a1 & _ & _ & Hwe). cbn [snd] in Hwe.
    destruct (filtered_from _ _ _ Hfilt i (arm, env) (or_introl eq_refl))
      as (a & Hin & Ea & tenv_d & Henv & Hstarts & Hmemd & Hfits_d & Hkept_d
          & Hw & Hak & Hfmk).
    cbn [fst snd] in Ea, Henv, Hw, Hak, Hfmk. subst a.
    destruct (arms_read_in R X S _ _ Harms i arm Hin)
      as (ac_m & Hin_m & Hac).
    pose proof (find_arm_of_in R X S _ _ Hsorted Harms _ _ Hin_m) as Hfind.
    pose proof (others_not_taken_w R X S good tenv s_m dacc metadata_of _ arms_m
                  i (arm, env) Harms Hfilt) as Hothers.
    eapply if_returns_bind.
    { eapply if_returns_bind;
        [exact (if_returns_conj _ _ _
                  (rat_ret _ _ _ (text_da_denv X T dacc)) Hwe) | ].
      intros d0 (Hd0 & Hwe0). cbv beta in Hd0. subst d0.
      exact (if_returns_conj _ _ _
               (if_returns_conj _ _ _ (de_with_typing_env_text X T _ env)
                  (de_with_typing_env_record X T _ env))
               Hwe0). }
    intros denv1 ((Hdenv1 & Hdt1) & Hwe1).
    eapply if_returns_bind;
      [exact (if_returns_conj _ _ _
                (if_returns_conj _ _ _ (da_with_denv_text R X S W dacc denv1)
                   (da_with_denv_record R X S W dacc denv1))
                Hwe1) | ].
    intros dacc1 (((Hcue1 & Hdd1) & Hd1t) & Hk1).
    m_with (arm_get_action R X S W arm) as ac0 Hac0. cbv beta in Hac0.
    subst ac0.
    refine (rat_if_returns _ (fun p => p) _ Q
              (text_simplify_apply_cont R X S W dacc1 _ _) _).
    apply (simplify_apply_cont_within R X name_of T C A SI AC SM L E good Hval
             Hkept Q dacc1 (arm_action S arm) ac_m tenv_d old metadata_of _ kp
             Htrans Hrec Hmap).
    + apply (accumulator_reads_of_text R X T). rewrite Hdd1, Hdenv1.
      exact Henv.
    + unfold use_width_is_64.
      change (SimplifyPort.env.Downwards_acc.denv (da_text X dacc1))
        with (da_denv X dacc1).
      rewrite Hdd1, Hdenv1. exact Hw.
    + exact Hfits_d.
    + exact Hac.
    + eapply Forall_impl; [ | exact (Hargs _ _ Hin_m)].
      intros x Hx. rewrite Hmemd. exact Hx.
    + intros k. exact (uses_read_same R X dacc dacc1 k (old k) Hcue1
                         (Hold k)).
    + destruct (Harity (i, arm) Hin) as (kinds & Hkinds & Hmk & Hms).
      exists kinds.
      split; [ | split; [exact Hmk | exact Hms]].
      apply (arity_recorded_same X dacc dacc1); [ | exact Hkinds].
      unfold arities. rewrite Hcue1. reflexivity.
    + exact (Hak tenv_d ac_m Henv Hac).
    + apply Hfmk.
      exists denv1,
        (SimplifyPort.env.Downwards_acc.continuation_uses_env
           (da_text X dacc)),
        (SimplifyPort.env.Downwards_acc.flow_acc (da_text X dacc)).
      split; [exact Hdt1 | split; [reflexivity | ]].
      rewrite Hd1t. destruct (da_text X dacc); reflexivity.
    + intros dacc' se Huses Hk' Hdata. cbv beta.
      m_with (se_notify_removed R X S W
                SimplifyPort.decl.Removed_operations.branch se)
        as se2 Hse2.
      apply Hdown.
      * intros k. destruct (Huses k) as (new & Hnew & Hex & Hknow).
        exists new. split; [exact Hnew | split].
        -- intros outers Hknown.
           apply switch_exits_shown. intros d' ac' Hfind'.
           destruct (Z.eq_dec d' (ti_value S i)) as [-> | Hne].
           ++ right. rewrite Hfind in Hfind'. injection Hfind' as <-.
              exists tenv_d, new.
              split; [exact (Hstarts outers Hknown) | split; [ | auto]].
              apply Hex.
              exact (outers_known_more tenv tenv_d outers
                       (fun x H => proj2 (proj2 (proj2 Hkept_d)) (Name_var x) H)
                       Hknown).
           ++ left. exact (not_taken_within_all good outers tenv s_m d'
                             (Hothers d' ac' Hfind' Hne)).
        -- unfold SimplifyExprFormsSpec.uses_know in Hknow |- *.
           eapply Forall_impl; [ | exact Hknow].
           intros use (Hku & Hmu). split.
           ++ exact (typing_env_kept_trans _ _ _ Hkept_d Hku).
           ++ intros s Hs. apply Hmu. rewrite Hmemd. exact Hs.
      * exact (Htrans _ _ _ Hk1 Hk').
      * right. exists (ti_value S i), ac_m, tenv_d.
        split; [exact Hfind | split; [exact (Hstarts [] (outers_known_nil tenv))
                                      | split]].
        -- intros d' ac' Hfind' Hne. exact (Hothers d' ac' Hfind' Hne).
        -- destruct Hdata as (ac' & args & id & Hsimp & Hdesc).
           exists ac', args, id. split; [ | exact Hdesc].
           destruct Hsimp as (sac & removed & is_cold & Hp & Hsac).
           cbv beta in Hse2. rewrite Hp in Hse2. cbv beta iota in Hse2.
           destruct Hse2 as (removed' & Hp2).
           exists sac, removed', is_cold. exact (conj Hp2 Hsac).
  - (* SEVERAL ARMS, OR NONE: the fold of [simplify_arm]. *)
    pose proof (filtered_sorted _ (fun i j => (ti_value S i < ti_value S j)%Z)
                  _ _ Hfilt Hsorted) as Hsorted'.
    eapply if_returns_bind.
    { eapply if_returns_as_run; [intros n s; apply (ti_fold R X S W) | ].
      apply (fold_bindings_inv _
               (fun seen p =>
                  switch_inv_w R X S good tenv s_m arms_m old metadata_of dacc
                    seen p
                  /\ kp dacc (snd p))).
      - intros seen e rest p Heq [Hinv Hkp].
        apply if_returns_conj;
          [ | exact (simplify_arm_kept kp dacc Htrans Hrec Hmap _ _ p Hkp)].
        exact (simplify_arm_step_w R X S good tenv s_m arms_m old metadata_of
                 dacc _ _ name_of T C A AC SM L W E Hval Hkept Harms Hsorted
                 Hfilt Hsorted' Hargs Harity seen e rest p Heq Hinv).
      - split; [ | exact (Hrefl dacc)].
        exists [], (fun _ => []). cbn [fst snd]. rewrite (ti_empty R X S W).
        split; [constructor | split; [constructor | split; [reflexivity | ]]].
        split; [reflexivity | ].
        split.
        { exists (SimplifyPort.env.Downwards_acc.continuation_uses_env
                    (da_text X dacc)),
            (SimplifyPort.env.Downwards_acc.flow_acc (da_text X dacc)).
          destruct (da_text X dacc); reflexivity. }
        intros k. split; [exact (Hold k) | split; [intros kb [] | ]].
        unfold SimplifyExprFormsSpec.uses_know. constructor.
        }
    intros [arms_f dacc_f]
      ((kept & newf & Hdata & Hkd & Hkeys & Har_f & (cue_f & fa_f & Hdt_f)
        & Huses_f) & Hkf).
    cbn [fst snd] in *. cbv beta iota.
    pose proof (choosing_of_inv X dacc dacc_f cue_f fa_f Har_f Hdt_f) as Hch_f.
    apply (if_returns_bind _ _
             (fun d => cue_of X d = cue_of X dacc_f /\ kp dacc d
                       /\ choosing_accumulator X dacc d)).
    { m_any c.
      match goal with |- if_returns (if ?b then _ else _) _ => destruct b end;
        [m_ret; split; [reflexivity | split; [exact Hkf | exact Hch_f]] | ].
      m_any fn. m_any f3.
      eapply if_returns_weaken;
        [exact (if_returns_conj _ _ _ (da_map_flow_acc_cue X T dacc_f f3)
                  (if_returns_conj _ _ _ (da_map_flow_acc_record X T dacc_f f3)
                     (Hmap dacc_f f3))) | ].
      intros d (Hc & (fa & Hd) & Hk).
      split; [exact Hc | split; [exact (Htrans _ _ _ Hkf Hk) | ]].
      exact (choosing_flow X dacc dacc_f d fa Hch_f Hd). }
    intros dacc3 (Hcue3 & Hk3 & Hch3).
    m_any condition_dbg.
    apply (if_returns_bind _ _
             (fun d => cue_of X d = cue_of X dacc3 /\ kp dacc d)).
    { eapply if_returns_bind; [exact (Hspec1 dacc3 Hch3) | ].
      intros r Hr.
      destruct r as [ | | | | | | | | | | | | kc cost];
        try (m_ret; split; [reflexivity | exact Hk3]).
      destruct Hr as (Hdec & Hlift & Hadd).
      m_with (if_returns_conj _ _ _ (da_decrease_cue R X S W dacc3 cost)
                (Hdec dacc3 cost))
        as d1 (H1 & Hk1).
      eapply if_returns_bind.
      { m_any lift.
        exact (if_returns_conj _ _ _
                 (da_with_are_lifting_conts_cue R X S W d1 lift)
                 (Hlift d1 lift)). }
      intros d2 (H2 & Hk2).
      m_with (if_returns_conj _ _ _
                (da_add_continuation_to_specialize_cue R X S W d2 kc)
                (Hadd d2 kc))
        as d3 (H3 & Hk4).
      m_ret. split; [rewrite H3, H2; exact H1 | ].
      exact (Htrans _ _ _ (Htrans _ _ _ (Htrans _ _ _ Hk3 Hk1) Hk2) Hk4). }
    intros dacc4 (Hcue4 & Hk_4).
    m_any shareable.
    m_with (typing_env_of_accumulator R AC dacc tenv Hacc) as te0 Hte0.
    m_any cse.
    m_with (se_simplified_switch R X S W arms_f condition_dbg scr' sty
              shareable te0 cse)
      as se Hse.
    assert (Hcue_f : cue_of X dacc4 = cue_of X dacc_f)
      by (rewrite Hcue4; exact Hcue3).
    assert (Hkept_of :
              forall (d : Z) (ac : apply_cont),
                find_arm d arms_m = Some ac ->
                arm_not_taken good tenv s_m d
                \/ exists tenv_d : Typing_env.t,
                     In (d, ac, tenv_d) kept
                     /\ (forall outers : list (Typing_env.t * env),
                           outers_known tenv outers ->
                           arm_starts (within_all good outers)
                             (within_all good outers) tenv s_m d tenv_d)
                     /\ typing_env_kept tenv tenv_d).
    { intros d ac Hfind'.
      destruct (arms_read_from R X S _ _ Harms d ac
                  (FlambdaSemanticsLawsProofs.find_arm_in d arms_m ac Hfind'))
        as (i' & a' & Hin' & Hi' & _).
      destruct (filtered_in _ _ _ Hfilt i' a' Hin')
        as [Hnone | (b & Hinb & _)].
      - left. rewrite <- Hi'. exact Hnone.
      - right.
        destruct (Forall2_in_l _ _ _ Hkd (i', b) Hinb)
          as ([[d0 ac0] tenv0] & Hinkb & Hd0 & Hfind0 & Hstarts0 & Hkt0).
        cbn [fst snd] in Hd0, Hfind0, Hstarts0, Hkt0. subst d0.
        rewrite Hi' in Hfind0, Hstarts0. rewrite Hfind' in Hfind0.
        injection Hfind0 as <-. rewrite Hi' in Hinkb.
        exists tenv0.
        split; [exact Hinkb | split; [exact Hstarts0 | exact Hkt0]]. }
    apply Hdown.
    + intros k. exists (newf k).
      split; [exact (uses_read_same R X dacc_f dacc4 k _ Hcue_f
                       (proj1 (Huses_f k))) | split].
      * intros outers Hknown.
        apply switch_exits_shown. intros d ac Hfind'.
        destruct (Hkept_of d ac Hfind')
          as [Hnot | (tenv_d & Hinkb & Hst & Hkt)];
          [left; exact (not_taken_within_all good outers tenv s_m d Hnot)
          | right].
        exists tenv_d, (newf k).
        split; [exact (Hst outers Hknown) | split; [ | auto]].
        apply (proj1 (proj2 (Huses_f k)) _ Hinkb).
        exact (outers_known_more tenv tenv_d outers
                 (fun x H => proj2 (proj2 (proj2 Hkt)) (Name_var x) H)
                 Hknown).
      * exact (proj2 (proj2 (Huses_f k))).
    + exact Hk_4.
    + left. eexists. exists c_m, kept.
      split; [exact Hse | ].
      split.
      { unfold switch_data_reads. cbn.
        split; [exact Hscr' | split; [exact Hte0 | ]].
        eapply Forall2_impl; [ | exact Hdata].
        intros b [[d ac] tenv_d] H. exact H. }
      split; [exact Hcan | ].
      split.
      * intros d ac tenv_d Hin.
        destruct (Forall2_in_r _ _ _ Hkd _ Hin)
          as (e & _ & Hd & Hfind0 & Hstarts0 & _).
        cbn [fst snd] in Hd, Hfind0, Hstarts0.
        split; [exact Hfind0 | exact (Hstarts0 [] (outers_known_nil tenv))].
      * intros d ac Hfind' Hnot.
        destruct (Hkept_of d ac Hfind') as [H | (tenv_d & Hinkb & _ & _)];
          [exact H | ].
        destruct (Hnot ac tenv_d Hinkb).
Qed.

(* ======================================================================== *)
(* Part 4: [fun _ _ => True] has every premise on [kept]                   *)
(* ======================================================================== *)

(* THE WITNESS OF THE PREMISES ON [kept]: the relation that holds of
   every two accumulators has them all, in every case. *)
Lemma kept_true_has_premises (R : readings) (X : expr_readings)
    (S : switch_readings) (dacc : DA.t)
    (sw : SimplifyPort.decl.Flambda.Switch.t) :
  let kept := fun _ _ : DA.t => True in
  (forall d : DA.t, kept d d)
  /\ (forall d1 d2 d3 : DA.t, kept d1 d2 -> kept d2 d3 -> kept d1 d3)
  /\ (forall (d : DA.t) (cont : SimplifyPort.decl.Continuation.t)
        (kind : SimplifyPort.decl.Continuation_use_kind.t)
        (denv : SimplifyPort.decl.Downwards_env.t)
        (tys : list SimplifyPort.decl.Flambda2_types.t),
        if_returns
          (SimplifyPort.decl.Downwards_acc.record_continuation_use d cont
             kind denv tys)
          (fun r => kept d (fst r)))
  /\ (forall (d : DA.t)
        (f : SimplifyPort.decl.Flow.Acc.t -> M SimplifyPort.decl.Flow.Acc.t),
        if_returns (SimplifyPort.decl.Downwards_acc.map_flow_acc d f)
          (fun d' => kept d d'))
  /\ arm_env_kept R X S dacc sw kept
  /\ specialized_kept R X S dacc sw kept.
Proof.
  intros kept.
  split; [intros d; exact I | ].
  split; [intros d1 d2 d3 _ _; exact I | ].
  split; [intros; apply if_returns_any; intros; exact I | ].
  split; [intros; apply if_returns_any; intros; exact I | ].
  split.
  - apply if_returns_any; intros p. apply if_returns_any; intros te.
    intros arm _. apply if_returns_any; intros shape.
    apply if_returns_any; intros [[ty te'] | ]; [ | exact I].
    apply if_returns_any; intros denv. apply if_returns_any; intros denv'.
    apply if_returns_any; intros d'. exact I.
  - apply if_returns_any; intros p. intros dacc' _.
    apply if_returns_any; intros r.
    destruct r; try exact I.
    split; [ | split]; intros; apply if_returns_any; intros; exact I.
Qed.
