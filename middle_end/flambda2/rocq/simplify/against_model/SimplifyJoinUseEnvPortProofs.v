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



(* THE THREE STATEMENTS OF
   SimplifyJoinUseEnvPortSpec.v, PROVED: the statement of the
   environment of a use at the machine of the text with its whole
   premise as one premise ([use_env_machine]); the same from the claim
   of text itself ([use_env_text]); and that the function keeps the
   states of record ([use_env_keeps]).

   THE WALK OF [use_env_machine].
   - The run of the text is taken apart into the runs of its calls
     ([run_bind_returned], [wp_bind_run]): the environment of the
     use, the replay history, the definition of the parameters and
     the call that is given the function; ALL WITH THE ONE FUEL OF
     THE RUN OF THE TEXT.
   - Each of them is in the list of record, so it keeps the states:
     the state after the call that is given the function has [ok]
     and holds the environment answered.
   - THE THEOREM OF THE COMPOSITION OVER A MACHINE
     ([guse_site_gives_equations_premise],
     SimplifyJoinUseEnvPremiseLemmas.v), at the machine of the text:
     its premises are the laws of [stays] of the set reached, that
     the four calls keep ([record_use_calls_keep]), the guarded form
     of the claim of text and the caller's premise; it gives the run
     of the equations and THEIR WHOLE PREMISE at the state of their
     call.
   - THE THEOREM OF THE EQUATIONS ([equations_names_machine]) IS
     APPLIED to that premise and that run: the typing environment of
     the text of the environment answered reads, at the state after
     the call, as an environment of the model to which the equations
     were added and which has no new name.
   - The kind and the identifier of the use: two calls of the list;
     the reading is carried to the state after them by two laws of
     the texts ([g_de_te_follows], [g_de_te_held]) and the law of
     the readings of an environment.
   - THE MODEL'S SIDE ([use_made]): from [params_defined] (which the
     owed statement of the definition gives), [equations_added] and
     [no_new_name], by the landed lemmas [kept_trans]
     (SimplifyJoinEquationsProofs.v) and [use_shown_made]
     (SimplifyJoinUseEnvProofs.v). Here the premise that each
     argument may occur in terms under the environment of the use
     is used.

   This file follows no file of the compiler. *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaMapSpec FlambdaValueSpec FlambdaSemanticsSpec FlambdaClosuresSpec
  FlambdaSubkindSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaBindingTime FlambdaTypingEnv
  FlambdaTypingEnvSpec FlambdaMeetSpec FlambdaMeetKeepsSpec.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Join_points SimplifyPort.env.Downwards_env
  SimplifyPort.env.One_continuation_use.
From SimplifyPort.decl Require Alloc_mode Apply_cont_rewrite_id
  Bound_parameter Bound_parameters Continuation_use_kind Downwards_env
  Flambda2_types Flambda_kind Int_ids Name One_continuation_use Or_bottom
  Replay_history Simple Target_system Variable_.
From SimplifyPortAgainstModel Require Import SimplifyJoinEquationsProofs
  SimplifyJoinUseEnvProofs SimplifyMachineSpec SimplifyMachineProofs
  SimplifyCodesSpec SimplifyCodesDecl SimplifyStatesSpec SimplifyStatesProofs
  SimplifyReachedSpec SimplifyReachedProofs SimplifyDeclCallsSpec
  SimplifyTextValuesSpec SimplifyCallSites SimplifyTextCallsSpec
  SimplifyListTactics SimplifyStateLawsMachineSpec
  SimplifyExprStateLawsSpec SimplifyJoinEquationsStatementsSpec
  SimplifyJoinEquationsStatementsProofs SimplifyJoinUseEnvPremiseSpec
  SimplifyJoinUseEnvPremiseLemmas SimplifyJoinUseEnvTextsSpec
  SimplifyJoinUseEnvTextsProofs SimplifyJoinUseEnvPortSpec.
Import ListNotations.

Module DEd := SimplifyPort.decl.Downwards_env.
Module Ud := SimplifyPort.decl.One_continuation_use.
Module BPs := SimplifyPort.decl.Bound_parameters.
Module RH := SimplifyPort.decl.Replay_history.

(* ======================================================================== *)
(* 1. A run taken apart                                                     *)
(* ======================================================================== *)

(* Where a computation after another returns, the first returned and
   the second returned from the state after, with the same fuel. *)
Lemma run_bind_returned {A B : Type} (m : M A) (k : A -> M B) (n : nat)
    (s : ocaml_state) (b : B) (s'' : ocaml_state) :
  run (bind m k) n s = Returned b s'' ->
  exists (a : A) (s' : ocaml_state),
    run m n s = Returned a s' /\ run (k a) n s' = Returned b s''.
Proof.
  rewrite run_bind.
  destruct (run m n s) as [a s' | e s' | ]; intro H;
    [ | discriminate H | discriminate H ].
  exists a, s'. split; [reflexivity | exact H].
Qed.

(* What holds of the end of a computation after another, where nothing
   is said of an exception: it is enough to show it where the first
   returns. *)
Lemma wp_bind_run {A B : Type} (m : M A) (k : A -> M B)
    (Q : B -> ocaml_state -> Prop) (n : nat) (s : ocaml_state) :
  (forall (a : A) (s' : ocaml_state),
     run m n s = Returned a s' -> wp (k a) Q any_exn n s') ->
  wp (bind m k) Q any_exn n s.
Proof.
  intro H. unfold wp. rewrite run_bind.
  destruct (run m n s) as [a s' | e s' | ] eqn:R;
    [exact (H a s' eq_refl) | exact I | exact I].
Qed.

(* ======================================================================== *)
(* 2. The calls of the text are in the list of record                       *)
(* ======================================================================== *)

Lemma keeps_env_at_use (starts : run_start -> Prop) (use : Ud.t) :
  call_keeps (record_states starts) use (Ud.env_at_use use).
Proof.
  keeps_by (mk_call _ _ (fun p => Ud.env_at_use p)) use
    using (in_list calls_One_continuation_use).
Qed.

Lemma keeps_arg_types (starts : run_start -> Prop) (use : Ud.t) :
  call_keeps (record_states starts) use (Ud.arg_types use).
Proof.
  keeps_by (mk_call _ _ (fun p => Ud.arg_types p)) use
    using (in_list calls_One_continuation_use).
Qed.

Lemma keeps_use_kind (starts : run_start -> Prop) (use : Ud.t) :
  call_keeps (record_states starts) use (Ud.use_kind use).
Proof.
  keeps_by (mk_call _ _ (fun p => Ud.use_kind p)) use
    using (in_list calls_One_continuation_use).
Qed.

Lemma keeps_use_id (starts : run_start -> Prop) (use : Ud.t) :
  call_keeps (record_states starts) use (Ud.id use).
Proof.
  keeps_by (mk_call _ _ (fun p => Ud.id p)) use
    using (in_list calls_One_continuation_use).
Qed.

Lemma keeps_with_replay_history (starts : run_start -> Prop)
    (replay : option (RH.t * bool)) (denv : DEd.t) :
  call_keeps (record_states starts) (replay, denv)
    (DEd.with_replay_history replay denv).
Proof.
  keeps_by (mk_call _ _ (fun p => DEd.with_replay_history (F p) (S p)))
    (replay, denv) using (in_list calls_Downwards_env).
Qed.

Lemma keeps_define_parameters (starts : run_start -> Prop) (extra : bool)
    (denv : DEd.t) (params' : BPs.t) :
  call_keeps (record_states starts) (extra, denv, params')
    (DEd.define_parameters extra denv params').
Proof.
  keeps_by
    (mk_call _ _ (fun p => DEd.define_parameters (F (F p)) (S (F p)) (S p)))
    (extra, denv, params') using (in_list calls_Downwards_env).
Qed.

(* The call site of the text: [DE.map_typing_env] at the function that
   the text gives it. *)
Lemma keeps_map_typing_env (starts : run_start -> Prop) (is_recursive : bool)
    (params' : BPs.t) (use : Ud.t) (denv : DEd.t) :
  call_keeps (record_states starts) (is_recursive, params', use, denv)
    (DEd.map_typing_env denv
       (Use_env_sites.add_or_meet is_recursive params' use)).
Proof.
  keeps_by Use_env_sites.site_use_env (is_recursive, params', use, denv)
    using (in_text Use_env_sites.text_calls_use_env).
Qed.

(* THE FOUR CALLS BEFORE THE EQUATIONS KEEP THE STATES OF RECORD, in the
   form over a machine. *)
Theorem record_use_calls_keep : record_use_calls_keep_statement.
Proof.
  intro starts. split; [ | split; [ | split]].
  - intros use n s Hok Hx.
    exact
      (proj1 (port_wp _ _ _ _ n s) (keeps_env_at_use starts use n s Hok Hx)).
  - intros use n s Hok Hx.
    exact
      (proj1 (port_wp _ _ _ _ n s) (keeps_arg_types starts use n s Hok Hx)).
  - intros replay denv n s Hok Hx.
    exact
      (proj1 (port_wp _ _ _ _ n s)
         (keeps_with_replay_history starts replay denv n s Hok Hx)).
  - intros denv params' n s Hok [Hd Hp].
    exact
      (proj1 (port_wp _ _ _ _ n s)
         (keeps_define_parameters starts false denv params' n s Hok
            (conj (conj I Hd) Hp))).
Qed.

(* ======================================================================== *)
(* 3. The statement of the caller                                           *)
(* ======================================================================== *)

(* The theorem of the composition, at the machine of the text. *)
Lemma port_use_site_gives (St : states) (Rs : ocaml_state -> readings)
    (X : expr_readings) (Xs : ocaml_state -> expr_readings)
    (J : join_readings) (Dv Dn : Type)
    (tv : table_view SimplifyPort.decl.Variable_.t Dv)
    (vr : Dv -> variable -> Prop)
    (tnm : table_view SimplifyPort.decl.Name.t Dn)
    (nmr : Dn -> name -> Prop) :
  port_use_site_gives_statement St Rs X Xs J tv vr tnm nmr.
Proof. apply guse_site_gives_equations_premise. Qed.

Theorem use_env_machine : use_env_machine_statement.
Proof.
  intros starts Rs X Xs J Dv Dn tv vr tnm nmr good Hgood replay is_recursive
    params' use tenv_use args params kinds n s [HM Hprem].
  pose proof
    (creached_stays_laws _ _ _ _ port_machine list_of_record
       (simplify_start starts) (simplify_seed starts)) as L.
  change (cstays_laws (record_states starts)) in L.
  pose proof Hprem as (G & Hok0 & Hheld0 & Hstart).
  pose proof G as (Geq & _ & [Fte _ Hte _ _] & _ & _).
  pose proof Geq as ([_ Fenvr] & _).
  pose proof Hstart as (_ & _ & _ & (_ & Hnodup & Hfresh & Hargs & _) & _).
  assert (Hreplay0 : held (record_states starts) s replay)
    by exact (proj1 (proj1 Hheld0)).
  assert (Hparams0 : held (record_states starts) s params')
    by exact (proj2 (proj1 Hheld0)).
  assert (Huse0 : held (record_states starts) s use) by exact (proj2 Hheld0).
  unfold SimplifyPort.Join_points.compute_use_env_with_ids. cbv zeta.
  apply wp_bind_run. intros denv3 s5 R.
  apply run_bind_returned in R. destruct R as (denv1 & s2 & R01 & R23).
  apply run_bind_returned in R01. destruct R01 as (denv0 & s1 & R0 & R1).
  apply run_bind_returned in R23. destruct R23 as (denv2 & s3 & R2 & R3).
  (* The four calls keep the states: what each state holds. *)
  pose proof
    (wp_returned _ _ _ _ _ _ _ (keeps_env_at_use starts use n s Hok0 Huse0)
       R0) as (Hok1 & Hdenv0 & Hg01 & Hst01).
  pose proof
    (wp_returned _ _ _ _ _ _ _
       (keeps_with_replay_history starts replay denv0 n s1 Hok1
          (conj (Hg01 (c_option (c_pair (dcode_of RH.t) c_bool)) replay
                   Hreplay0)
             Hdenv0))
       R1) as (Hok2 & Hdenv1 & Hg12 & Hst12).
  assert (Hparams2 : held (record_states starts) s2 params').
  { exact
      (Hg12 (dcode_of BPs.t) params'
         (Hg01 (dcode_of BPs.t) params' Hparams0)). }
  assert (Huse2 : held (record_states starts) s2 use).
  { exact (Hg12 (dcode_of Ud.t) use (Hg01 (dcode_of Ud.t) use Huse0)). }
  pose proof
    (wp_returned _ _ _ _ _ _ _
       (keeps_define_parameters starts false denv1 params' n s2 Hok2
          (conj (conj I Hdenv1) Hparams2))
       R2) as (Hok3 & Hdenv2 & Hg23 & Hst23).
  pose proof
    (wp_returned _ _ _ _ _ _ _
       (keeps_map_typing_env starts is_recursive params' use denv2 n s3 Hok3
          (conj
             (conj (conj I (Hg23 (dcode_of BPs.t) params' Hparams2))
                (Hg23 (dcode_of Ud.t) use Huse2))
             Hdenv2))
       R3) as (Hok5 & Hdenv3 & Hg35 & Hst35).
  assert (Huse5 : held (record_states starts) s5 use).
  { exact (Hg35 (dcode_of Ud.t) use (Hg23 (dcode_of Ud.t) use Huse2)). }
  (* The composition: the equations were called, at a state at which
     their whole premise holds. *)
  pose proof
    (port_use_site_gives (record_states starts) Rs X Xs J Dv Dn tv vr tnm
       nmr) as HS.
  unfold port_use_site_gives_statement,
    guse_site_gives_equations_premise_statement in HS.
  destruct
    (HS L (record_use_calls_keep starts) HM replay is_recursive params' use
       tenv_use args params kinds s Hprem n n n n denv0 denv1 denv2 denv3 s1
       s2 s3 s5 (port_run_of_returned _ _ _ _ _ R0)
       (port_run_of_returned _ _ _ _ _ R1)
       (port_run_of_returned _ _ _ _ _ R2)
       (port_run_of_returned _ _ _ _ _ R3))
    as (tys & s4 & tenv1 & Etys & Eeqs & Hdefined & Hcallee).
  (* The theorem of the equations, at that state. *)
  pose proof
    (equations_names_machine starts Rs X J Dv Dn tv vr tnm nmr
       (port_de_te Xs s3 denv2) is_recursive params' tys tenv1 params kinds
       args n s4 Hcallee) as Hw.
  destruct (wp_returned _ _ _ _ _ _ _ Hw (port_run_returned _ _ _ _ _ Eeqs))
    as (tenv' & Hte' & Hadded & Hnonew).
  (* The kind and the identifier of the use. *)
  apply wp_bind_run. intros kind s6 R6.
  apply wp_bind_run. intros id s7 R7.
  pose proof
    (wp_returned _ _ _ _ _ _ _ (keeps_use_kind starts use n s5 Hok5 Huse5)
       R6) as (Hok6 & _ & Hg56 & Hst56).
  pose proof
    (wp_returned _ _ _ _ _ _ _
       (keeps_use_id starts use n s6 Hok6 (Hg56 (dcode_of Ud.t) use Huse5))
       R7) as (_ & _ & _ & Hst67).
  unfold wp. rewrite run_ret. cbn [ends]. unfold use_env_answer.
  exists tenv'. split.
  - assert (Hst57 : gstays (record_states starts) s5 s7)
      by exact (cstays_trans _ L s5 s6 s7 Hst56 Hst67).
    rewrite (Fte s5 s7 denv3 Hst57 Hdenv3).
    exact
      (proj2 (Fenvr s5 s7 _ tenv' Hst57 (Hte s5 denv3 Hok5 Hdenv3)) Hte').
  - pose proof Hdefined as (Hkept1 & Hnames1 & Hterms1 & _).
    pose proof Hadded as (Hkept2 & Hterms2 & _).
    split; [exact (kept_trans tenv_use tenv1 tenv' Hkept1 Hkept2) | ].
    split; [ | split].
    + intro nm. split.
      * intro Hn. exact (proj1 (Hnames1 nm) (Hnonew nm Hn)).
      * intro Hn. destruct Hkept2 as (_ & _ & _ & Hkeep).
        exact (Hkeep nm (proj2 (Hnames1 nm) Hn)).
    + intro sm. rewrite (Hterms2 sm). exact (Hterms1 sm).
    + intros metadata Hmk Hmsk.
      exact
        (use_shown_made good tenv_use tenv1 tenv' params kinds args metadata
           Hgood Hnodup Hfresh Hargs Hdefined Hadded Hnonew Hmk Hmsk).
Qed.

(* THE SAME FROM THE CLAIM OF TEXT ITSELF. *)
Theorem use_env_text : use_env_text_statement.
Proof.
  intros starts Rs X Xs Us Ws J Dv Dn tv vr tnm nmr good EL Htext Hgood
    replay is_recursive params' use tenv_use args params kinds n s Hprem.
  exact
    (use_env_machine starts Rs X Xs J Dv Dn tv vr tnm nmr good Hgood replay
       is_recursive params' use tenv_use args params kinds n s
       (conj (use_map_text_gives starts Xs Us Ws EL Htext) Hprem)).
Qed.

(* ======================================================================== *)
(* 4. The function keeps the states of record                               *)
(* ======================================================================== *)

Theorem use_env_keeps : use_env_keeps_statement.
Proof.
  intros starts replay is_recursive params' use n s Hok Hheld.
  pose proof
    (reached_stays_laws list_of_record (simplify_start starts)
       (simplify_seed starts)) as L.
  change (stays_laws (record_states starts)) in L.
  assert (Hreplay : held (record_states starts) s replay)
    by exact (proj1 (proj1 Hheld)).
  assert (Hparams' : held (record_states starts) s params')
    by exact (proj2 (proj1 Hheld)).
  assert (Huse : held (record_states starts) s use) by exact (proj2 Hheld).
  unfold SimplifyPort.Join_points.compute_use_env_with_ids. cbv zeta.
  walk L (keeps_env_at_use starts use) as denv0 s1.
  walk L (keeps_with_replay_history starts replay denv0) as denv1 s2.
  walk L (keeps_define_parameters starts false denv1 params') as denv2 s3.
  walk L (keeps_map_typing_env starts is_recursive params' use denv2)
    as denv3 s4.
  walk L (keeps_use_kind starts use) as kind s5.
  walk L (keeps_use_id starts use) as id s6.
  apply wp_ret.
  split; [assumption | split; [grows_chain | split; [stays_chain L | ]]].
  cbv beta iota.
  split; [held_solve L | split; held_solve L].
Qed.
