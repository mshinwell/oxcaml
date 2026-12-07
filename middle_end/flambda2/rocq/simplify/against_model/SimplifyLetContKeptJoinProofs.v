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

(* THE PROOFS OF THE STATEMENTS OF SimplifyLetContKeptJoinSpec.v.

   THE ORDER. 1. Of lists. 2. Of environments: an environment that is
   well formed knows the variables that it mentions (the model's
   [well_formed_not_mentioned]); the property with a list kept gives
   the property. 3. The source ([params_defined_source_shown]). 4.
   The property of the target with a list kept
   ([target_good_within_all]: once for each place of the list, by
   the model's [within_target_good]). 5. The exits and the join
   ([join_of_uses_admits], by the model's [joined_exits_admit]: the
   uses are shown by [use_made]; the valuations of the uses are of
   the runs with values by the model's [good_runs_in_range], since
   [use_good] says that the valuation is in range; then
   [join_of_uses_reversed_admits]). 6. The exits and an environment
   made with no join ([handler_made_admits], by the model's
   [unjoined_exits_admit] and [within_all_extended]).

   This file follows no file of the compiler. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec FlambdaContainerTypesProofs FlambdaValueSpec FlambdaSemanticsSpec
  FlambdaBindersSpec FlambdaSubkindSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaBindingTime FlambdaTypingEnv FlambdaTypingEnvSpec
  FlambdaTypingEnvInvariantSpec FlambdaTypingEnvOperationsSpec
  FlambdaTypingEnvOperationsProofs FlambdaMeetSpec FlambdaMeetKeepsSpec
  FlambdaJoinEnv FlambdaJoinSpec FlambdaJoinInTermsSpec.
From SimplifyAgainstModel Require Import FlambdaModelJoinOnRunsSpec
  FlambdaModelExitsSpec FlambdaModelExitsProofs FlambdaModelJoinExitsSpec
  FlambdaModelJoinExitsProofs.
From SimplifyAgainstModel Require Import SimplifyJoinDefineSpec
  SimplifyJoinUseEnvSpec SimplifyJoinUseEnvProofs
  SimplifyJoinHandlerNoJoinSpec SimplifyJoinHandlerNoJoinProofs
  SimplifyExprFormsSpec SimplifyLetContKeptJoinSpec.
Import ListNotations.

(* ======================================================================== *)
(* 1. Of lists                                                              *)
(* ======================================================================== *)

(* Two lists related one for one: what is at an index of the first is
   related to what is at that index of the second. *)
Lemma Forall2_nth_left {A B : Type} (P : A -> B -> Prop) (l : list A)
    (l' : list B) :
  Forall2 P l l' ->
  forall (i : nat) (a : A),
    nth_error l i = Some a -> exists b : B, nth_error l' i = Some b /\ P a b.
Proof.
  intro H. induction H as [ | a0 b0 l l' Hab _ IH]; intros [ | i] a Hn;
    cbn in Hn; try discriminate Hn.
  - injection Hn as <-. exists b0. split; [reflexivity | exact Hab].
  - exact (IH i a Hn).
Qed.

(* A list related one for one to a second list is so to the second
   list with an identifier put before each element. *)
Lemma Forall2_combine_snd {A B C : Type} (Q : B -> C -> Prop) (l : list B)
    (l' : list C) :
  Forall2 Q l l' ->
  forall ids : list A,
    length ids = length l' ->
    Forall2 (fun b u => Q b (snd u)) l (combine ids l').
Proof.
  intro H. induction H as [ | b c l l' Hbc _ IH]; intros [ | i ids] Hlen;
    cbn in Hlen |- *; try discriminate Hlen; constructor.
  - exact Hbc.
  - apply IH. injection Hlen as Hlen. exact Hlen.
Qed.

(* Two lists related one for one are so when both are reversed. *)
Lemma Forall2_rev_both {A B : Type} (P : A -> B -> Prop) (l : list A)
    (l' : list B) :
  Forall2 P l l' -> Forall2 P (rev l) (rev l').
Proof.
  intro H. induction H as [ | a b l l' Hab _ IH]; [constructor | ].
  cbn [rev].
  apply Forall2_app; [exact IH | constructor; [exact Hab | constructor]].
Qed.

(* ======================================================================== *)
(* 2. Of environments                                                       *)
(* ======================================================================== *)

(* An environment that is well formed knows the variables that it
   mentions. *)
Lemma mentions_knows (tenv : Typing_env.t) (x : variable) :
  typing_env_well_formed tenv = true ->
  typing_env_mentions tenv x -> knows tenv x.
Proof.
  intros Hwf Hm. unfold knows.
  destruct (Typing_env.mem None tenv (Name_var x)) eqn:E; [reflexivity | ].
  exact (False_ind _ (well_formed_not_mentioned tenv x Hwf E Hm)).
Qed.

(* The property with a list kept gives the property. *)
Lemma within_all_good (good : Typing_env.t -> static_env -> env -> Prop)
    (outers : list (Typing_env.t * env)) (tenv : Typing_env.t)
    (statics : static_env) (valuation : env) :
  within_all good outers tenv statics valuation ->
  good tenv statics valuation.
Proof.
  intro H.
  exact (proj1 (proj1 (within_all_parts good outers tenv statics valuation) H)).
Qed.

(* ======================================================================== *)
(* 3. The source                                                            *)
(* ======================================================================== *)

Theorem params_defined_source_shown : params_defined_source_shown_statement.
Proof.
  intros tenv source params metadata Hnodup (Hkept & Hnames & Hterms & Hsem).
  intros statics vars valuation vs handler_vars valuation' Hbound Hsat Hagrees
    Hkinds Hsub Hbind_vars Hbind.
  destruct (Hsem statics valuation valuation' vs Hsat Hkinds Hbind)
    as [Hsat' _].
  assert
    (Hterm :
       forall x : variable,
         in_scope_in_terms source x ->
         In x params \/ in_scope_in_terms tenv x).
  { intros x Hx.
    change
      (Typing_env.mem_simple (Some FlambdaBindingTime.Name_mode.normal) source
         (Var x)
       = true)
      in Hx.
    apply (proj1 (Hterms (Var x))) in Hx.
    destruct Hx as [(y & Hy & Heq) | Hx]; [left | right; exact Hx].
    injection Heq as ->. exact Hy. }
  split; [exact Hsat' | split].
  - intros x Hx. destruct (in_dec Pos.eq_dec x params) as [Hin | Hout].
    + destruct
        (Forall2_in_left _ params vs x
           (bind_params_in params vs vars handler_vars Hnodup Hbind_vars) Hin)
        as (v & _ & Hv).
      exists v. exact Hv.
    + destruct (Hterm x Hx) as [Hin | Hx']; [contradiction (Hout Hin) | ].
      destruct (Hbound x Hx') as [v Hv]. exists v.
      rewrite (bind_params_out params vs vars handler_vars x Hout Hbind_vars).
      exact Hv.
  - intros x Hx.
    apply
      (bind_params_same params vs valuation vars valuation' handler_vars x
         Hbind Hbind_vars).
    destruct (Hterm x Hx) as [Hin | Hx'];
      [left; exact Hin | right; exact (Hagrees x Hx')].
Qed.

(* ======================================================================== *)
(* 4. The property of the target, with a list kept                          *)
(* ======================================================================== *)

(* What the contract gives of the valuation of the target gives the
   property with a list of outer places kept, if it gives the
   property: once for each place of the list, by the model's
   [within_target_good]. The variables that a place mentions it knows
   (it is well formed), so [tenv] knows them; and the source and each
   application know what [tenv] knows, which is no parameter. *)
Lemma target_good_within_all (A : Type)
    (good good_use : Typing_env.t -> static_env -> env -> Prop)
    (params : list variable)
    (applications : list (Typing_env.t * list simple))
    (inputs : join_inputs A) (target : Typing_env.t)
    (analysis : Analysis.t A) (tenv : Typing_env.t)
    (outers : list (Typing_env.t * env)) :
  (forall x : variable, knows tenv x -> knows (source inputs) x) ->
  (forall (application : Typing_env.t * list simple) (x : variable),
     In application applications -> knows tenv x ->
     knows (fst application) x) ->
  (forall x : variable, knows tenv x -> among x params = false) ->
  outers_known tenv outers ->
  target_good good good_use good params applications inputs target analysis ->
  target_good (within_all good outers) good_use (within_all good outers)
    params applications inputs target analysis.
Proof.
  intros Hs Ha Hp Hok Htg.
  induction outers as [ | [outer vars_outer] rest IH]; [exact Htg | ].
  cbn [within_all].
  pose proof (proj1 (outers_known_parts tenv _) Hok) as Hparts.
  destruct (Hparts outer vars_outer (or_introl eq_refl)) as [Hwfo Hko].
  apply
    (within_target_good A (within_all good rest) good_use
       (within_all good rest) outer vars_outer params applications inputs
       target analysis).
  - intros x Hm. exact (Hs x (Hko x (mentions_knows outer x Hwfo Hm))).
  - intros application x Hin Hm.
    exact (Ha application x Hin (Hko x (mentions_knows outer x Hwfo Hm))).
  - intros x Hm. exact (Hp x (Hko x (mentions_knows outer x Hwfo Hm))).
  - apply IH. apply (proj2 (outers_known_parts tenv rest)).
    intros o v Hin. exact (Hparts o v (or_intror Hin)).
Qed.

(* ======================================================================== *)
(* 5. The exits and the join                                                *)
(* ======================================================================== *)

Theorem join_of_uses_admits : join_of_uses_admits_statement.
Proof.
  intros good A avoid tenv k params kinds metadata body applications inputs
    target analysis outers Hwf Hnodup Hfresh Hmk Hmsk Hexits Hknow Hdef Hwfs
    Huses Hjoin Htg Hok.
  pose proof Hdef as (_ & Hnames_s & _ & _).
  (* What [tenv] knows: each application and the source know it, and
     it is no parameter. *)
  assert
    (Happ_knows :
       forall (application : Typing_env.t * list simple) (x : variable),
         In application applications -> knows tenv x ->
         knows (fst application) x).
  { intros application x Hin Hx. unfold uses_know in Hknow.
    rewrite Forall_forall in Hknow.
    destruct (Hknow application Hin) as [(_ & _ & _ & Hkm) _].
    exact (Hkm (Name_var x) Hx). }
  assert
    (Hsrc_knows : forall x : variable, knows tenv x -> knows (source inputs) x).
  { intros x Hx. apply (proj2 (Hnames_s (Name_var x))). right. exact Hx. }
  assert
    (Hnot_param : forall x : variable, knows tenv x -> among x params = false).
  { intros x Hx. destruct (among x params) eqn:E; [ | reflexivity].
    apply (proj1 (among_In x params)) in E.
    rewrite Forall_forall in Hfresh. unfold knows in Hx.
    rewrite (Hfresh x E) in Hx. discriminate Hx. }
  apply
    (joined_exits_admit (within_all good outers) use_good
       (within_all good outers)
       (fun (_ : Index.t) (use : Typing_env.t) => run_with_values use)
       typing_env_invariant A avoid tenv k params metadata body applications
       inputs target analysis).
  - (* The exits, seen from every start of the body. *)
    exact
      (exits_shown_all_within good tenv body k metadata applications outers
         Hwf Hok Hexits).
  - (* The source is shown. *)
    apply params_defined_source_shown; [exact Hnodup | ].
    rewrite Hmk. exact Hdef.
  - (* The source mentions what each application knows, or a
       parameter. *)
    intros application x Hin Hm.
    pose proof (mentions_knows (source inputs) x Hwfs Hm) as Hk.
    apply (proj1 (Hnames_s (Name_var x))) in Hk.
    destruct Hk as [(y & Hy & Heq) | Hk].
    + right. injection Heq as ->. exact (proj2 (among_In y params) Hy).
    + left. exact (Happ_knows application x Hin Hk).
  - (* The uses are shown. *)
    intros index application Hnth.
    destruct (Forall2_nth_left _ applications (uses inputs) Huses index
                application Hnth)
      as ([id use] & Hnth' & Hmade).
    exists use. split; [exists id; exact Hnth' | ].
    cbn [snd] in Hmade. destruct Hmade as (_ & _ & _ & Hshown).
    intros statics vars_use valuation vs valuation' Hstarts.
    apply (Hshown metadata Hmk Hmsk statics vars_use valuation vs valuation').
    destruct Hstarts as (Hb & Hs & Ha & Hg).
    exact
      (conj Hb
         (conj Hs
            (conj Ha
               (within_all_good good outers (fst application) statics
                  valuation Hg)))).
  - (* The join. *)
    exact Hjoin.
  - (* The valuations of the uses are of the runs with values. *)
    apply good_runs_in_range. intros use statics valuation (Hv & _ & Hk).
    exact (conj Hv Hk).
  - (* The property of the target, with the list kept. *)
    exact
      (target_good_within_all A good use_good params applications inputs
         target analysis tenv outers Hsrc_knows Happ_knows Hnot_param Hok
         Htg).
Qed.

Theorem join_of_uses_reversed_admits : join_of_uses_reversed_admits_statement.
Proof.
  intros good A avoid tenv k params kinds metadata body applications ids use_ms
    inputs target analysis outers Hwf Hnodup Hfresh Hmk Hmsk Hexits Hknow Hdef
    Hwfs Huses Hlen Einputs Hjoin Htg Hok.
  apply
    (join_of_uses_admits good A avoid tenv k params kinds metadata body
       (rev applications) inputs target analysis outers Hwf Hnodup Hfresh Hmk
       Hmsk Hexits);
    [ | exact Hdef | exact Hwfs | | exact Hjoin | exact Htg | exact Hok].
  - unfold uses_know in Hknow |- *. exact (Forall_rev Hknow).
  - rewrite Einputs. apply Forall2_rev_both.
    exact
      (Forall2_combine_snd
         (fun application use_m =>
            use_made good (fst application) params kinds (snd application)
              use_m)
         applications use_ms Huses ids Hlen).
Qed.

(* ======================================================================== *)
(* 6. The exits and an environment made with no join                        *)
(* ======================================================================== *)

Theorem handler_made_admits : handler_made_admits_statement.
Proof.
  intros good tenv k params kinds metadata body applications target outers
    Hug Hwf Hfresh Hmk Hmsk Hexits (_ & _ & _ & Hshown) Hstart Hok.
  apply
    (unjoined_exits_admit (within_all good outers) (within_all good outers)
       (use_good tenv) (use_good target) tenv k params metadata body
       applications target).
  - exact
      (exits_shown_all_within good tenv body k metadata applications outers
         Hwf Hok Hexits).
  - exact (Hshown metadata Hmk Hmsk).
  - intros application statics valuation Hin Hg.
    exact
      (Hstart application statics valuation Hin
         (within_all_good good outers (fst application) statics valuation
            Hg)).
  - (* The valuation of the handler keeps what [tenv] knew of the
       valuation of the application: so the list is kept. *)
    intros application statics valuation valuation' valuation_target vs Hin Hg
      Hbind Hagree Hsat Hgt.
    apply
      (within_all_extended (fun _ _ _ => True) good outers tenv target statics
         valuation valuation_target Hok).
    + intros x Hx. rewrite (Hagree x (or_introl Hx)).
      apply (bind_params_out params vs valuation valuation' x);
        [ | exact Hbind].
      intro Hinp. rewrite Forall_forall in Hfresh.
      rewrite (Hfresh x Hinp) in Hx. discriminate Hx.
    + apply (proj2 (within_all_parts _ outers tenv statics valuation)).
      split; [exact I | ].
      exact
        (proj2
           (proj1
              (within_all_parts good outers (fst application) statics
                 valuation)
              Hg)).
    + exact (Hug target statics valuation_target Hgt).
Qed.
