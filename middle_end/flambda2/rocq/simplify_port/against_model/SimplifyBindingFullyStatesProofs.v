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


(* THE PROOFS OF THE STATEMENTS OF SimplifyBindingFullyStatesSpec.v.
   [keeps_terms_carried], THE THEOREM, in three parts.
   - THE ENVIRONMENT ([keeps_terms_walk]): the walk of
     SimplifyBindingStatesProofs.v ([add_variable_walk]), with THE NEST
     [binding_keeps_after] WALKED BESIDE THE CLAIMS: at each of its six
     calls the walk takes two facts of the one call, the claim of the
     group and the next part of the nest. The first call of the nest
     is taken at the state of the call of the function itself (the
     reflexivity of [stays]); each of the others at the call of the
     text that it is, by the facts [stays] that the keeping of the
     calls between leaves. At the end the nest gives that the
     environment that the equation answered keeps the one that the
     definition answered, and the claim of the definition that this
     one keeps the environment given. Then, as in the landed proofs
     (SimplifyBindingFullyProofs.v, SimplifyBindingTermsProofs.v):
     what the two environments keep, one after the other; the simples
     that may occur in terms; the variable; and the start at every
     list of outer places, by the landed lemmas of the three premises
     with a list kept.
   - THE RECORD OF THE USES ([add_variable_text_keeps_uses],
     [uses_follow]): [DA.add_variable] runs as its text, which leaves
     the record of the uses of the text of the accumulator; this is
     taken AT THE READING OF THE STATE AFTER. The record of the
     accumulator given is carried from the state of the call to that
     state by the two laws of the texts; the record of uses of the
     text of an accumulator held is held, by the law that the text is
     held and the projection of the list of record.
   - THE READING AT THE LATER STATES: [text_env_carried] of
     SimplifyBindingStatesProofs.v, from the state after, which has
     [ok] and holds the accumulator returned because [DA.add_variable]
     is itself a call of the list.
   [starts_fully_states], which concludes less: a
   corollary.

   NO OTHER ASSUMED LAW OF A READING IS USED than the two of the
   reading of a type and of an environment, and the two of the texts
   for the record of the uses. The lemmas of the calls are those of
   SimplifyBindingStatesProofs.v.

   This file follows no file of the compiler. *)

(* THE FIRST PART OF THIS FILE, FROM HERE TO THE LINE OF EQUALS SIGNS
   AFTER THE PROOF OF [bind_fully_machine_iff], WAS WRITTEN AS A FILE OF
   ITS OWN: it has its head comment, the files that it requires, and its
   text. Where its head comment says "this file", it speaks of this
   part. *)

(* THE PROOFS OF THE TWO EQUIVALENCES OF SimplifyBindingFullyStatesSpec.v.
   [port_binding_keeps_after_iff]: the instance over a machine of the
   nest is the nest in the form of the states, one call after
   another, by the equivalence of the form of a call after another
   with its instance ([port_later_ok_iff], SimplifyStatesProofs.v).
   [bind_fully_machine_iff]: the statement over a machine
   and the theorem are one, premise by premise: the fourteen
   conjuncts of the binding as in SimplifyBindingStatesProofs.v; the
   two laws of the texts are the same in the two forms by the
   definitions; the nest by the first equivalence.

   Nothing is assumed in this file.

   This file follows no file of the compiler. *)

From Stdlib Require Import ZArith Bool List.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.env.Downwards_acc SimplifyPort.env.Downwards_env
  SimplifyPort.env.Continuation_uses_env.
From SimplifyPort.decl Require Bound_name Bound_var Continuation_uses_env
  Downwards_acc Downwards_env Flambda2_types Flambda_kind Int_ids Name
  Name_mode Variable_.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaMapSpec FlambdaValueSpec FlambdaHeapSpec FlambdaSemanticsSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaTypingEnv FlambdaTypingEnvSpec
  FlambdaTypingEnvInvariantSpec FlambdaMeetSpec FlambdaMeetKeepsSpec.
From SimplifyPortAgainstModel Require Import SimplifyBindingSpec
  SimplifyCodesSpec SimplifyCodesDecl SimplifyStatesSpec SimplifyStatesProofs
  SimplifyMachineSpec SimplifyStateLawsSpec SimplifyExprStateLawsSpec
  SimplifyStateLawsMachineSpec SimplifyStateLawsMachineProofs
  SimplifyValueTextsStatesSpec SimplifyValueTextsStatesProofs
  SimplifyNameKindStatesSpec SimplifyNameKindStatesProofs
  SimplifyDefinitionsStatesSpec SimplifyDefinitionsStatesProofs
  SimplifyEquationClaimsPortSpec SimplifyEquationClaimsPortProofs
  SimplifyBindingMachineSpec SimplifyBindingStatesSpec
  SimplifyBindingStatesProofs SimplifyBindingFullyMachineSpec
  SimplifyBindingFullyStatesSpec.
Import ListNotations.

(* ======================================================================== *)
(* 1. The nest                                                              *)
(* ======================================================================== *)

Theorem port_binding_keeps_after_iff : port_binding_keeps_after_iff_statement.
Proof.
  intros St Rs Xs dacc x ty s0.
  unfold port_binding_keeps_after, gbinding_keeps_after, binding_keeps_after.
  pose
    (c1 :=
       dcode_of
         (SimplifyPort.decl.Downwards_acc.t * SimplifyPort.decl.Bound_var.t
          * T.t)).
  pose (c2 := dcode_of SimplifyPort.decl.Bound_var.t).
  pose
    (c3 := dcode_of (T.Typing_env.t * SimplifyPort.decl.Bound_name.t * K.t)).
  pose (c5 := dcode_of SimplifyPort.decl.Variable_.t).
  pose (c6 := dcode_of (T.Typing_env.t * SimplifyPort.decl.Name.t * T.t)).
  symmetry.
  exact
    (port_later_ok_iff St s0 c1 _ (dacc, x, ty) _ _ _
       (fun _ k s1 =>
          port_later_ok_iff St s1 c2 _ x _ _ _
            (fun _ the_name s2 =>
               port_later_ok_iff St s2 c3 _
                 (accumulator_typing_env (Xs s0) dacc, the_name, k) _ _ _
                 (fun _ te' s3 =>
                    port_later_ok_iff St s3 c2 _ x _ _ _
                      (fun _ v s4 =>
                         port_later_ok_iff St s4 c5 _ v _ _ _
                           (fun _ nm s5 =>
                              port_later_ok_iff St s5 c6 _ (te', nm, ty) _ _
                                _ (fun _ _ _ => iff_refl _))))))).
Qed.

(* ======================================================================== *)
(* 2. The statement over a machine is the theorem                           *)
(* ======================================================================== *)

Theorem bind_fully_machine_iff : binding_fully_machine_statement_iff_statement.
Proof.
  split.
  - intros H starts Rs Xs Dn tnm nmr Vs kind_of HL HHa HHe HVs HTs HNK HD HE
      HFa HFc good good' dacc x ty tenv x_m ty_m d Hwf Hfresh Hfits Htyfits
      Hfv Hruns Hgv Htags Hgk n s Hok (Henv & Hty & Hx & Hnest) Hheld.
    apply
      (H starts Rs Xs Dn tnm nmr Vs kind_of good good' dacc x ty tenv x_m
         ty_m d n s).
    unfold port_binding_fully_premise, gbinding_fully_premise.
    split.
    { unfold gbinding_premise.
      split; [exact (proj1 (type_env_follow_iff _ Rs) HL) | ].
      split; [exact HHa | ].
      split; [exact HHe | ].
      split; [exact (proj2 (port_value_text_claims_iff Xs) HVs) | ].
      split; [exact (proj2 (port_binding_text_claims_iff Xs) HTs) | ].
      split.
      { exact
          (proj2 (port_name_kind_claims_iff _ Rs Dn tnm nmr Vs kind_of) HNK). }
      split;
        [exact (proj2 (port_definition_joined_iff _ Rs Vs kind_of) HD) | ].
      split; [exact (proj2 (port_equation_claims_iff _ Rs Dn tnm nmr) HE) | ].
      split.
      { repeat (split; [assumption | ]). assumption. }
      split; [exact Hok | ].
      split; [exact Hheld | ].
      split; [exact Henv | ].
      split; [exact Hty | ].
      exact (proj2 (var_reads_after_iff _ Vs s x x_m) Hx). }
    split; [exact HFa | ].
    split; [exact HFc | ].
    exact (proj2 (port_binding_keeps_after_iff _ Rs Xs dacc x ty s) Hnest).
  - intros H starts Rs Xs Dn tnm nmr Vs kind_of good good' dacc x ty tenv
      x_m ty_m d n s Hprem.
    unfold port_binding_fully_premise, gbinding_fully_premise in Hprem.
    destruct Hprem as (Hb & HFa & HFc & Hnest).
    unfold gbinding_premise in Hb.
    destruct Hb
      as (HL & HHa & HHe & HVs & HTs & HNK & HD & HE & Hm & Hok & Hheld
          & Henv & Hty & Hx).
    destruct Hm
      as (Hwf & Hfresh & Hfits & Htyfits & Hfv & Hruns & Hgv & Htags & Hgk).
    exact
      (H starts Rs Xs Dn tnm nmr Vs kind_of
         (proj2 (type_env_follow_iff _ Rs) HL) HHa HHe
         (proj1 (port_value_text_claims_iff Xs) HVs)
         (proj1 (port_binding_text_claims_iff Xs) HTs)
         (proj1 (port_name_kind_claims_iff _ Rs Dn tnm nmr Vs kind_of) HNK)
         (proj1 (port_definition_joined_iff _ Rs Vs kind_of) HD)
         (proj1 (port_equation_claims_iff _ Rs Dn tnm nmr) HE) HFa HFc good
         good' dacc x ty tenv x_m ty_m d Hwf Hfresh Hfits Htyfits Hfv Hruns
         Hgv Htags Hgk n s Hok
         (conj Henv
            (conj Hty
               (conj
                  (proj1 (var_reads_after_iff _ Vs s x x_m)
                     Hx)
                  (proj1 (port_binding_keeps_after_iff _ Rs Xs dacc x ty s)
                     Hnest))))
         Hheld).
Qed.

(* ====================================================================== *)
(* THE PART FROM HERE TO THE END IS THIS FILE AS IT WAS BEFORE THE PART
   ABOVE WAS PUT IN IT. *)

From Stdlib Require Import ZArith Bool List String.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.env.Downwards_acc SimplifyPort.env.Downwards_env
  SimplifyPort.env.Continuation_uses_env.
From SimplifyPort.decl Require Bound_name Bound_parameter Bound_var
  Continuation_uses_env Downwards_acc Downwards_env Flambda2_types
  Flambda_kind Int_ids Lifted_cont_params Name Replay_history Variable_.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaMapSpec FlambdaValueSpec FlambdaHeapSpec FlambdaSemanticsSpec
  FlambdaClosuresSpec FlambdaSubkindSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaBindingTime FlambdaTypingEnv
  FlambdaTypingEnvSpec FlambdaTypingEnvInvariantSpec
  FlambdaTypingEnvRefinementProofs FlambdaMeetSpec FlambdaMeetKeepsSpec.
From SimplifyPortAgainstModel Require Import FlambdaPortIntArithInvalidSpec
  FlambdaPortIntArithInvalidProofs SimplifyTactics SimplifyApplyContProofs
  FlambdaModelExitsProofs FlambdaModelPrimitiveRunsProofs SimplifyBindingSpec
  SimplifyBindingProofs SimplifyBindingFullyProofs SimplifyBindingTermsProofs
  SimplifyCodesSpec SimplifyCodesDecl SimplifyStatesSpec
  SimplifyStatesProofs SimplifyReachedSpec SimplifyReachedProofs
  SimplifyDeclCallsSpec SimplifyTextValuesSpec SimplifyTextCallsSpec
  SimplifyListTactics SimplifyStateLawsSpec SimplifyExprStateLawsSpec
  SimplifyHeldLawsSpec SimplifyHeldLawsProofs SimplifyMachineSpec
  SimplifyRunsAsTextSpec SimplifyRunsAsTextProofs
  SimplifyStateLawsMachineSpec SimplifyStateLawsMachineProofs
  SimplifyValueTextsStatesSpec SimplifyValueTextsStatesProofs
  SimplifyNameKindStatesSpec SimplifyNameKindStatesProofs
  SimplifyDefinitionsStatesSpec SimplifyDefinitionsStatesProofs
  SimplifyEquationClaimsPortSpec SimplifyEquationClaimsPortProofs
  SimplifyBindingMachineSpec SimplifyBindingStatesSpec
  SimplifyBindingStatesProofs SimplifyBindingFullyMachineSpec
  SimplifyBindingFullyStatesSpec.
Import ListNotations.

(* ======================================================================== *)
(* 1. The environment: the walk, with the nest beside the claims            *)
(* ======================================================================== *)

Lemma keeps_terms_walk :
  forall (starts : run_start -> Prop) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Dn : Type) (tnm : table_view SimplifyPort.decl.Name.t Dn)
    (nmr : Dn -> name -> Prop)
    (Vs : ocaml_state -> SimplifyPort.decl.Variable_.t -> variable)
    (kind_of : K.t -> flambda_kind),
    type_env_follow (record_states starts) Rs ->
    reading_held (record_states starts) (fun s => da_text (Xs s)) ->
    reading_held (record_states starts) (fun s => de_text (Xs s)) ->
    (forall s : ocaml_state, value_text_claims (Xs s)) ->
    (forall s : ocaml_state, binding_text_claims (Xs s)) ->
    name_kind_claims (record_states starts) Rs tnm nmr Vs kind_of ->
    definition_joined (record_states starts) Rs Vs kind_of definition_holds ->
    equation_claims (record_states starts) Rs tnm nmr ->
    forall (good good' : Typing_env.t -> static_env -> env -> Prop)
      (dacc : SimplifyPort.decl.Downwards_acc.t)
      (x : SimplifyPort.decl.Bound_var.t) (ty : T.t)
      (tenv : Typing_env.t) (x_m : variable) (ty_m : flambda_type)
      (d : named),
      typing_env_well_formed tenv = true ->
      Typing_env.mem None tenv (Name_var x_m) = false ->
      typing_env_fits tenv ->
      type_fits tenv ty_m ->
      (forall y : variable,
         In y (free_variables ty_m) -> in_scope_in_terms tenv y) ->
      runs_typed tenv d ty_m ->
      good_valid good ->
      type_tags_hold good tenv x_m d ty_m ->
      good_kept_by_binding good good' tenv x_m (FlambdaTypeGrammar.kind ty_m)
        d ->
      if_returns_okp (record_states starts)
        (fun s =>
           env_reads (Rs s) (accumulator_typing_env (Xs s) dacc) tenv
           /\ type_reads (Rs s) ty ty_m
           /\ bound_variable_reads_after (record_states starts) Vs s x x_m
           /\ binding_keeps_after (record_states starts) Rs Xs dacc x ty s)
        (dacc, x, ty)
        (SimplifyPort.decl.Downwards_acc.add_variable dacc x ty)
        (fun _ dacc' s' =>
           exists tenv' : Typing_env.t,
             env_reads (Rs s') (accumulator_typing_env (Xs s') dacc') tenv'
             /\ typing_env_kept tenv tenv'
             /\ terms_kept tenv tenv'
             /\ in_scope_in_terms tenv' x_m
             /\ let_starts_all good good' tenv x_m
                  (FlambdaTypeGrammar.kind ty_m) d tenv').
Proof.
  intros starts Rs Xs Dn tnm nmr Vs kind_of F HHa HHe HVs HTs HNK HD HE good
    good' dacc x ty tenv x_m ty_m d Hwf Hfresh Hfits Htyfits Hfv Hruns Hgv
    Htags Hgk.
  intros n s Hok (Henv & Hty & Hx & Hnest) Hheld.
  unfold binding_keeps_after, accumulator_typing_env, denv_typing_env
    in Hnest.
  pose proof (Lb starts) as L.
  pose proof (HTs s) as HT.
  pose proof (HVs s) as HVX.
  held_split L.
  destruct
    (held_text_fields starts Xs dacc s HHa HHe Hok ltac:(assumption))
    as (Hte0 & Hrh0 & Hlifted0 & Hscope0 & Htop0).
  remember (Xs s) as X eqn:EX. clear EX HTs HHa HHe.
  change
    (env_reads (Rs s)
       (DEt.typing_env (de_text X (DAt.denv (da_text X dacc)))) tenv)
    in Henv.
  set (after :=
         fun tenv' : Typing_env.t =>
           typing_env_kept tenv tenv'
           /\ terms_kept tenv tenv'
           /\ in_scope_in_terms tenv' x_m
           /\ let_starts_all good good' tenv x_m
                (FlambdaTypeGrammar.kind ty_m) d tenv').
  (* The two functions run as their texts. *)
  eapply wp_weaken;
    [ apply
        (via_text_wp _ _ _
           (fun (t' : DAt.t) (s' : ocaml_state) =>
              exists tenv' : Typing_env.t,
                env_reads (Rs s') (denv_typing_env X (DAt.denv t')) tenv'
                /\ after tenv')
           n s (bind_text_da_add_variable X HT dacc x ty))
    | intros dacc' s' (tenv' & Hreads & Hafter); exists tenv';
      exact
        (conj
           (accumulator_gives_text_env (Rs s') (Xs s') (HVs s') dacc' tenv'
              s'
              (text_env_gives_accumulator (Rs s') X HVX dacc' tenv' Hreads))
           Hafter)
    | intros e s' He; exact He ].
  unfold DAt.add_variable.
  eapply wp_then;
    [ | intros denv' s' Hdenv'; unfold DAt.with_denv; apply wp_ret;
        exact Hdenv' ].
  eapply wp_weaken;
    [ apply
        (via_text_wp _ (de_text X) _
           (fun (t' : DEt.t) (s' : ocaml_state) =>
              exists tenv' : Typing_env.t,
                env_reads (Rs s') (DEt.typing_env t') tenv' /\ after tenv')
           n s
           (bind_text_de_add_variable X HT (DAt.denv (da_text X dacc)) x ty))
    | intros denv' s' Hq; exact Hq
    | intros e s' He; exact He ].
  unfold DEt.add_variable, DEt.add_variable0, DEt.define_variable0.
  cbn [or_else].
  (* The kind of the type: the claim, and the first call of the nest. *)
  walk2 L (keeps_kind starts ty)
    with (kind_of_type_ok _ Rs tnm nmr Vs kind_of HNK ty ty_m) and Hnest
    as k s1 Hk Na.
  specialize (Hk Hty).
  (* The replay history. *)
  walk L (keeps_bv_var starts x) as v1 s2.
  walk L (keeps_define starts v1 _) as rh s3.
  (* The variables defined by scope. *)
  cbv beta. apply wp_bind_assoc.
  eapply wp_then;
    [apply (scope_block_quiet starts _ x k rh n s3); walk_side L | ].
  intros dvbs s4 (Hok4 & Hg4 & Hst4). cbv beta.
  (* The definition: the one field, its two calls one after another,
     and the second and the third calls of the nest. *)
  walk2 L (keeps_create_var starts x)
    with (HD (DEt.typing_env (de_text X (DAt.denv (da_text X dacc)))) x k
            tenv x_m s Hx)
    and Na as the_name s5 Hdef Nb.
  walk2 L (keeps_add_definition starts _ the_name k) with Hdef and Nb
    as te1 s6 Hdef1 Nc.
  assert (Henv5 :
            env_reads (Rs s5)
              (DEt.typing_env (de_text X (DAt.denv (da_text X dacc)))) tenv)
    by carry_te F L Henv.
  destruct (Hdef1 Henv5 Hfresh)
    as (tenv1 & Hreads1 & Hok1 & Hterms1 & Hnames1 & Hkept1).
  rewrite Hk in Hok1, Hterms1, Hnames1.
  destruct (Hkept1 Hfits) as (Hfits1 & Htyfits1 & Hkinds1 & Hmem1).
  (* The variables defined at toplevel. *)
  cbv beta. apply wp_bind_assoc.
  eapply wp_then;
    [apply (toplevel_block_quiet starts _ x n s6); walk_side L | ].
  intros vdat s7 (Hok7 & Hg7 & Hst7). cbv beta.
  apply wp_ret_then. cbv beta.
  (* The name of the variable, and the equation: the claims, and the
     last three calls of the nest. *)
  walk2 L (keeps_bv_var starts x) with (proj1 Hx) and Nc as v s8 Hv Nd.
  walk2 L (keeps_name_var starts v)
    with (variable_name_ok _ Rs tnm nmr Vs kind_of HNK v) and Nd
    as nm s9 Hnm Ne.
  rewrite Hv in Hnm.
  walk2 L (keeps_add_equation starts te1 nm ty)
    with (equation_ok _ Rs tnm nmr HE te1 nm ty tenv1 (Name_var x_m) ty_m)
    and Ne as te2 s10 Heq Hkeq.
  apply wp_ret.
  assert (Hreads9 : env_reads (Rs s9) te1 tenv1) by carry_te F L Hreads1.
  assert (Hty9 : type_reads (Rs s9) ty ty_m) by carry_te F L Hty.
  destruct
    (Heq
       (conj Hreads9
          (conj Hnm (conj Hty9 (conj Hfits1 (Htyfits1 ty_m Htyfits))))))
    as (tenv2 & Hreads2 & Hok2 & Hterms2).
  (* THE NEST: what the equation answered keeps what the definition
     answered. *)
  destruct (Hkeq tenv1 tenv2 Hreads9 Hreads2)
    as (Hfits2 & Htyfits2 & Hkinds2 & Hmem2).
  exists tenv2. split; [exact Hreads2 | ]. unfold after. split.
  { (* What the two environments keep, one after the other. *)
    split; [exact Hfits2 | ].
    split; [intros t Ht; exact (Htyfits2 t (Htyfits1 t Ht)) | ].
    split; [intros sm k' Hs; exact (Hkinds2 sm k' (Hkinds1 sm k' Hs)) | ].
    intros nm' Hn. exact (Hmem2 nm' (Hmem1 nm' Hn)). }
  split.
  { (* What may occur in terms: the two steps keep which simples may,
       and the definition of a variable takes none away. *)
    intros sm Hs. rewrite (Hterms2 sm), (Hterms1 sm).
    exact
      (defined_keeps_terms tenv x_m (FlambdaTypeGrammar.kind ty_m) Hwf sm
         Hs). }
  split.
  { (* The variable may occur in terms: the definition is at the normal
       name mode. *)
    unfold in_scope_in_terms.
    pose proof (Hterms2 (Var x_m)) as Hin2.
    pose proof (Hterms1 (Var x_m)) as Hin1.
    cbn [Typing_env.mem_simple] in Hin2, Hin1. rewrite Hin2, Hin1.
    apply
      (proj2
         (add_variable_definition_in_scope tenv x_m
            (FlambdaTypeGrammar.kind ty_m) x_m Hwf)).
    left. reflexivity. }
  (* THE ENVIRONMENT IS ONE, WHATEVER THE TWO PROPERTIES ARE: the start,
     by the model's rule, for every two properties that have the three
     premises. *)
  assert
    (Hevery :
       forall G G' : Typing_env.t -> static_env -> env -> Prop,
         good_valid G ->
         type_tags_hold G tenv x_m d ty_m ->
         good_kept_by_binding G G' tenv x_m (FlambdaTypeGrammar.kind ty_m) d ->
         let_starts G G' tenv x_m (FlambdaTypeGrammar.kind ty_m) d tenv2).
  { clear good good' Hgv Htags Hgk after. intros good good' Hgv Htags Hgk.
    apply
      (let_starts_extended good good' tenv x_m (FlambdaTypeGrammar.kind ty_m)
         (FlambdaTypeGrammar.kind ty_m) d tenv2 Hwf).
    - intros sm. rewrite (Hterms2 sm). exact (Hterms1 sm).
    - intros statics hp hp' rd rd' vars valuation v' Hstart Hrange Hrun Hkind.
      destruct (proj1 (starts_parts good tenv statics vars valuation) Hstart)
        as (_ & Hsat & Hagrees & Hgood).
      destruct (Hgv tenv statics valuation Hgood) as (Hvalid & Htagsenv).
      destruct (Hok1 statics valuation v' Hsat Hkind) as (Hsat1 & Htags1).
      pose proof
        (Hruns statics hp hp' rd rd' vars v'
           (starts_satisfies good tenv statics vars valuation Hstart) Hrun)
        as Hhas.
      pose proof
        (proj1
           (type_satisfied_in_valuation tenv statics vars valuation x_m v' v'
              ty_m Hfresh Hfv Hagrees)
           Hhas)
        as Hhas'.
      assert
        (Hvalue :
           value_of_name ((x_m, v') :: valuation) (Name_var x_m) = Some v').
      { unfold value_of_name. cbn. rewrite Pos.eqb_refl. reflexivity. }
      destruct
        (Hok2 statics ((x_m, v') :: valuation) v' Hvalid Hsat1
           (Htags1 Htagsenv)
           (Htags statics hp hp' rd rd' vars valuation v' Hstart Hrange Hrun)
           Hvalue
           Hhas')
        as (valuation' & Hext & Hsat2 & Htags2).
      assert (Hext' :
                extended_from
                  (variable_defined tenv x_m (FlambdaTypeGrammar.kind ty_m))
                  ((x_m, v') :: valuation) valuation').
      { intros y Hy. apply Hext. rewrite (Hnames1 (Name_var y)). exact Hy. }
      exists valuation'.
      exact
        (conj Hext'
           (conj Hsat2
              (Hgk tenv2 statics hp hp' rd rd' vars valuation valuation' v'
                 Hstart Hrange Hrun Hkind Hext' Hsat2 Htags2))). }
  (* With a list of outer places kept: the three premises hold of the
     two properties with the list kept. *)
  intros outers Hknown.
  apply Hevery.
  - exact (good_valid_at_a_list good outers Hgv).
  - exact (type_tags_at_a_list good outers tenv x_m d ty_m Htags).
  - apply
      (good_kept_at_a_list good good' outers tenv x_m
         (FlambdaTypeGrammar.kind ty_m) d Hknown Hfresh);
      [ | exact Hgk].
    intros nm' Hn. rewrite <- (Hnames1 nm'). exact (Hmem1 nm' Hn).
Qed.

(* ======================================================================== *)
(* 2. The record of the uses                                                *)
(* ======================================================================== *)

(* What a run that returns has. *)
Lemma wp_returned {A : Type} (m : M A) (Q : A -> ocaml_state -> Prop)
    (Ex : exn -> ocaml_state -> Prop) (n : nat) (s : ocaml_state) (a : A)
    (s' : ocaml_state) :
  wp m Q Ex n s -> Port_monad.run m n s = Returned a s' -> Q a s'.
Proof. unfold wp. intros H E. rewrite E in H. exact H. Qed.

(* [DA.add_variable] KEEPS THE RECORD OF THE USES, at one reading of
   expressions: it runs as its text, which leaves that part of the
   text of the accumulator. The landed [add_variable_keeps_uses]
   (SimplifyLetDownProofs.v), from the one claim of text that it
   uses. *)
Lemma add_variable_text_keeps_uses (X : expr_readings) :
  binding_text_claims X ->
  forall (dacc : DA.t) (x : BV.t) (ty : T.t),
    if_returns (DA.add_variable dacc x ty)
      (fun dacc' => cue_of X dacc' = cue_of X dacc).
Proof.
  intros HT dacc x ty.
  apply
    (via_text _ _ _ _
       (fun t : DAt.t =>
          DAt.continuation_uses_env t
          = DAt.continuation_uses_env (da_text X dacc))
       (bind_text_da_add_variable X HT dacc x ty)).
  2: { intros dacc' Huses. unfold cue_of. rewrite Huses. reflexivity. }
  unfold DAt.add_variable. m_any denv'. unfold DAt.with_denv. m_ret.
  reflexivity.
Qed.

(* THE RECORD OF THE USES OF AN ACCUMULATOR HELD reads the same at a
   later state: the text of the accumulator, and the text of its
   record of uses, which is held by the projection of the list. *)
Lemma uses_follow (starts : run_start -> Prop)
    (Xs : ocaml_state -> expr_readings) :
  reading_held (record_states starts) (fun s => da_text (Xs s)) ->
  reading_follows (record_states starts) (fun s => da_text (Xs s)) ->
  reading_follows (record_states starts) (fun s => cue_text (Xs s)) ->
  forall (s s' : ocaml_state) (dacc : DA.t),
    ok (record_states starts) s -> stays (record_states starts) s s' ->
    held (record_states starts) s dacc ->
    cue_of (Xs s') dacc = cue_of (Xs s) dacc.
Proof.
  intros HHa HFa HFc s s' dacc Hok Hst Hd. unfold cue_of.
  pose (c_dat := dcode_of DAt.t).
  pose (c_cue := dcode_of SimplifyPort.decl.Continuation_uses_env.t).
  pose proof (HFa s s' dacc Hst Hd) as E1. cbv beta in E1. rewrite E1.
  assert
    (Hcue :
       held (record_states starts) s
         (DAt.continuation_uses_env (da_text (Xs s) dacc))).
  { exact
      (held_of_ret_call list_of_record (simplify_start starts)
         (simplify_seed starts) c_dat c_cue DAt.continuation_uses_env _ s
         ltac:(in_tvalues tvalues_env_Downwards_acc) Hok
         (HHa s dacc Hok Hd)). }
  exact (HFc s s' _ Hst Hcue).
Qed.

(* ======================================================================== *)
(* 3. The theorem, and the statement that concludes less                    *)
(* ======================================================================== *)

Theorem keeps_terms_carried : add_variable_keeps_terms_carried_statement.
Proof.
  intros starts Rs Xs Dn tnm nmr Vs kind_of F HHa HHe HVs HTs HNK HD HE HFa
    HFc good good' dacc x ty tenv x_m ty_m d Hwf Hfresh Hfits Htyfits Hfv
    Hruns Hgv Htags Hgk n s Hok Hstart Hheld.
  pose proof (keeps_da_add_variable starts dacc x ty n s Hok Hheld) as Hc.
  pose proof
    (keeps_terms_walk starts Rs Xs Dn tnm nmr Vs kind_of F HHa HHe HVs HTs
       HNK HD HE good good' dacc x ty tenv x_m ty_m d Hwf Hfresh Hfits
       Htyfits Hfv Hruns Hgv Htags Hgk n s Hok Hstart Hheld)
    as Hw.
  pose proof (Lb starts) as L. held_split L.
  unfold wp, Kit_laws.ends.
  destruct (Port_monad.run (DA.add_variable dacc x ty) n s)
    as [dacc' s' | e s' | ] eqn:E; [ | exact I | exact I].
  cbv beta iota.
  destruct (wp_returned _ _ _ n s dacc' s' Hc E) as (Hok' & Hheld' & _ & Hst).
  destruct (wp_returned _ _ _ n s dacc' s' Hw E)
    as (tenv' & Hreads & Hkept & Hterms & Hscope & Hstarts).
  pose proof
    (wp_returned _ _ _ n s dacc' s'
       (add_variable_text_keeps_uses (Xs s') (HTs s') dacc x ty n s) E)
    as Hu.
  cbv beta in Hu.
  split.
  { unfold uses_kept_states. rewrite Hu.
    exact
      (uses_follow starts Xs HHa HFa HFc s s' dacc Hok Hst
         ltac:(assumption)). }
  exists tenv'. split; [exact Hreads | ]. split; [exact Hkept | ].
  split; [exact Hterms | ]. split; [exact Hscope | ].
  split; [ | exact Hstarts].
  intros s1 Hst1.
  exact
    (text_env_carried starts Rs Xs F HHa HHe HVs dacc' tenv' s' s1 Hok'
       Hheld' Hst1 Hreads).
Qed.

(* THE STATEMENT THAT CONCLUDES LESS: a corollary. *)
Theorem starts_fully_states : add_variable_starts_fully_states_statement.
Proof.
  intros starts Rs Xs Dn tnm nmr Vs kind_of F HHa HHe HVs HTs HNK HD HE HFa
    HFc good good' dacc x ty tenv x_m ty_m d Hwf Hfresh Hfits Htyfits Hfv
    Hruns Hgv Htags Hgk n s Hok Hstart Hheld.
  eapply wp_weaken;
    [ exact
        (keeps_terms_carried starts Rs Xs Dn tnm nmr Vs kind_of
           F HHa HHe HVs HTs HNK HD HE HFa HFc good good' dacc x ty tenv x_m
           ty_m d Hwf Hfresh Hfits Htyfits Hfv Hruns Hgv Htags Hgk n s Hok
           Hstart Hheld)
    | intros dacc' s' (Hu & tenv' & Hreads & Hkept & _ & Hscope & _ & Hstarts);
      split; [exact Hu | ]; exists tenv';
      exact (conj Hreads (conj Hkept (conj Hscope Hstarts)))
    | intros e s' He; exact He ].
Qed.
