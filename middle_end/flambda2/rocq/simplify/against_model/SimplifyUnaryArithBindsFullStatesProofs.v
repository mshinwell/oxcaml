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

(* THE FULL BINDING OF THE Need_meet UNIT: the proofs of
   SimplifyUnaryArithBindsFullStatesSpec.v. The
   four claims over a machine are the four in the form of the states
   ([port_need_meet_binds_claims_iff]: field by field by
   [port_if_returns_ok_iff]); the three groups give the four
   ([unary_groups_give_need_meet_binds_claims]); and THE STATEMENT OVER
   A MACHINE AND THE STATEMENT IN THE FORM OF THE STATES ARE ONE
   ([unary_arith_binds_machine_iff]), premise by premise, by the
   equivalence of each group with its instance; the start condition's
   readings of the accumulator and of the term are the same in the two
   forms by the definitions.

   THE STATEMENT ([unary_arith_binds_states]). The walk of the text,
   as in SimplifyUnaryArithBindsStatesProofs.v: [DA.typing_env] and
   the prover by the nest (the answer [Need_meet] chooses the
   branch), [to_kind] by its claim (the kind read is the kind of the
   module). At [SPR.create_unknown], ITS CLAIM with the property [Q]
   of the composite: from a state [sq] with [ok] that holds the
   inputs, IF [sq] COMES AFTER THE STATE OF THE CALL ([wp_under]: a
   premise of no state taken under [wp]), the accumulator answered
   has a typing environment of its text that reads, at the state
   after, as some [tenv'] in which the [Let] starts. [Q] is shown by
   the walk of the composite: [T.unknown] by its claim (the type
   reads, at the state of the add, as the unknown type of the kind
   read, so of the kind of the module), then THE THEOREM OF THE
   BINDING AT THE STATE OF THE ADD: [add_variable_starts_states]
   (SimplifyBindingStatesProofs.v; not [add_variable_starts_carried]
   of the same file, whose two more conclusions are not needed), with
   the start of the unit at that state (the environment by the
   premise of the later states, the bound variable by
   [later_ok_later]) and the nine of the model; the kind of the [Let]
   is the kind of the unknown type, the kind given ([kind_unknown] of
   the model). At the end of [SPR.create_unknown]: the result is of
   the term and of the accumulator answered ([port_result_is]); its
   term has the reading [d] by the premise of the later states; [d] runs as
   [d].

   This file follows no file of the compiler. *)

From Stdlib Require Import ZArith List.
From Simplify Require Import Port_monad Kit_laws.
Require Simplify.Simplify_unary_primitive.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaSemanticsSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar FlambdaTypingEnv.
From OxCamlFlambda2Types Require FlambdaTypeCreatorsProofs.
From SimplifyAgainstModel Require Import SimplifyMachineSpec
  SimplifyCodesSpec SimplifyCodesDecl SimplifyStatesSpec SimplifyStatesProofs
  SimplifyReachedSpec SimplifyReachedProofs SimplifyDeclCallsSpec
  SimplifyTextCallsSpec SimplifyListTactics SimplifyStateLawsSpec
  SimplifyHeldLawsSpec SimplifyHeldLawsProofs
  SimplifyStateLawsMachineProofs SimplifyValueTextsStatesProofs
  SimplifyNameKindStatesProofs SimplifyDefinitionsStatesProofs
  SimplifyEquationClaimsPortProofs SimplifyBindingStatesProofs
  SimplifyUnaryGroupsStatesProofs SimplifyUnaryArithBindsStatesProofs
  SimplifyUnaryArithBindsFullMachineSpec SimplifyUnaryArithBindsFullStatesSpec.

(* ======================================================================== *)
(* 1. The four claims                                                       *)
(* ======================================================================== *)

Theorem port_need_meet_binds_claims_iff : port_need_meet_binds_claims_iff_statement.
Proof.
  intros St Rs. unfold port_need_meet_binds_claims.
  pose (c0 := dcode_of K.Standard_int_or_float.t).
  pose (c1 := dcode_of K.t).
  pose (c2 := dcode_of (DA.t * Bound_var.t * K.t * Named.t)).
  split.
  - intros [H0 H1 H2 H3]. constructor.
    + intros k.
      exact
        (proj2
           (port_if_returns_ok_iff St c0 _ k _ _ _
              (fun _ _ _ => iff_refl _))
           (H0 k)).
    + intros k.
      exact
        (proj2
           (port_if_returns_ok_iff St c1 _ k _ _ _
              (fun _ _ _ => iff_refl _))
           (H1 k)).
    + intros dacc x k term Q HQ.
      exact
        (proj2
           (port_if_returns_ok_iff St c2 _ (dacc, x, k, term) _ _ _
              (fun _ _ _ => iff_refl _))
           (H2 dacc x k term Q
              (proj1
                 (port_if_returns_ok_iff St c2 _ (dacc, x, k, term) _ _ _
                    (fun _ _ _ => iff_refl _))
                 HQ))).
    + intros dacc x k term.
      exact
        (proj2
           (port_if_returns_ok_iff St c2 _ (dacc, x, k, term) _ _ _
              (fun _ _ _ => iff_refl _))
           (H3 dacc x k term)).
  - intros [H0 H1 H2 H3]. constructor.
    + intros k.
      exact
        (proj1
           (port_if_returns_ok_iff St c0 _ k _ _ _
              (fun _ _ _ => iff_refl _))
           (H0 k)).
    + intros k.
      exact
        (proj1
           (port_if_returns_ok_iff St c1 _ k _ _ _
              (fun _ _ _ => iff_refl _))
           (H1 k)).
    + intros dacc x k term Q HQ.
      exact
        (proj1
           (port_if_returns_ok_iff St c2 _ (dacc, x, k, term) _ _ _
              (fun _ _ _ => iff_refl _))
           (H2 dacc x k term Q
              (proj2
                 (port_if_returns_ok_iff St c2 _ (dacc, x, k, term) _ _ _
                    (fun _ _ _ => iff_refl _))
                 HQ))).
    + intros dacc x k term.
      exact
        (proj1
           (port_if_returns_ok_iff St c2 _ (dacc, x, k, term) _ _ _
              (fun _ _ _ => iff_refl _))
           (H3 dacc x k term)).
Qed.

Theorem unary_groups_give_need_meet_binds_claims : unary_groups_give_need_meet_binds_claims_statement.
Proof.
  intros St Rs HK HB HF. constructor.
  - exact (to_kind_ok _ _ HK).
  - exact (type_unknown_ok _ _ HB).
  - exact (create_unknown_adds_ok _ _ HB).
  - exact (flag_of_create_unknown_ok _ HF).
Qed.

(* ======================================================================== *)
(* 2. The statement with the whole premise over a machine                   *)
(* ======================================================================== *)

Theorem unary_arith_binds_machine_iff : unary_arith_binds_machine_iff_statement.
Proof.
  split.
  - intros H starts Rs Xs Dn tnm nmr Vs kind_of HL HHa HHe HVs HTs HNK HD HE
      HNB cn cs is_empty map swap not_ kind prover these op dacc term arg
      arg_ty x good good' tenv x_m d HPK Hm n s Hok
      (Henv & Hterm & Hx & Hnm) Hheld.
    apply
      (H starts Rs Xs Dn tnm nmr Vs kind_of cn cs is_empty map swap not_ kind
         prover these op dacc term arg arg_ty x good good' tenv x_m d n s).
    unfold port_need_meet_binds_premise, gneed_meet_binds_premise.
    split; [exact (proj1 (type_env_follow_iff _ Rs) HL) | ].
    split; [exact HHa | ].
    split; [exact HHe | ].
    split; [exact (proj2 (port_value_text_claims_iff Xs) HVs) | ].
    split; [exact (proj2 (port_binding_text_claims_iff Xs) HTs) | ].
    split.
    { exact
        (proj2 (port_name_kind_claims_iff _ Rs Dn tnm nmr Vs kind_of) HNK). }
    split; [exact (proj2 (port_definition_joined_iff _ Rs Vs kind_of) HD) | ].
    split; [exact (proj2 (port_equation_claims_iff _ Rs Dn tnm nmr) HE) | ].
    split; [exact (proj2 (port_need_meet_binds_claims_iff _ Rs) HNB) | ].
    split; [exact (proj2 (port_prover_keeps_iff _ cs prover) HPK) | ].
    split; [exact Hm | ].
    split; [exact Hok | ].
    split; [exact Hheld | ].
    split; [exact Henv | ].
    split; [exact Hterm | ].
    split.
    { exact (proj2 (var_reads_after_iff _ Vs s x x_m) Hx). }
    exact
      (proj2 (port_need_meet_answered_iff _ _ prover dacc arg_ty s) Hnm).
  - intros H starts Rs Xs Dn tnm nmr Vs kind_of cn cs is_empty map swap not_
      kind prover these op dacc term arg arg_ty x good good' tenv x_m d n s
      Hprem.
    unfold port_need_meet_binds_premise, gneed_meet_binds_premise in Hprem.
    destruct Hprem
      as (HL & HHa & HHe & HVs & HTs & HNK & HD & HE & HNB & HPK & Hm & Hok
          & Hheld & Henv & Hterm & Hx & Hnm).
    exact
      (H starts Rs Xs Dn tnm nmr Vs kind_of
         (proj2 (type_env_follow_iff _ Rs) HL) HHa HHe
         (proj1 (port_value_text_claims_iff Xs) HVs)
         (proj1 (port_binding_text_claims_iff Xs) HTs)
         (proj1 (port_name_kind_claims_iff _ Rs Dn tnm nmr Vs kind_of) HNK)
         (proj1 (port_definition_joined_iff _ Rs Vs kind_of) HD)
         (proj1 (port_equation_claims_iff _ Rs Dn tnm nmr) HE)
         (proj1 (port_need_meet_binds_claims_iff _ Rs) HNB) cn cs is_empty
         map swap not_ kind prover these op dacc term arg arg_ty x good good'
         tenv x_m d (proj1 (port_prover_keeps_iff _ cs prover) HPK) Hm n s
         Hok
         (conj Henv
            (conj Hterm
               (conj
                  (proj1 (var_reads_after_iff _ Vs s x x_m) Hx)
                  (proj1 (port_need_meet_answered_iff _ _ prover dacc arg_ty s)
                     Hnm))))
         Hheld).
Qed.

(* ======================================================================== *)
(* 3. The statement                                                         *)
(* ======================================================================== *)

(* A premise of no state may be taken under [wp]: where it holds, the
   run ends as [wp] says; where the run returns, the premise is then
   asked. *)
Lemma wp_under {A : Type} (H : Prop) (m : M A)
    (Q : A -> ocaml_state -> Prop) (n : nat) (s : ocaml_state) :
  (H -> wp m Q any_exn n s) -> wp m (fun a s' => H -> Q a s') any_exn n s.
Proof.
  intros Hw. unfold wp, ends in *.
  destruct (Port_monad.run m n s); [ | exact I | exact I ].
  intros Hh. exact (Hw Hh).
Qed.

(* Two claims of one call give their conjunction. *)
Lemma if_returns_ok_and (St : states) {X A : Type} {CX : dcoded X} (x : X)
    (m : M A) (Q1 Q2 : ocaml_state -> A -> ocaml_state -> Prop) :
  if_returns_ok St x m Q1 -> if_returns_ok St x m Q2 ->
  if_returns_ok St x m (fun s a s' => Q1 s a s' /\ Q2 s a s').
Proof.
  intros H1 H2 n s Hok Hh.
  specialize (H1 n s Hok Hh). specialize (H2 n s Hok Hh).
  unfold wp, ends in *.
  destruct (Port_monad.run m n s); [exact (conj H1 H2) | exact I | exact I].
Qed.

Lemma keeps_unknown (starts : run_start -> Prop) (k : K.t) :
  call_keeps (record_states starts) k (T.unknown k).
Proof.
  keeps_by (mk_call _ _ (fun p => T.unknown p)) k
    using (in_list calls_Flambda2_types).
Qed.

Theorem unary_arith_binds_states : unary_arith_binds_states_statement.
Proof.
  intros starts Rs Xs Dn tnm nmr Vs kind_of HL HHa HHe HVs HTs HNK HD HE
    HNB cn cs is_empty map swap not_ kind prover these op dacc term arg
    arg_ty x good good' tenv x_m d HPK Hm n s0 Hok0 Hstart Hheld.
  destruct Hstart as (Henv & Hterm & Hx & Hnest).
  pose proof Hm as Hm'.
  destruct Hm'
    as (Hwf & Hfresh & Hfits & Htyfits & Hfv & Hruns & Hgv & Htags & Hgk).
  pose proof (Lr starts) as L.
  held_split L.
  unfold need_meet_answered_calls in Hnest.
  unfold U.Unary_int_arith.simplify.
  walk L (keeps_da_typing_env starts dacc) with Hnest as te s1 Hte.
  walk L (HPK te arg_ty) with Hte as answer s2 Ha.
  subst answer. cbv beta iota.
  walk L (keeps_to_kind starts kind) with (nb_to_kind _ _ HNB kind)
    as rk s3 Hrk.
  (* THE COMPOSITE: from every state after [s0] that holds the inputs,
     [T.unknown] and then the binding theorem at the state of the add. *)
  pose (K_m := kind_of_int_or_float kind).
  pose (Q := fun (sq : ocaml_state) (dacc' : DA.t) (s' : ocaml_state) =>
               stays (record_states starts) s0 sq ->
               exists tenv' : Typing_env.t,
                 env_reads (Rs s') (accumulator_typing_env (Xs s') dacc')
                   tenv'
                 /\ let_starts good good' tenv x_m K_m d tenv').
  assert (HQ :
            if_returns_ok (record_states starts) (dacc, x, rk, term)
              (port_unknown_then_add dacc x rk) Q).
  { intros nq sq Hokq Hhq. unfold Q. apply wp_under. intros Hstq.
    held_split L.
    unfold port_unknown_then_add.
    walk L (keeps_unknown starts rk) with (nb_type_unknown _ _ HNB rk)
      as ty s5 Hty.
    rewrite Hrk in Hty.
    assert (Hb :
              wp (DA.add_variable dacc x ty)
                (fun dacc' s' =>
                   exists tenv' : Typing_env.t,
                     env_reads (Rs s') (accumulator_typing_env (Xs s') dacc')
                       tenv'
                     /\ let_starts good good' tenv x_m
                          (FlambdaTypeGrammar.kind
                             (FlambdaTypeGrammar.unknown K_m)) d tenv')
                any_exn nq s5).
    { apply (add_variable_starts_states starts Rs Xs Dn tnm nmr Vs kind_of
               HL HHa HHe HVs HTs HNK HD HE good good' dacc x ty tenv x_m
               (FlambdaTypeGrammar.unknown K_m) d Hwf Hfresh Hfits Htyfits Hfv
               Hruns Hgv Htags Hgk nq s5).
      - assumption.
      - split; [apply Henv; [assumption | stays_chain L | held_solve L] | ].
        split; [exact Hty | ].
        split.
        + exact (later_ok_later _ s0 s5 (dcode_of Bound_var.t) _ x _ _ L
                   ltac:(stays_chain L) (proj1 Hx)).
        + exact (later_ok_later _ s0 s5 (dcode_of Bound_var.t) _ x _ _ L
                   ltac:(stays_chain L) (proj2 Hx)).
      - held_solve L. }
    apply (wp_weaken _ _ _ _ _ _ _ Hb); [ | intros; exact I ].
    intros dacc' s' (tenv' & Hr' & Hls).
    rewrite (FlambdaTypeCreatorsProofs.kind_unknown K_m) in Hls.
    exists tenv'. exact (conj Hr' Hls). }
  eapply (wp_end _ _ _ _ _ _ _ (keeps_create_unknown starts dacc x rk term));
    [ walk_side L | walk_side L
    | apply (if_returns_ok_and _ _ _ _ _
               (nb_create_unknown_adds _ _ HNB dacc x rk term Q HQ)
               (nb_flag _ _ HNB dacc x rk term));
      walk_side L | ].
  intros r s4 Hc Hok4 Hh4 Hg4 Hst4. cbv beta in Hc.
  destruct Hc as ((dacc' & Hr & HQ4) & Hflag).
  destruct (HQ4 ltac:(stays_chain L)) as (tenv' & Hr' & Hls).
  assert (Hterm4 : term_reads_as (Rs s4) term d)
    by (apply Hterm; [assumption | stays_chain L | held_solve L]).
  unfold port_result_is in Hr. unfold result_flag_is in Hflag.
  unfold result_binds_states, SimplifyResultBindsSpec.does_not_reify.
  destruct r as [simplified | rw]; [ | destruct Hr].
  destruct Hr as (Hdacc & Hsn).
  destruct (SPR.simplified_named simplified) as [sn | ]; [ | destruct Hsn].
  split; [ | exact Hflag].
  exists d, tenv'.
  split; [exact (Hterm4 _ Hsn) | ].
  split; [intros statics hp hp' rd rd' vars v _ Hrun; exact Hrun | ].
  rewrite Hdacc. exact (conj Hr' Hls).
Qed.

(* ======================================================================== *)
(* 4. The seven instances                                                   *)
(* ======================================================================== *)

(* THE STATEMENT OF ONE MODULE FROM THE STATEMENT OF THE FUNCTION: the
   premise on the prover by its place in the list, and the kind of the
   module held as a declared constant. *)
Lemma instance_states_of (cn cs : dcode) (is_empty : dEl cs -> M bool)
    (map : (dEl cn -> M (dEl cn)) -> dEl cs -> M (dEl cs))
    (swap not_ : dEl cn -> M (dEl cn)) (kind : K.Standard_int_or_float.t)
    (prover : T.Typing_env.t -> T.t -> M (T.meet_shortcut (dEl cs)))
    (these : dEl cs -> M T.t) :
  list_of_record
    (mk_call _ _ (fun p : T.Typing_env.t * T.t => prover (F p) (S p))) ->
  (forall (starts : run_start -> Prop) (s : ocaml_state),
     ok (record_states starts) s -> held (record_states starts) s kind) ->
  need_meet_binds_instance_states cs kind prover
    (U.Unary_int_arith.simplify is_empty map swap not_ kind prover these).
Proof.
  intros Hl Hk starts Rs Xs Dn tnm nmr Vs kind_of HL HHa HHe HVs HTs HNK HD
    HE HNB op dacc term arg arg_ty x good good' tenv x_m d Hm n s Hok Hstart
    Hheld.
  exact
    (unary_arith_binds_states starts Rs Xs Dn tnm nmr Vs kind_of HL HHa HHe
       HVs HTs HNK HD HE HNB cn cs is_empty map swap not_ kind prover these op
       dacc term arg arg_ty x good good' tenv x_m d
       (prover_keeps_of_list starts cs prover Hl) Hm n s Hok Hstart
       (conj Hheld (Hk starts s Hok))).
Qed.

(* THE TWO FORMS OF ONE MODULE ARE ONE: prover in the list, kind held. *)
Lemma instance_iff (cs : dcode) (kind : K.Standard_int_or_float.t)
    (prover : T.Typing_env.t -> T.t -> M (T.meet_shortcut (dEl cs)))
    (simplify :
       P.unary_int_arith_op -> DA.t -> Named.t -> Simple.t -> T.t ->
       Bound_var.t -> M SPR.t) :
  list_of_record
    (mk_call _ _ (fun p : T.Typing_env.t * T.t => prover (F p) (S p))) ->
  (forall (starts : run_start -> Prop) (s : ocaml_state),
     ok (record_states starts) s -> held (record_states starts) s kind) ->
  need_meet_binds_instance_machine cs kind prover simplify
  <-> need_meet_binds_instance_states cs kind prover simplify.
Proof.
  intros Hl Hk. split.
  - intros H starts Rs Xs Dn tnm nmr Vs kind_of HL HHa HHe HVs HTs HNK HD HE
      HNB op dacc term arg arg_ty x good good' tenv x_m d Hm n s Hok
      (Henv & Hterm & Hx & Hnm) Hheld.
    apply
      (H starts Rs Xs Dn tnm nmr Vs kind_of op dacc term arg arg_ty x good
         good' tenv x_m d n s).
    unfold port_need_meet_binds_premise, gneed_meet_binds_premise.
    split; [exact (proj1 (type_env_follow_iff _ Rs) HL) | ].
    split; [exact HHa | ].
    split; [exact HHe | ].
    split; [exact (proj2 (port_value_text_claims_iff Xs) HVs) | ].
    split; [exact (proj2 (port_binding_text_claims_iff Xs) HTs) | ].
    split.
    { exact
        (proj2 (port_name_kind_claims_iff _ Rs Dn tnm nmr Vs kind_of) HNK). }
    split; [exact (proj2 (port_definition_joined_iff _ Rs Vs kind_of) HD) | ].
    split; [exact (proj2 (port_equation_claims_iff _ Rs Dn tnm nmr) HE) | ].
    split; [exact (proj2 (port_need_meet_binds_claims_iff _ Rs) HNB) | ].
    split.
    { exact (proj2 (port_prover_keeps_iff _ cs prover)
               (prover_keeps_of_list starts cs prover Hl)). }
    split; [exact Hm | ].
    split; [exact Hok | ].
    split; [exact (conj Hheld (Hk starts s Hok)) | ].
    split; [exact Henv | ].
    split; [exact Hterm | ].
    split.
    { exact (proj2 (var_reads_after_iff _ Vs s x x_m) Hx). }
    exact
      (proj2 (port_need_meet_answered_iff _ _ prover dacc arg_ty s) Hnm).
  - intros H starts Rs Xs Dn tnm nmr Vs kind_of op dacc term arg arg_ty x
      good good' tenv x_m d n s Hprem.
    unfold port_need_meet_binds_premise, gneed_meet_binds_premise in Hprem.
    destruct Hprem
      as (HL & HHa & HHe & HVs & HTs & HNK & HD & HE & HNB & _ & Hm & Hok
          & Hheld & Henv & Hterm & Hx & Hnm).
    exact
      (H starts Rs Xs Dn tnm nmr Vs kind_of
         (proj2 (type_env_follow_iff _ Rs) HL) HHa HHe
         (proj1 (port_value_text_claims_iff Xs) HVs)
         (proj1 (port_binding_text_claims_iff Xs) HTs)
         (proj1 (port_name_kind_claims_iff _ Rs Dn tnm nmr Vs kind_of) HNK)
         (proj1 (port_definition_joined_iff _ Rs Vs kind_of) HD)
         (proj1 (port_equation_claims_iff _ Rs Dn tnm nmr) HE)
         (proj1 (port_need_meet_binds_claims_iff _ Rs) HNB) op dacc term arg
         arg_ty x good good' tenv x_m d Hm n s Hok
         (conj Henv
            (conj Hterm
               (conj
                  (proj1 (var_reads_after_iff _ Vs s x x_m) Hx)
                  (proj1 (port_need_meet_answered_iff _ _ prover dacc arg_ty s)
                     Hnm))))
         (proj1 Hheld)).
Qed.

(* The kind of a module is held at every state with [ok]. *)
Ltac kind_held k :=
  intros starts s Hok;
  exact
    (held_of_constant list_of_record (simplify_start starts)
       (simplify_seed starts) (dcode_of K.Standard_int_or_float.t) k s
       ltac:(in_values values_Number_adjuncts) Hok).

(* THE TAGGED IMMEDIATES, at the declared kind (in the tree:
   int_arith_tagged_binds_statement). *)
Theorem int_arith_tagged_binds_states : int_arith_tagged_binds_states_statement.
Proof.
  exact
    (instance_states_of (dcode_of NAI.For_tagged_immediates.Num.t)
       (dcode_of NAI.For_tagged_immediates.Num.Set_.t)
       NAI.For_tagged_immediates.Num.Set_.is_empty
       NAI.For_tagged_immediates.Num.Set_.map
       NAI.For_tagged_immediates.Num.swap_byte_endianness
       NAI.For_tagged_immediates.Num.not_
       NAI.For_tagged_immediates.standard_int_or_float_kind
       NAI.For_tagged_immediates.unboxed_prover
       NAI.For_tagged_immediates.these_unboxed
       ltac:(in_list calls_Number_adjuncts)
       ltac:(kind_held NAI.For_tagged_immediates.standard_int_or_float_kind)).
Qed.

Theorem int_arith_tagged_binds_iff : int_arith_tagged_binds_iff_statement.
Proof.
  exact
    (instance_iff (dcode_of NAI.For_tagged_immediates.Num.Set_.t)
       NAI.For_tagged_immediates.standard_int_or_float_kind
       NAI.For_tagged_immediates.unboxed_prover
       U.Unary_int_arith_tagged_immediate.simplify
       ltac:(in_list calls_Number_adjuncts)
       ltac:(kind_held NAI.For_tagged_immediates.standard_int_or_float_kind)).
Qed.

(* At the declared kind; in the tree: int_arith_naked_imm_binds_statement. *)
Theorem int_arith_naked_imm_binds_states : int_arith_naked_imm_binds_states_statement.
Proof.
  exact
    (instance_states_of (dcode_of NAI.For_naked_immediates.Num.t)
       (dcode_of NAI.For_naked_immediates.Num.Set_.t)
       NAI.For_naked_immediates.Num.Set_.is_empty
       NAI.For_naked_immediates.Num.Set_.map
       NAI.For_naked_immediates.Num.swap_byte_endianness
       NAI.For_naked_immediates.Num.not_
       NAI.For_naked_immediates.standard_int_or_float_kind
       NAI.For_naked_immediates.unboxed_prover
       NAI.For_naked_immediates.these_unboxed
       ltac:(in_list calls_Number_adjuncts)
       ltac:(kind_held NAI.For_naked_immediates.standard_int_or_float_kind)).
Qed.

Theorem int_arith_naked_imm_binds_iff : int_arith_naked_imm_binds_iff_statement.
Proof.
  exact
    (instance_iff (dcode_of NAI.For_naked_immediates.Num.Set_.t)
       NAI.For_naked_immediates.standard_int_or_float_kind
       NAI.For_naked_immediates.unboxed_prover
       U.Unary_int_arith_naked_immediate.simplify
       ltac:(in_list calls_Number_adjuncts)
       ltac:(kind_held NAI.For_naked_immediates.standard_int_or_float_kind)).
Qed.

(* At the declared kind; in the tree: int_arith_int8_binds_statement. *)
Theorem int_arith_int8_binds_states : int_arith_int8_binds_states_statement.
Proof.
  exact
    (instance_states_of (dcode_of NAI.For_int8s.Num.t)
       (dcode_of NAI.For_int8s.Num.Set_.t) NAI.For_int8s.Num.Set_.is_empty
       NAI.For_int8s.Num.Set_.map NAI.For_int8s.Num.swap_byte_endianness
       NAI.For_int8s.Num.not_ NAI.For_int8s.standard_int_or_float_kind
       NAI.For_int8s.unboxed_prover NAI.For_int8s.these_unboxed
       ltac:(in_list calls_Number_adjuncts)
       ltac:(kind_held NAI.For_int8s.standard_int_or_float_kind)).
Qed.

Theorem int_arith_int8_binds_iff : int_arith_int8_binds_iff_statement.
Proof.
  exact
    (instance_iff (dcode_of NAI.For_int8s.Num.Set_.t)
       NAI.For_int8s.standard_int_or_float_kind NAI.For_int8s.unboxed_prover
       U.Unary_int_arith_naked_int8.simplify
       ltac:(in_list calls_Number_adjuncts)
       ltac:(kind_held NAI.For_int8s.standard_int_or_float_kind)).
Qed.

(* At the declared kind; in the tree: int_arith_int16_binds_statement. *)
Theorem int_arith_int16_binds_states : int_arith_int16_binds_states_statement.
Proof.
  exact
    (instance_states_of (dcode_of NAI.For_int16s.Num.t)
       (dcode_of NAI.For_int16s.Num.Set_.t) NAI.For_int16s.Num.Set_.is_empty
       NAI.For_int16s.Num.Set_.map NAI.For_int16s.Num.swap_byte_endianness
       NAI.For_int16s.Num.not_ NAI.For_int16s.standard_int_or_float_kind
       NAI.For_int16s.unboxed_prover NAI.For_int16s.these_unboxed
       ltac:(in_list calls_Number_adjuncts)
       ltac:(kind_held NAI.For_int16s.standard_int_or_float_kind)).
Qed.

Theorem int_arith_int16_binds_iff : int_arith_int16_binds_iff_statement.
Proof.
  exact
    (instance_iff (dcode_of NAI.For_int16s.Num.Set_.t)
       NAI.For_int16s.standard_int_or_float_kind NAI.For_int16s.unboxed_prover
       U.Unary_int_arith_naked_int16.simplify
       ltac:(in_list calls_Number_adjuncts)
       ltac:(kind_held NAI.For_int16s.standard_int_or_float_kind)).
Qed.

(* At the declared kind; in the tree: int_arith_int32_binds_statement. *)
Theorem int_arith_int32_binds_states : int_arith_int32_binds_states_statement.
Proof.
  exact
    (instance_states_of (dcode_of NAI.For_int32s.Num.t)
       (dcode_of NAI.For_int32s.Num.Set_.t) NAI.For_int32s.Num.Set_.is_empty
       NAI.For_int32s.Num.Set_.map NAI.For_int32s.Num.swap_byte_endianness
       NAI.For_int32s.Num.not_ NAI.For_int32s.standard_int_or_float_kind
       NAI.For_int32s.unboxed_prover NAI.For_int32s.these_unboxed
       ltac:(in_list calls_Number_adjuncts)
       ltac:(kind_held NAI.For_int32s.standard_int_or_float_kind)).
Qed.

Theorem int_arith_int32_binds_iff : int_arith_int32_binds_iff_statement.
Proof.
  exact
    (instance_iff (dcode_of NAI.For_int32s.Num.Set_.t)
       NAI.For_int32s.standard_int_or_float_kind NAI.For_int32s.unboxed_prover
       U.Unary_int_arith_naked_int32.simplify
       ltac:(in_list calls_Number_adjuncts)
       ltac:(kind_held NAI.For_int32s.standard_int_or_float_kind)).
Qed.

(* At the declared kind; in the tree: int_arith_int64_binds_statement. *)
Theorem int_arith_int64_binds_states : int_arith_int64_binds_states_statement.
Proof.
  exact
    (instance_states_of (dcode_of NAI.For_int64s.Num.t)
       (dcode_of NAI.For_int64s.Num.Set_.t) NAI.For_int64s.Num.Set_.is_empty
       NAI.For_int64s.Num.Set_.map NAI.For_int64s.Num.swap_byte_endianness
       NAI.For_int64s.Num.not_ NAI.For_int64s.standard_int_or_float_kind
       NAI.For_int64s.unboxed_prover NAI.For_int64s.these_unboxed
       ltac:(in_list calls_Number_adjuncts)
       ltac:(kind_held NAI.For_int64s.standard_int_or_float_kind)).
Qed.

Theorem int_arith_int64_binds_iff : int_arith_int64_binds_iff_statement.
Proof.
  exact
    (instance_iff (dcode_of NAI.For_int64s.Num.Set_.t)
       NAI.For_int64s.standard_int_or_float_kind NAI.For_int64s.unboxed_prover
       U.Unary_int_arith_naked_int64.simplify
       ltac:(in_list calls_Number_adjuncts)
       ltac:(kind_held NAI.For_int64s.standard_int_or_float_kind)).
Qed.

(* At the declared kind; in the tree: int_arith_nativeint_binds_statement. *)
Theorem int_arith_nativeint_binds_states : int_arith_nativeint_binds_states_statement.
Proof.
  exact
    (instance_states_of (dcode_of NAI.For_nativeints.Num.t)
       (dcode_of NAI.For_nativeints.Num.Set_.t)
       NAI.For_nativeints.Num.Set_.is_empty NAI.For_nativeints.Num.Set_.map
       NAI.For_nativeints.Num.swap_byte_endianness NAI.For_nativeints.Num.not_
       NAI.For_nativeints.standard_int_or_float_kind
       NAI.For_nativeints.unboxed_prover NAI.For_nativeints.these_unboxed
       ltac:(in_list calls_Number_adjuncts)
       ltac:(kind_held NAI.For_nativeints.standard_int_or_float_kind)).
Qed.

Theorem int_arith_nativeint_binds_iff : int_arith_nativeint_binds_iff_statement.
Proof.
  exact
    (instance_iff (dcode_of NAI.For_nativeints.Num.Set_.t)
       NAI.For_nativeints.standard_int_or_float_kind
       NAI.For_nativeints.unboxed_prover
       U.Unary_int_arith_naked_nativeint.simplify
       ltac:(in_list calls_Number_adjuncts)
       ltac:(kind_held NAI.For_nativeints.standard_int_or_float_kind)).
Qed.
