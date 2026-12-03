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

(* THE OPAQUE IDENTITY
   ([simplify_opaque_identity] of Simplify, Simplify_unary_primitive.v
   1193 to 1196): THE PROOFS OF ITS TWO STATEMENTS IN THE FORM OF THE
   STATES (SimplifyOpaqueIdentityStatesSpec.v), of the corollary with
   the landed [result_binds], and of the two statements over a
   machine. FIVE THEOREMS, each of the statement of its name:
   - [opaque_identity_correct_states] (row 131; the numbers are those of
     a list of statements about Simplify which this tree has not; a
     number with no name beside it names nothing in this tree);
   - [opaque_identity_binds_states] (row 91);
   - [opaque_identity_binds_landed] (the corollary);
   - [opaque_identity_binds_machine], [opaque_identity_correct_machine].

   THE LANDED STATEMENTS of the numbers of this file that this file does
   not name: 91 [opaque_identity_binds_statement]
   (SimplifyUnaryBindsSpec.v); 131 [opaque_identity_correct_statement]
   (SimplifyUnaryKindsSpec.v).

   THE RIGHT DECISION ([opaque_identity_correct_states]). The text is
   the one call of the declared [SPR.create_unknown]. Its claim
   ([or_unknown]) is taken AT THE STATE OF THE CALL, which holds the
   accumulator, the variable and the term; the three parts of the
   start are its three premises, read at that state. So, ON A RETURN,
   the result is of the term given and of an accumulator that has
   for the variable, at the state after, a type that reads as the
   unknown type of the kind. The term is a primitive: NO READING OF
   THE TERM OR OF THE ARGUMENT IS USED. The landed [result_reads] of the
   result, written out, is the decision [Stays_with_type] of that
   type; it is right of the model's opaque identity by the landed
   [unknown_kind_correct] (SimplifyUnaryKindsProofs.v 103: the value of
   a primitive, in a state that satisfies the environment strictly,
   has the unknown type of its result kind). NO PREMISE THAT IS A LAW
   IS TAKEN, AND NO KEEPING OF A CALL IS USED: the inputs that the
   state holds are taken apart by the kit's [held_pair_at].

   THE [Let] ([opaque_identity_binds_states]). It is the walk of the
   proof of rows 92 to 99 ([unary_arith_binds_states],
   SimplifyUnaryArithBindsFullStatesProofs.v 264 to 348) from its
   composite on, with the kind given in the place of the kind that
   [to_kind] answered:
   - the five premises of the model give the nine of the theorem of
     the binding at the unknown type ([opaque_model_premises_give_nine],
     the first part of this file);
   - THE PROPERTY [Q] OF THE COMPOSITE, of a state [sq] of its call, of
     the accumulator answered and of the state after: IF [sq] COMES
     AFTER THE STATE OF THE CALL OF THE TEXT, the typing environment of
     the text of the accumulator answered reads, at the state after,
     as some [tenv'] in which the [Let] starts. It is shown of the
     composite from every state with [ok] that holds the inputs
     ([HQ]): [T.unknown] by its claim ([ob_type_unknown]: the type
     reads, at the state of the add, as the unknown type of the
     kind), then THE THEOREM OF THE BINDING AT THE STATE OF THE ADD
     ([add_variable_starts_states], SimplifyBindingStatesProofs.v), with
     the start of the unit at that state (the environment by the first
     part of the start, the bound variable by [later_ok_later]);
   - AT [SPR.create_unknown]: its two claims together
     ([ob_create_unknown_adds] with [Q], and [ob_flag]), at the state
     of the call of the text, which comes after itself;
   - at the end: the result is of the term and of the accumulator
     answered ([port_result_is]); its term reads as [d] at the state
     after by the second part of the start; [d] runs as [d]; the flag
     is false.
   WHAT THE PROOF USES OF THE LAWS: the two laws of [stays] at the
   states of record ([Lr] of SimplifyUnaryArithBindsStatesProofs.v, a
   lemma, not a premise) and the kit's [held_pair_at]; the two laws that
   follow and the two that a text held is held are passed to the theorem
   of the binding and are used nowhere else. THIS DESCRIBES THE USES IN
   THIS PROOF; it does not show that a part is necessary.
   THE COROLLARY ([opaque_identity_binds_landed]): the theorem of the
   [Let], then [result_binds_states_gives_landed] at the readings of
   the state after, with the two claims of text of a value there.
   THE TWO OVER A MACHINE: each by its statement in the form of the
   states and the equivalence of the two
   ([opaque_identity_binds_machine_iff],
   [opaque_identity_correct_machine_iff]). They are of the machine of
   the text, not of every machine.

   THREE LEMMAS ARE COPIES (section 1): [wp_under],
   [if_returns_ok_and] and [keeps_unknown], each the bytes of the
   lines of SimplifyUnaryArithBindsFullStatesProofs.v
   that its comment names. This file does not require that file: its
   compile is long.

   NO ADDITIONAL ASSUMPTION IS MADE IN THIS FILE BEYOND THE STATED
   PREMISES AND THE IMPORTED FRAMEWORK.

   This file follows no file of the compiler. *)

(* THE FIRST PART OF THIS FILE, FROM HERE TO THE LINE OF EQUALS SIGNS
   AFTER THE PROOF OF [opaque_identity_correct_machine_iff], WAS WRITTEN
   AS A FILE OF ITS OWN: it has its head comment, the files that it
   requires, and its text. Where its head comment says "this file", it
   speaks of this part. *)

(* THE OPAQUE IDENTITY
   ([simplify_opaque_identity] of Simplify): THE PROOFS OF THE BRIDGES
   of SimplifyOpaqueIdentityStatesSpec.v, section 6. THE TWO
   STATEMENTS OF THE UNIT ARE NOT PROVED HERE, nor their forms over a
   machine, nor the corollary with the landed [result_binds]: they
   are proved in SimplifyOpaqueIdentityStatesProofs.v. No theorem of
   this file says what the function returns.

   THE SEVENTEEN THEOREMS, each of the statement of its name:
   - [port_opaque_binds_claims_iff], [port_opaque_correct_claims_iff]:
     field by field, by the kit's [port_if_returns_ok_iff];
   - [need_meet_binds_claims_give_opaque_binds_claims],
     [unary_groups_give_opaque_binds_claims],
     [unary_arith_claims_give_opaque_correct_claims]: by the projection
     of each field; [unary_makers_give_opaque_correct_claims]: by the
     field [unknown_ok], with the accumulator read through its text
     ([text_env_gives_accumulator], SimplifyValueTextsStatesProofs.v);
   - [landed_give_opaque_correct_claims]: by the landed field
     [make_unknown], whose three premises of the inputs are here
     premises inside what is said of the result; the landed
     [is_the_term] and the equality of the accumulator are
     [port_result_is];
   - [opaque_identity_kind]: by computation;
   - [opaque_model_premises_give_nine]: the four more by the landed
     lemmas [unknown_fits], [free_variables_unknown] and
     [unknown_tags_hold] (SimplifyUnaryBindsProofs.v) and
     [unknown_kind_correct] (SimplifyUnaryKindsProofs.v), and the
     model's [kind_unknown]; [nine_give_opaque_model_premises]: by
     [kind_unknown];
   - [kinds_term_reads_gives_term_reads_as],
     [kinds_term_reads_gives_named_is_prim] (the landed
     [kinds_term_is_prim]),
     [kinds_inputs_read_give_binds_start_readings],
     [kinds_premises_give_correct_start]: by cases on the term, and
     [accumulator_gives_text_env] (SimplifyValueTextsStatesProofs.v);
   - [result_binds_states_gives_landed]: by cases on the result, and
     [text_env_gives_accumulator];
   - [opaque_identity_binds_machine_iff],
     [opaque_identity_correct_machine_iff]: premise by premise, by the
     equivalence of each group with its instance; the readings of
     the accumulator and of the term in the starts are the same in
     the two forms by the definitions.

   NO ADDITIONAL ASSUMPTION IS MADE IN THIS FILE BEYOND THE STATED
   PREMISES AND THE IMPORTED FRAMEWORK.

   This file follows no file of the compiler. *)

From Stdlib Require Import ZArith List.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Simplify_unary_primitive.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaSemanticsSpec.
From OxCamlFlambda2 Require FlambdaPrimitiveModel.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar FlambdaTypingEnv.
From OxCamlFlambda2Types Require FlambdaTypeCreatorsProofs.
From SimplifyPortAgainstModel Require Import SimplifyMachineSpec
  SimplifyCodesSpec SimplifyCodesDecl SimplifyStatesSpec SimplifyStatesProofs
  SimplifyStateLawsSpec SimplifyStateLawsMachineProofs
  SimplifyValueTextsStatesProofs SimplifyNameKindStatesProofs
  SimplifyDefinitionsStatesProofs SimplifyEquationClaimsPortProofs
  SimplifyBindingStatesProofs SimplifyUnaryGroupsStatesProofs
  SimplifyUnaryArithPremisesStatesProofs SimplifyOpaqueIdentityMachineSpec
  SimplifyOpaqueIdentityStatesSpec.
From SimplifyPortAgainstModel Require SimplifyUnaryKindsProofs
  SimplifyUnaryBindsProofs.
Import ListNotations.

(* ======================================================================== *)
(* 1. The claims                                                            *)
(* ======================================================================== *)

Theorem port_opaque_binds_claims_iff : port_opaque_binds_claims_iff_statement.
Proof.
  intros St Rs. unfold port_opaque_binds_claims.
  pose (c1 := dcode_of K.t).
  pose (c2 := dcode_of (DA.t * Bound_var.t * K.t * Named.t)).
  split.
  - intros [H1 H2 H3]. constructor.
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
  - intros [H1 H2 H3]. constructor.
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

Theorem port_opaque_correct_claims_iff : port_opaque_correct_claims_iff_statement.
Proof.
  intros St Rs Xs. unfold port_opaque_correct_claims.
  pose (c3 := dcode_of (DA.t * Bound_var.t * Named.t)).
  split; intros [H1]; constructor; intros dacc tenv x k term.
  - exact
      (proj2
         (port_if_returns_ok_iff St c3 _ (dacc, x, term) _ _ _
            (fun _ _ _ => iff_refl _))
         (H1 dacc tenv x k term)).
  - exact
      (proj1
         (port_if_returns_ok_iff St c3 _ (dacc, x, term) _ _ _
            (fun _ _ _ => iff_refl _))
         (H1 dacc tenv x k term)).
Qed.

Theorem need_meet_binds_claims_give_opaque_binds_claims : need_meet_binds_claims_give_opaque_binds_claims_statement.
Proof.
  intros St Rs H. constructor.
  - exact (nb_type_unknown _ _ H).
  - exact (nb_create_unknown_adds _ _ H).
  - exact (nb_flag _ _ H).
Qed.

Theorem unary_groups_give_opaque_binds_claims : unary_groups_give_opaque_binds_claims_statement.
Proof.
  intros St Rs HB HF. constructor.
  - exact (type_unknown_ok _ _ HB).
  - exact (create_unknown_adds_ok _ _ HB).
  - exact (flag_of_create_unknown_ok _ HF).
Qed.

Theorem unary_arith_claims_give_opaque_correct_claims : unary_arith_claims_give_opaque_correct_claims_statement.
Proof.
  intros St Rs Xs H. constructor. exact (uac_unknown _ _ _ H).
Qed.

Theorem unary_makers_give_opaque_correct_claims : unary_makers_give_opaque_correct_claims_statement.
Proof.
  intros St Rs Xs VT HMk. constructor.
  intros dacc tenv x k term n s Hok Hh.
  eapply wp_weaken;
    [ exact (unknown_ok _ _ HMk dacc tenv x k term n s Hok Hh)
    | | intros; exact I ].
  intros r s' H He. apply H.
  exact (text_env_gives_accumulator (Rs s) (Xs s) (VT s) dacc tenv He).
Qed.

(* The landed field takes the three premises of the inputs before the
   call; here they are premises inside what is said of the result.
   At one reading taken at every state, the place of those
   implications agrees on the same run: of a run from a state with
   [ok] that holds the inputs, the two ask the same of the result.
   IT DOES NOT SAY THAT THE TWO REQUIREMENTS ARE ONE: the landed one is
   asked from every state and with every fuel; no converse is
   proved. *)
Theorem landed_give_opaque_correct_claims : landed_give_opaque_correct_claims_statement.
Proof.
  intros R X HU VT St. constructor.
  intros dacc tenv x k term n s _ _. unfold wp.
  destruct (Port_monad.run (SPR.create_unknown dacc x k term) n s)
    as [r s1 | e s1 | ] eqn:E; [ | exact I | exact I].
  intros He Hnb Hfresh.
  pose proof
    (SimplifyUnaryContractsSpec.make_unknown R HU dacc tenv x k term
       (text_env_gives_accumulator R X VT dacc tenv He) Hnb Hfresh n s)
    as H.
  unfold wp in H. rewrite E in H. cbv beta iota delta [ends] in H.
  destruct r as [simplified | f]; [ | destruct H].
  destruct H as [(ty & Hx & Hty) Hnamed].
  exists (SPR.dacc simplified), ty.
  split; [ | exact (conj Hx Hty)].
  exact (conj eq_refl Hnamed).
Qed.

(* ======================================================================== *)
(* 2. The kind and the model's values                                       *)
(* ======================================================================== *)

Theorem opaque_identity_kind : opaque_identity_kind_statement.
Proof. intros k. reflexivity. Qed.

Theorem opaque_model_premises_give_nine : opaque_model_premises_give_nine_statement.
Proof.
  intros good good' tenv x_m k arg_m d (Hmem & Hwf & Hfits & Hgv & Hgk).
  unfold binding_model_premises.
  split; [exact Hwf | ].
  split; [exact Hmem | ].
  split; [exact Hfits | ].
  split; [exact (SimplifyUnaryBindsProofs.unknown_fits tenv k) | ].
  split.
  { intros y Hin.
    rewrite SimplifyUnaryBindsProofs.free_variables_unknown in Hin.
    destruct Hin. }
  split.
  { exact
      (SimplifyUnaryKindsProofs.unknown_kind_correct tenv
         (FlambdaPrimitiveModel.Unary
            (FlambdaPrimitiveModel.Opaque_identity k))
         [arg_m]). }
  split; [exact Hgv | ].
  split.
  { exact (SimplifyUnaryBindsProofs.unknown_tags_hold good tenv x_m d k). }
  rewrite (FlambdaTypeCreatorsProofs.kind_unknown k). exact Hgk.
Qed.

Theorem nine_give_opaque_model_premises : nine_give_opaque_model_premises_statement.
Proof.
  intros good good' tenv x_m k d
    (Hwf & Hmem & Hfits & _ & _ & _ & Hgv & _ & Hgk).
  rewrite (FlambdaTypeCreatorsProofs.kind_unknown k) in Hgk.
  exact (conj Hmem (conj Hwf (conj Hfits (conj Hgv Hgk)))).
Qed.

(* ======================================================================== *)
(* 3. The landed premises give the starts, at one reading                   *)
(* ======================================================================== *)

Theorem kinds_term_reads_gives_term_reads_as : kinds_term_reads_gives_term_reads_as_statement.
Proof.
  intros R term d.
  destruct term; cbn [kinds_term_reads]; try contradiction.
  intros H sn Hsn. cbn [is_the_term] in Hsn. rewrite Hsn.
  right; right; right; exact H.
Qed.

Theorem kinds_term_reads_gives_named_is_prim : kinds_term_reads_gives_named_is_prim_statement.
Proof.
  intros R term d H.
  exact (SimplifyUnaryKindsProofs.kinds_term_is_prim R term d H).
Qed.

Theorem kinds_inputs_read_give_binds_start_readings : kinds_inputs_read_give_binds_start_readings_statement.
Proof.
  intros R X dacc term arg tenv d arg_m s VT (Hacc & _ & Hterm).
  split.
  - exact (accumulator_gives_text_env R X VT dacc tenv s Hacc).
  - exact (kinds_term_reads_gives_term_reads_as R term d Hterm).
Qed.

Theorem kinds_premises_give_correct_start : kinds_premises_give_correct_start_statement.
Proof.
  intros R X dacc term arg x tenv d arg_m s VT
    ((Hacc & _ & Hterm) & Hnb & Hfresh).
  split.
  - exact
      (conj (accumulator_gives_text_env R X VT dacc tenv s Hacc)
         (conj Hnb Hfresh)).
  - exact (SimplifyUnaryKindsProofs.kinds_term_is_prim R term d Hterm).
Qed.

(* ======================================================================== *)
(* 4. The conclusion of the [Let] gives the landed one                      *)
(* ======================================================================== *)

Theorem result_binds_states_gives_landed : result_binds_states_gives_landed_statement.
Proof.
  intros good good' R X x_m kind tenv d r VT.
  unfold result_binds_states, SimplifyResultBindsSpec.result_binds.
  destruct r as [simplified | f]; [ | exact (fun H => H)].
  destruct (SPR.simplified_named simplified) as [sn | ];
    [ | exact (fun H => H)].
  intros (d' & tenv' & Ht & Hruns & Henv & Hls).
  exists d', tenv'.
  exact
    (conj Ht
       (conj Hruns
          (conj (text_env_gives_accumulator R X VT _ tenv' Henv) Hls))).
Qed.

(* ======================================================================== *)
(* 5. Each statement over a machine is its statement of the states          *)
(* ======================================================================== *)

Theorem opaque_identity_binds_machine_iff : opaque_identity_binds_machine_iff_statement.
Proof.
  split.
  - intros H starts Rs Xs Dn tnm nmr Vs kind_of HL HHa HHe HVs HTs HNK HD HE
      HOB good good' x_m dacc kind term arg arg_ty x tenv arg_m u d Hm n s
      Hok (Henv & Hterm & Hx) Hheld.
    apply
      (H starts Rs Xs Dn tnm nmr Vs kind_of good good' x_m dacc kind term arg
         arg_ty x tenv arg_m n s).
    unfold port_opaque_identity_binds_premise,
      gopaque_identity_binds_premise.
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
    split; [exact (proj2 (port_opaque_binds_claims_iff _ Rs) HOB) | ].
    split; [exact Hm | ].
    split; [exact Hok | ].
    split; [exact Hheld | ].
    split; [exact Henv | ].
    split; [exact Hterm | ].
    exact (proj2 (var_reads_after_iff _ Vs s x x_m) Hx).
  - intros H starts Rs Xs Dn tnm nmr Vs kind_of good good' x_m dacc kind term
      arg arg_ty x tenv arg_m n s u d Hprem.
    unfold port_opaque_identity_binds_premise,
      gopaque_identity_binds_premise in Hprem.
    destruct Hprem
      as (HL & HHa & HHe & HVs & HTs & HNK & HD & HE & HOB & Hm & Hok & Hheld
          & Henv & Hterm & Hx).
    exact
      (H starts Rs Xs Dn tnm nmr Vs kind_of
         (proj2 (type_env_follow_iff _ Rs) HL) HHa HHe
         (proj1 (port_value_text_claims_iff Xs) HVs)
         (proj1 (port_binding_text_claims_iff Xs) HTs)
         (proj1 (port_name_kind_claims_iff _ Rs Dn tnm nmr Vs kind_of) HNK)
         (proj1 (port_definition_joined_iff _ Rs Vs kind_of) HD)
         (proj1 (port_equation_claims_iff _ Rs Dn tnm nmr) HE)
         (proj1 (port_opaque_binds_claims_iff _ Rs) HOB) good good' x_m dacc
         kind term arg arg_ty x tenv arg_m Hm n s Hok
         (conj Henv
            (conj Hterm
               (proj1 (var_reads_after_iff _ Vs s x x_m) Hx)))
         Hheld).
Qed.

Theorem opaque_identity_correct_machine_iff : opaque_identity_correct_machine_iff_statement.
Proof.
  split.
  - intros H starts Rs Xs HOR dacc kind term arg arg_ty x tenv arg_m d Hprim
      n s Hok (Henv & Hnb & Hfresh) Hheld.
    apply (H starts Rs Xs dacc kind term arg arg_ty x tenv arg_m n s).
    unfold port_opaque_identity_correct_premise,
      gopaque_identity_correct_premise.
    split; [exact (proj2 (port_opaque_correct_claims_iff _ Rs Xs) HOR) | ].
    split; [exact Hprim | ].
    split; [exact Hok | ].
    split; [exact Hheld | ].
    split; [exact Henv | ].
    split; [exact Hnb | exact Hfresh].
  - intros H starts Rs Xs dacc kind term arg arg_ty x tenv arg_m n s d Hprem.
    unfold port_opaque_identity_correct_premise,
      gopaque_identity_correct_premise in Hprem.
    destruct Hprem as (HOR & Hprim & Hok & Hheld & Henv & Hnb & Hfresh).
    exact
      (H starts Rs Xs (proj1 (port_opaque_correct_claims_iff _ Rs Xs) HOR) dacc
         kind term arg arg_ty x tenv arg_m Hprim n s Hok
         (conj Henv (conj Hnb Hfresh)) Hheld).
Qed.

(* ====================================================================== *)
(* THE PART FROM HERE TO THE END IS THIS FILE AS IT WAS BEFORE THE PART
   ABOVE WAS PUT IN IT. *)

From Stdlib Require Import ZArith List.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Simplify_unary_primitive.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaSemanticsSpec.
From OxCamlFlambda2 Require FlambdaPrimitiveModel.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar FlambdaTypingEnv
  FlambdaSimplifyPassSpec.
From OxCamlFlambda2Types Require FlambdaTypeCreatorsProofs.
From SimplifyPortAgainstModel Require Import SimplifyMachineSpec
  SimplifyCodesSpec SimplifyCodesDecl SimplifyStatesSpec SimplifyStatesProofs
  SimplifyReachedSpec SimplifyReachedProofs SimplifyDeclCallsSpec
  SimplifyTextCallsSpec SimplifyListTactics SimplifyStateLawsSpec
  SimplifyHeldLawsSpec SimplifyHeldLawsProofs
  SimplifyStateLawsMachineProofs SimplifyValueTextsStatesProofs
  SimplifyNameKindStatesProofs SimplifyDefinitionsStatesProofs
  SimplifyEquationClaimsPortProofs SimplifyBindingStatesProofs
  SimplifyUnaryGroupsStatesProofs SimplifyUnaryArithBindsStatesProofs
  SimplifyOpaqueIdentityMachineSpec SimplifyOpaqueIdentityStatesSpec.
From SimplifyPortAgainstModel Require SimplifyUnaryKindsProofs
  SimplifyOutcomeSpec SimplifyReadingsSpec.
Import ListNotations.

(* ======================================================================== *)
(* 1. Three lemmas, copied                                                  *)
(* ======================================================================== *)

(* THE THREE LEMMAS OF THIS SECTION ARE COPIES. Each has the bytes of
   the lines of SimplifyUnaryArithBindsFullStatesProofs.v that are named
   here, with the comment that is before it there: [wp_under], 233 to
   243; [if_returns_ok_and], 245 to 255; [keeps_unknown], 257 to 262.
   THE
   COPIES START AFTER THIS COMMENT. *)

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

(* ======================================================================== *)
(* 2. The right decision (row 131)                                          *)
(* ======================================================================== *)

Theorem opaque_identity_correct_states : opaque_identity_correct_states_statement.
Proof.
  intros starts Rs Xs HOR dacc kind term arg arg_ty x tenv arg_m d Hprim n s
    Hok (Henv & Hnb & Hfresh) Hheld.
  pose proof (Lr starts) as L.
  held_split L.
  unfold U.simplify_opaque_identity.
  (* The one call, by its claim at the state of the call. *)
  eapply wp_weaken;
    [ apply (or_unknown _ _ _ HOR dacc tenv x kind term n s Hok);
      held_solve L
    | | intros; exact I ].
  intros r s' Hru. specialize (Hru Henv Hnb Hfresh).
  destruct Hru as (dacc' & ty & Hr & Hx & Hty).
  destruct Hprim as (prim & dbg & ->).
  unfold port_result_is in Hr.
  destruct r as [simplified | rw]; [ | destruct Hr].
  destruct Hr as (Hdacc & Hsn).
  destruct (SPR.simplified_named simplified) as [sn | ] eqn:Esn;
    [ | destruct Hsn].
  cbn [is_the_term] in Hsn.
  (* The decision: the term stays, with the unknown type of the
     kind. *)
  exists
    (SimplifyOutcomeSpec.Decides
       (Stays_with_type
          (FlambdaTypeGrammar.unknown (kind_of_compiler kind)))).
  split.
  - unfold SimplifyReadingsSpec.result_reads. rewrite Esn. cbv beta iota.
    rewrite Hsn, Hdacc.
    exists ty, (FlambdaTypeGrammar.unknown (kind_of_compiler kind)).
    split; [exact Hx | split; [exact Hty | left; split; reflexivity]].
  - exact
      (SimplifyUnaryKindsProofs.unknown_kind_correct tenv
         (FlambdaPrimitiveModel.Unary
            (FlambdaPrimitiveModel.Opaque_identity (kind_of_compiler kind)))
         [arg_m]).
Qed.

(* ======================================================================== *)
(* 3. The [Let] (row 91)                                                    *)
(* ======================================================================== *)

Theorem opaque_identity_binds_states : opaque_identity_binds_states_statement.
Proof.
  intros starts Rs Xs Dn tnm nmr Vs kind_of HL HHa HHe HVs HTs HNK HD HE
    HOB good good' x_m dacc kind term arg arg_ty x tenv arg_m u d Hm n s0
    Hok0 Hstart Hheld.
  destruct Hstart as (Henv & Hterm & Hx).
  (* The five of the model give the nine of the binding. *)
  pose proof
    (opaque_model_premises_give_nine good good' tenv x_m
       (kind_of_compiler kind) arg_m Hm) as Hm'.
  destruct Hm'
    as (Hwf & Hfresh & Hfits & Htyfits & Hfv & Hruns & Hgv & Htags & Hgk).
  pose proof (Lr starts) as L.
  held_split L.
  unfold U.simplify_opaque_identity.
  (* THE COMPOSITE: from every state after [s0] that holds the inputs,
     [T.unknown] and then the binding theorem at the state of the
     add. *)
  pose (K_m := kind_of_compiler kind).
  pose (Q := fun (sq : ocaml_state) (dacc' : DA.t) (s' : ocaml_state) =>
               stays (record_states starts) s0 sq ->
               exists tenv' : Typing_env.t,
                 env_reads (Rs s') (accumulator_typing_env (Xs s') dacc')
                   tenv'
                 /\ let_starts good good' tenv x_m K_m d tenv').
  assert (HQ :
            if_returns_ok (record_states starts) (dacc, x, kind, term)
              (port_unknown_then_add dacc x kind) Q).
  { intros nq sq Hokq Hhq. unfold Q. apply wp_under. intros Hstq.
    held_split L.
    unfold port_unknown_then_add.
    walk L (keeps_unknown starts kind) with (ob_type_unknown _ _ HOB kind)
      as ty s5 Hty.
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
  (* The one call of the text, by its two claims together. *)
  eapply (wp_end _ _ _ _ _ _ _
            (keeps_create_unknown starts dacc x kind term));
    [ walk_side L | walk_side L
    | apply (if_returns_ok_and _ _ _ _ _
               (ob_create_unknown_adds _ _ HOB dacc x kind term Q HQ)
               (ob_flag _ _ HOB dacc x kind term));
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

(* The corollary: the landed [result_binds] at the readings of the
   state after. *)
Theorem opaque_identity_binds_landed : opaque_identity_binds_landed_statement.
Proof.
  intros starts Rs Xs Dn tnm nmr Vs kind_of HL HHa HHe HVs HTs HNK HD HE
    HOB good good' x_m dacc kind term arg arg_ty x tenv arg_m u d Hm n s
    Hok Hstart Hheld.
  eapply wp_weaken;
    [ exact
        (opaque_identity_binds_states starts Rs Xs Dn tnm nmr Vs kind_of HL
           HHa HHe HVs HTs HNK HD HE HOB good good' x_m dacc kind term arg
           arg_ty x tenv arg_m Hm n s Hok Hstart Hheld)
    | | intros; exact I ].
  intros r s' (Hb & Hf). split; [ | exact Hf].
  exact
    (result_binds_states_gives_landed good good' (Rs s') (Xs s') x_m _ tenv d
       r (HVs s') Hb).
Qed.

(* ======================================================================== *)
(* 4. Over a machine                                                        *)
(* ======================================================================== *)

Theorem opaque_identity_binds_machine : opaque_identity_binds_machine_statement.
Proof.
  exact (proj2 opaque_identity_binds_machine_iff opaque_identity_binds_states).
Qed.

Theorem opaque_identity_correct_machine : opaque_identity_correct_machine_statement.
Proof.
  exact (proj2 opaque_identity_correct_machine_iff opaque_identity_correct_states).
Qed.
