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

(* The proofs of SimplifyUnaryArithSplitStatesSpec.v.

   THE FUNCTION. Row 149 ([unary_arith_unknown_fixed]):
   [unary_arith_unknown_states] of SimplifyUnaryArithBindsStatesProofs.v
   (the walk of the branch of [Need_meet], the readback of the
   variable's type by [uac_unknown]), then the
   reading of the result ([readback_correct], below) at the fixed
   kind in the tree. Rows 132 and 112 ([unary_arith_correct_fixed],
   [unary_arith_cases_fixed]): ONE WALK of the text, [DA.typing_env] and
   the prover by [call_keeps] only (no nest), THEN THE ANSWER TAKEN
   APART: [Known_result] ([is_empty], the assertion, the map by the
   operation, [these], [DA.add_variable], each by [known_keeps] or the
   list; [SPR.create] by [rm_make_result]: the term kept,
   [computed_type_not_read]); [Need_meet] (of the right decision: as
   [unary_arith_unknown_states], the readback; of the cases: the walk of
   rows 92 to 99, [unary_arith_binds_states] of
   SimplifyUnaryArithBindsFullStatesProofs.v, its text
   after the prover's answer copied here, the theorem of the binding at
   the state of the add); [Invalid] ([SPR.create_invalid] by
   [im_make_invalid]).

   The numbers of rows are those of a list of statements about Simplify
   which this tree has not; a number with no name beside it names
   nothing in this tree. THE STATEMENTS IN THE TREE of the numbers of this
   file that this file does not name: 112 [unary_int_arith_cases]
   (SimplifyUnaryBindsProofs.v); 132 [unary_int_arith_correct], 149
   [unary_int_arith_unknown] (SimplifyUnaryKindsProofs.v).

   THE SEVEN MODULES: each from the statement of the function, at the
   module's operations; the field in the tree of its kind gives the premise
   [standard_int_of_int_or_float kind = Some kind_m] by computation; the
   kind is held at every state with [ok] (a declared constant); the
   prover keeps by its place in the list ([prover_keeps_of_list]); and
   [known_keeps] IS DISCHARGED BY THE LIST, module by module
   ([known_keeps_tagged] ... [known_keeps_nativeint]: [Num.Set_.is_empty]
   and [these_unboxed] are declared calls of [Number_adjuncts]; the two
   maps are call sites of [Unary_sites.text_calls_unary]).

   This file follows no file of the compiler. *)

From Stdlib Require Import ZArith List.
From Simplify Require Import Port_monad Kit_laws.
Require Simplify.Simplify_unary_primitive.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaSemanticsSpec.
From OxCamlFlambda2 Require Import FlambdaPrimitiveLawsSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar FlambdaTypingEnv.
From OxCamlFlambda2Types Require FlambdaTypeCreatorsProofs
  FlambdaSimplifyPassSpec.
From SimplifyAgainstModel Require Import SimplifyMachineSpec
  SimplifyCodesSpec SimplifyCodesDecl SimplifyStatesSpec SimplifyStatesProofs
  SimplifyReachedSpec SimplifyReachedProofs SimplifyDeclCallsSpec
  SimplifyTextCallsSpec SimplifyListTactics SimplifyStateLawsSpec
  SimplifyHeldLawsSpec SimplifyHeldLawsProofs
  SimplifyHeldLawsRecordSpec SimplifyHeldLawsRecordProofs
  SimplifyStateLawsMachineProofs SimplifyValueTextsStatesProofs
  SimplifyNameKindStatesProofs SimplifyDefinitionsStatesProofs
  SimplifyEquationClaimsPortProofs SimplifyBindingStatesProofs
  SimplifyUnaryGroupsStatesProofs SimplifyUnaryArithBindsStatesProofs
  SimplifyUnaryArithKnownStatesProofs SimplifyUnaryArithInvalidStatesProofs
  SimplifyUnaryArithBindsFullStatesProofs
  SimplifyUnaryArithBindsFixedKindsStatesProofs
  SimplifyUnaryArithSplitStatesSpec SimplifyUnaryArithSplitListedLemmas.
From SimplifyAgainstModel Require SimplifyUnaryKindsProofs
  SimplifyOutcomeSpec.
Import ListNotations.

(* ======================================================================== *)
(* 1. What a result says                                                    *)
(* ======================================================================== *)

(* A RESULT OF THE TERM, whose accumulator has for [x] a type whose
   reading is the unknown type of the kind: the right decision at the
   fixed kind. *)
Lemma readback_correct (R : readings) (term : Named.t) (x : Bound_var.t)
    (tenv : Typing_env.t) (kind : K.Standard_int_or_float.t)
    (kind_m : standard_int) (op : P.unary_int_arith_op) (arg_m : simple)
    (r : SPR.t) (dacc' : DA.t) (ty : T.t) :
  standard_int_of_int_or_float kind = Some kind_m ->
  term_is_prim term ->
  port_result_is r term dacc' ->
  type_of_variable R dacc' x = Some ty ->
  type_reads R ty (FlambdaTypeGrammar.unknown (kind_of_int_or_float kind)) ->
  SimplifyUnaryPrimitivesSpec.result_correct R term x tenv
    (SimplifyUnaryKindsSpec.unary_term (arith_u kind_m op) arg_m) r.
Proof.
  intros Hk (prim & dbg & ->) Hr Hv Hty.
  rewrite (SimplifyUnaryKindsProofs.kind_of_int_or_float_int kind kind_m Hk)
    in Hty.
  destruct r as [simplified | f]; [ | contradiction].
  destruct Hr as [Hdacc Hnamed].
  destruct (SPR.simplified_named simplified) as [sn | ] eqn:Hsn;
    [ | contradiction].
  cbn [is_the_term] in Hnamed.
  exists
    (SimplifyOutcomeSpec.Decides
       (FlambdaSimplifyPassSpec.Stays_with_type
          (FlambdaTypeGrammar.unknown (kind_of_standard_int kind_m)))).
  split.
  - unfold result_reads. rewrite Hsn. cbv beta iota. rewrite Hnamed, Hdacc.
    exists ty, (FlambdaTypeGrammar.unknown (kind_of_standard_int kind_m)).
    split; [exact Hv | split; [exact Hty | left; split; reflexivity]].
  - pose proof
      (SimplifyUnaryKindsProofs.unknown_kind_correct tenv
         (FlambdaPrimitiveModel.Unary (arith_u kind_m op)) [arg_m]) as H.
    change (prim_result_kind (FlambdaPrimitiveModel.Unary (arith_u kind_m op)))
      with (SimplifyUnaryBindsSpec.unary_kind (arith_u kind_m op)) in H.
    rewrite arith_u_kind in H. exact H.
Qed.

(* A RESULT MADE OF THE TERM: the term kept. *)
Lemma made_computed (term : Named.t) (r : SPR.t) (dacc' : DA.t) :
  term_is_prim term -> result_made_of r term dacc' ->
  SimplifyUnaryKindsSpec.computed_type_not_read term r.
Proof.
  intros (prim & dbg & ->) Hr.
  unfold SimplifyUnaryKindsSpec.computed_type_not_read.
  destruct r as [simplified | f]; [ | contradiction].
  destruct Hr as [_ Hnamed].
  destruct (SPR.simplified_named simplified) as [sn | ];
    [ | contradiction].
  cbn [is_the_term] in Hnamed. exists prim, dbg.
  split; [reflexivity | exact Hnamed].
Qed.

(* ======================================================================== *)
(* 2. The function                                                          *)
(* ======================================================================== *)

(* Row 149. *)
Theorem unary_arith_unknown_fixed : unary_arith_unknown_fixed_statement.
Proof.
  intros starts Rs Xs HL HC cn cs is_empty map swap not_ kind prover these
    kind_m op dacc term arg arg_ty x tenv arg_m Hk d HPK Hprim n s0 Hok0
    Hstart Hheld.
  pose proof
    (unary_arith_unknown_states starts Rs Xs HL HC cn cs is_empty map swap
       not_ kind prover these op dacc term arg arg_ty x tenv HPK n s0 Hok0
       Hstart Hheld) as W.
  eapply wp_weaken; [exact W | | intros; exact I].
  intros r s' (dacc' & ty & Hr & Hv & Hty).
  exact (readback_correct (Rs s') term x tenv kind kind_m op arg_m r dacc' ty
           Hk Hprim Hr Hv Hty).
Qed.

(* Row 132. *)
Theorem unary_arith_correct_fixed : unary_arith_correct_fixed_statement.
Proof.
  intros starts Rs Xs HL HC HI HR cn cs is_empty map swap not_ kind prover
    these kind_m op dacc term arg arg_ty x tenv arg_m Hk d HPK HKK Hprim n s0
    Hok0 Hstart Hheld.
  destruct Hstart as (Henv & Hbot & Hnone).
  destruct HKK as (Ke & Ks & Kn & Kt).
  pose proof (Lr starts) as L.
  held_split L.
  unfold U.Unary_int_arith.simplify.
  walk L (keeps_da_typing_env starts dacc) as te s1.
  walk L (HPK te arg_ty) as answer s2.
  destruct answer as [ints | | ]; cbv beta iota.
  - (* Known_result: the term kept. *)
    match goal with
    | H : held _ s2 (T.Known_result ints) |- _ =>
        pose proof (known_set_held starts cs s2 ints ltac:(assumption) H)
          as Hints
    end.
    unfold seq. walk_assoc.
    walk L (Ke ints) as b s3.
    apply wp_assert_step. intros _. cbv beta zeta.
    destruct op; cbv iota.
    + walk L (Ks ints) as possible s4.
      walk L (Kt possible) as ty s5.
      walk L (keeps_add_variable starts dacc x ty) as dacc' s6.
      walk_end L (keeps_create starts term true dacc')
        with (rm_make_result _ HR term true dacc') as r s7 Hr.
      right; left. exact (made_computed term r dacc' Hprim Hr).
    + walk L (Kn ints) as possible s4.
      walk L (Kt possible) as ty s5.
      walk L (keeps_add_variable starts dacc x ty) as dacc' s6.
      walk_end L (keeps_create starts term true dacc')
        with (rm_make_result _ HR term true dacc') as r s7 Hr.
      right; left. exact (made_computed term r dacc' Hprim Hr).
  - (* Need_meet: the readback, as [unary_arith_unknown_states]. *)
    walk L (keeps_to_kind starts kind) with (uac_to_kind _ _ _ HC kind)
      as rk s3 Hrk.
    assert (Hacc3 : env_reads (Rs s3) (accumulator_typing_env (Xs s3) dacc)
                      tenv)
      by (apply Henv; [assumption | stays_chain L | held_solve L]).
    assert (Hnone3 : type_of_variable (Rs s3) dacc x = None).
    { rewrite (ual_variable_follows _ _ HL s0 s3 dacc x ltac:(stays_chain L)
                 ltac:(held_solve L)).
      exact Hnone. }
    eapply (wp_end _ _ _ _ _ _ _ (keeps_create_unknown starts dacc x rk term));
      [ walk_side L | walk_side L
      | eapply (uac_unknown _ _ _ HC dacc tenv x rk term); walk_side L | ].
    intros r s4 Hc _ _ _ _. cbv beta in Hc.
    destruct (Hc Hacc3 Hbot Hnone3) as (dacc' & ty & Hr & Hv & Hty).
    rewrite Hrk in Hty.
    left. exact (readback_correct (Rs s4) term x tenv kind kind_m op arg_m r
                   dacc' ty Hk Hprim Hr Hv Hty).
  - (* Invalid. *)
    walk_end L (keeps_create_invalid starts dacc)
      with (im_make_invalid _ HI dacc) as r s3 Hr.
    right; right. exact Hr.
Qed.

(* Row 112. *)
Theorem unary_arith_cases_fixed : unary_arith_cases_fixed_statement.
Proof.
  intros starts Rs Xs Dn tnm nmr Vs kind_of HL HHa HHe HVs HTs HNK HD HE
    HNB HI HR cn cs is_empty map swap not_ kind prover these kind_m op dacc
    term arg arg_ty x good good' tenv x_m arg_m Hk u d HPK HKK Hprim Hm.
  assert (E : kind_of_int_or_float kind
              = SimplifyUnaryBindsSpec.unary_kind u).
  { unfold u. rewrite arith_u_kind.
    exact (SimplifyUnaryKindsProofs.kind_of_int_or_float_int kind kind_m Hk).
  }
  rewrite <- E in Hm |- *.
  intros n s0 Hok0 Hstart Hheld.
  destruct Hstart as (Henv & Hterm & Hx).
  destruct HKK as (Ke & Ks & Kn & Kt).
  pose proof Hm as Hm'.
  destruct Hm'
    as (Hwf & Hfresh & Hfits & Htyfits & Hfv & Hruns & Hgv & Htags & Hgk).
  pose proof (Lr starts) as L.
  held_split L.
  unfold U.Unary_int_arith.simplify.
  walk L (keeps_da_typing_env starts dacc) as te s1.
  walk L (HPK te arg_ty) as answer s2.
  destruct answer as [ints | | ]; cbv beta iota.
  - (* Known_result: the term kept. *)
    match goal with
    | H : held _ s2 (T.Known_result ints) |- _ =>
        pose proof (known_set_held starts cs s2 ints ltac:(assumption) H)
          as Hints
    end.
    unfold seq. walk_assoc.
    walk L (Ke ints) as b s3.
    apply wp_assert_step. intros _. cbv beta zeta.
    destruct op; cbv iota.
    + walk L (Ks ints) as possible s4.
      walk L (Kt possible) as ty s5.
      walk L (keeps_add_variable starts dacc x ty) as dacc' s6.
      walk_end L (keeps_create starts term true dacc')
        with (rm_make_result _ HR term true dacc') as r s7 Hr.
      right; left. exact (made_computed term r dacc' Hprim Hr).
    + walk L (Kn ints) as possible s4.
      walk L (Kt possible) as ty s5.
      walk L (keeps_add_variable starts dacc x ty) as dacc' s6.
      walk_end L (keeps_create starts term true dacc')
        with (rm_make_result _ HR term true dacc') as r s7 Hr.
      right; left. exact (made_computed term r dacc' Hprim Hr).
  - (* Need_meet: the walk of rows 92 to 99 ([unary_arith_binds_states]),
       from the prover's answer on. *)
    walk L (keeps_to_kind starts kind) with (nb_to_kind _ _ HNB kind)
      as rk s3 Hrk.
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
                       env_reads (Rs s')
                         (accumulator_typing_env (Xs s') dacc') tenv'
                       /\ let_starts good good' tenv x_m
                            (FlambdaTypeGrammar.kind
                               (FlambdaTypeGrammar.unknown K_m)) d tenv')
                  any_exn nq s5).
      { apply (add_variable_starts_states starts Rs Xs Dn tnm nmr Vs kind_of
                 HL HHa HHe HVs HTs HNK HD HE good good' dacc x ty tenv x_m
                 (FlambdaTypeGrammar.unknown K_m) d Hwf Hfresh Hfits Htyfits
                 Hfv Hruns Hgv Htags Hgk nq s5).
        - assumption.
        - split; [apply Henv; [assumption | stays_chain L | held_solve L] | ].
          split; [exact Hty | ].
          split.
          + exact (later_ok_later _ s0 s5 (dcode_of Bound_var.t) _ x _ _ L
                     ltac:(stays_chain L) (proj1 Hx)).
          + exact (later_ok_later _ s0 s5 (dcode_of Bound_var.t) _ x _ _ L
                     ltac:(stays_chain L) (proj2 Hx)).
        - held_solve L. }
      apply (wp_weaken _ _ _ _ _ _ _ Hb); [ | intros; exact I].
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
    left.
    unfold port_result_is in Hr. unfold result_flag_is in Hflag.
    unfold result_binds_states, SimplifyResultBindsSpec.does_not_reify.
    destruct r as [simplified | rw]; [ | destruct Hr].
    destruct Hr as (Hdacc & Hsn).
    destruct (SPR.simplified_named simplified) as [sn | ];
      [ | destruct Hsn].
    split; [ | exact Hflag].
    exists d, tenv'.
    split; [exact (Hterm4 _ Hsn) | ].
    split; [intros statics hp hp' rd rd' vars v _ Hrun; exact Hrun | ].
    rewrite Hdacc. exact (conj Hr' Hls).
  - (* Invalid. *)
    walk_end L (keeps_create_invalid starts dacc)
      with (im_make_invalid _ HI dacc) as r s3 Hr.
    right; right. exact Hr.
Qed.

(* ======================================================================== *)
(* 3. The seven modules                                                     *)
(* ======================================================================== *)

(* ONE MODULE FROM THE FUNCTION, of each row kind: the prover by its
   place in the list, the kind held as a declared constant, the
   premise in the tree of the kind by [Hk], and (right, cases) [known_keeps] given. *)
Lemma unknown_instance_of (cn cs : dcode) (is_empty : dEl cs -> M bool)
    (map : (dEl cn -> M (dEl cn)) -> dEl cs -> M (dEl cs))
    (swap not_ : dEl cn -> M (dEl cn)) (kind : K.Standard_int_or_float.t)
    (prover : T.Typing_env.t -> T.t -> M (T.meet_shortcut (dEl cs)))
    (these : dEl cs -> M T.t) (kind_m : standard_int) :
  standard_int_of_int_or_float kind = Some kind_m ->
  list_of_record
    (mk_call _ _ (fun p : T.Typing_env.t * T.t => prover (F p) (S p))) ->
  (forall (starts : run_start -> Prop) (s : ocaml_state),
     ok (record_states starts) s -> held (record_states starts) s kind) ->
  unknown_fixed_states cs kind_m prover
    (U.Unary_int_arith.simplify is_empty map swap not_ kind prover these).
Proof.
  intros Hk Hl Hkh starts Rs Xs HL HC op dacc term arg arg_ty x tenv arg_m d
    Hprim n s Hok Hstart Hheld.
  exact
    (unary_arith_unknown_fixed starts Rs Xs HL HC cn cs is_empty map swap
       not_ kind prover these kind_m op dacc term arg arg_ty x tenv arg_m Hk
       (prover_keeps_of_list starts cs prover Hl) Hprim n s Hok Hstart
       (conj Hheld (Hkh starts s Hok))).
Qed.

Lemma right_instance_of (cn cs : dcode) (is_empty : dEl cs -> M bool)
    (map : (dEl cn -> M (dEl cn)) -> dEl cs -> M (dEl cs))
    (swap not_ : dEl cn -> M (dEl cn)) (kind : K.Standard_int_or_float.t)
    (prover : T.Typing_env.t -> T.t -> M (T.meet_shortcut (dEl cs)))
    (these : dEl cs -> M T.t) (kind_m : standard_int) :
  standard_int_of_int_or_float kind = Some kind_m ->
  list_of_record
    (mk_call _ _ (fun p : T.Typing_env.t * T.t => prover (F p) (S p))) ->
  (forall (starts : run_start -> Prop) (s : ocaml_state),
     ok (record_states starts) s -> held (record_states starts) s kind) ->
  (forall starts : run_start -> Prop,
     known_keeps (record_states starts) cn cs is_empty map swap not_ these) ->
  correct_fixed_states cs kind_m prover
    (U.Unary_int_arith.simplify is_empty map swap not_ kind prover these).
Proof.
  intros Hk Hl Hkh HKK starts Rs Xs HL HC HI HR op dacc term arg arg_ty x
    tenv arg_m d Hprim n s Hok Hstart Hheld.
  exact
    (unary_arith_correct_fixed starts Rs Xs HL HC HI HR cn cs is_empty map swap
       not_ kind prover these kind_m op dacc term arg arg_ty x tenv arg_m Hk
       (prover_keeps_of_list starts cs prover Hl) (HKK starts) Hprim n s Hok
       Hstart (conj Hheld (Hkh starts s Hok))).
Qed.

Lemma cases_instance_of (cn cs : dcode) (is_empty : dEl cs -> M bool)
    (map : (dEl cn -> M (dEl cn)) -> dEl cs -> M (dEl cs))
    (swap not_ : dEl cn -> M (dEl cn)) (kind : K.Standard_int_or_float.t)
    (prover : T.Typing_env.t -> T.t -> M (T.meet_shortcut (dEl cs)))
    (these : dEl cs -> M T.t) (kind_m : standard_int) :
  standard_int_of_int_or_float kind = Some kind_m ->
  list_of_record
    (mk_call _ _ (fun p : T.Typing_env.t * T.t => prover (F p) (S p))) ->
  (forall (starts : run_start -> Prop) (s : ocaml_state),
     ok (record_states starts) s -> held (record_states starts) s kind) ->
  (forall starts : run_start -> Prop,
     known_keeps (record_states starts) cn cs is_empty map swap not_ these) ->
  cases_fixed_states cs kind_m prover
    (U.Unary_int_arith.simplify is_empty map swap not_ kind prover these).
Proof.
  intros Hk Hl Hkh HKK starts Rs Xs Dn tnm nmr Vs kind_of HL HHa HHe HVs HTs
    HNK HD HE HNB HI HR op dacc term arg arg_ty x good good' tenv x_m arg_m u
    d Hprim Hm n s Hok Hstart Hheld.
  exact
    (unary_arith_cases_fixed starts Rs Xs Dn tnm nmr Vs kind_of HL HHa HHe
       HVs HTs HNK HD HE HNB HI HR cn cs is_empty map swap not_ kind prover
       these kind_m op dacc term arg arg_ty x good good' tenv x_m arg_m Hk
       (prover_keeps_of_list starts cs prover Hl) (HKK starts) Hprim Hm n s
       Hok Hstart (conj Hheld (Hkh starts s Hok))).
Qed.


(* EACH MODULE, OF EACH ROW KIND: the function's statement at the
   module's operations, by the facts of the list of
   SimplifyUnaryArithSplitListedLemmas.v; the premise in the tree of the
   kind ([Hk]) gives [standard_int_of_int_or_float] by computation. *)

Theorem int_arith_tagged_cases_fixed : int_arith_tagged_cases_fixed_statement.
Proof.
  intro Hk.
  exact
    (cases_instance_of (dcode_of NAI.For_tagged_immediates.Num.t)
       (dcode_of NAI.For_tagged_immediates.Num.Set_.t)
       NAI.For_tagged_immediates.Num.Set_.is_empty
         NAI.For_tagged_immediates.Num.Set_.map
       NAI.For_tagged_immediates.Num.swap_byte_endianness
         NAI.For_tagged_immediates.Num.not_
       NAI.For_tagged_immediates.standard_int_or_float_kind
       NAI.For_tagged_immediates.unboxed_prover
         NAI.For_tagged_immediates.these_unboxed
       Standard_tagged_immediate ltac:(rewrite Hk; reflexivity)
       listed_prover_tagged held_kind_tagged
       known_keeps_tagged).
Qed.

Theorem int_arith_naked_imm_cases_fixed : int_arith_naked_imm_cases_fixed_statement.
Proof.
  intro Hk.
  exact
    (cases_instance_of (dcode_of NAI.For_naked_immediates.Num.t)
       (dcode_of NAI.For_naked_immediates.Num.Set_.t)
       NAI.For_naked_immediates.Num.Set_.is_empty
         NAI.For_naked_immediates.Num.Set_.map
       NAI.For_naked_immediates.Num.swap_byte_endianness
         NAI.For_naked_immediates.Num.not_
       NAI.For_naked_immediates.standard_int_or_float_kind
       NAI.For_naked_immediates.unboxed_prover
         NAI.For_naked_immediates.these_unboxed
       Standard_naked_immediate ltac:(rewrite Hk; reflexivity)
       listed_prover_naked_imm held_kind_naked_imm
       known_keeps_naked_imm).
Qed.

Theorem int_arith_int8_cases_fixed : int_arith_int8_cases_fixed_statement.
Proof.
  intro Hk.
  exact
    (cases_instance_of (dcode_of NAI.For_int8s.Num.t)
       (dcode_of NAI.For_int8s.Num.Set_.t)
       NAI.For_int8s.Num.Set_.is_empty NAI.For_int8s.Num.Set_.map
       NAI.For_int8s.Num.swap_byte_endianness NAI.For_int8s.Num.not_
       NAI.For_int8s.standard_int_or_float_kind
       NAI.For_int8s.unboxed_prover NAI.For_int8s.these_unboxed
       Standard_naked_int8 ltac:(rewrite Hk; reflexivity)
       listed_prover_int8 held_kind_int8
       known_keeps_int8).
Qed.

Theorem int_arith_int16_cases_fixed : int_arith_int16_cases_fixed_statement.
Proof.
  intro Hk.
  exact
    (cases_instance_of (dcode_of NAI.For_int16s.Num.t)
       (dcode_of NAI.For_int16s.Num.Set_.t)
       NAI.For_int16s.Num.Set_.is_empty NAI.For_int16s.Num.Set_.map
       NAI.For_int16s.Num.swap_byte_endianness NAI.For_int16s.Num.not_
       NAI.For_int16s.standard_int_or_float_kind
       NAI.For_int16s.unboxed_prover NAI.For_int16s.these_unboxed
       Standard_naked_int16 ltac:(rewrite Hk; reflexivity)
       listed_prover_int16 held_kind_int16
       known_keeps_int16).
Qed.

Theorem int_arith_int32_cases_fixed : int_arith_int32_cases_fixed_statement.
Proof.
  intro Hk.
  exact
    (cases_instance_of (dcode_of NAI.For_int32s.Num.t)
       (dcode_of NAI.For_int32s.Num.Set_.t)
       NAI.For_int32s.Num.Set_.is_empty NAI.For_int32s.Num.Set_.map
       NAI.For_int32s.Num.swap_byte_endianness NAI.For_int32s.Num.not_
       NAI.For_int32s.standard_int_or_float_kind
       NAI.For_int32s.unboxed_prover NAI.For_int32s.these_unboxed
       Standard_naked_int32 ltac:(rewrite Hk; reflexivity)
       listed_prover_int32 held_kind_int32
       known_keeps_int32).
Qed.

Theorem int_arith_int64_cases_fixed : int_arith_int64_cases_fixed_statement.
Proof.
  intro Hk.
  exact
    (cases_instance_of (dcode_of NAI.For_int64s.Num.t)
       (dcode_of NAI.For_int64s.Num.Set_.t)
       NAI.For_int64s.Num.Set_.is_empty NAI.For_int64s.Num.Set_.map
       NAI.For_int64s.Num.swap_byte_endianness NAI.For_int64s.Num.not_
       NAI.For_int64s.standard_int_or_float_kind
       NAI.For_int64s.unboxed_prover NAI.For_int64s.these_unboxed
       Standard_naked_int64 ltac:(rewrite Hk; reflexivity)
       listed_prover_int64 held_kind_int64
       known_keeps_int64).
Qed.

Theorem int_arith_nativeint_cases_fixed : int_arith_nativeint_cases_fixed_statement.
Proof.
  intro Hk.
  exact
    (cases_instance_of (dcode_of NAI.For_nativeints.Num.t)
       (dcode_of NAI.For_nativeints.Num.Set_.t)
       NAI.For_nativeints.Num.Set_.is_empty NAI.For_nativeints.Num.Set_.map
       NAI.For_nativeints.Num.swap_byte_endianness NAI.For_nativeints.Num.not_
       NAI.For_nativeints.standard_int_or_float_kind
       NAI.For_nativeints.unboxed_prover NAI.For_nativeints.these_unboxed
       Standard_naked_nativeint ltac:(rewrite Hk; reflexivity)
       listed_prover_nativeint held_kind_nativeint
       known_keeps_nativeint).
Qed.

Theorem int_arith_tagged_correct_fixed : int_arith_tagged_correct_fixed_statement.
Proof.
  intro Hk.
  exact
    (right_instance_of (dcode_of NAI.For_tagged_immediates.Num.t)
       (dcode_of NAI.For_tagged_immediates.Num.Set_.t)
       NAI.For_tagged_immediates.Num.Set_.is_empty
         NAI.For_tagged_immediates.Num.Set_.map
       NAI.For_tagged_immediates.Num.swap_byte_endianness
         NAI.For_tagged_immediates.Num.not_
       NAI.For_tagged_immediates.standard_int_or_float_kind
       NAI.For_tagged_immediates.unboxed_prover
         NAI.For_tagged_immediates.these_unboxed
       Standard_tagged_immediate ltac:(rewrite Hk; reflexivity)
       listed_prover_tagged held_kind_tagged
       known_keeps_tagged).
Qed.

Theorem int_arith_naked_imm_correct_fixed : int_arith_naked_imm_correct_fixed_statement.
Proof.
  intro Hk.
  exact
    (right_instance_of (dcode_of NAI.For_naked_immediates.Num.t)
       (dcode_of NAI.For_naked_immediates.Num.Set_.t)
       NAI.For_naked_immediates.Num.Set_.is_empty
         NAI.For_naked_immediates.Num.Set_.map
       NAI.For_naked_immediates.Num.swap_byte_endianness
         NAI.For_naked_immediates.Num.not_
       NAI.For_naked_immediates.standard_int_or_float_kind
       NAI.For_naked_immediates.unboxed_prover
         NAI.For_naked_immediates.these_unboxed
       Standard_naked_immediate ltac:(rewrite Hk; reflexivity)
       listed_prover_naked_imm held_kind_naked_imm
       known_keeps_naked_imm).
Qed.

Theorem int_arith_int8_correct_fixed : int_arith_int8_correct_fixed_statement.
Proof.
  intro Hk.
  exact
    (right_instance_of (dcode_of NAI.For_int8s.Num.t)
       (dcode_of NAI.For_int8s.Num.Set_.t)
       NAI.For_int8s.Num.Set_.is_empty NAI.For_int8s.Num.Set_.map
       NAI.For_int8s.Num.swap_byte_endianness NAI.For_int8s.Num.not_
       NAI.For_int8s.standard_int_or_float_kind
       NAI.For_int8s.unboxed_prover NAI.For_int8s.these_unboxed
       Standard_naked_int8 ltac:(rewrite Hk; reflexivity)
       listed_prover_int8 held_kind_int8
       known_keeps_int8).
Qed.

Theorem int_arith_int16_correct_fixed : int_arith_int16_correct_fixed_statement.
Proof.
  intro Hk.
  exact
    (right_instance_of (dcode_of NAI.For_int16s.Num.t)
       (dcode_of NAI.For_int16s.Num.Set_.t)
       NAI.For_int16s.Num.Set_.is_empty NAI.For_int16s.Num.Set_.map
       NAI.For_int16s.Num.swap_byte_endianness NAI.For_int16s.Num.not_
       NAI.For_int16s.standard_int_or_float_kind
       NAI.For_int16s.unboxed_prover NAI.For_int16s.these_unboxed
       Standard_naked_int16 ltac:(rewrite Hk; reflexivity)
       listed_prover_int16 held_kind_int16
       known_keeps_int16).
Qed.

Theorem int_arith_int32_correct_fixed : int_arith_int32_correct_fixed_statement.
Proof.
  intro Hk.
  exact
    (right_instance_of (dcode_of NAI.For_int32s.Num.t)
       (dcode_of NAI.For_int32s.Num.Set_.t)
       NAI.For_int32s.Num.Set_.is_empty NAI.For_int32s.Num.Set_.map
       NAI.For_int32s.Num.swap_byte_endianness NAI.For_int32s.Num.not_
       NAI.For_int32s.standard_int_or_float_kind
       NAI.For_int32s.unboxed_prover NAI.For_int32s.these_unboxed
       Standard_naked_int32 ltac:(rewrite Hk; reflexivity)
       listed_prover_int32 held_kind_int32
       known_keeps_int32).
Qed.

Theorem int_arith_int64_correct_fixed : int_arith_int64_correct_fixed_statement.
Proof.
  intro Hk.
  exact
    (right_instance_of (dcode_of NAI.For_int64s.Num.t)
       (dcode_of NAI.For_int64s.Num.Set_.t)
       NAI.For_int64s.Num.Set_.is_empty NAI.For_int64s.Num.Set_.map
       NAI.For_int64s.Num.swap_byte_endianness NAI.For_int64s.Num.not_
       NAI.For_int64s.standard_int_or_float_kind
       NAI.For_int64s.unboxed_prover NAI.For_int64s.these_unboxed
       Standard_naked_int64 ltac:(rewrite Hk; reflexivity)
       listed_prover_int64 held_kind_int64
       known_keeps_int64).
Qed.

Theorem int_arith_nativeint_correct_fixed : int_arith_nativeint_correct_fixed_statement.
Proof.
  intro Hk.
  exact
    (right_instance_of (dcode_of NAI.For_nativeints.Num.t)
       (dcode_of NAI.For_nativeints.Num.Set_.t)
       NAI.For_nativeints.Num.Set_.is_empty NAI.For_nativeints.Num.Set_.map
       NAI.For_nativeints.Num.swap_byte_endianness NAI.For_nativeints.Num.not_
       NAI.For_nativeints.standard_int_or_float_kind
       NAI.For_nativeints.unboxed_prover NAI.For_nativeints.these_unboxed
       Standard_naked_nativeint ltac:(rewrite Hk; reflexivity)
       listed_prover_nativeint held_kind_nativeint
       known_keeps_nativeint).
Qed.

Theorem int_arith_tagged_unknown_fixed : int_arith_tagged_unknown_fixed_statement.
Proof.
  intro Hk.
  exact
    (unknown_instance_of (dcode_of NAI.For_tagged_immediates.Num.t)
       (dcode_of NAI.For_tagged_immediates.Num.Set_.t)
       NAI.For_tagged_immediates.Num.Set_.is_empty
         NAI.For_tagged_immediates.Num.Set_.map
       NAI.For_tagged_immediates.Num.swap_byte_endianness
         NAI.For_tagged_immediates.Num.not_
       NAI.For_tagged_immediates.standard_int_or_float_kind
       NAI.For_tagged_immediates.unboxed_prover
         NAI.For_tagged_immediates.these_unboxed
       Standard_tagged_immediate ltac:(rewrite Hk; reflexivity)
       listed_prover_tagged held_kind_tagged).
Qed.

Theorem int_arith_naked_imm_unknown_fixed : int_arith_naked_imm_unknown_fixed_statement.
Proof.
  intro Hk.
  exact
    (unknown_instance_of (dcode_of NAI.For_naked_immediates.Num.t)
       (dcode_of NAI.For_naked_immediates.Num.Set_.t)
       NAI.For_naked_immediates.Num.Set_.is_empty
         NAI.For_naked_immediates.Num.Set_.map
       NAI.For_naked_immediates.Num.swap_byte_endianness
         NAI.For_naked_immediates.Num.not_
       NAI.For_naked_immediates.standard_int_or_float_kind
       NAI.For_naked_immediates.unboxed_prover
         NAI.For_naked_immediates.these_unboxed
       Standard_naked_immediate ltac:(rewrite Hk; reflexivity)
       listed_prover_naked_imm held_kind_naked_imm).
Qed.

Theorem int_arith_int8_unknown_fixed : int_arith_int8_unknown_fixed_statement.
Proof.
  intro Hk.
  exact
    (unknown_instance_of (dcode_of NAI.For_int8s.Num.t)
       (dcode_of NAI.For_int8s.Num.Set_.t)
       NAI.For_int8s.Num.Set_.is_empty NAI.For_int8s.Num.Set_.map
       NAI.For_int8s.Num.swap_byte_endianness NAI.For_int8s.Num.not_
       NAI.For_int8s.standard_int_or_float_kind
       NAI.For_int8s.unboxed_prover NAI.For_int8s.these_unboxed
       Standard_naked_int8 ltac:(rewrite Hk; reflexivity)
       listed_prover_int8 held_kind_int8).
Qed.

Theorem int_arith_int16_unknown_fixed : int_arith_int16_unknown_fixed_statement.
Proof.
  intro Hk.
  exact
    (unknown_instance_of (dcode_of NAI.For_int16s.Num.t)
       (dcode_of NAI.For_int16s.Num.Set_.t)
       NAI.For_int16s.Num.Set_.is_empty NAI.For_int16s.Num.Set_.map
       NAI.For_int16s.Num.swap_byte_endianness NAI.For_int16s.Num.not_
       NAI.For_int16s.standard_int_or_float_kind
       NAI.For_int16s.unboxed_prover NAI.For_int16s.these_unboxed
       Standard_naked_int16 ltac:(rewrite Hk; reflexivity)
       listed_prover_int16 held_kind_int16).
Qed.

Theorem int_arith_int32_unknown_fixed : int_arith_int32_unknown_fixed_statement.
Proof.
  intro Hk.
  exact
    (unknown_instance_of (dcode_of NAI.For_int32s.Num.t)
       (dcode_of NAI.For_int32s.Num.Set_.t)
       NAI.For_int32s.Num.Set_.is_empty NAI.For_int32s.Num.Set_.map
       NAI.For_int32s.Num.swap_byte_endianness NAI.For_int32s.Num.not_
       NAI.For_int32s.standard_int_or_float_kind
       NAI.For_int32s.unboxed_prover NAI.For_int32s.these_unboxed
       Standard_naked_int32 ltac:(rewrite Hk; reflexivity)
       listed_prover_int32 held_kind_int32).
Qed.

Theorem int_arith_int64_unknown_fixed : int_arith_int64_unknown_fixed_statement.
Proof.
  intro Hk.
  exact
    (unknown_instance_of (dcode_of NAI.For_int64s.Num.t)
       (dcode_of NAI.For_int64s.Num.Set_.t)
       NAI.For_int64s.Num.Set_.is_empty NAI.For_int64s.Num.Set_.map
       NAI.For_int64s.Num.swap_byte_endianness NAI.For_int64s.Num.not_
       NAI.For_int64s.standard_int_or_float_kind
       NAI.For_int64s.unboxed_prover NAI.For_int64s.these_unboxed
       Standard_naked_int64 ltac:(rewrite Hk; reflexivity)
       listed_prover_int64 held_kind_int64).
Qed.

Theorem int_arith_nativeint_unknown_fixed : int_arith_nativeint_unknown_fixed_statement.
Proof.
  intro Hk.
  exact
    (unknown_instance_of (dcode_of NAI.For_nativeints.Num.t)
       (dcode_of NAI.For_nativeints.Num.Set_.t)
       NAI.For_nativeints.Num.Set_.is_empty NAI.For_nativeints.Num.Set_.map
       NAI.For_nativeints.Num.swap_byte_endianness NAI.For_nativeints.Num.not_
       NAI.For_nativeints.standard_int_or_float_kind
       NAI.For_nativeints.unboxed_prover NAI.For_nativeints.these_unboxed
       Standard_naked_nativeint ltac:(rewrite Hk; reflexivity)
       listed_prover_nativeint held_kind_nativeint).
Qed.
