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

(* The proofs of SimplifyNumConvStatesSpec.v. THE FUNCTOR'S FUNCTION
   ([Make_simplify_int_conv.simplify]) IS PROVED ONCE, of any arguments
   (section 2), each statement by A WALK OF THE ACTUAL RUN, each call by
   its keeper:
   - UNKNOWN and BINDS KEEP THEIR NESTS (the landed premises): the test
     of the kinds by [kinds_differ_after] (the answer false), then
     [DA.typing_env] and the answer [Need_meet] of the prover by the
     nest, each level at the state where the call before ended.
   - RIGHT and CASES HAVE NO NEST: the answers of the actual run are
     taken apart. The kinds one: [DA.add_variable] of the type of the
     argument, [Named.create_simple] (its claim [sm_make_simple]),
     [SPR.create] ([rm_make_result]): [argument_not_shown]. Else
     [DA.typing_env], the prover, and its answer: [Known_result], the
     set held at the prover's POST by [known_set_held] (the registered
     inverse); [cardinal], the assertion, [DA.denv], [DE.machine_width];
     the destination taken apart (the two float kinds excluded by the
     landed premise on [dst]); at each integer kind the fold of
     [simplify_For_kind_result], its [these_*], [DA.add_variable],
     [SPR.create] ([rm_make_result]): [computed_type_not_read]; at the
     nativeints a second [DA.denv] and [DE.machine_width] first.
     [Need_meet]: as UNKNOWN (RIGHT) or as BINDS (CASES), at the states
     of this run. [Invalid]: [SPR.create_invalid] ([im_make_invalid]).
   - The arguments of the functor that the walk calls keep by
     [conv_keeps]; the prover by [prover_keeps_of_list]; the kind of
     the module is held ([held_kind_*]).
   THE 28 ROWS (section 3): each the functor's statement at its module's
   arguments; [conv_keeps] DISCHARGED at each module by
   [conv_keeps_*] (SimplifyNumConvListedLemmas.v).

   The numbers of rows are those of a list of statements about Simplify
   which this tree has not; a number with no name beside it names
   nothing in this tree. For 92 to 99 no landed statement is given here;
   SimplifyOpaqueIdentityStatesProofs.v names beside them the theorem
   [unary_arith_binds_states]
   (SimplifyUnaryArithBindsFullStatesProofs.v).

   This file follows no file of the compiler. *)

From Stdlib Require Import ZArith List.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Simplify_unary_primitive.
From SimplifyPort.decl Require Numeric_types.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaSemanticsSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar FlambdaTypingEnv.
From OxCamlFlambda2Types Require FlambdaTypeCreatorsProofs
  FlambdaSimplifyPassSpec.
From SimplifyPortAgainstModel Require Import SimplifyMachineSpec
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
  SimplifyUnaryArithSplitListedLemmas SimplifyUnaryArithSplitStatesProofs
  SimplifyStringLengthListedLemmas SimplifyNumConvStatesSpec
  SimplifyNumConvListedLemmas.
From SimplifyPortAgainstModel Require SimplifyUnaryKindsProofs
  SimplifyOutcomeSpec.
Import ListNotations.

(* ======================================================================== *)
(* 1. What a result says                                                    *)
(* ======================================================================== *)

(* The kind of the model's conversion is that of its destination. *)
Lemma conv_u_kind (src_m dst_m : standard_int) :
  SimplifyUnaryBindsSpec.unary_kind (conv_u src_m dst_m)
  = kind_of_standard_int dst_m.
Proof. destruct src_m, dst_m; reflexivity. Qed.

(* A RESULT OF THE TERM, whose accumulator has for [x] a type that reads
   as the unknown type of the kind of [u]: the landed right decision. *)
Lemma readback_correct_u (R : readings) (term : Named.t) (x : Bound_var.t)
    (tenv : Typing_env.t) (u : FlambdaPrimitiveModel.unary_primitive)
    (arg_m : simple) (r : SPR.t) (dacc' : DA.t) (ty : T.t)
    (k : flambda_kind) :
  k = SimplifyUnaryBindsSpec.unary_kind u ->
  term_is_prim term ->
  port_result_is r term dacc' ->
  type_of_variable R dacc' x = Some ty ->
  type_reads R ty (FlambdaTypeGrammar.unknown k) ->
  SimplifyUnaryPrimitivesSpec.result_correct R term x tenv
    (SimplifyUnaryKindsSpec.unary_term u arg_m) r.
Proof.
  intros -> (prim & dbg & ->) Hr Hv Hty.
  destruct r as [simplified | f]; [ | contradiction].
  destruct Hr as [Hdacc Hnamed].
  destruct (SPR.simplified_named simplified) as [sn | ] eqn:Hsn;
    [ | contradiction].
  cbn [is_the_term] in Hnamed.
  exists
    (SimplifyOutcomeSpec.Decides
       (FlambdaSimplifyPassSpec.Stays_with_type
          (FlambdaTypeGrammar.unknown (SimplifyUnaryBindsSpec.unary_kind u)))).
  split.
  - unfold result_reads. rewrite Hsn. cbv beta iota. rewrite Hnamed, Hdacc.
    exists ty,
      (FlambdaTypeGrammar.unknown (SimplifyUnaryBindsSpec.unary_kind u)).
    split; [exact Hv | split; [exact Hty | left; split; reflexivity]].
  - exact
      (SimplifyUnaryKindsProofs.unknown_kind_correct tenv
         (FlambdaPrimitiveModel.Unary u) [arg_m]).
Qed.

(* A RESULT MADE OF THE SIMPLE [arg]: the term becomes the argument. *)
Lemma made_argument (arg : Simple.t) (r : SPR.t) (dacc' : DA.t) :
  result_made_of r (SimplifyPort.decl.Flambda.Simple arg) dacc' ->
  SimplifyUnaryKindsSpec.argument_not_shown arg r.
Proof.
  intros Hr. unfold SimplifyUnaryKindsSpec.argument_not_shown.
  destruct r as [simplified | f]; [ | contradiction].
  destruct Hr as [_ Hnamed].
  destruct (SPR.simplified_named simplified) as [sn | ];
    [ | contradiction].
  cbn [is_the_term] in Hnamed. exact Hnamed.
Qed.

(* The kind of the destination, read. *)
Lemma conv_kind (rk : K.t) (dst : K.Standard_int_or_float.t)
    (src_m dst_m : standard_int) :
  kind_of_compiler rk = kind_of_int_or_float dst ->
  standard_int_of_int_or_float dst = Some dst_m ->
  kind_of_compiler rk = SimplifyUnaryBindsSpec.unary_kind (conv_u src_m dst_m).
Proof.
  intros Hrk Hdst. rewrite Hrk, conv_u_kind.
  exact (SimplifyUnaryKindsProofs.kind_of_int_or_float_int dst dst_m Hdst).
Qed.

(* ======================================================================== *)
(* 2. The functor's function, of any arguments                              *)
(* ======================================================================== *)

Section Conv.

  Context (cn cs : dcode) (card : dEl cs -> M int).
  Context
    (f_imm : (dEl cn -> Target_ocaml_int.Set_.t ->
              M Target_ocaml_int.Set_.t) ->
             dEl cs -> Target_ocaml_int.Set_.t -> M Target_ocaml_int.Set_.t)
    (f_f32 : (dEl cn ->
      SimplifyPort.decl.Numeric_types.Float32_by_bit_pattern.Set_.t ->
              M SimplifyPort.decl.Numeric_types.Float32_by_bit_pattern.Set_.t)
                ->
             dEl cs ->
               SimplifyPort.decl.Numeric_types.Float32_by_bit_pattern.Set_.t ->
             M SimplifyPort.decl.Numeric_types.Float32_by_bit_pattern.Set_.t)
    (f_f : (dEl cn ->
      SimplifyPort.decl.Numeric_types.Float_by_bit_pattern.Set_.t ->
            M SimplifyPort.decl.Numeric_types.Float_by_bit_pattern.Set_.t) ->
           dEl cs -> SimplifyPort.decl.Numeric_types.Float_by_bit_pattern.Set_.t
             ->
           M SimplifyPort.decl.Numeric_types.Float_by_bit_pattern.Set_.t)
    (f_i8 : (dEl cn -> SimplifyPort.decl.Numeric_types.Int8.Set_.t -> M
      SimplifyPort.decl.Numeric_types.Int8.Set_.t) ->
            dEl cs -> SimplifyPort.decl.Numeric_types.Int8.Set_.t -> M
              SimplifyPort.decl.Numeric_types.Int8.Set_.t)
    (f_i16 : (dEl cn -> SimplifyPort.decl.Numeric_types.Int16.Set_.t -> M
      SimplifyPort.decl.Numeric_types.Int16.Set_.t) ->
             dEl cs -> SimplifyPort.decl.Numeric_types.Int16.Set_.t -> M
               SimplifyPort.decl.Numeric_types.Int16.Set_.t)
    (f_i32 : (dEl cn -> SimplifyPort.decl.Numeric_types.Int32.Set_.t -> M
      SimplifyPort.decl.Numeric_types.Int32.Set_.t) ->
             dEl cs -> SimplifyPort.decl.Numeric_types.Int32.Set_.t -> M
               SimplifyPort.decl.Numeric_types.Int32.Set_.t)
    (f_i64 : (dEl cn -> SimplifyPort.decl.Numeric_types.Int64.Set_.t -> M
      SimplifyPort.decl.Numeric_types.Int64.Set_.t) ->
             dEl cs -> SimplifyPort.decl.Numeric_types.Int64.Set_.t -> M
               SimplifyPort.decl.Numeric_types.Int64.Set_.t)
    (f_ni : (dEl cn -> Targetint_32_64.Set_.t ->
             M Targetint_32_64.Set_.t) ->
            dEl cs -> Targetint_32_64.Set_.t -> M Targetint_32_64.Set_.t).
  Context
    (t_imm : dEl cn -> Target_system.Machine_width.t ->
             M Target_ocaml_int.t)
    (t_f32 : dEl cn -> M
      SimplifyPort.decl.Numeric_types.Float32_by_bit_pattern.t)
    (t_f : dEl cn -> M SimplifyPort.decl.Numeric_types.Float_by_bit_pattern.t)
    (t_i8 : dEl cn -> M SimplifyPort.decl.Numeric_types.Int8.t) (t_i16 : dEl cn
      -> M SimplifyPort.decl.Numeric_types.Int16.t)
    (t_i32 : dEl cn -> M SimplifyPort.decl.Numeric_types.Int32.t) (t_i64 : dEl
      cn -> M SimplifyPort.decl.Numeric_types.Int64.t)
    (t_ni : dEl cn -> Target_system.Machine_width.t ->
            M Targetint_32_64.t).
  Context (skind : K.Standard_int_or_float.t)
    (prover : T.Typing_env.t -> T.t -> M (T.meet_shortcut (dEl cs))).

  #[local] Abbreviation simplify :=
    (U.Make_simplify_int_conv.simplify card f_imm f_f32 f_f f_i8 f_i16
       f_i32 f_i64 f_ni t_imm t_f32 t_f t_i8 t_i16 t_i32 t_i64 t_ni skind
       prover).


  Lemma conv_unknown_gen (src_m : standard_int) :
    list_of_record
      (mk_call _ _ (fun p : T.Typing_env.t * T.t => prover (F p) (S p))) ->
    (forall (starts : run_start -> Prop) (s : ocaml_state),
       ok (record_states starts) s -> held (record_states starts) s skind) ->
    conv_unknown_states cs skind src_m prover simplify.
  Proof.
    intros Hl Hkh starts Rs Xs HL HC dst dst_m dacc term arg arg_ty x tenv
      arg_m Hdst d Hprim n s0 Hok0 (Hstart & Hdiff) Hheld.
    destruct Hstart as (Henv & Hbot & Hnone & Hnest).
    pose proof (Lr starts) as L.
    held_split L.
    pose proof (Hkh starts s0 Hok0) as Hk0.
    pose proof (prover_keeps_of_list starts cs prover Hl) as HPK.
    unfold need_meet_answered_calls in Hnest.
    unfold U.Make_simplify_int_conv.simplify.
    walk L (keeps_kind_equal starts skind dst) with Hdiff as same s1 Hsame.
    subst same. cbv iota. walk_assoc.
    walk L (keeps_da_typing_env starts dacc) with Hnest as te s2 Hte.
    walk L (HPK te arg_ty) with Hte as answer s3 Ha.
    subst answer. cbv beta iota.

    walk L (keeps_to_kind starts dst) with (uac_to_kind _ _ _ HC dst)
      as rk s4 Hrk.
    assert (Hacc4 : env_reads (Rs s4) (accumulator_typing_env (Xs s4) dacc)
                      tenv)
      by (apply Henv; [assumption | stays_chain L | held_solve L]).
    assert (Hnone4 : type_of_variable (Rs s4) dacc x = None).
    { rewrite (ual_variable_follows _ _ HL s0 s4 dacc x ltac:(stays_chain L)
                 ltac:(held_solve L)).
      exact Hnone. }
    eapply (wp_end _ _ _ _ _ _ _ (keeps_create_unknown starts dacc x rk term));
      [ walk_side L | walk_side L
      | eapply (uac_unknown _ _ _ HC dacc tenv x rk term); walk_side L | ].
    intros r s5 Hc _ _ _ _. cbv beta in Hc.
    destruct (Hc Hacc4 Hbot Hnone4) as (dacc' & ty & Hr & Hv & Hty).
    exact (readback_correct_u (Rs s5) term x tenv (conv_u src_m dst_m) arg_m
             r dacc' ty (kind_of_compiler rk)
             (conv_kind rk dst src_m dst_m Hrk Hdst) Hprim Hr Hv Hty).

  Qed.

  Lemma conv_correct_gen (src_m : standard_int) :
    list_of_record
      (mk_call _ _ (fun p : T.Typing_env.t * T.t => prover (F p) (S p))) ->
    (forall (starts : run_start -> Prop) (s : ocaml_state),
       ok (record_states starts) s -> held (record_states starts) s skind) ->
    (forall starts : run_start -> Prop,
       conv_keeps (record_states starts) cn cs card f_imm f_i8 f_i16 f_i32
         f_i64 f_ni t_imm t_i8 t_i16 t_i32 t_i64 t_ni) ->
    conv_correct_states cs skind src_m prover simplify.
  Proof.
    intros Hl Hkh HCK starts Rs Xs HL HC HI HR HS dst dst_m dacc term arg
      arg_ty x tenv arg_m Hdst d Hprim n s0 Hok0 Hstart Hheld.
    destruct Hstart as (Henv & Hbot & Hnone).
    destruct (HCK starts) as (Kc & Kimm & Ki8 & Ki16 & Ki32 & Ki64 & Kni).
    pose proof (Lr starts) as L.
    held_split L.
    pose proof (Hkh starts s0 Hok0) as Hk0.
    pose proof (prover_keeps_of_list starts cs prover Hl) as HPK.
    unfold U.Make_simplify_int_conv.simplify.
    walk L (keeps_kind_equal starts skind dst) as same s1.
    destruct same; cbv iota.
    - (* The kinds one: the argument. *)
      walk L (keeps_add_variable starts dacc x arg_ty) as dacc' s2.
      walk L (keeps_create_simple starts arg) with (sm_make_simple _ HS arg)
        as t s3 Ht.
      subst t.
      walk_end L (keeps_create starts (SimplifyPort.decl.Flambda.Simple arg)
        false
                    dacc')
        with (rm_make_result _ HR (SimplifyPort.decl.Flambda.Simple arg) false
                dacc') as r s4 Hr.
      right; left. exact (made_argument arg r dacc' Hr).

    - (* The kinds differ. *)
      walk_assoc.
      walk L (keeps_da_typing_env starts dacc) as te s2.
      walk L (HPK te arg_ty) as answer s3.
      destruct answer as [is_ | | ]; cbv beta iota.
      + (* Known_result: the term kept. *)
        match goal with
        | H : held _ s3 (T.Known_result is_) |- _ =>
            pose proof (known_set_held starts cs s3 is_ ltac:(assumption) H)
              as His
        end.
        unfold seq. walk_assoc.
        walk L (Kc is_) as c s4.
        apply wp_assert_step. intros _. cbv beta zeta. walk_assoc.
        walk L (keeps_da_denv starts dacc) as denv s5.
        walk L (keeps_machine_width starts denv) as mw s6.
        destruct dst; try discriminate Hdst; cbv iota;
          unfold U.Make_simplify_int_conv.simplify_For_kind_result; cbv beta.
        * walk L (Kimm mw is_) as res s9.
          walk L (keeps_these_tagged_immediates starts res) as ty s10.
          walk L (keeps_add_variable starts dacc x ty) as dacc' s11.
          walk_end L (keeps_create starts term true dacc')
            with (rm_make_result _ HR term true dacc') as r s12 Hr.
          right; right; left. exact (made_computed term r dacc' Hprim Hr).
        * walk L (Kimm mw is_) as res s9.
          walk L (keeps_these_naked_immediates starts res) as ty s10.
          walk L (keeps_add_variable starts dacc x ty) as dacc' s11.
          walk_end L (keeps_create starts term true dacc')
            with (rm_make_result _ HR term true dacc') as r s12 Hr.
          right; right; left. exact (made_computed term r dacc' Hprim Hr).
        * walk L (Ki8 is_) as res s9.
          walk L (keeps_these_naked_int8s starts res) as ty s10.
          walk L (keeps_add_variable starts dacc x ty) as dacc' s11.
          walk_end L (keeps_create starts term true dacc')
            with (rm_make_result _ HR term true dacc') as r s12 Hr.
          right; right; left. exact (made_computed term r dacc' Hprim Hr).
        * walk L (Ki16 is_) as res s9.
          walk L (keeps_these_naked_int16s starts res) as ty s10.
          walk L (keeps_add_variable starts dacc x ty) as dacc' s11.
          walk_end L (keeps_create starts term true dacc')
            with (rm_make_result _ HR term true dacc') as r s12 Hr.
          right; right; left. exact (made_computed term r dacc' Hprim Hr).
        * walk L (Ki32 is_) as res s9.
          walk L (keeps_these_naked_int32s starts res) as ty s10.
          walk L (keeps_add_variable starts dacc x ty) as dacc' s11.
          walk_end L (keeps_create starts term true dacc')
            with (rm_make_result _ HR term true dacc') as r s12 Hr.
          right; right; left. exact (made_computed term r dacc' Hprim Hr).
        * walk L (Ki64 is_) as res s9.
          walk L (keeps_these_naked_int64s starts res) as ty s10.
          walk L (keeps_add_variable starts dacc x ty) as dacc' s11.
          walk_end L (keeps_create starts term true dacc')
            with (rm_make_result _ HR term true dacc') as r s12 Hr.
          right; right; left. exact (made_computed term r dacc' Hprim Hr).
        * walk_assoc.
          walk L (keeps_da_denv starts dacc) as denv' s7.
          walk L (keeps_machine_width starts denv') as mw' s8.
          walk L (Kni mw' is_) as res s9.
          walk L (keeps_these_naked_nativeints starts res) as ty s10.
          walk L (keeps_add_variable starts dacc x ty) as dacc' s11.
          walk_end L (keeps_create starts term true dacc')
            with (rm_make_result _ HR term true dacc') as r s12 Hr.
          right; right; left. exact (made_computed term r dacc' Hprim Hr).

      + (* Need_meet. *)
        walk L (keeps_to_kind starts dst) with (uac_to_kind _ _ _ HC dst)
          as rk s4 Hrk.
        assert (Hacc4 : env_reads (Rs s4) (accumulator_typing_env (Xs s4) dacc)
                          tenv)
          by (apply Henv; [assumption | stays_chain L | held_solve L]).
        assert (Hnone4 : type_of_variable (Rs s4) dacc x = None).
        { rewrite (ual_variable_follows _ _ HL s0 s4 dacc x ltac:(stays_chain L)
                     ltac:(held_solve L)).
          exact Hnone. }
        eapply (wp_end _ _ _ _ _ _ _ (keeps_create_unknown starts dacc x rk
          term));
          [ walk_side L | walk_side L
          | eapply (uac_unknown _ _ _ HC dacc tenv x rk term); walk_side L | ].
        intros r s5 Hc _ _ _ _. cbv beta in Hc.
        destruct (Hc Hacc4 Hbot Hnone4) as (dacc' & ty & Hr & Hv & Hty).
        left. exact (readback_correct_u (Rs s5) term x tenv (conv_u src_m dst_m)
          arg_m
                 r dacc' ty (kind_of_compiler rk)
                 (conv_kind rk dst src_m dst_m Hrk Hdst) Hprim Hr Hv Hty).

      + (* Invalid. *)
        walk_end L (keeps_create_invalid starts dacc)
          with (im_make_invalid _ HI dacc) as r s4 Hr.
        right; right; right. exact Hr.
  Qed.

  Lemma conv_binds_gen (src_m : standard_int) :
    list_of_record
      (mk_call _ _ (fun p : T.Typing_env.t * T.t => prover (F p) (S p))) ->
    (forall (starts : run_start -> Prop) (s : ocaml_state),
       ok (record_states starts) s -> held (record_states starts) s skind) ->
    conv_binds_states cs skind src_m prover simplify.
  Proof.
    intros Hl Hkh starts Rs Xs Dn tnm nmr Vs kind_of HL HHa HHe HVs HTs HNK HD
      HE HNB dst dst_m dacc term arg arg_ty x good
      good' tenv x_m arg_m Hdst u d Hm n s0 Hok0 (Hstart & Hdiff) Hheld.
    destruct Hstart as (Henv & Hterm & Hx & Hnest).
    pose proof Hm as Hm'.
    destruct Hm'
      as (Hwf & Hfresh & Hfits & Htyfits & Hfv & Hruns & Hgv & Htags & Hgk).
    pose proof (Lr starts) as L.
    held_split L.
    pose proof (Hkh starts s0 Hok0) as Hk0.
    pose proof (prover_keeps_of_list starts cs prover Hl) as HPK.
    unfold need_meet_answered_calls in Hnest.
    unfold U.Make_simplify_int_conv.simplify.
    walk L (keeps_kind_equal starts skind dst) with Hdiff as same s1 Hsame.
    subst same. cbv iota. walk_assoc.
    walk L (keeps_da_typing_env starts dacc) with Hnest as te s2 Hte.
    walk L (HPK te arg_ty) with Hte as answer s3 Ha.
    subst answer. cbv beta iota.

    walk L (keeps_to_kind starts dst) with (nb_to_kind _ _ HNB dst)
      as rk s4 Hrk.
    pose proof (conv_kind rk dst src_m dst_m Hrk Hdst) as E.
    pose (K_m := SimplifyUnaryBindsSpec.unary_kind (conv_u src_m dst_m)).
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
      rewrite E in Hty.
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
    intros r s6 Hc Hok6 Hh6 Hg6 Hst6. cbv beta in Hc.
    destruct Hc as ((dacc' & Hr & HQ6) & Hflag).
    destruct (HQ6 ltac:(stays_chain L)) as (tenv' & Hr' & Hls).
    assert (Hterm6 : term_reads_as (Rs s6) term d)
      by (apply Hterm; [assumption | stays_chain L | held_solve L]).
    unfold port_result_is in Hr. unfold result_flag_is in Hflag.
    unfold result_binds_states, SimplifyResultBindsSpec.does_not_reify.
    destruct r as [simplified | rw]; [ | destruct Hr].
    destruct Hr as (Hdacc & Hsn).
    destruct (SPR.simplified_named simplified) as [sn | ];
      [ | destruct Hsn].
    split; [ | exact Hflag].
    exists d, tenv'.
    split; [exact (Hterm6 _ Hsn) | ].
    split; [intros statics hp hp' rd rd' vars v _ Hrun; exact Hrun | ].
    rewrite Hdacc. exact (conj Hr' Hls).

  Qed.

  Lemma conv_cases_gen (src_m : standard_int) :
    list_of_record
      (mk_call _ _ (fun p : T.Typing_env.t * T.t => prover (F p) (S p))) ->
    (forall (starts : run_start -> Prop) (s : ocaml_state),
       ok (record_states starts) s -> held (record_states starts) s skind) ->
    (forall starts : run_start -> Prop,
       conv_keeps (record_states starts) cn cs card f_imm f_i8 f_i16 f_i32
         f_i64 f_ni t_imm t_i8 t_i16 t_i32 t_i64 t_ni) ->
    conv_cases_states cs skind src_m prover simplify.
  Proof.
    intros Hl Hkh HCK starts Rs Xs Dn tnm nmr Vs kind_of HL HHa HHe HVs HTs HNK
      HD HE HNB HI HR HS dst dst_m dacc term arg arg_ty
      x good good' tenv x_m arg_m Hdst u d Hprim Hm n s0 Hok0 Hstart Hheld.
    destruct Hstart as (Henv & Hterm & Hx).
    destruct (HCK starts) as (Kc & Kimm & Ki8 & Ki16 & Ki32 & Ki64 & Kni).
    pose proof Hm as Hm'.
    destruct Hm'
      as (Hwf & Hfresh & Hfits & Htyfits & Hfv & Hruns & Hgv & Htags & Hgk).
    pose proof (Lr starts) as L.
    held_split L.
    pose proof (Hkh starts s0 Hok0) as Hk0.
    pose proof (prover_keeps_of_list starts cs prover Hl) as HPK.
    unfold U.Make_simplify_int_conv.simplify.
    walk L (keeps_kind_equal starts skind dst) as same s1.
    destruct same; cbv iota.
    - (* The kinds one: the argument. *)
      walk L (keeps_add_variable starts dacc x arg_ty) as dacc' s2.
      walk L (keeps_create_simple starts arg) with (sm_make_simple _ HS arg)
        as t s3 Ht.
      subst t.
      walk_end L (keeps_create starts (SimplifyPort.decl.Flambda.Simple arg)
        false
                    dacc')
        with (rm_make_result _ HR (SimplifyPort.decl.Flambda.Simple arg) false
                dacc') as r s4 Hr.
      right; left. exact (made_argument arg r dacc' Hr).

    - (* The kinds differ. *)
      walk_assoc.
      walk L (keeps_da_typing_env starts dacc) as te s2.
      walk L (HPK te arg_ty) as answer s3.
      destruct answer as [is_ | | ]; cbv beta iota.
      + (* Known_result: the term kept. *)
        match goal with
        | H : held _ s3 (T.Known_result is_) |- _ =>
            pose proof (known_set_held starts cs s3 is_ ltac:(assumption) H)
              as His
        end.
        unfold seq. walk_assoc.
        walk L (Kc is_) as c s4.
        apply wp_assert_step. intros _. cbv beta zeta. walk_assoc.
        walk L (keeps_da_denv starts dacc) as denv s5.
        walk L (keeps_machine_width starts denv) as mw s6.
        destruct dst; try discriminate Hdst; cbv iota;
          unfold U.Make_simplify_int_conv.simplify_For_kind_result; cbv beta.
        * walk L (Kimm mw is_) as res s9.
          walk L (keeps_these_tagged_immediates starts res) as ty s10.
          walk L (keeps_add_variable starts dacc x ty) as dacc' s11.
          walk_end L (keeps_create starts term true dacc')
            with (rm_make_result _ HR term true dacc') as r s12 Hr.
          right; right; left. exact (made_computed term r dacc' Hprim Hr).
        * walk L (Kimm mw is_) as res s9.
          walk L (keeps_these_naked_immediates starts res) as ty s10.
          walk L (keeps_add_variable starts dacc x ty) as dacc' s11.
          walk_end L (keeps_create starts term true dacc')
            with (rm_make_result _ HR term true dacc') as r s12 Hr.
          right; right; left. exact (made_computed term r dacc' Hprim Hr).
        * walk L (Ki8 is_) as res s9.
          walk L (keeps_these_naked_int8s starts res) as ty s10.
          walk L (keeps_add_variable starts dacc x ty) as dacc' s11.
          walk_end L (keeps_create starts term true dacc')
            with (rm_make_result _ HR term true dacc') as r s12 Hr.
          right; right; left. exact (made_computed term r dacc' Hprim Hr).
        * walk L (Ki16 is_) as res s9.
          walk L (keeps_these_naked_int16s starts res) as ty s10.
          walk L (keeps_add_variable starts dacc x ty) as dacc' s11.
          walk_end L (keeps_create starts term true dacc')
            with (rm_make_result _ HR term true dacc') as r s12 Hr.
          right; right; left. exact (made_computed term r dacc' Hprim Hr).
        * walk L (Ki32 is_) as res s9.
          walk L (keeps_these_naked_int32s starts res) as ty s10.
          walk L (keeps_add_variable starts dacc x ty) as dacc' s11.
          walk_end L (keeps_create starts term true dacc')
            with (rm_make_result _ HR term true dacc') as r s12 Hr.
          right; right; left. exact (made_computed term r dacc' Hprim Hr).
        * walk L (Ki64 is_) as res s9.
          walk L (keeps_these_naked_int64s starts res) as ty s10.
          walk L (keeps_add_variable starts dacc x ty) as dacc' s11.
          walk_end L (keeps_create starts term true dacc')
            with (rm_make_result _ HR term true dacc') as r s12 Hr.
          right; right; left. exact (made_computed term r dacc' Hprim Hr).
        * walk_assoc.
          walk L (keeps_da_denv starts dacc) as denv' s7.
          walk L (keeps_machine_width starts denv') as mw' s8.
          walk L (Kni mw' is_) as res s9.
          walk L (keeps_these_naked_nativeints starts res) as ty s10.
          walk L (keeps_add_variable starts dacc x ty) as dacc' s11.
          walk_end L (keeps_create starts term true dacc')
            with (rm_make_result _ HR term true dacc') as r s12 Hr.
          right; right; left. exact (made_computed term r dacc' Hprim Hr).

      + (* Need_meet: the walk of rows 92 to 99, at this run's states. *)
        walk L (keeps_to_kind starts dst) with (nb_to_kind _ _ HNB dst)
          as rk s4 Hrk.
        pose proof (conv_kind rk dst src_m dst_m Hrk Hdst) as E.
        pose (K_m := SimplifyUnaryBindsSpec.unary_kind (conv_u src_m dst_m)).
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
          rewrite E in Hty.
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
            - split; [apply Henv; [assumption | stays_chain L | held_solve L] |
              ].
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
        eapply (wp_end _ _ _ _ _ _ _ (keeps_create_unknown starts dacc x rk
          term));
          [ walk_side L | walk_side L
          | apply (if_returns_ok_and _ _ _ _ _
                     (nb_create_unknown_adds _ _ HNB dacc x rk term Q HQ)
                     (nb_flag _ _ HNB dacc x rk term));
            walk_side L | ].
        intros r s6 Hc Hok6 Hh6 Hg6 Hst6. cbv beta in Hc.
        destruct Hc as ((dacc' & Hr & HQ6) & Hflag).
        destruct (HQ6 ltac:(stays_chain L)) as (tenv' & Hr' & Hls).
        assert (Hterm6 : term_reads_as (Rs s6) term d)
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
        split; [exact (Hterm6 _ Hsn) | ].
        split; [intros statics hp hp' rd rd' vars v _ Hrun; exact Hrun | ].
        rewrite Hdacc. exact (conj Hr' Hls).

      + (* Invalid. *)
        walk_end L (keeps_create_invalid starts dacc)
          with (im_make_invalid _ HI dacc) as r s4 Hr.
        right; right; right. exact Hr.
  Qed.

End Conv.

(* ======================================================================== *)
(* 3. The 28 rows                                                           *)
(* ======================================================================== *)

Theorem int_conv_tagged_binds_states : int_conv_tagged_binds_states_statement.
Proof.
  exact
    (conv_binds_gen (dcode_of NAI.For_tagged_immediates.Num.t) (dcode_of
      NAI.For_tagged_immediates.Num.Set_.t)
       NAI.For_tagged_immediates.Num.Set_.cardinal
       NAI.For_tagged_immediates.Num.Set_.fold
       NAI.For_tagged_immediates.Num.Set_.fold
       NAI.For_tagged_immediates.Num.Set_.fold
       NAI.For_tagged_immediates.Num.Set_.fold
       NAI.For_tagged_immediates.Num.Set_.fold
       NAI.For_tagged_immediates.Num.Set_.fold
       NAI.For_tagged_immediates.Num.Set_.fold
       NAI.For_tagged_immediates.Num.Set_.fold
       NAI.For_tagged_immediates.Num.to_immediate
       NAI.For_tagged_immediates.Num.to_naked_float32
       NAI.For_tagged_immediates.Num.to_naked_float
       NAI.For_tagged_immediates.Num.to_naked_int8
       NAI.For_tagged_immediates.Num.to_naked_int16
       NAI.For_tagged_immediates.Num.to_naked_int32
       NAI.For_tagged_immediates.Num.to_naked_int64
       NAI.For_tagged_immediates.Num.to_naked_nativeint
       NAI.For_tagged_immediates.standard_int_or_float_kind
         NAI.For_tagged_immediates.unboxed_prover
       Standard_tagged_immediate listed_prover_tagged held_kind_tagged).
Qed.

Theorem int_conv_naked_imm_binds_states : int_conv_naked_imm_binds_states_statement.
Proof.
  exact
    (conv_binds_gen (dcode_of NAI.For_naked_immediates.Num.t) (dcode_of
      NAI.For_naked_immediates.Num.Set_.t)
       NAI.For_naked_immediates.Num.Set_.cardinal
       NAI.For_naked_immediates.Num.Set_.fold
       NAI.For_naked_immediates.Num.Set_.fold
       NAI.For_naked_immediates.Num.Set_.fold
       NAI.For_naked_immediates.Num.Set_.fold
       NAI.For_naked_immediates.Num.Set_.fold
       NAI.For_naked_immediates.Num.Set_.fold
       NAI.For_naked_immediates.Num.Set_.fold
       NAI.For_naked_immediates.Num.Set_.fold
       NAI.For_naked_immediates.Num.to_immediate
       NAI.For_naked_immediates.Num.to_naked_float32
       NAI.For_naked_immediates.Num.to_naked_float
       NAI.For_naked_immediates.Num.to_naked_int8
       NAI.For_naked_immediates.Num.to_naked_int16
       NAI.For_naked_immediates.Num.to_naked_int32
       NAI.For_naked_immediates.Num.to_naked_int64
       NAI.For_naked_immediates.Num.to_naked_nativeint
       NAI.For_naked_immediates.standard_int_or_float_kind
         NAI.For_naked_immediates.unboxed_prover
       Standard_naked_immediate listed_prover_naked_imm held_kind_naked_imm).
Qed.

Theorem int_conv_int8_binds_states : int_conv_int8_binds_states_statement.
Proof.
  exact
    (conv_binds_gen (dcode_of NAI.For_int8s.Num.t) (dcode_of
      NAI.For_int8s.Num.Set_.t)
       NAI.For_int8s.Num.Set_.cardinal
       NAI.For_int8s.Num.Set_.fold
       NAI.For_int8s.Num.Set_.fold
       NAI.For_int8s.Num.Set_.fold
       NAI.For_int8s.Num.Set_.fold
       NAI.For_int8s.Num.Set_.fold
       NAI.For_int8s.Num.Set_.fold
       NAI.For_int8s.Num.Set_.fold
       NAI.For_int8s.Num.Set_.fold
       NAI.For_int8s.Num.to_immediate
       NAI.For_int8s.Num.to_naked_float32
       NAI.For_int8s.Num.to_naked_float
       NAI.For_int8s.Num.to_naked_int8
       NAI.For_int8s.Num.to_naked_int16
       NAI.For_int8s.Num.to_naked_int32
       NAI.For_int8s.Num.to_naked_int64
       NAI.For_int8s.Num.to_naked_nativeint
       NAI.For_int8s.standard_int_or_float_kind NAI.For_int8s.unboxed_prover
       Standard_naked_int8 listed_prover_int8 held_kind_int8).
Qed.

Theorem int_conv_int16_binds_states : int_conv_int16_binds_states_statement.
Proof.
  exact
    (conv_binds_gen (dcode_of NAI.For_int16s.Num.t) (dcode_of
      NAI.For_int16s.Num.Set_.t)
       NAI.For_int16s.Num.Set_.cardinal
       NAI.For_int16s.Num.Set_.fold
       NAI.For_int16s.Num.Set_.fold
       NAI.For_int16s.Num.Set_.fold
       NAI.For_int16s.Num.Set_.fold
       NAI.For_int16s.Num.Set_.fold
       NAI.For_int16s.Num.Set_.fold
       NAI.For_int16s.Num.Set_.fold
       NAI.For_int16s.Num.Set_.fold
       NAI.For_int16s.Num.to_immediate
       NAI.For_int16s.Num.to_naked_float32
       NAI.For_int16s.Num.to_naked_float
       NAI.For_int16s.Num.to_naked_int8
       NAI.For_int16s.Num.to_naked_int16
       NAI.For_int16s.Num.to_naked_int32
       NAI.For_int16s.Num.to_naked_int64
       NAI.For_int16s.Num.to_naked_nativeint
       NAI.For_int16s.standard_int_or_float_kind NAI.For_int16s.unboxed_prover
       Standard_naked_int16 listed_prover_int16 held_kind_int16).
Qed.

Theorem int_conv_int32_binds_states : int_conv_int32_binds_states_statement.
Proof.
  exact
    (conv_binds_gen (dcode_of NAI.For_int32s.Num.t) (dcode_of
      NAI.For_int32s.Num.Set_.t)
       NAI.For_int32s.Num.Set_.cardinal
       NAI.For_int32s.Num.Set_.fold
       NAI.For_int32s.Num.Set_.fold
       NAI.For_int32s.Num.Set_.fold
       NAI.For_int32s.Num.Set_.fold
       NAI.For_int32s.Num.Set_.fold
       NAI.For_int32s.Num.Set_.fold
       NAI.For_int32s.Num.Set_.fold
       NAI.For_int32s.Num.Set_.fold
       NAI.For_int32s.Num.to_immediate
       NAI.For_int32s.Num.to_naked_float32
       NAI.For_int32s.Num.to_naked_float
       NAI.For_int32s.Num.to_naked_int8
       NAI.For_int32s.Num.to_naked_int16
       NAI.For_int32s.Num.to_naked_int32
       NAI.For_int32s.Num.to_naked_int64
       NAI.For_int32s.Num.to_naked_nativeint
       NAI.For_int32s.standard_int_or_float_kind NAI.For_int32s.unboxed_prover
       Standard_naked_int32 listed_prover_int32 held_kind_int32).
Qed.

Theorem int_conv_int64_binds_states : int_conv_int64_binds_states_statement.
Proof.
  exact
    (conv_binds_gen (dcode_of NAI.For_int64s.Num.t) (dcode_of
      NAI.For_int64s.Num.Set_.t)
       NAI.For_int64s.Num.Set_.cardinal
       NAI.For_int64s.Num.Set_.fold
       NAI.For_int64s.Num.Set_.fold
       NAI.For_int64s.Num.Set_.fold
       NAI.For_int64s.Num.Set_.fold
       NAI.For_int64s.Num.Set_.fold
       NAI.For_int64s.Num.Set_.fold
       NAI.For_int64s.Num.Set_.fold
       NAI.For_int64s.Num.Set_.fold
       NAI.For_int64s.Num.to_immediate
       NAI.For_int64s.Num.to_naked_float32
       NAI.For_int64s.Num.to_naked_float
       NAI.For_int64s.Num.to_naked_int8
       NAI.For_int64s.Num.to_naked_int16
       NAI.For_int64s.Num.to_naked_int32
       NAI.For_int64s.Num.to_naked_int64
       NAI.For_int64s.Num.to_naked_nativeint
       NAI.For_int64s.standard_int_or_float_kind NAI.For_int64s.unboxed_prover
       Standard_naked_int64 listed_prover_int64 held_kind_int64).
Qed.

Theorem int_conv_nativeint_binds_states : int_conv_nativeint_binds_states_statement.
Proof.
  exact
    (conv_binds_gen (dcode_of NAI.For_nativeints.Num.t) (dcode_of
      NAI.For_nativeints.Num.Set_.t)
       NAI.For_nativeints.Num.Set_.cardinal
       NAI.For_nativeints.Num.Set_.fold
       NAI.For_nativeints.Num.Set_.fold
       NAI.For_nativeints.Num.Set_.fold
       NAI.For_nativeints.Num.Set_.fold
       NAI.For_nativeints.Num.Set_.fold
       NAI.For_nativeints.Num.Set_.fold
       NAI.For_nativeints.Num.Set_.fold
       NAI.For_nativeints.Num.Set_.fold
       NAI.For_nativeints.Num.to_immediate
       NAI.For_nativeints.Num.to_naked_float32
       NAI.For_nativeints.Num.to_naked_float
       NAI.For_nativeints.Num.to_naked_int8
       NAI.For_nativeints.Num.to_naked_int16
       NAI.For_nativeints.Num.to_naked_int32
       NAI.For_nativeints.Num.to_naked_int64
       NAI.For_nativeints.Num.to_naked_nativeint
       NAI.For_nativeints.standard_int_or_float_kind
         NAI.For_nativeints.unboxed_prover
       Standard_naked_nativeint listed_prover_nativeint held_kind_nativeint).
Qed.

Theorem int_conv_tagged_cases_states : int_conv_tagged_cases_states_statement.
Proof.
  exact
    (conv_cases_gen (dcode_of NAI.For_tagged_immediates.Num.t) (dcode_of
      NAI.For_tagged_immediates.Num.Set_.t)
       NAI.For_tagged_immediates.Num.Set_.cardinal
       NAI.For_tagged_immediates.Num.Set_.fold
       NAI.For_tagged_immediates.Num.Set_.fold
       NAI.For_tagged_immediates.Num.Set_.fold
       NAI.For_tagged_immediates.Num.Set_.fold
       NAI.For_tagged_immediates.Num.Set_.fold
       NAI.For_tagged_immediates.Num.Set_.fold
       NAI.For_tagged_immediates.Num.Set_.fold
       NAI.For_tagged_immediates.Num.Set_.fold
       NAI.For_tagged_immediates.Num.to_immediate
       NAI.For_tagged_immediates.Num.to_naked_float32
       NAI.For_tagged_immediates.Num.to_naked_float
       NAI.For_tagged_immediates.Num.to_naked_int8
       NAI.For_tagged_immediates.Num.to_naked_int16
       NAI.For_tagged_immediates.Num.to_naked_int32
       NAI.For_tagged_immediates.Num.to_naked_int64
       NAI.For_tagged_immediates.Num.to_naked_nativeint
       NAI.For_tagged_immediates.standard_int_or_float_kind
         NAI.For_tagged_immediates.unboxed_prover
       Standard_tagged_immediate listed_prover_tagged held_kind_tagged
       conv_keeps_tagged).
Qed.

Theorem int_conv_naked_imm_cases_states : int_conv_naked_imm_cases_states_statement.
Proof.
  exact
    (conv_cases_gen (dcode_of NAI.For_naked_immediates.Num.t) (dcode_of
      NAI.For_naked_immediates.Num.Set_.t)
       NAI.For_naked_immediates.Num.Set_.cardinal
       NAI.For_naked_immediates.Num.Set_.fold
       NAI.For_naked_immediates.Num.Set_.fold
       NAI.For_naked_immediates.Num.Set_.fold
       NAI.For_naked_immediates.Num.Set_.fold
       NAI.For_naked_immediates.Num.Set_.fold
       NAI.For_naked_immediates.Num.Set_.fold
       NAI.For_naked_immediates.Num.Set_.fold
       NAI.For_naked_immediates.Num.Set_.fold
       NAI.For_naked_immediates.Num.to_immediate
       NAI.For_naked_immediates.Num.to_naked_float32
       NAI.For_naked_immediates.Num.to_naked_float
       NAI.For_naked_immediates.Num.to_naked_int8
       NAI.For_naked_immediates.Num.to_naked_int16
       NAI.For_naked_immediates.Num.to_naked_int32
       NAI.For_naked_immediates.Num.to_naked_int64
       NAI.For_naked_immediates.Num.to_naked_nativeint
       NAI.For_naked_immediates.standard_int_or_float_kind
         NAI.For_naked_immediates.unboxed_prover
       Standard_naked_immediate listed_prover_naked_imm held_kind_naked_imm
       conv_keeps_naked_imm).
Qed.

Theorem int_conv_int8_cases_states : int_conv_int8_cases_states_statement.
Proof.
  exact
    (conv_cases_gen (dcode_of NAI.For_int8s.Num.t) (dcode_of
      NAI.For_int8s.Num.Set_.t)
       NAI.For_int8s.Num.Set_.cardinal
       NAI.For_int8s.Num.Set_.fold
       NAI.For_int8s.Num.Set_.fold
       NAI.For_int8s.Num.Set_.fold
       NAI.For_int8s.Num.Set_.fold
       NAI.For_int8s.Num.Set_.fold
       NAI.For_int8s.Num.Set_.fold
       NAI.For_int8s.Num.Set_.fold
       NAI.For_int8s.Num.Set_.fold
       NAI.For_int8s.Num.to_immediate
       NAI.For_int8s.Num.to_naked_float32
       NAI.For_int8s.Num.to_naked_float
       NAI.For_int8s.Num.to_naked_int8
       NAI.For_int8s.Num.to_naked_int16
       NAI.For_int8s.Num.to_naked_int32
       NAI.For_int8s.Num.to_naked_int64
       NAI.For_int8s.Num.to_naked_nativeint
       NAI.For_int8s.standard_int_or_float_kind NAI.For_int8s.unboxed_prover
       Standard_naked_int8 listed_prover_int8 held_kind_int8
       conv_keeps_int8).
Qed.

Theorem int_conv_int16_cases_states : int_conv_int16_cases_states_statement.
Proof.
  exact
    (conv_cases_gen (dcode_of NAI.For_int16s.Num.t) (dcode_of
      NAI.For_int16s.Num.Set_.t)
       NAI.For_int16s.Num.Set_.cardinal
       NAI.For_int16s.Num.Set_.fold
       NAI.For_int16s.Num.Set_.fold
       NAI.For_int16s.Num.Set_.fold
       NAI.For_int16s.Num.Set_.fold
       NAI.For_int16s.Num.Set_.fold
       NAI.For_int16s.Num.Set_.fold
       NAI.For_int16s.Num.Set_.fold
       NAI.For_int16s.Num.Set_.fold
       NAI.For_int16s.Num.to_immediate
       NAI.For_int16s.Num.to_naked_float32
       NAI.For_int16s.Num.to_naked_float
       NAI.For_int16s.Num.to_naked_int8
       NAI.For_int16s.Num.to_naked_int16
       NAI.For_int16s.Num.to_naked_int32
       NAI.For_int16s.Num.to_naked_int64
       NAI.For_int16s.Num.to_naked_nativeint
       NAI.For_int16s.standard_int_or_float_kind NAI.For_int16s.unboxed_prover
       Standard_naked_int16 listed_prover_int16 held_kind_int16
       conv_keeps_int16).
Qed.

Theorem int_conv_int32_cases_states : int_conv_int32_cases_states_statement.
Proof.
  exact
    (conv_cases_gen (dcode_of NAI.For_int32s.Num.t) (dcode_of
      NAI.For_int32s.Num.Set_.t)
       NAI.For_int32s.Num.Set_.cardinal
       NAI.For_int32s.Num.Set_.fold
       NAI.For_int32s.Num.Set_.fold
       NAI.For_int32s.Num.Set_.fold
       NAI.For_int32s.Num.Set_.fold
       NAI.For_int32s.Num.Set_.fold
       NAI.For_int32s.Num.Set_.fold
       NAI.For_int32s.Num.Set_.fold
       NAI.For_int32s.Num.Set_.fold
       NAI.For_int32s.Num.to_immediate
       NAI.For_int32s.Num.to_naked_float32
       NAI.For_int32s.Num.to_naked_float
       NAI.For_int32s.Num.to_naked_int8
       NAI.For_int32s.Num.to_naked_int16
       NAI.For_int32s.Num.to_naked_int32
       NAI.For_int32s.Num.to_naked_int64
       NAI.For_int32s.Num.to_naked_nativeint
       NAI.For_int32s.standard_int_or_float_kind NAI.For_int32s.unboxed_prover
       Standard_naked_int32 listed_prover_int32 held_kind_int32
       conv_keeps_int32).
Qed.

Theorem int_conv_int64_cases_states : int_conv_int64_cases_states_statement.
Proof.
  exact
    (conv_cases_gen (dcode_of NAI.For_int64s.Num.t) (dcode_of
      NAI.For_int64s.Num.Set_.t)
       NAI.For_int64s.Num.Set_.cardinal
       NAI.For_int64s.Num.Set_.fold
       NAI.For_int64s.Num.Set_.fold
       NAI.For_int64s.Num.Set_.fold
       NAI.For_int64s.Num.Set_.fold
       NAI.For_int64s.Num.Set_.fold
       NAI.For_int64s.Num.Set_.fold
       NAI.For_int64s.Num.Set_.fold
       NAI.For_int64s.Num.Set_.fold
       NAI.For_int64s.Num.to_immediate
       NAI.For_int64s.Num.to_naked_float32
       NAI.For_int64s.Num.to_naked_float
       NAI.For_int64s.Num.to_naked_int8
       NAI.For_int64s.Num.to_naked_int16
       NAI.For_int64s.Num.to_naked_int32
       NAI.For_int64s.Num.to_naked_int64
       NAI.For_int64s.Num.to_naked_nativeint
       NAI.For_int64s.standard_int_or_float_kind NAI.For_int64s.unboxed_prover
       Standard_naked_int64 listed_prover_int64 held_kind_int64
       conv_keeps_int64).
Qed.

Theorem int_conv_nativeint_cases_states : int_conv_nativeint_cases_states_statement.
Proof.
  exact
    (conv_cases_gen (dcode_of NAI.For_nativeints.Num.t) (dcode_of
      NAI.For_nativeints.Num.Set_.t)
       NAI.For_nativeints.Num.Set_.cardinal
       NAI.For_nativeints.Num.Set_.fold
       NAI.For_nativeints.Num.Set_.fold
       NAI.For_nativeints.Num.Set_.fold
       NAI.For_nativeints.Num.Set_.fold
       NAI.For_nativeints.Num.Set_.fold
       NAI.For_nativeints.Num.Set_.fold
       NAI.For_nativeints.Num.Set_.fold
       NAI.For_nativeints.Num.Set_.fold
       NAI.For_nativeints.Num.to_immediate
       NAI.For_nativeints.Num.to_naked_float32
       NAI.For_nativeints.Num.to_naked_float
       NAI.For_nativeints.Num.to_naked_int8
       NAI.For_nativeints.Num.to_naked_int16
       NAI.For_nativeints.Num.to_naked_int32
       NAI.For_nativeints.Num.to_naked_int64
       NAI.For_nativeints.Num.to_naked_nativeint
       NAI.For_nativeints.standard_int_or_float_kind
         NAI.For_nativeints.unboxed_prover
       Standard_naked_nativeint listed_prover_nativeint held_kind_nativeint
       conv_keeps_nativeint).
Qed.

Theorem int_conv_tagged_correct_states : int_conv_tagged_correct_states_statement.
Proof.
  exact
    (conv_correct_gen (dcode_of NAI.For_tagged_immediates.Num.t) (dcode_of
      NAI.For_tagged_immediates.Num.Set_.t)
       NAI.For_tagged_immediates.Num.Set_.cardinal
       NAI.For_tagged_immediates.Num.Set_.fold
       NAI.For_tagged_immediates.Num.Set_.fold
       NAI.For_tagged_immediates.Num.Set_.fold
       NAI.For_tagged_immediates.Num.Set_.fold
       NAI.For_tagged_immediates.Num.Set_.fold
       NAI.For_tagged_immediates.Num.Set_.fold
       NAI.For_tagged_immediates.Num.Set_.fold
       NAI.For_tagged_immediates.Num.Set_.fold
       NAI.For_tagged_immediates.Num.to_immediate
       NAI.For_tagged_immediates.Num.to_naked_float32
       NAI.For_tagged_immediates.Num.to_naked_float
       NAI.For_tagged_immediates.Num.to_naked_int8
       NAI.For_tagged_immediates.Num.to_naked_int16
       NAI.For_tagged_immediates.Num.to_naked_int32
       NAI.For_tagged_immediates.Num.to_naked_int64
       NAI.For_tagged_immediates.Num.to_naked_nativeint
       NAI.For_tagged_immediates.standard_int_or_float_kind
         NAI.For_tagged_immediates.unboxed_prover
       Standard_tagged_immediate listed_prover_tagged held_kind_tagged
       conv_keeps_tagged).
Qed.

Theorem int_conv_naked_imm_correct_states : int_conv_naked_imm_correct_states_statement.
Proof.
  exact
    (conv_correct_gen (dcode_of NAI.For_naked_immediates.Num.t) (dcode_of
      NAI.For_naked_immediates.Num.Set_.t)
       NAI.For_naked_immediates.Num.Set_.cardinal
       NAI.For_naked_immediates.Num.Set_.fold
       NAI.For_naked_immediates.Num.Set_.fold
       NAI.For_naked_immediates.Num.Set_.fold
       NAI.For_naked_immediates.Num.Set_.fold
       NAI.For_naked_immediates.Num.Set_.fold
       NAI.For_naked_immediates.Num.Set_.fold
       NAI.For_naked_immediates.Num.Set_.fold
       NAI.For_naked_immediates.Num.Set_.fold
       NAI.For_naked_immediates.Num.to_immediate
       NAI.For_naked_immediates.Num.to_naked_float32
       NAI.For_naked_immediates.Num.to_naked_float
       NAI.For_naked_immediates.Num.to_naked_int8
       NAI.For_naked_immediates.Num.to_naked_int16
       NAI.For_naked_immediates.Num.to_naked_int32
       NAI.For_naked_immediates.Num.to_naked_int64
       NAI.For_naked_immediates.Num.to_naked_nativeint
       NAI.For_naked_immediates.standard_int_or_float_kind
         NAI.For_naked_immediates.unboxed_prover
       Standard_naked_immediate listed_prover_naked_imm held_kind_naked_imm
       conv_keeps_naked_imm).
Qed.

Theorem int_conv_int8_correct_states : int_conv_int8_correct_states_statement.
Proof.
  exact
    (conv_correct_gen (dcode_of NAI.For_int8s.Num.t) (dcode_of
      NAI.For_int8s.Num.Set_.t)
       NAI.For_int8s.Num.Set_.cardinal
       NAI.For_int8s.Num.Set_.fold
       NAI.For_int8s.Num.Set_.fold
       NAI.For_int8s.Num.Set_.fold
       NAI.For_int8s.Num.Set_.fold
       NAI.For_int8s.Num.Set_.fold
       NAI.For_int8s.Num.Set_.fold
       NAI.For_int8s.Num.Set_.fold
       NAI.For_int8s.Num.Set_.fold
       NAI.For_int8s.Num.to_immediate
       NAI.For_int8s.Num.to_naked_float32
       NAI.For_int8s.Num.to_naked_float
       NAI.For_int8s.Num.to_naked_int8
       NAI.For_int8s.Num.to_naked_int16
       NAI.For_int8s.Num.to_naked_int32
       NAI.For_int8s.Num.to_naked_int64
       NAI.For_int8s.Num.to_naked_nativeint
       NAI.For_int8s.standard_int_or_float_kind NAI.For_int8s.unboxed_prover
       Standard_naked_int8 listed_prover_int8 held_kind_int8
       conv_keeps_int8).
Qed.

Theorem int_conv_int16_correct_states : int_conv_int16_correct_states_statement.
Proof.
  exact
    (conv_correct_gen (dcode_of NAI.For_int16s.Num.t) (dcode_of
      NAI.For_int16s.Num.Set_.t)
       NAI.For_int16s.Num.Set_.cardinal
       NAI.For_int16s.Num.Set_.fold
       NAI.For_int16s.Num.Set_.fold
       NAI.For_int16s.Num.Set_.fold
       NAI.For_int16s.Num.Set_.fold
       NAI.For_int16s.Num.Set_.fold
       NAI.For_int16s.Num.Set_.fold
       NAI.For_int16s.Num.Set_.fold
       NAI.For_int16s.Num.Set_.fold
       NAI.For_int16s.Num.to_immediate
       NAI.For_int16s.Num.to_naked_float32
       NAI.For_int16s.Num.to_naked_float
       NAI.For_int16s.Num.to_naked_int8
       NAI.For_int16s.Num.to_naked_int16
       NAI.For_int16s.Num.to_naked_int32
       NAI.For_int16s.Num.to_naked_int64
       NAI.For_int16s.Num.to_naked_nativeint
       NAI.For_int16s.standard_int_or_float_kind NAI.For_int16s.unboxed_prover
       Standard_naked_int16 listed_prover_int16 held_kind_int16
       conv_keeps_int16).
Qed.

Theorem int_conv_int32_correct_states : int_conv_int32_correct_states_statement.
Proof.
  exact
    (conv_correct_gen (dcode_of NAI.For_int32s.Num.t) (dcode_of
      NAI.For_int32s.Num.Set_.t)
       NAI.For_int32s.Num.Set_.cardinal
       NAI.For_int32s.Num.Set_.fold
       NAI.For_int32s.Num.Set_.fold
       NAI.For_int32s.Num.Set_.fold
       NAI.For_int32s.Num.Set_.fold
       NAI.For_int32s.Num.Set_.fold
       NAI.For_int32s.Num.Set_.fold
       NAI.For_int32s.Num.Set_.fold
       NAI.For_int32s.Num.Set_.fold
       NAI.For_int32s.Num.to_immediate
       NAI.For_int32s.Num.to_naked_float32
       NAI.For_int32s.Num.to_naked_float
       NAI.For_int32s.Num.to_naked_int8
       NAI.For_int32s.Num.to_naked_int16
       NAI.For_int32s.Num.to_naked_int32
       NAI.For_int32s.Num.to_naked_int64
       NAI.For_int32s.Num.to_naked_nativeint
       NAI.For_int32s.standard_int_or_float_kind NAI.For_int32s.unboxed_prover
       Standard_naked_int32 listed_prover_int32 held_kind_int32
       conv_keeps_int32).
Qed.

Theorem int_conv_int64_correct_states : int_conv_int64_correct_states_statement.
Proof.
  exact
    (conv_correct_gen (dcode_of NAI.For_int64s.Num.t) (dcode_of
      NAI.For_int64s.Num.Set_.t)
       NAI.For_int64s.Num.Set_.cardinal
       NAI.For_int64s.Num.Set_.fold
       NAI.For_int64s.Num.Set_.fold
       NAI.For_int64s.Num.Set_.fold
       NAI.For_int64s.Num.Set_.fold
       NAI.For_int64s.Num.Set_.fold
       NAI.For_int64s.Num.Set_.fold
       NAI.For_int64s.Num.Set_.fold
       NAI.For_int64s.Num.Set_.fold
       NAI.For_int64s.Num.to_immediate
       NAI.For_int64s.Num.to_naked_float32
       NAI.For_int64s.Num.to_naked_float
       NAI.For_int64s.Num.to_naked_int8
       NAI.For_int64s.Num.to_naked_int16
       NAI.For_int64s.Num.to_naked_int32
       NAI.For_int64s.Num.to_naked_int64
       NAI.For_int64s.Num.to_naked_nativeint
       NAI.For_int64s.standard_int_or_float_kind NAI.For_int64s.unboxed_prover
       Standard_naked_int64 listed_prover_int64 held_kind_int64
       conv_keeps_int64).
Qed.

Theorem int_conv_nativeint_correct_states : int_conv_nativeint_correct_states_statement.
Proof.
  exact
    (conv_correct_gen (dcode_of NAI.For_nativeints.Num.t) (dcode_of
      NAI.For_nativeints.Num.Set_.t)
       NAI.For_nativeints.Num.Set_.cardinal
       NAI.For_nativeints.Num.Set_.fold
       NAI.For_nativeints.Num.Set_.fold
       NAI.For_nativeints.Num.Set_.fold
       NAI.For_nativeints.Num.Set_.fold
       NAI.For_nativeints.Num.Set_.fold
       NAI.For_nativeints.Num.Set_.fold
       NAI.For_nativeints.Num.Set_.fold
       NAI.For_nativeints.Num.Set_.fold
       NAI.For_nativeints.Num.to_immediate
       NAI.For_nativeints.Num.to_naked_float32
       NAI.For_nativeints.Num.to_naked_float
       NAI.For_nativeints.Num.to_naked_int8
       NAI.For_nativeints.Num.to_naked_int16
       NAI.For_nativeints.Num.to_naked_int32
       NAI.For_nativeints.Num.to_naked_int64
       NAI.For_nativeints.Num.to_naked_nativeint
       NAI.For_nativeints.standard_int_or_float_kind
         NAI.For_nativeints.unboxed_prover
       Standard_naked_nativeint listed_prover_nativeint held_kind_nativeint
       conv_keeps_nativeint).
Qed.

Theorem int_conv_tagged_unknown_states : int_conv_tagged_unknown_states_statement.
Proof.
  exact
    (conv_unknown_gen (dcode_of NAI.For_tagged_immediates.Num.t) (dcode_of
      NAI.For_tagged_immediates.Num.Set_.t)
       NAI.For_tagged_immediates.Num.Set_.cardinal
       NAI.For_tagged_immediates.Num.Set_.fold
       NAI.For_tagged_immediates.Num.Set_.fold
       NAI.For_tagged_immediates.Num.Set_.fold
       NAI.For_tagged_immediates.Num.Set_.fold
       NAI.For_tagged_immediates.Num.Set_.fold
       NAI.For_tagged_immediates.Num.Set_.fold
       NAI.For_tagged_immediates.Num.Set_.fold
       NAI.For_tagged_immediates.Num.Set_.fold
       NAI.For_tagged_immediates.Num.to_immediate
       NAI.For_tagged_immediates.Num.to_naked_float32
       NAI.For_tagged_immediates.Num.to_naked_float
       NAI.For_tagged_immediates.Num.to_naked_int8
       NAI.For_tagged_immediates.Num.to_naked_int16
       NAI.For_tagged_immediates.Num.to_naked_int32
       NAI.For_tagged_immediates.Num.to_naked_int64
       NAI.For_tagged_immediates.Num.to_naked_nativeint
       NAI.For_tagged_immediates.standard_int_or_float_kind
         NAI.For_tagged_immediates.unboxed_prover
       Standard_tagged_immediate listed_prover_tagged held_kind_tagged).
Qed.

Theorem int_conv_naked_imm_unknown_states : int_conv_naked_imm_unknown_states_statement.
Proof.
  exact
    (conv_unknown_gen (dcode_of NAI.For_naked_immediates.Num.t) (dcode_of
      NAI.For_naked_immediates.Num.Set_.t)
       NAI.For_naked_immediates.Num.Set_.cardinal
       NAI.For_naked_immediates.Num.Set_.fold
       NAI.For_naked_immediates.Num.Set_.fold
       NAI.For_naked_immediates.Num.Set_.fold
       NAI.For_naked_immediates.Num.Set_.fold
       NAI.For_naked_immediates.Num.Set_.fold
       NAI.For_naked_immediates.Num.Set_.fold
       NAI.For_naked_immediates.Num.Set_.fold
       NAI.For_naked_immediates.Num.Set_.fold
       NAI.For_naked_immediates.Num.to_immediate
       NAI.For_naked_immediates.Num.to_naked_float32
       NAI.For_naked_immediates.Num.to_naked_float
       NAI.For_naked_immediates.Num.to_naked_int8
       NAI.For_naked_immediates.Num.to_naked_int16
       NAI.For_naked_immediates.Num.to_naked_int32
       NAI.For_naked_immediates.Num.to_naked_int64
       NAI.For_naked_immediates.Num.to_naked_nativeint
       NAI.For_naked_immediates.standard_int_or_float_kind
         NAI.For_naked_immediates.unboxed_prover
       Standard_naked_immediate listed_prover_naked_imm held_kind_naked_imm).
Qed.

Theorem int_conv_int8_unknown_states : int_conv_int8_unknown_states_statement.
Proof.
  exact
    (conv_unknown_gen (dcode_of NAI.For_int8s.Num.t) (dcode_of
      NAI.For_int8s.Num.Set_.t)
       NAI.For_int8s.Num.Set_.cardinal
       NAI.For_int8s.Num.Set_.fold
       NAI.For_int8s.Num.Set_.fold
       NAI.For_int8s.Num.Set_.fold
       NAI.For_int8s.Num.Set_.fold
       NAI.For_int8s.Num.Set_.fold
       NAI.For_int8s.Num.Set_.fold
       NAI.For_int8s.Num.Set_.fold
       NAI.For_int8s.Num.Set_.fold
       NAI.For_int8s.Num.to_immediate
       NAI.For_int8s.Num.to_naked_float32
       NAI.For_int8s.Num.to_naked_float
       NAI.For_int8s.Num.to_naked_int8
       NAI.For_int8s.Num.to_naked_int16
       NAI.For_int8s.Num.to_naked_int32
       NAI.For_int8s.Num.to_naked_int64
       NAI.For_int8s.Num.to_naked_nativeint
       NAI.For_int8s.standard_int_or_float_kind NAI.For_int8s.unboxed_prover
       Standard_naked_int8 listed_prover_int8 held_kind_int8).
Qed.

Theorem int_conv_int16_unknown_states : int_conv_int16_unknown_states_statement.
Proof.
  exact
    (conv_unknown_gen (dcode_of NAI.For_int16s.Num.t) (dcode_of
      NAI.For_int16s.Num.Set_.t)
       NAI.For_int16s.Num.Set_.cardinal
       NAI.For_int16s.Num.Set_.fold
       NAI.For_int16s.Num.Set_.fold
       NAI.For_int16s.Num.Set_.fold
       NAI.For_int16s.Num.Set_.fold
       NAI.For_int16s.Num.Set_.fold
       NAI.For_int16s.Num.Set_.fold
       NAI.For_int16s.Num.Set_.fold
       NAI.For_int16s.Num.Set_.fold
       NAI.For_int16s.Num.to_immediate
       NAI.For_int16s.Num.to_naked_float32
       NAI.For_int16s.Num.to_naked_float
       NAI.For_int16s.Num.to_naked_int8
       NAI.For_int16s.Num.to_naked_int16
       NAI.For_int16s.Num.to_naked_int32
       NAI.For_int16s.Num.to_naked_int64
       NAI.For_int16s.Num.to_naked_nativeint
       NAI.For_int16s.standard_int_or_float_kind NAI.For_int16s.unboxed_prover
       Standard_naked_int16 listed_prover_int16 held_kind_int16).
Qed.

Theorem int_conv_int32_unknown_states : int_conv_int32_unknown_states_statement.
Proof.
  exact
    (conv_unknown_gen (dcode_of NAI.For_int32s.Num.t) (dcode_of
      NAI.For_int32s.Num.Set_.t)
       NAI.For_int32s.Num.Set_.cardinal
       NAI.For_int32s.Num.Set_.fold
       NAI.For_int32s.Num.Set_.fold
       NAI.For_int32s.Num.Set_.fold
       NAI.For_int32s.Num.Set_.fold
       NAI.For_int32s.Num.Set_.fold
       NAI.For_int32s.Num.Set_.fold
       NAI.For_int32s.Num.Set_.fold
       NAI.For_int32s.Num.Set_.fold
       NAI.For_int32s.Num.to_immediate
       NAI.For_int32s.Num.to_naked_float32
       NAI.For_int32s.Num.to_naked_float
       NAI.For_int32s.Num.to_naked_int8
       NAI.For_int32s.Num.to_naked_int16
       NAI.For_int32s.Num.to_naked_int32
       NAI.For_int32s.Num.to_naked_int64
       NAI.For_int32s.Num.to_naked_nativeint
       NAI.For_int32s.standard_int_or_float_kind NAI.For_int32s.unboxed_prover
       Standard_naked_int32 listed_prover_int32 held_kind_int32).
Qed.

Theorem int_conv_int64_unknown_states : int_conv_int64_unknown_states_statement.
Proof.
  exact
    (conv_unknown_gen (dcode_of NAI.For_int64s.Num.t) (dcode_of
      NAI.For_int64s.Num.Set_.t)
       NAI.For_int64s.Num.Set_.cardinal
       NAI.For_int64s.Num.Set_.fold
       NAI.For_int64s.Num.Set_.fold
       NAI.For_int64s.Num.Set_.fold
       NAI.For_int64s.Num.Set_.fold
       NAI.For_int64s.Num.Set_.fold
       NAI.For_int64s.Num.Set_.fold
       NAI.For_int64s.Num.Set_.fold
       NAI.For_int64s.Num.Set_.fold
       NAI.For_int64s.Num.to_immediate
       NAI.For_int64s.Num.to_naked_float32
       NAI.For_int64s.Num.to_naked_float
       NAI.For_int64s.Num.to_naked_int8
       NAI.For_int64s.Num.to_naked_int16
       NAI.For_int64s.Num.to_naked_int32
       NAI.For_int64s.Num.to_naked_int64
       NAI.For_int64s.Num.to_naked_nativeint
       NAI.For_int64s.standard_int_or_float_kind NAI.For_int64s.unboxed_prover
       Standard_naked_int64 listed_prover_int64 held_kind_int64).
Qed.

Theorem int_conv_nativeint_unknown_states : int_conv_nativeint_unknown_states_statement.
Proof.
  exact
    (conv_unknown_gen (dcode_of NAI.For_nativeints.Num.t) (dcode_of
      NAI.For_nativeints.Num.Set_.t)
       NAI.For_nativeints.Num.Set_.cardinal
       NAI.For_nativeints.Num.Set_.fold
       NAI.For_nativeints.Num.Set_.fold
       NAI.For_nativeints.Num.Set_.fold
       NAI.For_nativeints.Num.Set_.fold
       NAI.For_nativeints.Num.Set_.fold
       NAI.For_nativeints.Num.Set_.fold
       NAI.For_nativeints.Num.Set_.fold
       NAI.For_nativeints.Num.Set_.fold
       NAI.For_nativeints.Num.to_immediate
       NAI.For_nativeints.Num.to_naked_float32
       NAI.For_nativeints.Num.to_naked_float
       NAI.For_nativeints.Num.to_naked_int8
       NAI.For_nativeints.Num.to_naked_int16
       NAI.For_nativeints.Num.to_naked_int32
       NAI.For_nativeints.Num.to_naked_int64
       NAI.For_nativeints.Num.to_naked_nativeint
       NAI.For_nativeints.standard_int_or_float_kind
         NAI.For_nativeints.unboxed_prover
       Standard_naked_nativeint listed_prover_nativeint held_kind_nativeint).
Qed.
