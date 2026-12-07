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

(* CR mshinwell: lemmas of this file state calls of [simplify] of
   [Binary_arith_like] as its text makes them
   (middle_end/flambda2/simplify/simplify_binary_primitive.ml):
   [finish] is of the end of [check_possible_results], DA.add_variable
   then SPR.create of the term or of the simple (lines 183 to 188);
   [check_end] and [one_side] are of [check_possible_results] and
   [only_one_side_known] with the local functions [result_unknown],
   [result_invalid] and [check_possible_results] as the callbacks that
   the text gives them (lines 143 to 154 and 190); the proof of
   [simplify_ok] gives [one_side] the two tables as the text passes them
   (fun i -> N.op_rhs_unknown ..., fun i -> N.op_lhs_unknown ..., lines
   264 to 272). The assertions [Hsome] of [op_step] and [Hadd] of
   [one_side] write out the body of [always_some] with its operation
   abstracted (line 328) and the add-then-Some tail of the folder with
   its element abstracted (lines 199, 201, 226, 229 and 232). They are
   lemmas of these proofs, not a transcription of that text as a
   function (PROVENANCE.md has the row). This file has the MIT header of
   an original file: are more credits owed? *)

(* THE LEMMAS OF THE PROOF of
  [binary_int_arith_naked_immediate_correct_statement]
   of SimplifyBinaryIntArithKindsCorrectSpec.v; the theorem is in
   SimplifyBinaryIntArithKindsCorrectProofs.v. Nothing here needs
   review: no statement of a unit is here. Nothing is assumed: the
   readings, the groups of claims and the premises of the statement are
   premises of the lemmas. This file follows no file of the compiler: it
   steps through the Rocq text of [Binary_arith_like.simplify] at the
   module by the names of that text, and writes out no function of it.
   The lemmas of the other five kinds are this file with the names of
   their module (one script makes the six). *)

From Stdlib Require Import ZArith Bool List Lia.
From Simplify Require Import Port_monad Kit_laws.
Require Simplify.Simplify_binary_primitive.
Require Simplify.env.Downwards_acc Simplify.env.Downwards_env.
From Simplify.decl Require Bound_var Debuginfo Downwards_acc
  Downwards_env Flambda Flambda2_types Flambda_kind Flambda_primitive
  Number_adjuncts Or_invalid Reg_width_const Simple Simplified_named
  Simplify_primitive_result Target_system Scalar.
From Simplify.contracts Require List.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaPrimitiveSpec FlambdaValueSpec FlambdaSemanticsSpec.
From OxCamlFlambda2 Require FlambdaPrimitive.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar FlambdaTypingEnv
  FlambdaMeetSpec FlambdaProvers FlambdaProversSpec FlambdaTypingEnvSpec
  FlambdaTypeMeaningSpec FlambdaTypeMeaningProofs
  FlambdaSimplifyArithSpec FlambdaSimplifyArithProofs.
From SimplifyAgainstModel Require Import FlambdaModelPrimitiveRunsSpec
  FlambdaModelPrimitiveRunsProofs FlambdaModelIntArithOtherPrimitiveSpec
  FlambdaModelIntArithOtherPrimitiveProofs FlambdaModelArgumentFitsSpec
  FlambdaModelArgumentFitsProofs FlambdaModelArgumentInTermsSpec
  FlambdaModelArgumentInTermsProofs FlambdaModelIntArithKindsSpec
  FlambdaModelIntArithKindsProofs SimplifyMachineSpec SimplifyMachineProofs
  SimplifyCodesSpec SimplifyCodesDecl SimplifyStatesSpec SimplifyStatesProofs
  SimplifyReachedSpec SimplifyReachedProofs SimplifyDeclCallsSpec
  SimplifyTextValuesSpec SimplifyTextCallsSpec SimplifyListTactics
  SimplifyHeldLawsSpec SimplifyHeldLawsProofs SimplifyHeldLawsRecordSpec
  SimplifyHeldLawsRecordProofs SimplifyApplyContProofs
  SimplifyExprContractsSpec
  SimplifyValueTextsStatesSpec SimplifyValueTextsStatesProofs
  FlambdaPortIntArithTableSpec FlambdaPortIntArithTableProofs
  FlambdaPortIntArithTableKindsSpec FlambdaPortIntArithTableKindsProofs
  FlambdaPortIntArithInvalidSpec FlambdaPortIntArithInvalidProofs
  FlambdaPortIntArithInvalidTermProofs
  SimplifyBinaryIntArithKindsCorrectSpec SimplifyListEntriesLemmas
    SimplifyWalkStepsLemmas
  SimplifyBinaryIntArithNakedImmediateKeepsLemmas.
Import ListNotations.

Local Open Scope Z_scope.

Module DAt := Simplify.env.Downwards_acc.
Module DEt := Simplify.env.Downwards_env.
Module BA := SBP.Binary_int_arith_naked_immediate.
Module PR := BA.Possible_result.
Module IO := SBP.Int_ops_for_binary_arith_naked_immediate.
Module NI := NAI.For_naked_immediates.

(* ======================================================================== *)
(* 2. Under the premises of the statement                                   *)
(* ======================================================================== *)

(* A term of Simplify is read as its simplified term. *)
Lemma named_to_term (R : readings) (t : Named.t)
    (sn : SN.simplified_named) (d' : named) :
  is_the_term t sn -> arith_kinds_named_reads R t d' ->
  arith_kinds_term_reads R sn d'.
Proof.
  destruct t; cbn [is_the_term arith_kinds_named_reads]; intros H Hr;
    try contradiction; subst; exact Hr.
Qed.

Section Run.

  Context (starts : run_start -> Prop) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Nk : gnum_readings (dEl num_code_naked_immediates) (dEl
      set_code_naked_immediates)
            (dEl pair_code_naked_immediates)).

  #[local] Abbreviation St := (record_states starts).
  #[local] Abbreviation km := Standard_naked_immediate.
  #[local] Abbreviation w := (int_width Standard_naked_immediate).
  #[local] Abbreviation o := ops_naked_immediates.
  #[local] Abbreviation mw64 := TS.Machine_width.mk_Sixty_four.

  Context (HF : readings_follow St Rs)
    (HX : forall s : ocaml_state, value_text_claims (Xs s))
    (HN : arith_kind_numbers o Nk w) (HS : arith_kind_sets o Nk)
    (HL : lists) (HM : arith_kind_makers o Nk St Rs km)
    (HC : arith_kind_compares) (HH : arith_kind_held o Nk St)
    (HP : arith_kind_prover o Nk St Rs km) (HK : result_kind_is)
    (Hk1 :
       NI.standard_int_or_float_kind = K.Standard_int_or_float.Naked_immediate)
    (Hk2 : NI.standard_int_kind = K.Standard_int.Naked_immediate).

  Lemma L : stays_laws St.
  Proof.
    exact
      (reached_stays_laws list_of_record (simplify_start starts)
         (simplify_seed starts)).
  Qed.

  (* The model's kind of the results. *)
  Lemma result_kind_km :
    kind_of_compiler IO.result_kind = kind_of_standard_int km.
  Proof. unfold IO.result_kind, IO.arg_kind. rewrite HK, Hk1. reflexivity. Qed.

  (* ---------------------------------------------------------------- *)
  (* The tables of one side                                            *)
  (* ---------------------------------------------------------------- *)

  (* What an answer of a table says beside its soundness: a number that
     fits and is held; the negation or the complement of the other
     argument; never a negation of floats. *)
  Definition table_extra (s : ocaml_state) (a : answer NI.Num.t)
      (result : Z -> option Z) : Prop :=
    match a with
    | SBP.Exactly e => n_fits Nk e /\ held St s e
    | SBP.Negation_of_the_other_side =>
      forall j : Z,
        result j = eval_int_arith w FlambdaPrimitive.Sub 0 j
    | SBP.Bitwise_not_of_the_other_side k =>
      k = NI.standard_int_kind
      /\ forall j : Z,
           result j
           = Some (eval_unary_int_arith km FlambdaPrimitive.Not j)
    | SBP.Float_negation_of_the_other_side _ => False
    | SBP.The_other_side | SBP.Cannot_simplify | SBP.Invalid => True
    end.

  Definition table_ok (s : ocaml_state) (a : answer NI.Num.t)
      (result : Z -> option Z) : Prop :=
    answer_is_sound w (n_value Nk) a result /\ table_extra s a result.

  Ltac twalk :=
    repeat
      match goal with
      | |- wp (bind (NI.Num.zero ?mw) _) _ _ _ _ =>
        let z := fresh "z" in
        let Hz := fresh "Hz" in
        let Hzh := fresh "Hzh" in
        apply (wp_pure_keeps St mw (NI.Num.zero mw) _ _ _ _ _
                 (keeps_zero starts mw) (kn_zero _ _ _ HN));
        [ assumption | assumption | intros z Hz Hzh; destruct Hz ]
      | |- wp (bind (NI.Num.one ?mw) _) _ _ _ _ =>
        let z := fresh "z" in
        let Hz := fresh "Hz" in
        let Hzh := fresh "Hzh" in
        apply (wp_pure_keeps St mw (NI.Num.one mw) _ _ _ _ _
                 (keeps_one starts mw) (kn_one _ _ _ HN));
        [ assumption | assumption | intros z Hz Hzh; destruct Hz ]
      | |- wp (bind (NI.Num.minus_one ?mw) _) _ _ _ _ =>
        let z := fresh "z" in
        let Hz := fresh "Hz" in
        let Hzh := fresh "Hzh" in
        apply (wp_pure_keeps St mw (NI.Num.minus_one mw) _ _ _ _ _
                 (keeps_minus_one starts mw) (kn_minus_one _ _ _ HN));
        [ assumption | assumption | intros z Hz Hzh; destruct Hz ]
      | |- wp (bind (NI.Num.equal ?a ?b) _) _ _ _ _ =>
        apply (wp_pure_keeps St (a, b) (NI.Num.equal a b) _ _ _ _ _
                 (keeps_equal starts a b)
                 ((kn_equal _ _ _ HN) a b ltac:(assumption) ltac:(assumption)));
        [ assumption | held_solve L | intros ? -> _ ]
      | |- wp (if (?a =? ?b) && _ then _ else _) _ _ _ _ =>
        destruct (Z.eqb_spec a b); cbn [andb]
      | |- wp (if ?a =? ?b then _ else _) _ _ _ _ =>
        destruct (Z.eqb_spec a b)
      end.

  Ltac tend :=
    apply wp_ret; cbv beta; split; [ reflexivity | ];
    cbn [table_extra int_arith_op_of_port signedness_of_port];
    first
      [ exact I
      | split; assumption
      | let j := fresh "j" in
        let H := fresh "H" in
        try (split; [ try reflexivity | ]);
        intro j;
        repeat match goal with
               | E : n_value Nk ?a = _ |- context [n_value Nk ?a] =>
                 rewrite E
               end;
        pose proof (int_arith_prim_identities km j) as H;
        cbv zeta in H;
        destruct H as (Hmul_l & Hmul_r & Hdiv & Hxor_l & Hxor_r);
        first [ assumption | reflexivity ] ].

  Lemma symmetric_at (sop : IO.symmetric_op) (this : NI.Num.t) (n : nat)
      (s : ocaml_state) :
    ok St s -> held St s mw64 -> held St s this -> n_fits Nk this ->
    let model_op :=
      match sop with
      | IO.Add => FlambdaPrimitive.Add
      | IO.Mul => FlambdaPrimitive.Mul
      | IO.And => FlambdaPrimitive.And
      | IO.Or => FlambdaPrimitive.Or
      | IO.Xor => FlambdaPrimitive.Xor
      end
    in
    wp (IO.symmetric_op_one_side_unknown mw64 sop this)
      (fun a s' =>
         s' = s
         /\ table_extra s a
              (fun j => eval_int_arith w model_op j (n_value Nk this))
         /\ table_extra s a
              (fun j => eval_int_arith w model_op (n_value Nk this) j))
      any_exn n s.
  Proof.
    intros Hok Hmw Hh Hf model_op. subst model_op.
    destruct sop; cbn [IO.symmetric_op_one_side_unknown]; twalk;
      (apply wp_ret; cbv beta; split; [ reflexivity | ]);
      cbn [table_extra];
      first
        [ split; exact I
        | split; split; assumption
        | let j := fresh "j" in
          let H := fresh "H" in
          split;
          [ try (split; [ try reflexivity | ]) | try (split; [ try reflexivity
            | ]) ];
          intro j;
          repeat match goal with
                 | E : n_value Nk ?a = _ |- context [n_value Nk ?a] =>
                   rewrite E
                 end;
          pose proof (int_arith_prim_identities km j) as H;
          cbv zeta in H;
          destruct H as (Hmul_l & Hmul_r & Hdiv & Hxor_l & Hxor_r);
          first [ assumption | reflexivity ] ].
  Qed.


  Ltac tables_end :=
    apply wp_ret; cbv beta; split; [ reflexivity | ];
    cbn [table_extra int_arith_op_of_port signedness_of_port];
    first
      [ exact I
      | split; assumption
      | let j := fresh "j" in
        let H := fresh "H" in
        try (split; [ try reflexivity | ]);
        intro j;
        repeat match goal with
               | E : n_value Nk ?a = _ |- context [n_value Nk ?a] =>
                 rewrite E
               end;
        pose proof (int_arith_prim_identities km j) as H;
        cbv zeta in H;
        destruct H as (Hmul_l & Hmul_r & Hdiv & Hxor_l & Hxor_r);
        first [ assumption | reflexivity ] ].

  Lemma lhs_extra (op : P.binary_int_arith_op) (rhs : NI.Num.t) (n : nat)
      (s : ocaml_state) :
    ok St s -> held St s mw64 -> held St s rhs -> n_fits Nk rhs ->
    wp (IO.op_lhs_unknown mw64 op rhs)
      (fun a s' =>
         s' = s
         /\ table_extra s a
              (fun j =>
                 eval_int_arith w (int_arith_op_of_port op) j
                   (n_value Nk rhs)))
      any_exn n s.
  Proof.
    intros Hok Hmw Hh Hf.
    destruct op as [ | | | sg | sg | | | ]; cbn [IO.op_lhs_unknown];
      try (eapply wp_weaken;
           [ exact (symmetric_at _ rhs n s Hok Hmw Hh Hf)
           | intros a s' (H1 & H2 & _); exact (conj H1 H2)
           | intros; exact I ]);
      try destruct sg; twalk; tables_end.
  Qed.

  Lemma rhs_extra (op : P.binary_int_arith_op) (lhs : NI.Num.t) (n : nat)
      (s : ocaml_state) :
    ok St s -> held St s mw64 -> held St s lhs -> n_fits Nk lhs ->
    wp (IO.op_rhs_unknown mw64 op lhs)
      (fun a s' =>
         s' = s
         /\ table_extra s a
              (fun j =>
                 eval_int_arith w (int_arith_op_of_port op) (n_value Nk lhs)
                   j))
      any_exn n s.
  Proof.
    intros Hok Hmw Hh Hf.
    destruct op as [ | | | sg | sg | | | ]; cbn [IO.op_rhs_unknown];
      try (eapply wp_weaken;
           [ exact (symmetric_at _ lhs n s Hok Hmw Hh Hf)
           | intros a s' (H1 & _ & H2); exact (conj H1 H2)
           | intros; exact I ]);
      try destruct sg; twalk; try tables_end.
    all: apply wp_ret; cbv beta; split; [ reflexivity | exact I ].
  Qed.

  (* THE TWO TABLES, whole: the soundness and the lemmas above. *)
  Lemma lhs_table (op : P.binary_int_arith_op) (rhs : NI.Num.t) (n : nat)
      (s : ocaml_state) :
    ok St s -> held St s mw64 -> held St s rhs -> n_fits Nk rhs ->
    wp (IO.op_lhs_unknown mw64 op rhs)
      (fun a s' =>
         s' = s
         /\ table_ok s a
              (fun j =>
                 eval_int_arith w (int_arith_op_of_port op) j
                   (n_value Nk rhs)))
      any_exn n s.
  Proof.
    intros Hok Hmw Hh Hf.
    pose proof
      (pure_wp _ _ n s
         (naked_op_lhs_unknown_sound km mw64 (n_value Nk) (n_fits Nk)
            (kn_zero _ _ _ HN) (kn_one _ _ _ HN) (kn_minus_one _ _ _ HN)
              (kn_equal _ _ _ HN) op rhs
            Hf)) as Hsound.
    eapply wp_weaken;
      [ exact (wp_and _ _ _ n s Hsound (lhs_extra op rhs n s Hok Hmw Hh Hf))
      | | intros; exact I ].
    intros a s' [[Ha _] [-> Hx]]. split; [ reflexivity | split; assumption ].
  Qed.

  Lemma rhs_table (op : P.binary_int_arith_op) (lhs : NI.Num.t) (n : nat)
      (s : ocaml_state) :
    ok St s -> held St s mw64 -> held St s lhs -> n_fits Nk lhs ->
    wp (IO.op_rhs_unknown mw64 op lhs)
      (fun a s' =>
         s' = s
         /\ table_ok s a
              (fun j =>
                 eval_int_arith w (int_arith_op_of_port op) (n_value Nk lhs)
                   j))
      any_exn n s.
  Proof.
    intros Hok Hmw Hh Hf.
    pose proof
      (pure_wp _ _ n s
         (naked_op_rhs_unknown_sound km mw64 (n_value Nk) (n_fits Nk)
            (kn_zero _ _ _ HN) (kn_one _ _ _ HN) (kn_minus_one _ _ _ HN)
              (kn_equal _ _ _ HN) op lhs
            Hf)) as Hsound.
    eapply wp_weaken;
      [ exact (wp_and _ _ _ n s Hsound (rhs_extra op lhs n s Hok Hmw Hh Hf))
      | | intros; exact I ].
    intros a s' [[Ha _] [-> Hx]]. split; [ reflexivity | split; assumption ].
  Qed.

  (* ---------------------------------------------------------------- *)
  (* The operation on two numbers                                      *)
  (* ---------------------------------------------------------------- *)

  (* What the operation answers on two numbers: a number that fits and
     has as its reading the model's result, or none where the model has
     none. *)
  Definition op_answer (op : P.binary_int_arith_op) (c1 c2 : NI.Num.t)
      (answer : option NI.Num.t) : Prop :=
    match answer with
    | Some e =>
      n_fits Nk e
      /\ eval_int_arith w (int_arith_op_of_port op) (n_value Nk c1)
           (n_value Nk c2)
         = Some (n_value Nk e)
    | None =>
      eval_int_arith w (int_arith_op_of_port op) (n_value Nk c1)
        (n_value Nk c2)
      = None
    end.

  Lemma op_step {B : Type} (mw : TS.Machine_width.t)
      (op : P.binary_int_arith_op) (c1 c2 : NI.Num.t)
      (k : option NI.Num.t -> M B) (Q : B -> ocaml_state -> Prop) (n : nat)
      (s : ocaml_state) :
    ok St s -> held St s (c1, c2) ->
    n_fits Nk c1 -> n_fits Nk c2 ->
    in_range w (n_value Nk c1) = true -> in_range w (n_value Nk c2) = true ->
    (forall (answer : option NI.Num.t) (s' : ocaml_state),
       op_answer op c1 c2 answer -> ok St s' -> held St s' answer ->
       grows St s s' -> stays St s s' -> wp (k answer) Q any_exn n s') ->
    wp (bind (IO.op mw op c1 c2) k) Q any_exn n s.
  Proof.
    intros Hok Hh H1 H2 H3 H4 Hk.
    assert (Hsome :
      forall f : NI.Num.t -> NI.Num.t -> M NI.Num.t,
        call_keeps St (c1, c2) (f c1 c2) ->
        if_returns (f c1 c2)
          (fun c =>
             n_fits Nk c
             /\ eval_int_arith w (int_arith_op_of_port op) (n_value Nk c1)
                  (n_value Nk c2)
                = Some (n_value Nk c)) ->
        wp (bind (bind (f c1 c2) (fun t => ret (Some t))) k) Q any_exn n s).
    { intros f Hkf Hf. apply wp_bind_assoc.
      eapply (wp_step St (c1, c2) (f c1 c2) _ _ _ n s Hkf Hok Hh (Hf n s)).
      intros e s' He Hok' Hhe Hg Hst. apply wp_bind. apply wp_ret.
      apply (Hk (Some e) s' He Hok' Hhe Hg Hst). }
    assert (Hopt :
      forall f : NI.Num.t -> NI.Num.t -> M (option NI.Num.t),
        call_keeps St (c1, c2) (f c1 c2) ->
        if_returns (f c1 c2)
          (fun answer =>
             forall c : NI.Num.t,
               answer = Some c ->
               n_fits Nk c
               /\ eval_int_arith w (int_arith_op_of_port op)
                    (n_value Nk c1) (n_value Nk c2)
                  = Some (n_value Nk c)) ->
        if_returns (f c1 c2)
          (fun answer =>
             answer = None ->
             eval_int_arith w (int_arith_op_of_port op) (n_value Nk c1)
               (n_value Nk c2)
             = None) ->
        wp (bind (f c1 c2) k) Q any_exn n s).
    { intros f Hkf Hf Hn.
      eapply (wp_step2 St (c1, c2) (f c1 c2) _ _ _ _ n s Hkf Hok Hh
                (Hf n s) (Hn n s)).
      intros answer s' Ha Hb Hok' Hha Hg Hst. apply Hk; try assumption.
      destruct answer as [e | ]; [ exact (Ha e eq_refl) | exact (Hb eq_refl) ].
    }
    destruct op as [ | | | sg | sg | | | ]; try destruct sg;
      unfold IO.op; cbv zeta beta.
    - exact (Hsome _ (keeps_add starts c1 c2) ((kn_add _ _ _ HN) c1 c2 H1 H2
      H3 H4)).
    - exact (Hsome _ (keeps_sub starts c1 c2) ((kn_sub _ _ _ HN) c1 c2 H1 H2
      H3 H4)).
    - exact (Hsome _ (keeps_mul starts c1 c2) ((kn_mul _ _ _ HN) c1 c2 H1 H2
      H3 H4)).
    - exact (Hopt _ (keeps_div starts c1 c2) ((kn_div _ _ _ HN) c1 c2 H1 H2 H3
      H4)
               ((kn_div_none _ _ _ HN) c1 c2 H1 H2 H3 H4)).
    - exact (Hopt _ (keeps_udiv starts c1 c2) ((kn_udiv _ _ _ HN) c1 c2 H1 H2
      H3 H4)
               ((kn_udiv_none _ _ _ HN) c1 c2 H1 H2 H3 H4)).
    - exact (Hopt _ (keeps_mod starts c1 c2) ((kn_mod _ _ _ HN) c1 c2 H1 H2 H3
      H4)
               ((kn_mod_none _ _ _ HN) c1 c2 H1 H2 H3 H4)).
    - exact (Hopt _ (keeps_umod starts c1 c2) ((kn_umod _ _ _ HN) c1 c2 H1 H2
      H3 H4)
               ((kn_umod_none _ _ _ HN) c1 c2 H1 H2 H3 H4)).
    - exact (Hsome _ (keeps_and starts c1 c2) ((kn_and _ _ _ HN) c1 c2 H1 H2
      H3 H4)).
    - exact (Hsome _ (keeps_or starts c1 c2) ((kn_or _ _ _ HN) c1 c2 H1 H2 H3
      H4)).
    - exact (Hsome _ (keeps_xor starts c1 c2) ((kn_xor _ _ _ HN) c1 c2 H1 H2
      H3 H4)).
  Qed.

  (* ---------------------------------------------------------------- *)
  (* The set of the possible results                                   *)
  (* ---------------------------------------------------------------- *)

  Section Other.

    (* The argument that is not known. *)
    Context (other : Simple.t).

    (* The negation of the other argument, with its zero held and read
       at the state; its complement. *)
    Definition prim_neg (s : ocaml_state) (p : P.t) : Prop :=
      exists zero : Simple.t,
        p
        = P.Binary (P.Int_arith_ K.Standard_int.Naked_immediate P.Sub) zero
            other
        /\ held St s zero
        /\ simple_reads (Rs s) zero (FlambdaIdentifiers.Const (const_of_int km 0)).

    Definition prim_not (p : P.t) : Prop :=
      p = P.Unary (P.Int_arith K.Standard_int.Naked_immediate P.Not) other.

    (* An element that Simplify may have put in the set, at a state. *)
    Definition pr_ok (s : ocaml_state) (pr : PR.t) : Prop :=
      match pr with
      | PR.Exactly e => n_fits Nk e /\ held St s e
      | PR.Simple v => v = other
      | PR.Prim p => prim_neg s p \/ prim_not p
      end.

    (* What an element says of a number [j] that the other argument may
       be and a result [r] of the operation there. *)
    Definition pr_covers (s : ocaml_state) (pr : PR.t) (j r : Z) : Prop :=
      match pr with
      | PR.Exactly e => n_value Nk e = r
      | PR.Simple v => v = other /\ r = j
      | PR.Prim p =>
        (prim_neg s p
         /\ eval_int_arith w FlambdaPrimitive.Sub 0 j = Some r)
        \/ (prim_not p
            /\ r = eval_unary_int_arith km FlambdaPrimitive.Not j)
      end.

    Lemma prim_neg_later (s s' : ocaml_state) (p : P.t) :
      prim_neg s p -> stays St s s' -> grows St s s' -> prim_neg s' p.
    Proof.
      intros (zero & Hp & Hh & Hr) Hst Hg. exists zero.
      split; [ exact Hp | split ].
      - exact (held_later St s s' zero Hh Hg).
      - exact (simple_reads_later St Rs HF s s' zero _ Hr Hst Hh).
    Qed.

    Lemma pr_ok_later (s s' : ocaml_state) (pr : PR.t) :
      pr_ok s pr -> stays St s s' -> grows St s s' -> pr_ok s' pr.
    Proof.
      intros H Hst Hg. destruct pr as [v | p | e]; cbn [pr_ok] in *.
      - exact H.
      - destruct H as [H | H];
          [ left; exact (prim_neg_later s s' p H Hst Hg) | right; exact H ].
      - destruct H as [Hf Hh]. split; [ exact Hf | ].
        exact (held_later St s s' e Hh Hg).
    Qed.

    Lemma pr_covers_later (s s' : ocaml_state) (pr : PR.t) (j r : Z) :
      pr_covers s pr j r -> stays St s s' -> grows St s s' ->
      pr_covers s' pr j r.
    Proof.
      intros H Hst Hg. destruct pr as [v | p | e]; cbn [pr_covers] in *;
        try exact H.
      destruct H as [[H1 H2] | H]; [ left | right; exact H ].
      split; [ exact (prim_neg_later s s' p H1 Hst Hg) | exact H2 ].
    Qed.

    (* Where the comparison answers 0, the second element says what the
       first says. *)
    Lemma compare_zero (s : ocaml_state) (pr pr' : PR.t) :
      pr_ok s pr' ->
      pure_if_returns (PR.compare pr pr')
        (fun c =>
           c = 0 ->
           forall j r : Z, pr_covers s pr j r -> pr_covers s pr' j r).
    Proof.
      intros Hok.
      destruct pr as [v1 | p1 | e1], pr' as [v2 | p2 | e2];
        cbn [PR.compare];
        try (apply pure_ret; intros Hc; cbv in Hc; discriminate Hc).
      - eapply pure_weaken; [ exact ((kc_simple HC) v1 v2) | ].
        intros c Hc Hc0 j r [_ Hr]. split; [ exact Hok | exact Hr ].
      - eapply pure_weaken; [ exact ((kc_prim HC) p1 p2) | ].
        intros c Hc Hc0 j r H. rewrite <- (Hc Hc0). exact H.
      - eapply pure_weaken; [ exact ((kn_compare _ _ _ HN) e1 e2) | ].
        intros c Hc Hc0 j r H. cbn [pr_covers] in *. rewrite <- (Hc Hc0).
        exact H.
    Qed.

    (* The set after [add]: nothing is lost, nothing else is there, and
       an element says what the new one says. *)
    Lemma add_pure (s : ocaml_state) (pr : PR.t) :
      forall set : PR.Set_.t,
        (forall pr' : PR.t, In pr' set -> pr_ok s pr') ->
        pure_if_returns (PR.Set_.add pr set)
          (fun set' =>
             (forall pr' : PR.t, In pr' set -> In pr' set')
             /\ (forall pr' : PR.t, In pr' set' -> pr' = pr \/ In pr' set)
             /\ (forall j r : Z,
                   pr_covers s pr j r ->
                   exists pr' : PR.t, In pr' set' /\ pr_covers s pr' j r)).
    Proof.
      induction set as [ | pr0 rest IH ]; intros Hok;
        cbn [PR.Set_.add].
      - apply pure_ret. split; [ intros pr' [] | split ].
        + intros pr' [<- | []]. left. reflexivity.
        + intros j r H. exists pr. split; [ left; reflexivity | exact H ].
      - eapply pure_bind;
          [ exact (compare_zero s pr pr0 (Hok pr0 (or_introl eq_refl))) | ].
        intros c Hc.
        destruct (c <? 0).
        + apply pure_ret. split; [ intros pr' H; right; exact H | split ].
          * intros pr' [<- | H]; [ left; reflexivity | right; exact H ].
          * intros j r H. exists pr. split; [ left; reflexivity | exact H ].
        + destruct (Z.eqb_spec c 0) as [Hc0 | Hc0].
          * apply pure_ret. split; [ intros pr' H; exact H | split ].
            -- intros pr' H. right. exact H.
            -- intros j r H. exists pr0.
               split; [ left; reflexivity | exact (Hc Hc0 j r H) ].
          * eapply pure_bind;
              [ exact (IH (fun pr' H => Hok pr' (or_intror H))) | ].
            intros rest' (Hkeep & Hnew & Hcov).
            apply pure_ret. split; [ | split ].
            -- intros pr' [<- | H];
                 [ left; reflexivity | right; exact (Hkeep pr' H) ].
            -- intros pr' [<- | H]; [ right; left; reflexivity | ].
               destruct (Hnew pr' H) as [-> | H'];
                 [ left; reflexivity | right; right; exact H' ].
            -- intros j r H. destruct (Hcov j r H) as (pr' & Hin & Hc').
               exists pr'. split; [ right; exact Hin | exact Hc' ].
    Qed.

  End Other.


  (* ---------------------------------------------------------------- *)
  (* One run, from the state of the call                               *)
  (* ---------------------------------------------------------------- *)

  Section One_run.

    Context (op : P.binary_int_arith_op) (dacc : DA.t) (term : Named.t)
      (dbg : Simplify.decl.Debuginfo.t) (arg1 : Simple.t)
      (arg1_ty : T.t) (arg2 : Simple.t) (arg2_ty : T.t) (x : Bound_var.t)
      (tenv : Typing_env.t) (arg1_m : simple) (ty1_m : flambda_type)
      (arg2_m : simple) (ty2_m : flambda_type)
      (Q : ocaml_state -> DA.t -> ocaml_state -> Prop).

    #[local] Abbreviation op_m := (int_arith_op_of_port op).
    #[local] Abbreviation d :=
      (FlambdaTermLanguage.Prim
         (FlambdaPrimitive.Binary
            (FlambdaPrimitive.Int_arith km (int_arith_op_of_port op)))
         [arg1_m; arg2_m]).

    Context (Hfits : typing_env_fits tenv)
      (Hty1 : argument_typed tenv arg1_m ty1_m)
      (Hty2 : argument_typed tenv arg2_m ty2_m)
      (Hwf1 : well_formed_input tenv ty1_m)
      (Hwf2 : well_formed_input tenv ty2_m)
      (Hkd1 : FlambdaTypeGrammar.kind ty1_m = kind_of_standard_int km)
      (Hkd2 : FlambdaTypeGrammar.kind ty2_m = kind_of_standard_int km).

    Context (s0 : ocaml_state) (Hok0 : ok St s0)
      (Hstart :
         arith_kind_start o Nk St Rs Xs dacc term arg1 arg1_ty arg2 arg2_ty x
           tenv d arg1_m ty1_m arg2_m ty2_m km Q s0).

    Context (Hh_dacc : held St s0 dacc) (Hh_term : held St s0 term)
      (Hh_arg1 : held St s0 arg1) (Hh_arg1_ty : held St s0 arg1_ty)
      (Hh_arg2 : held St s0 arg2) (Hh_arg2_ty : held St s0 arg2_ty)
      (Hh_x : held St s0 x).

    #[local] Abbreviation denv0 := (DAt.denv (da_text (Xs s0) dacc)).

    #[local] Abbreviation result :=
      (fun r s' => arith_kind_result St Rs tenv d Q s0 r s').

    #[local] Abbreviation possible1 := (possible_int km tenv ty1_m).
    #[local] Abbreviation possible2 := (possible_int km tenv ty2_m).

    Lemma arg1_reads : simple_reads (Rs s0) arg1 arg1_m.
    Proof. destruct Hstart as (_ & H & _). exact H. Qed.

    Lemma arg2_reads : simple_reads (Rs s0) arg2 arg2_m.
    Proof. destruct Hstart as (_ & _ & _ & H & _). exact H. Qed.

    (* The term given has the operation as its reading at every later state. *)
    Lemma term_reads (s : ocaml_state) :
      ok St s -> stays St s0 s -> grows St s0 s ->
      arith_kinds_named_reads (Rs s) term d.
    Proof.
      intros Hok Hst Hg. destruct Hstart as (_ & _ & _ & _ & _ & H & _).
      exact (H s Hok Hst (held_later St s0 s term Hh_term Hg)).
    Qed.

    (* -------------------------------------------------------------- *)
    (* What the runs of the operation are                             *)
    (* -------------------------------------------------------------- *)

    Lemma invalid_runs :
      (forall i1 i2 r : Z,
         possible1 i1 -> possible2 i2 ->
         eval_int_arith w op_m i1 i2 = Some r -> False) ->
      never_runs tenv d.
    Proof.
      intros H.
      pose proof
        (int_arith_kinds_runs km tenv op_m arg1_m arg2_m ty1_m ty2_m Hty1
           Hty2 Hwf1 Hwf2) as Hl.
      cbv zeta in Hl. destruct Hl as (_ & _ & _ & Hnone).
      apply Hnone. intros i1 i2 Hi1 Hi2.
      destruct (eval_int_arith (int_width km) op_m i1 i2) as [r | ] eqn:E;
        [ exfalso; exact (H i1 i2 r Hi1 Hi2 E) | reflexivity ].
    Qed.

    Lemma constant_runs (c : Z) :
      (forall i1 i2 r : Z,
         possible1 i1 -> possible2 i2 ->
         eval_int_arith w op_m i1 i2 = Some r -> r = c) ->
      runs_as tenv d (FlambdaTermLanguage.Simple (FlambdaIdentifiers.Const
                                             (const_of_int km c))).
    Proof.
      intros H.
      pose proof
        (int_arith_kinds_runs km tenv op_m arg1_m arg2_m ty1_m ty2_m Hty1
           Hty2 Hwf1 Hwf2) as Hl.
      cbv zeta in Hl. destruct Hl as (Hc & _).
      apply Hc. intros i1 i2 Hi1 Hi2 r' Hr'. exact (H i1 i2 r' Hi1 Hi2 Hr').
    Qed.

    Lemma other_runs (first : bool) :
      (forall i1 i2 r : Z,
         possible1 i1 -> possible2 i2 ->
         eval_int_arith w op_m i1 i2 = Some r ->
         r = (if first then i1 else i2)) ->
      runs_as tenv d
        (FlambdaTermLanguage.Simple (if first then arg1_m else arg2_m)).
    Proof.
      intros H.
      pose proof
        (int_arith_kinds_runs km tenv op_m arg1_m arg2_m ty1_m ty2_m Hty1
           Hty2 Hwf1 Hwf2) as Hl.
      cbv zeta in Hl. destruct Hl as (_ & Hsecond & Hfirst & _).
      destruct first.
      - apply Hfirst. intros i1 i2 Hi1 Hi2 r' Hr'.
        exact (H i1 i2 r' Hi1 Hi2 Hr').
      - apply Hsecond. intros i1 i2 Hi1 Hi2 r' Hr'.
        exact (H i1 i2 r' Hi1 Hi2 Hr').
    Qed.

    Lemma negation_runs (first : bool) :
      (forall i1 i2 r : Z,
         possible1 i1 -> possible2 i2 ->
         eval_int_arith w op_m i1 i2 = Some r ->
         eval_int_arith w FlambdaPrimitive.Sub 0
           (if first then i1 else i2)
         = Some r) ->
      runs_as tenv d (negation_at km (if first then arg1_m else arg2_m)).
    Proof.
      intros H.
      pose proof
        (int_arith_kinds_prim_runs km tenv op_m arg1_m arg2_m ty1_m ty2_m
           Hty1 Hty2 Hwf1 Hwf2) as Hl.
      cbv zeta in Hl. destruct Hl as (Hneg2 & Hneg1 & _ & _).
      destruct first.
      - apply Hneg1. intros i1 i2 Hi1 Hi2 r' Hr'.
        exact (H i1 i2 r' Hi1 Hi2 Hr').
      - apply Hneg2. intros i1 i2 Hi1 Hi2 r' Hr'.
        exact (H i1 i2 r' Hi1 Hi2 Hr').
    Qed.

    Lemma complement_runs (first : bool) :
      (forall i1 i2 r : Z,
         possible1 i1 -> possible2 i2 ->
         eval_int_arith w op_m i1 i2 = Some r ->
         r
         = eval_unary_int_arith km FlambdaPrimitive.Not
             (if first then i1 else i2)) ->
      runs_as tenv d (complement_at km (if first then arg1_m else arg2_m)).
    Proof.
      intros H.
      pose proof
        (int_arith_kinds_prim_runs km tenv op_m arg1_m arg2_m ty1_m ty2_m
           Hty1 Hty2 Hwf1 Hwf2) as Hl.
      cbv zeta in Hl. destruct Hl as (_ & _ & Hnot2 & Hnot1).
      destruct first.
      - apply Hnot1. intros i1 i2 Hi1 Hi2 r' Hr'.
        exact (H i1 i2 r' Hi1 Hi2 Hr').
      - apply Hnot2. intros i1 i2 Hi1 Hi2 r' Hr'.
        exact (H i1 i2 r' Hi1 Hi2 Hr').
    Qed.

    (* -------------------------------------------------------------- *)
    (* The types that the variable may get                            *)
    (* -------------------------------------------------------------- *)

    Lemma these_ok (l : list Z) :
      (forall i1 i2 r : Z,
         possible1 i1 -> possible2 i2 ->
         eval_int_arith w op_m i1 i2 = Some r -> In r l) ->
      arith_type_ok tenv d (kind_of_standard_int km) (these_of_kind km l).
    Proof.
      intros H. destruct (kinds_result_types_fit km tenv l)
        as (Hf & _ & Hk & _ & Hv & _).
      split; [ exact Hk | split; [ exact Hf | split ] ].
      - rewrite Hv. intros y [].
      - exact (int_arith_kinds_these_runs km tenv op_m arg1_m arg2_m ty1_m
                 ty2_m l Hty1 Hty2 Hwf1 Hwf2 H).
    Qed.

    Lemma any_ok :
      arith_type_ok tenv d (kind_of_standard_int km) (any_of_kind km).
    Proof.
      destruct (kinds_result_types_fit km tenv [])
        as (_ & Hf & _ & Hk & _ & Hv).
      split; [ exact Hk | split; [ exact Hf | split ] ].
      - rewrite Hv. intros y [].
      - exact (int_arith_kinds_any_runs km tenv op_m arg1_m arg2_m).
    Qed.

    Lemma alias_ok (first : bool) :
      runs_as tenv d
        (FlambdaTermLanguage.Simple (if first then arg1_m else arg2_m)) ->
      arith_type_ok tenv d (kind_of_standard_int km)
        (alias_type_of (kind_of_standard_int km)
           (if first then arg1_m else arg2_m)).
    Proof.
      intros Hruns.
      assert (Hfit :
        type_fits tenv
          (alias_type_of (kind_of_standard_int km)
             (if first then arg1_m else arg2_m))).
      { destruct first.
        - rewrite <- Hkd1.
          exact (proj2 (proj2 (argument_typed_fits tenv arg1_m ty1_m Hfits
                                 Hty1))).
        - rewrite <- Hkd2.
          exact (proj2 (proj2 (argument_typed_fits tenv arg2_m ty2_m Hfits
                                 Hty2))). }
      split; [ reflexivity | split; [ exact Hfit | split ] ].
      - intros y Hy. destruct first.
        + exact (argument_typed_alias_in_scope tenv arg1_m ty1_m _ y Hty1 Hy).
        + exact (argument_typed_alias_in_scope tenv arg2_m ty2_m _ y Hty2 Hy).
      - intros statics hp hp' rd rd' vars v Hsat Hrun.
        apply (proj2 (alias_satisfied statics vars v _ _)). split.
        + exact
            (proj1
               (proj1 (runs_as_simple tenv d _) Hruns statics hp hp' rd rd'
                  vars v Hsat Hrun)).
        + rewrite (type_satisfied_kind statics vars v (any_of_kind km)
                     (int_arith_kinds_any_runs km tenv op_m arg1_m arg2_m
                        statics hp hp' rd rd' vars v Hsat Hrun)).
          destruct (kinds_result_types_fit km tenv [])
            as (_ & _ & _ & Hk & _ & _).
          exact Hk.
    Qed.

    (* -------------------------------------------------------------- *)
    (* The ends of the run                                            *)
    (* -------------------------------------------------------------- *)

    (* The variable gets its type, and the result is made of the term
       [named], or of the simple where there is one. *)
    Lemma finish (s1 : ocaml_state) (ty : T.t) (ty_m : flambda_type)
        (simple_opt : option Simple.t) (tm : Named.t) (d' : named)
        (n : nat) :
      ok St s1 -> stays St s0 s1 -> held St s1 (dacc, x, ty) ->
      type_reads (Rs s1) ty ty_m ->
      arith_type_ok tenv d (kind_of_standard_int km) ty_m ->
      runs_as tenv d d' ->
      (forall s' : ocaml_state,
         ok St s' -> stays St s1 s' -> grows St s1 s' ->
         arith_kinds_named_reads (Rs s')
           (match simple_opt with
            | None => tm
            | Some v => Simplify.decl.Flambda.Simple v
            end)
           d') ->
      wp (bind (DA.add_variable dacc x ty)
            (fun dacc' =>
               match simple_opt with
               | None => SPR.create tm false dacc'
               | Some simple =>
                 bind (Named.create_simple simple)
                   (fun named' => SPR.create named' false dacc')
               end))
        result any_exn n s1.
    Proof.
      intros Hok1 Hst1 Hh1 Hty Hok_ty Hruns Hnamed.
      destruct Hstart as (_ & _ & _ & _ & _ & _ & _ & _ & Hadd).
      eapply (wp_step St _ _ _ _ _ n s1 (keeps_add_variable starts dacc x ty)
                Hok1 Hh1 (Hadd ty n s1 Hok1 Hst1 Hh1)).
      intros dacc' s1' HQ Hok1' _ Hg1 Hst1'. cbv beta in HQ.
      specialize (HQ ty_m Hty Hok_ty).
      set (t := match simple_opt with
                | None => tm
                | Some v => Simplify.decl.Flambda.Simple v
                end) in Hnamed.
      assert (Hcreate :
        wp (SPR.create t false dacc') result any_exn n s1').
      { apply (wp_pure_end _ _ _ n s1' ((km_create _ _ _ _ _ HM) t false
        dacc')).
        intros r Hr.
        destruct r as [simplified | ?]; [ | contradiction ].
        destruct Hr as (Hdacc & Hreify & Hsn).
        unfold arith_kind_result.
        destruct (SPR.simplified_named simplified) as [sn | ];
          [ | contradiction ].
        split; [ exact Hreify | split ].
        - exists d'. split; [ | exact Hruns ].
          exact (named_to_term (Rs s1') t (SN.named sn) d' Hsn
                   (Hnamed s1' Hok1' Hst1' Hg1)).
        - exists s1, s1'. split; [ exact Hst1 | split ].
          + rewrite Hdacc. exact HQ.
          + exact (stays_refl St L s1'). }
      subst t. destruct simple_opt as [v | ]; [ | exact Hcreate ].
      apply (wp_pure_step _ _ _ _ n s1' ((km_create_simple _ _ _ _ _ HM) v)).
      intros t' ->. exact Hcreate.
    Qed.

    Lemma invalid_end (kind : K.t) (n : nat) (s : ocaml_state) :
      never_runs tenv d ->
      wp (BA.simplify_result_invalid dacc x kind tt) result any_exn n s.
    Proof.
      intros Hnever. unfold BA.simplify_result_invalid.
      apply wp_bind_assoc. apply wp_any_step. intros t s'.
      apply wp_any_step. intros dacc' s''.
      apply (wp_pure_end _ _ _ n s'' ((km_create_invalid _ _ _ _ _ HM) dacc')).
      intros r Hr. destruct r as [simplified | ]; [ | contradiction ].
      unfold arith_kind_result. rewrite Hr. exact Hnever.
    Qed.

    Lemma unknown_end (n : nat) (s : ocaml_state) :
      ok St s -> stays St s0 s -> grows St s0 s -> held St s0 denv0 ->
      wp (BA.simplify_result_unknown op dacc term x denv0 tt) result
        any_exn n s.
    Proof.
      intros Hok Hst Hg Hdenv. unfold BA.simplify_result_unknown.
      walk L (keeps_machine_width starts denv0) as mw s1.
      apply wp_bind_assoc. unfold IO.unknown, IO.arg_kind. rewrite Hk1.
      apply wp_bind. apply wp_ret. cbv beta.
      pose proof (any_held starts s1 ltac:(assumption)) as Hany.
      apply (finish s1 T.any_naked_immediate (any_of_kind km) None term d n).
      - assumption.
      - stays_chain L.
      - held_solve L.
      - exact ((km_any _ _ _ _ _ HM) s1 ltac:(assumption)).
      - exact any_ok.
      - intros statics hp hp' rd rd' vars v _ Hrun. exact Hrun.
      - intros s' Hok' Hst' Hg'. apply term_reads; [ exact Hok' | | ].
        + stays_chain L.
        + grows_chain.
    Qed.

    (* -------------------------------------------------------------- *)
    (* The check of the possible results                              *)
    (* -------------------------------------------------------------- *)

    (* The term that the check takes first, by the form of the set. *)
    Definition named_for (ps : PR.Set_.t) (tm : Named.t) (s : ocaml_state)
        : Prop :=
      match ps with
      | [PR.Exactly i] =>
        exists v : Simple.t,
          tm = Simplify.decl.Flambda.Simple v /\ held St s v
          /\ simple_reads (Rs s) v
               (FlambdaIdentifiers.Const (const_of_int km (n_value Nk i)))
      | [PR.Prim p] => tm = Simplify.decl.Flambda.Prim p dbg
      | [PR.Simple v] => tm = Simplify.decl.Flambda.Simple v
      | _ => tm = term
      end.

    (* The type and the simple that the check takes next. *)
    Definition type_for (other_m : simple) (ps : PR.Set_.t)
        (p : T.t * option Simple.t) (s : ocaml_state) : Prop :=
      held St s (fst p)
      /\ match snd p with
         | Some v =>
           (ps = [PR.Simple v]
            /\ type_reads (Rs s) (fst p)
                 (alias_type_of (kind_of_standard_int km) other_m))
           \/ exists (c : NI.Num.t) (l : list Z),
                held St s v
                /\ simple_reads (Rs s) v
                     (FlambdaIdentifiers.Const (const_of_int km (n_value Nk c)))
                /\ type_reads (Rs s) (fst p) (these_of_kind km l)
                /\ forall pr : PR.t,
                     In pr ps ->
                     exists e : NI.Num.t,
                       pr = PR.Exactly e /\ n_value Nk e = n_value Nk c
                       /\ In (n_value Nk e) l
         | None =>
           type_reads (Rs s) (fst p) (any_of_kind km)
           \/ exists l : list Z,
                type_reads (Rs s) (fst p) (these_of_kind km l)
                /\ forall pr : PR.t,
                     In pr ps ->
                     exists e : NI.Num.t,
                       pr = PR.Exactly e /\ In (n_value Nk e) l
         end.

    (* The numbers that the possible results keep. *)
    Definition number_of (pr : PR.t) : option NI.Num.t :=
      match pr with
      | PR.Exactly i => Some i
      | PR.Simple _ | PR.Prim _ => None
      end.

    Lemma number_of_some (pr : PR.t) (i : NI.Num.t) :
      number_of pr = Some i -> pr = PR.Exactly i.
    Proof.
      destruct pr; cbn [number_of]; intros H; try discriminate H.
      injection H as ->. reflexivity.
    Qed.

    (* The type where nothing more is known: that of every number. *)
    Ltac unknown_type :=
      let mw := fresh "mw" in
      let s2 := fresh "s" in
      let Hany := fresh "Hany" in
      walk L (keeps_machine_width starts denv0) as mw s2;
      unfold IO.unknown, IO.arg_kind; rewrite Hk1;
      apply wp_bind; apply wp_ret; cbv beta; apply wp_ret; cbv beta;
      pose proof (any_held starts s2 ltac:(assumption)) as Hany;
      split; [ | split; [ assumption | split; [ stays_chain L | ] ] ];
      [ split; [ exact Hany | left;
                 exact ((km_any _ _ _ _ _ HM) s2 ltac:(assumption)) ]
      | grows_chain ].

    Lemma check_end (first : bool) (n : nat) (st : ocaml_state)
        (ps : PR.Set_.t) :
      ok St st -> stays St s0 st -> grows St s0 st -> held St s0 denv0 ->
      (forall pr : PR.t,
         In pr ps -> pr_ok (if first then arg1 else arg2) st pr) ->
      (forall i1 i2 r : Z,
         possible1 i1 -> possible2 i2 ->
         eval_int_arith w op_m i1 i2 = Some r ->
         exists pr : PR.t,
           In pr ps
           /\ pr_covers (if first then arg1 else arg2) st pr
                (if first then i1 else i2) r) ->
      wp (BA.simplify_check_possible_results op dacc term dbg x denv0
            IO.result_kind
            (fun u => BA.simplify_result_invalid dacc x IO.result_kind u)
            ps)
        result any_exn n st.
    Proof.
      intros Hok Hst Hg Hdenv Hset Hcover.
      assert (Hother :
        simple_reads (Rs s0) (if first then arg1 else arg2)
          (if first then arg1_m else arg2_m)).
      { destruct first; [ exact arg1_reads | exact arg2_reads ]. }
      assert (Hh_other : held St s0 (if first then arg1 else arg2)).
      { destruct first; assumption. }
      set (other := if first then arg1 else arg2) in *.
      set (other_m := if first then arg1_m else arg2_m) in *.
      unfold BA.simplify_check_possible_results.
      destruct ps as [ | pr1 rest ].
      { cbn [PR.Set_.is_empty]. apply wp_bind. apply wp_ret. cbv beta iota.
        apply invalid_end. apply invalid_runs. intros i1 i2 r Hi1 Hi2 Heval.
        destruct (Hcover i1 i2 r Hi1 Hi2 Heval) as (pr & [] & _). }
      cbn [PR.Set_.is_empty]. apply wp_bind. apply wp_ret. cbv beta iota.
      (* THE TERM. *)
      apply
        (wp_bind_post _ _
           (fun tm s1 =>
              named_for (pr1 :: rest) tm s1 /\ ok St s1 /\ stays St st s1
              /\ grows St st s1)).
      { destruct rest as [ | pr2 rest' ]; cbn [PR.Set_.get_singleton];
          apply wp_bind; apply wp_ret; cbv beta iota.
        - destruct pr1 as [v | p | i].
          + apply (wp_pure_end _ _ _ n st (km_create_simple _ _ _ _ _ HM v)).
            intros t ->.
            exact (conj eq_refl
                     (conj Hok (conj (stays_refl St L st) (grows_refl St st)))).
          + apply (wp_pure_end _ _ _ n st (km_create_prim _ _ _ _ _ HM p dbg)).
            intros t ->.
            exact (conj eq_refl
                     (conj Hok (conj (stays_refl St L st) (grows_refl St st)))).
          + destruct (Hset _ (or_introl eq_refl)) as [Hfi Hhi].
            eapply (wp_end St i (IO.term i) _ _ n st (keeps_term starts i) Hok
                      Hhi ((km_term _ _ _ _ _ HM) i n st Hok Hhi)).
            intros t s1 Ht Hok1 _ Hg1 Hst1.
            destruct (Ht Hfi) as (v & -> & Hv & Hr).
            split; [ exists v; split; [ reflexivity | split; assumption ] | ].
            split; [ exact Hok1 | split; assumption ].
        - apply wp_ret. cbv beta.
          destruct pr1;
          exact (conj eq_refl
                   (conj Hok (conj (stays_refl St L st) (grows_refl St st)))).
      }
      intros tm s1 (Hnamed & Hok1 & Hst1 & Hg1).
      (* THE TYPE AND THE SIMPLE. *)
      apply
        (wp_bind_post _ _
           (fun p s2 =>
              type_for other_m (pr1 :: rest) p s2 /\ ok St s2
              /\ stays St s1 s2 /\ grows St s1 s2)).
      { apply wp_bind_assoc. unfold PR.Set_.elements.
        apply wp_bind. apply wp_ret. cbv beta.
        eapply wp_bind_returned'.
        { apply (Simplify.contracts.List.filter_map_returns_what_is_kept
                   (list_filter_map HL)) with (g := number_of).
          intros [v | p | i] _ n' s'; reflexivity. }
        unfold PR.Set_.cardinal.
        eapply wp_bind_returned';
          [ apply (Simplify.contracts.List.length_returns_the_length
                     (list_length HL)) | ].
        eapply wp_bind_returned';
          [ apply (Simplify.contracts.List.length_returns_the_length
                     (list_length HL)) | ].
        set (ps := pr1 :: rest) in *.
        set (kept := Simplify.contracts.List.kept number_of ps).
        destruct
          (Z.eqb_spec (Z.of_nat (Datatypes.length kept))
             (Z.of_nat (Datatypes.length ps)))
          as [Hlen | Hlen].
        - (* Every element is a number. *)
          apply Nat2Z.inj in Hlen.
          pose proof (kept_length number_of ps Hlen) as Hall.
          assert (Hkept :
            forall i : NI.Num.t,
              In i kept -> n_fits Nk i /\ held St st i).
          { intros i Hi. destruct (proj1 (kept_in number_of ps i) Hi)
              as (pr & Hpr & Hg').
            rewrite (number_of_some pr i Hg') in Hpr.
            exact (Hset _ Hpr). }
          assert (Hh_kept : held St s1 kept).
          { let ca := decl_code NI.Num.t in
            refine (held_of_all St ca s1 kept _). intros i Hi.
            exact (held_later St st s1 i (proj2 (Hkept i Hi)) Hg1). }
          walk L (keeps_of_list starts kept) with
            ((ks_of_list _ _ HS) kept) as tmp6 s2 Hof.
          destruct Hof as [Hof1 Hof2].
          unfold IO.these.
          walk L (keeps_these starts tmp6) with
            ((km_these _ _ _ _ _ HM) tmp6) as ty s3 Hty.
          walk L (keeps_get_singleton starts tmp6) with
            ((ks_get_singleton _ _ HS) tmp6) as so s4 Hso.
          (* Each element is a number of [kept], read in the set. *)
          assert (Hin :
            forall pr : PR.t,
              In pr ps ->
              exists e : NI.Num.t,
                pr = PR.Exactly e
                /\ exists c' : NI.Num.t,
                     In c' (n_contents Nk tmp6)
                     /\ n_value Nk c' = n_value Nk e).
          { intros pr Hpr. destruct (Hall pr Hpr) as (e & He).
            exists e. split; [ exact (number_of_some pr e He) | ].
            apply Hof1. apply (proj2 (kept_in number_of ps e)).
            exists pr. split; [ exact Hpr | exact He ]. }
          destruct so as [i | ]; cbv beta iota.
          + (* One number: its constant. *)
            assert (Hi : In i (n_contents Nk tmp6))
              by (rewrite Hso; left; reflexivity).
            assert (Hhi : held St s4 i).
            { apply ((kh_contents _ _ _ HH) s4 tmp6 i); [ assumption | | ].
              - held_solve L.
              - exact Hi. }
            assert (Hfi : n_fits Nk i).
            { destruct (Hof2 i Hi) as (c & Hc & _ & Hfc).
              exact (Hfc (proj1 (Hkept c Hc))). }
            apply wp_bind_assoc. apply wp_assoc3.
            eapply (wp_step St i
                      (bind (NI.Num.to_const i) Simple.const) _ _ _ n s4
                      (keeps_const_of starts i)
                      ltac:(assumption) Hhi
                      ((km_const _ _ _ _ _ HM) i n s4 ltac:(assumption) Hhi)).
            intros v s5 Hv Hok5 Hhv Hg5 Hst5. cbv beta in Hv.
            apply wp_bind. apply wp_ret. cbv beta. apply wp_ret. cbv beta.
            split; [ | split; [ exact Hok5 | split; [ stays_chain L | ] ] ].
            * split; [ cbn [fst]; held_solve L | ]. cbn [snd fst]. right.
              exists i, (map (n_value Nk) (n_contents Nk tmp6)).
              split; [ exact Hhv | split; [ exact (Hv Hfi) | split ] ].
              -- carry_to HF L Hty s5 as Hty'. exact Hty'.
              -- intros pr Hpr. destruct (Hin pr Hpr) as (e & -> & c' & Hc' &
                Hv').
                 exists e. split; [ reflexivity | ].
                 rewrite Hso in Hc'. destruct Hc' as [<- | []].
                 split; [ symmetry; exact Hv' | ].
                 rewrite Hso. left. exact Hv'.
            * grows_chain.
          + (* No one number. *)
            apply wp_bind. apply wp_ret. cbv beta. apply wp_ret. cbv beta.
            split; [ | split; [ assumption | split; [ stays_chain L | ] ] ].
            * split; [ cbn [fst]; held_solve L | ]. cbn [snd fst]. right.
              exists (map (n_value Nk) (n_contents Nk tmp6)).
              split.
              -- carry_to HF L Hty s4 as Hty'. exact Hty'.
              -- intros pr Hpr. destruct (Hin pr Hpr) as (e & -> & c' & Hc' &
                Hv').
                 exists e. split; [ reflexivity | ].
                 rewrite <- Hv'. exact (in_map (n_value Nk) _ _ Hc').
            * grows_chain.
        - (* Not every element is a number. *)
          subst ps. destruct rest as [ | pr2 rest' ];
            cbn [PR.Set_.get_singleton]; apply wp_bind; apply wp_ret;
            cbv beta iota; [ | unknown_type ].
          destruct pr1 as [v | p | i]; [ | unknown_type | unknown_type ].
          (* One simple: the other argument, and its alias type. *)
          pose proof (Hset _ (or_introl eq_refl)) as Hv. cbn [pr_ok] in Hv.
          subst v.
          assert (Hkd : held St s1 IO.result_kind)
            by exact ((kh_kind _ _ _ HH) s1 Hok1).
          walk L (keeps_alias_type_of starts IO.result_kind other) with
            ((km_alias _ _ _ _ _ HM) IO.result_kind other) as ty s2 Hal.
          apply wp_ret. cbv beta.
          split; [ | split; [ assumption | split; [ stays_chain L | ] ] ].
          + split; [ cbn [fst]; held_solve L | ]. cbn [snd fst]. left.
            split; [ reflexivity | ].
            rewrite <- result_kind_km. apply Hal.
            carry_to HF L Hother s2 as Hother2. exact Hother2.
          + grows_chain. }
      intros [ty so] s2 ((Hh_ty & Htype) & Hok2 & Hst2 & Hg2).
      cbv beta iota. cbn [fst snd] in Hh_ty, Htype.
      assert (Hh2 : held St s2 (dacc, x, ty)) by held_solve L.
      assert (Hst02 : stays St s0 s2) by stays_chain L.
      (* What a set of numbers that every result is in gives. *)
      assert (Hlist :
        forall l : list Z,
          (forall pr : PR.t,
             In pr (pr1 :: rest) ->
             exists e : NI.Num.t, pr = PR.Exactly e /\ In (n_value Nk e) l) ->
          forall i1 i2 r : Z,
            possible1 i1 -> possible2 i2 ->
            eval_int_arith w op_m i1 i2 = Some r -> In r l).
      { intros l Hall i1 i2 r Hi1 Hi2 Heval.
        destruct (Hcover i1 i2 r Hi1 Hi2 Heval) as (pr & Hpr & Hcov).
        destruct (Hall pr Hpr) as (e & -> & He). cbn [pr_covers] in Hcov.
        rewrite <- Hcov. exact He. }
      (* The other argument has the reading [other_m] at every later state. *)
      assert (Hother_at :
        forall s' : ocaml_state,
          stays St s0 s' -> simple_reads (Rs s') other other_m).
      { intros s' Hs'. exact (simple_reads_later St Rs HF s0 s' other _
                                Hother Hs' Hh_other). }
      destruct so as [v | ].
      - (* A simple. *)
        destruct Htype as [[Hps Hal] | (c & l & Hhv & Hv & Hthese & Hall)].
        + (* The one simple, the other argument. *)
          injection Hps as -> ->.
          pose proof (Hset _ (or_introl eq_refl)) as Hv. cbn [pr_ok] in Hv.
          subst v.
          assert (Hruns : runs_as tenv d (FlambdaTermLanguage.Simple other_m)).
          { apply (other_runs first). intros i1 i2 r Hi1 Hi2 Heval.
            destruct (Hcover i1 i2 r Hi1 Hi2 Heval)
              as (pr & [<- | []] & _ & Hr).
            exact Hr. }
          apply (finish s2 ty _ (Some other) tm (FlambdaTermLanguage.Simple other_m)
                   n Hok2 Hst02 Hh2 Hal (alias_ok first Hruns) Hruns).
          intros s' Hok' Hst' Hg'. exists other_m.
          split; [ apply Hother_at; stays_chain L | reflexivity ].
        + (* Every element is the same number. *)
          assert (Hruns :
            runs_as tenv d
              (FlambdaTermLanguage.Simple
                 (FlambdaIdentifiers.Const (const_of_int km (n_value Nk c))))).
          { apply constant_runs. intros i1 i2 r Hi1 Hi2 Heval.
            destruct (Hcover i1 i2 r Hi1 Hi2 Heval) as (pr & Hpr & Hcov).
            destruct (Hall pr Hpr) as (e & -> & He & _).
            cbn [pr_covers] in Hcov. rewrite <- Hcov. exact He. }
          apply (finish s2 ty _ (Some v) tm _ n Hok2 Hst02 Hh2 Hthese
                   (these_ok l
                      (Hlist l
                         (fun pr Hpr =>
                            match Hall pr Hpr with
                            | ex_intro _ e (conj He (conj _ Hl)) =>
                              ex_intro _ e (conj He Hl)
                            end)))
                   Hruns).
          intros s' Hok' Hst' Hg'. eexists.
          split; [ | reflexivity ].
          exact (simple_reads_later St Rs HF s2 s' v _ Hv Hst' Hhv).
      - (* No simple: the type, then the term of the first step. *)
        assert (Hty_ok :
          exists ty_m : flambda_type,
            type_reads (Rs s2) ty ty_m
            /\ arith_type_ok tenv d (kind_of_standard_int km) ty_m).
        { destruct Htype as [Hany | (l & Hthese & Hall)].
          - exists (any_of_kind km). split; [ exact Hany | exact any_ok ].
          - exists (these_of_kind km l).
            split; [ exact Hthese | exact (these_ok l (Hlist l Hall)) ]. }
        destruct Hty_ok as (ty_m & Hty & Hty_ok).
        destruct rest as [ | pr2 rest' ].
        + destruct pr1 as [v | p | i]; cbn [named_for] in Hnamed.
          * (* The one simple, the other argument. *)
            subst tm.
            pose proof (Hset _ (or_introl eq_refl)) as Hv. cbn [pr_ok] in Hv.
            subst v.
            assert (Hruns : runs_as tenv d (FlambdaTermLanguage.Simple other_m)).
            { apply (other_runs first). intros i1 i2 r Hi1 Hi2 Heval.
              destruct (Hcover i1 i2 r Hi1 Hi2 Heval)
                as (pr & [<- | []] & _ & Hr).
              exact Hr. }
            apply (finish s2 ty ty_m None _ (FlambdaTermLanguage.Simple other_m) n
                     Hok2 Hst02 Hh2 Hty Hty_ok Hruns).
            intros s' Hok' Hst' Hg'. exists other_m.
            split; [ apply Hother_at; stays_chain L | reflexivity ].
          * (* The one primitive. *)
            subst tm.
            pose proof (Hset _ (or_introl eq_refl)) as Hp. cbn [pr_ok] in Hp.
            destruct Hp as [(zero & -> & Hhz & Hz) | Hp].
            -- assert (Hruns : runs_as tenv d (negation_at km other_m)).
               { apply (negation_runs first). intros i1 i2 r Hi1 Hi2 Heval.
                 destruct (Hcover i1 i2 r Hi1 Hi2 Heval)
                   as (pr & [<- | []] & Hcov).
                 destruct Hcov as [[_ Hr] | [Hn _]]; [ exact Hr | ].
                 discriminate Hn. }
               apply (finish s2 ty ty_m None _ _ n Hok2 Hst02 Hh2 Hty Hty_ok
                        Hruns).
               intros s' Hok' Hst' Hg'.
               exists (FlambdaIdentifiers.Const (const_of_int km 0)), other_m.
               split; [ | split; [ apply Hother_at; stays_chain L
                                 | reflexivity ] ].
               apply (simple_reads_later St Rs HF st s' zero _ Hz);
                 [ stays_chain L | exact Hhz ].
            -- unfold prim_not in Hp. subst p.
               assert (Hruns : runs_as tenv d (complement_at km other_m)).
               { apply (complement_runs first). intros i1 i2 r Hi1 Hi2 Heval.
                 destruct (Hcover i1 i2 r Hi1 Hi2 Heval)
                   as (pr & [<- | []] & Hcov).
                 destruct Hcov as [[(zero & Hn & _) _] | [_ Hr]];
                   [ discriminate Hn | exact Hr ]. }
               apply (finish s2 ty ty_m None _ _ n Hok2 Hst02 Hh2 Hty Hty_ok
                        Hruns).
               intros s' Hok' Hst' Hg'. exists other_m.
               split; [ apply Hother_at; stays_chain L | reflexivity ].
          * (* The one number: its constant. *)
            destruct Hnamed as (v & -> & Hhv & Hv).
            assert (Hruns :
              runs_as tenv d
                (FlambdaTermLanguage.Simple
                   (FlambdaIdentifiers.Const (const_of_int km (n_value Nk i))))).
            { apply constant_runs. intros i1 i2 r Hi1 Hi2 Heval.
              destruct (Hcover i1 i2 r Hi1 Hi2 Heval)
                as (pr & [<- | []] & Hcov).
              cbn [pr_covers] in Hcov. symmetry. exact Hcov. }
            apply (finish s2 ty ty_m None _ _ n Hok2 Hst02 Hh2 Hty Hty_ok
                     Hruns).
            intros s' Hok' Hst' Hg'. eexists. split; [ | reflexivity ].
            apply (simple_reads_later St Rs HF s1 s' v _ Hv);
              [ stays_chain L | exact Hhv ].
        + (* Two elements or more: the term stays. *)
          assert (Htm : tm = term) by (destruct pr1; exact Hnamed).
          subst tm.
          apply (finish s2 ty ty_m None term d n Hok2 Hst02 Hh2 Hty Hty_ok).
          * intros statics hp hp' rd rd' vars v' _ Hrun. exact Hrun.
          * intros s' Hok' Hst' Hg'. apply term_reads; [ exact Hok' | | ].
            -- stays_chain L.
            -- grows_chain.
    Qed.


    (* -------------------------------------------------------------- *)
    (* One argument known                                             *)
    (* -------------------------------------------------------------- *)

    (* [table] is the table of the side that is known, [result_of c j]
       the model's operation on the number [c] of that side and a number
       [j] of the other. *)
    Lemma one_side (first : bool) (table : NI.Num.t -> M (answer NI.Num.t))
        (result_of : NI.Num.t -> Z -> option Z) (nums : NI.Num.Set_.t)
        (n : nat) (st : ocaml_state) :
      ok St st -> stays St s0 st -> grows St s0 st -> held St s0 denv0 ->
      held St st nums ->
      (forall (c : NI.Num.t) (s : ocaml_state),
         ok St s -> stays St st s -> grows St st s -> held St s c ->
         n_fits Nk c ->
         wp (table c)
           (fun a s' => s' = s /\ table_ok s a (result_of c)) any_exn n s) ->
      (forall c : NI.Num.t, In c (n_contents Nk nums) -> n_fits Nk c) ->
      (forall i1 i2 r : Z,
         possible1 i1 -> possible2 i2 ->
         eval_int_arith w op_m i1 i2 = Some r ->
         exists c : NI.Num.t,
           In c (n_contents Nk nums)
           /\ in_range w (if first then i1 else i2) = true
           /\ result_of c (if first then i1 else i2) = Some r) ->
      wp (BA.simplify_only_one_side_known denv0
            (fun u => BA.simplify_result_unknown op dacc term x denv0 u)
            (fun ps =>
               BA.simplify_check_possible_results op dacc term dbg x denv0
                 IO.result_kind
                 (fun u => BA.simplify_result_invalid dacc x IO.result_kind u)
                 ps)
            table nums (@NI.Num.Set_.fold (option PR.Set_.t))
            (if first then arg1 else arg2))
        result any_exn n st.
    Proof.
      intros Hok Hst Hg Hdenv Hnums Htable Hnfit Hlink.
      pose proof Hstart as (_ & _ & _ & _ & _ & _ & Hmw0 & _).
      cbv zeta in Hmw0.
      assert (Hh_other : held St s0 (if first then arg1 else arg2)).
      { destruct first; assumption. }
      set (other := if first then arg1 else arg2) in *.
      unfold BA.simplify_only_one_side_known.
      set (full := n_contents Nk nums).
      pose (inv :=
        fun (acc : option PR.Set_.t) (s : ocaml_state)
            (rest : list NI.Num.t) =>
          exists seen : list NI.Num.t,
            full = seen ++ rest /\ ok St s /\ stays St st s
            /\ grows St st s
            /\ match acc with
               | None => True
               | Some ps =>
                 (forall pr : PR.t, In pr ps -> pr_ok other s pr)
                 /\ forall c : NI.Num.t,
                      In c seen ->
                      forall j r : Z,
                        in_range w j = true -> result_of c j = Some r ->
                        exists pr : PR.t,
                          In pr ps /\ pr_covers other s pr j r
               end).
      eapply wp_bind_runs_alike;
        [ exact ((ks_fold _ _ HS) _ _ nums _ n st) | ].
      refine (wp_fold_of_list _ _ inv _ n _ _ full (Some PR.Set_.empty) st _).
      - (* One number of the set. *)
        intros c acc s rest (seen & Hfull & Hok_s & Hst_s & Hg_s & Hacc).
        assert (Hc_in : In c full).
        { rewrite Hfull. apply in_or_app. right. left. reflexivity. }
        assert (Hnone :
          forall s' : ocaml_state,
            ok St s' -> stays St st s' -> grows St st s' ->
            inv None s' rest).
        { intros s' Hok' Hst' Hg'. exists (seen ++ [c]).
          split; [ rewrite <- app_assoc; exact Hfull | ].
          split; [ exact Hok' | split; [ exact Hst' | split; [ exact Hg' | ] ]
            ].
          exact I. }
        destruct acc as [ps | ]; cbv beta iota;
          [ | apply wp_ret; exact (Hnone s Hok_s Hst_s Hg_s) ].
        destruct Hacc as [Hps Hcov].
        assert (Hhc : held St s c).
        { apply ((kh_contents _ _ _ HH) s nums c Hok_s); [ | exact Hc_in ].
          exact (held_later St st s nums Hnums Hg_s). }
        (* The set after one more element. *)
        assert (Hadd :
          forall (s' : ocaml_state) (pr : PR.t),
            ok St s' -> stays St s s' -> grows St s s' ->
            pr_ok other s' pr ->
            (forall j r : Z,
               in_range w j = true -> result_of c j = Some r ->
               pr_covers other s' pr j r) ->
            wp (bind (PR.Set_.add pr ps) (fun tmp2 => ret (Some tmp2)))
              (fun a' s'' => inv a' s'' rest) any_exn n s').
        { intros s' pr Hok' Hst' Hg' Hpr Hnew.
          assert (Hps' : forall pr' : PR.t, In pr' ps -> pr_ok other s' pr')
            by (intros pr' H; exact (pr_ok_later other s s' pr' (Hps pr' H)
                                       Hst' Hg')).
          apply (wp_pure_step _ _ _ _ n s' (add_pure other s' pr ps Hps')).
          intros ps' (Hkeep & Hin' & Hcov'). apply wp_ret.
          exists (seen ++ [c]).
          split; [ rewrite <- app_assoc; exact Hfull | ].
          split; [ exact Hok' | split; [ stays_chain L | split; [ grows_chain
            | ] ] ].
          split.
          - intros pr' H. destruct (Hin' pr' H) as [-> | H'];
              [ exact Hpr | exact (Hps' pr' H') ].
          - intros c' Hc' j r Hj Hr. apply in_app_or in Hc'.
            destruct Hc' as [Hc' | [<- | []]].
            + destruct (Hcov c' Hc' j r Hj Hr) as (pr' & Hpr' & Hc'').
              exists pr'. split; [ exact (Hkeep pr' Hpr') | ].
              exact (pr_covers_later other s s' pr' j r Hc'' Hst' Hg').
            + exact (Hcov' j r (Hnew j r Hj Hr)). }
        apply (wp_bind_post _ _
                 (fun a s' => s' = s /\ table_ok s a (result_of c)) _ n s
                 (Htable c s Hok_s Hst_s Hg_s Hhc (Hnfit c Hc_in))).
        intros a s' [-> [Hsound Hextra]].
        destruct a as [e | | | k | fw | | ]; cbn [table_extra] in Hextra;
          cbv beta iota.
        + (* A number. *)
          apply (Hadd s (PR.Exactly e) Hok_s (stays_refl St L s)
                   (grows_refl St s) Hextra).
          intros j r Hj Hr. cbn [pr_covers].
          rewrite (Hsound j Hj) in Hr. injection Hr as <-. reflexivity.
        + (* The other argument. *)
          apply (Hadd s (PR.Simple other) Hok_s (stays_refl St L s)
                   (grows_refl St s) eq_refl).
          intros j r Hj Hr. cbn [pr_covers].
          rewrite (Hsound j Hj) in Hr. injection Hr as <-.
          split; reflexivity.
        + (* The negation of the other argument. *)
          unfold IO.arg_kind. rewrite Hk1.
          apply wp_bind. apply wp_ret. cbv beta.
          walk L (keeps_machine_width starts denv0) with Hmw0 as mw s1 Hmw.
          subst mw.
          pose proof (naked_immediate_kind_held starts s1 ltac:(assumption))
            as Hik.
          walk L (keeps_to_kind starts K.Standard_int.Naked_immediate) with
            ((km_to_kind _ _ _ _ _ HM) K.Standard_int.Naked_immediate)
            as kd s2 Hkd.
          walk L (keeps_const_int_of_kind starts mw64 kd) with
            ((km_zero _ _ _ _ _ HM) mw64 kd) as zero s3 Hz.
          specialize (Hz eq_refl Hkd). cbv zeta.
          apply (Hadd s3); [ assumption | stays_chain L | grows_chain | | ].
          * left. exists zero. split; [ reflexivity | split ];
              [ assumption | exact Hz ].
          * intros j r Hj Hr. left. split.
            -- exists zero. split; [ reflexivity | split ];
                 [ assumption | exact Hz ].
            -- rewrite <- (Hextra j). exact Hr.
        + (* The complement of the other argument. *)
          destruct Hextra as [Hk Hnot]. cbv zeta.
          assert (Hp :
            prim_not other (P.Unary (P.Int_arith k P.Not) other)).
          { unfold prim_not. rewrite Hk, Hk2. reflexivity. }
          apply (Hadd s (PR.Prim (P.Unary (P.Int_arith k P.Not) other)) Hok_s
                   (stays_refl St L s) (grows_refl St s) (or_intror Hp)).
          intros j r Hj Hr. right. split; [ exact Hp | ].
          rewrite (Hnot j) in Hr. injection Hr as <-. reflexivity.
        + (* A negation of floats: no answer of these tables. *)
          contradiction.
        + (* Nothing is known. *)
          apply wp_ret. exact (Hnone s Hok_s Hst_s Hg_s).
        + (* No result. *)
          apply wp_ret. exists (seen ++ [c]).
          split; [ rewrite <- app_assoc; exact Hfull | ].
          split; [ exact Hok_s | split; [ exact Hst_s | split; [ exact Hg_s |
            ] ] ].
          split; [ exact Hps | ].
          intros c' Hc' j r Hj Hr. apply in_app_or in Hc'.
          destruct Hc' as [Hc' | [<- | []]]; [ exact (Hcov c' Hc' j r Hj Hr) |
            ].
          rewrite (Hsound j Hj) in Hr. discriminate Hr.
      - (* The end of the fold. *)
        intros acc s (seen & Hfull & Hok_s & Hst_s & Hg_s & Hacc).
        rewrite app_nil_r in Hfull.
        destruct acc as [ps | ]; cbv beta iota.
        + destruct Hacc as [Hps Hcov].
          apply (check_end first n s ps); [ assumption | stays_chain L
            | grows_chain | exact Hdenv | exact Hps | ].
          intros i1 i2 r Hi1 Hi2 Heval.
          destruct (Hlink i1 i2 r Hi1 Hi2 Heval) as (c & Hc & Hj & Hr).
          fold full in Hc. rewrite Hfull in Hc.
          exact (Hcov c Hc _ r Hj Hr).
        + apply unknown_end; [ assumption | stays_chain L | grows_chain
            | exact Hdenv ].
      - (* The start of the fold. *)
        exists []. split; [ reflexivity | ].
        split; [ exact Hok | split; [ exact (stays_refl St L st) | ] ].
        split; [ exact (grows_refl St st) | ].
        split; [ intros pr [] | intros c [] ].
    Qed.

    (* -------------------------------------------------------------- *)
    (* The whole function                                             *)
    (* -------------------------------------------------------------- *)

    Lemma simplify_ok (n : nat) :
      wp (BA.simplify op dacc term dbg arg1 arg1_ty arg2 arg2_ty x) result
        any_exn n s0.
    Proof.
      pose proof Hstart as (Henv & Ha1 & Ht1 & Ha2 & Ht2 & _ & Hmw0 & Hpfit &
        _).
      cbv zeta in Hmw0.
      unfold BA.simplify.
      walk L (keeps_denv starts dacc) with
        (rat_wp _ _ _ _ _ (reify_text_da_denv _ (HX s0) dacc))
        as denv s1 Hdenv.
      destruct Hdenv as [Hdenv ->]. subst denv.
      walk L (keeps_typing_env starts denv0) with
        (rat_wp _ _ _ _ _ (reify_text_de_typing_env _ (HX s0) denv0))
        as te s1 Hte.
      destruct Hte as [Hte ->]. subst te.
      walk2 L (keeps_prover starts (denv_typing_env (Xs s0) denv0) arg1_ty)
        with (HP (denv_typing_env (Xs s0) denv0, arg1_ty))
        and (Hpfit (denv_typing_env (Xs s0) denv0) arg1_ty)
        as proof1 s1 Hcov1 Hfit1.
      specialize (Hcov1 (tenv, ty1_m) (conj Henv (conj Ht1 Hwf1))).
      cbn [fst snd] in Hcov1.
      assert (Henv1 :
        env_reads (Rs s1) (denv_typing_env (Xs s0) denv0) tenv)
        by carry HF L Henv.
      assert (Ht2' : type_reads (Rs s1) arg2_ty ty2_m) by carry HF L Ht2.
      walk2 L (keeps_prover starts (denv_typing_env (Xs s0) denv0) arg2_ty)
        with (HP (denv_typing_env (Xs s0) denv0, arg2_ty))
        and (Hpfit (denv_typing_env (Xs s0) denv0) arg2_ty)
        as proof2 s2 Hcov2 Hfit2.
      specialize (Hcov2 (tenv, ty2_m) (conj Henv1 (conj Ht2' Hwf2))).
      cbn [fst snd] in Hcov2.
      cbv zeta.
      destruct proof1 as [nums1 | | ], proof2 as [nums2 | | ];
        cbn [numbers_covered] in Hcov1, Hcov2; cbv beta iota;
        try (apply invalid_end; apply invalid_runs;
             intros i1 i2 r Hi1 Hi2 _;
             first [ exact (Hcov1 i1 Hi1) | exact (Hcov2 i2 Hi2) ]).
      - (* Both arguments known. *)
        unfold IO.ok_to_evaluate. apply wp_bind. apply wp_ret. cbv beta iota.
        assert (Hn1 : held St s2 nums1).
        { let a := decl_code NI.Num.Set_.t in
          apply (known_set_held starts a s2 nums1); [ assumption | ].
          held_solve L. }
        assert (Hn2 : held St s2 nums2).
        { let a := decl_code NI.Num.Set_.t in
          apply (known_set_held starts a s2 nums2); [ assumption | ].
          held_solve L. }
        unfold seq.
        walk L (keeps_is_empty starts nums1) as b1 s3.
        apply wp_bind_assert. intros _.
        walk L (keeps_is_empty starts nums2) as b2 s4.
        apply wp_bind_assert. intros _.
        walk L (keeps_cardinal starts nums1) as card1 s5.
        unfold or_else. destruct (card1 >? BA.max_num_possible_results).
        { apply wp_bind. apply wp_ret. cbv beta iota.
          apply unknown_end; [ assumption | stays_chain L | grows_chain
            | assumption ]. }
        walk L (keeps_cardinal starts nums2) as card2 s6.
        apply wp_bind. apply wp_ret. cbv beta.
        destruct (card2 >? BA.max_num_possible_results); cbv beta iota.
        { apply unknown_end; [ assumption | stays_chain L | grows_chain
            | assumption ]. }
        walk L (keeps_cross_product starts nums1 nums2) with
          ((ks_cross_product _ _ HS) nums1 nums2) as pairs s7 Hpairs.
        eapply wp_bind_runs_alike;
          [ exact ((ks_pair_fold _ _ HS) _ _ pairs _ n s7) | ].
        pose (inv :=
          fun (acc : PR.Set_.t) (s : ocaml_state)
              (rest : list (NI.Num.t * NI.Num.t)) =>
            exists seen : list (NI.Num.t * NI.Num.t),
              n_pair_contents Nk pairs = seen ++ rest /\ ok St s
              /\ stays St s7 s /\ grows St s7 s
              /\ (forall pr : PR.t,
                    In pr acc -> pr_ok arg1 s pr /\ exists e, pr = PR.Exactly e)
              /\ forall c1 c2 : NI.Num.t,
                   In (c1, c2) seen ->
                   forall r : Z,
                     eval_int_arith w op_m (n_value Nk c1) (n_value Nk c2)
                     = Some r ->
                     forall j : Z,
                       exists pr : PR.t, In pr acc /\ pr_covers arg1 s pr j r).
        refine (wp_fold_of_list _ _ inv _ n _ _ _ PR.Set_.empty s7 _).
        + intros [c1' c2'] acc s rest
            (seen & Hfull & Hok_s & Hst_s & Hg_s & Hall & Hcov).
          cbv beta iota.
          assert (Hin : In (c1', c2') (n_pair_contents Nk pairs)).
          { rewrite Hfull. apply in_or_app. right. left. reflexivity. }
          destruct (proj1 (Hpairs c1' c2') Hin) as [Hc1 Hc2].
          destruct (Hfit1 nums1 eq_refl c1' Hc1) as [Hf1 Hr1].
          destruct (Hfit2 nums2 eq_refl c2' Hc2) as [Hf2 Hr2].
          walk L (keeps_machine_width starts denv0) with Hmw0 as mw s' Hmw.
          assert (Hhp : held St s' (c1', c2')).
          { apply ((kh_pair_contents _ _ _ HH) s' pairs c1' c2');
              [ assumption | held_solve L | exact Hin ]. }
          apply (op_step mw op c1' c2' _ _ n s' ltac:(assumption) Hhp Hf1 Hf2
                   Hr1 Hr2).
          intros answer s'' Hans Hok'' Hha Hg'' Hst''.
          assert (Hold :
            forall pr : PR.t,
              In pr acc -> pr_ok arg1 s'' pr /\ exists e, pr = PR.Exactly e).
          { intros pr Hpr. destruct (Hall pr Hpr) as [Hpr' He].
            split; [ | exact He ].
            apply (pr_ok_later arg1 s s'' pr Hpr'); [ stays_chain L
              | grows_chain ]. }
          destruct answer as [e | ]; cbv beta iota.
          * apply (wp_pure_end _ _ _ n s''
                     (add_pure arg1 s'' (PR.Exactly e) acc
                        (fun pr H => proj1 (Hold pr H)))).
            intros ps' (Hkeep & Hnew & Hcov').
            exists (seen ++ [(c1', c2')]).
            split; [ rewrite <- app_assoc; exact Hfull | ].
            split; [ exact Hok'' | split; [ stays_chain L
              | split; [ grows_chain | ] ] ].
            split.
            -- intros pr Hpr. destruct (Hnew pr Hpr) as [-> | Hpr'];
                 [ | exact (Hold pr Hpr') ].
               split; [ split; [ exact (proj1 Hans) | exact Hha ]
                      | exists e; reflexivity ].
            -- intros c1 c2 Hc r Hr j. apply in_app_or in Hc.
               destruct Hc as [Hc | [Hc | []]].
               ++ destruct (Hcov c1 c2 Hc r Hr j) as (pr & Hpr & Hc').
                  exists pr. split; [ exact (Hkeep pr Hpr) | ].
                  apply (pr_covers_later arg1 s s'' pr j r Hc');
                    [ stays_chain L | grows_chain ].
               ++ injection Hc as <- <-. apply Hcov'. cbn [pr_covers].
                  destruct Hans as [_ He]. rewrite He in Hr.
                  injection Hr as <-. reflexivity.
          * apply wp_ret. exists (seen ++ [(c1', c2')]).
            split; [ rewrite <- app_assoc; exact Hfull | ].
            split; [ exact Hok'' | split; [ stays_chain L
              | split; [ grows_chain | ] ] ].
            split; [ exact Hold | ].
            intros c1 c2 Hc r Hr j. apply in_app_or in Hc.
            destruct Hc as [Hc | [Hc | []]].
            -- destruct (Hcov c1 c2 Hc r Hr j) as (pr & Hpr & Hc').
               exists pr. split; [ exact Hpr | ].
               apply (pr_covers_later arg1 s s'' pr j r Hc');
                 [ stays_chain L | grows_chain ].
            -- injection Hc as <- <-. cbn [op_answer] in Hans.
               rewrite Hans in Hr. discriminate Hr.
        + intros acc s (seen & Hfull & Hok_s & Hst_s & Hg_s & Hall & Hcov).
          rewrite app_nil_r in Hfull.
          apply (check_end true n s acc); [ assumption | stays_chain L
            | grows_chain | assumption | intros pr Hpr; exact (proj1 (Hall pr
              Hpr))
            | ].
          intros i1 i2 r Hi1 Hi2 Heval.
          destruct (Hcov1 i1 Hi1) as (c1 & Hc1 & <-).
          destruct (Hcov2 i2 Hi2) as (c2 & Hc2 & <-).
          assert (Hin : In (c1, c2) seen).
          { rewrite <- Hfull. exact (proj2 (Hpairs c1 c2) (conj Hc1 Hc2)). }
          exact (Hcov c1 c2 Hin r Heval _).
        + exists []. split; [ reflexivity | ].
          split; [ assumption | split; [ exact (stays_refl St L s7) | ] ].
          split; [ exact (grows_refl St s7) | ].
          split; [ intros pr [] | intros c1 c2 [] ].
      - (* The first argument known, the second not. *)
        unfold IO.ok_to_evaluate. apply wp_bind. apply wp_ret. cbv beta iota.
        assert (Hn1 : held St s2 nums1).
        { let a := decl_code NI.Num.Set_.t in
          apply (known_set_held starts a s2 nums1); [ assumption | ].
          held_solve L. }
        unfold seq.
        walk L (keeps_is_empty starts nums1) as b1 s3.
        apply wp_bind_assert. intros _.
        walk L (keeps_machine_width starts denv0) with Hmw0 as mw s4 Hmw.
        subst mw.
        apply (one_side false (fun i => IO.op_rhs_unknown mw64 op i)
                 (fun c j =>
                    eval_int_arith w (int_arith_op_of_port op)
                      (n_value Nk c) j)
                 nums1 n s4);
          [ assumption | stays_chain L | grows_chain | assumption
          | held_solve L | | | ].
        + intros c s Hok_s Hst_s Hg_s Hhc Hfc.
          apply (rhs_table op c n s Hok_s); [ | exact Hhc | exact Hfc ].
          held_solve L.
        + intros c Hc. exact (proj1 (Hfit1 nums1 eq_refl c Hc)).
        + intros i1 i2 r Hi1 Hi2 Heval.
          destruct (Hcov1 i1 Hi1) as (c & Hc & Hv). exists c.
          split; [ exact Hc | split; [ exact (proj1 Hi2) | ] ].
          rewrite Hv. exact Heval.
      - (* The second argument known, the first not. *)
        unfold IO.ok_to_evaluate. apply wp_bind. apply wp_ret. cbv beta iota.
        assert (Hn2 : held St s2 nums2).
        { let a := decl_code NI.Num.Set_.t in
          apply (known_set_held starts a s2 nums2); [ assumption | ].
          held_solve L. }
        unfold seq.
        walk L (keeps_is_empty starts nums2) as b2 s3.
        apply wp_bind_assert. intros _.
        walk L (keeps_machine_width starts denv0) with Hmw0 as mw s4 Hmw.
        subst mw.
        apply (one_side true (fun i => IO.op_lhs_unknown mw64 op i)
                 (fun c j =>
                    eval_int_arith w (int_arith_op_of_port op) j
                      (n_value Nk c))
                 nums2 n s4);
          [ assumption | stays_chain L | grows_chain | assumption
          | held_solve L | | | ].
        + intros c s Hok_s Hst_s Hg_s Hhc Hfc.
          apply (lhs_table op c n s Hok_s); [ | exact Hhc | exact Hfc ].
          held_solve L.
        + intros c Hc. exact (proj1 (Hfit2 nums2 eq_refl c Hc)).
        + intros i1 i2 r Hi1 Hi2 Heval.
          destruct (Hcov2 i2 Hi2) as (c & Hc & Hv). exists c.
          split; [ exact Hc | split; [ exact (proj1 Hi1) | ] ].
          rewrite Hv. exact Heval.
      - (* Neither argument known. *)
        apply unknown_end; [ assumption | stays_chain L | grows_chain
          | assumption ].
    Qed.

  End One_run.


End Run.
