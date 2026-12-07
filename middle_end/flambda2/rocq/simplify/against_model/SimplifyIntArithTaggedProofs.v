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


(* The proof of the statement of SimplifyIntArithTaggedSpec.v. Nothing
   here needs review but that the theorem has the statement of its name.
   Nothing is assumed in this file: the readings, the five groups of
   contracts and the premises of the statement are premises of the
   theorem, as the statement has them. This file follows no file of the
   compiler: it steps through the Rocq text of Simplify by the names of
   that text, and writes out no function of it. *)

From Stdlib Require Import ZArith Bool List.
From OxCamlFlambda2 Require Import FlambdaPrimitive
  FlambdaPrimitiveSpec.
From OxCamlFlambda2 Require FlambdaTermLanguage FlambdaKind.
From OxCamlFlambda2Types Require Import FlambdaSimplifyArithSpec.
From OxCamlFlambda2Types Require FlambdaTypeGrammar FlambdaTypingEnv
  FlambdaTypingEnvRefinementSpec FlambdaProversSpec
  FlambdaSimplifyPrimitivesSpec FlambdaSimplifyArithProofs
  FlambdaSimplifyPassSpec FlambdaSimplifyPassProofs.
From Simplify Require Import Port_monad Kit_laws.
Require Simplify.Simplify_binary_primitive.
From Simplify.contracts Require List.
From Simplify.decl Require Bound_var Debuginfo Downwards_acc
  Downwards_env Flambda Flambda2_types Flambda_kind Flambda_primitive
  Number_adjuncts Or_invalid Scalar Simple Simplified_named
  Simplify_primitive_result Target_system.
From SimplifyAgainstModel Require Import FlambdaPortIntArithTableSpec
  FlambdaPortIntArithTableProofs FlambdaPortIntArithInvalidSpec
  FlambdaPortIntArithInvalidProofs FlambdaPortIntArithInvalidTermSpec
  FlambdaPortIntArithInvalidTermProofs
  FlambdaPortIntArithExactlyKernelProofs
  FlambdaModelIntArithOtherPrimitiveSpec
  FlambdaModelIntArithOtherPrimitiveProofs
  FlambdaModelIntArithTheseTypedSpec FlambdaModelIntArithTheseTypedProofs
  SimplifyOutcomeSpec
  SimplifyOutcomeProofs SimplifyReadingsSpec SimplifyContractsSpec
  SimplifyTactics SimplifyIntArithTaggedSpec.
Import ListNotations.

Local Open Scope Z_scope.

(* ======================================================================== *)
(* 1. What a possible result of Simplify says                               *)
(* ======================================================================== *)

(* [other] is the argument that is not known, [other_m] its reading;
   [j] is a number that the other argument may be, [r] a result of
   the operation there. What an element of Simplify's set of possible
   results says of them: a number whose reading is [r]; the other
   argument, and [r] is [j]; another primitive on the other argument,
   the negation or the complement, and [r] is that of [j]. *)
Definition covers (R : readings) (other : Simple.t)
    (other_m : FlambdaIdentifiers.simple) (pr : Possible_result.t) (j r : Z)
    : Prop :=
  match pr with
  | Possible_result.Exactly e => value_of R e = r
  | Possible_result.Simple s => s = other /\ r = j
  | Possible_result.Prim p =>
    (primitive_reads R p (negation_of other_m)
     /\ eval_int_arith tagged_width Model.Sub 0 j = Some r)
    \/ (primitive_reads R p (complement_of other_m)
        /\ r
           = eval_unary_int_arith FlambdaKind.Standard_tagged_immediate
               Model.Not j)
  end.

(* An element that Simplify may have put in the set. *)
Definition element_ok (R : readings) (other : Simple.t)
    (other_m : FlambdaIdentifiers.simple) (pr : Possible_result.t) : Prop :=
  match pr with
  | Possible_result.Exactly _ => True
  | Possible_result.Simple s => s = other
  | Possible_result.Prim p =>
    primitive_reads R p (negation_of other_m)
    \/ primitive_reads R p (complement_of other_m)
  end.

(* An element of the set says it. *)
Definition covered (R : readings) (other : Simple.t)
    (other_m : FlambdaIdentifiers.simple) (s : Possible_result.Set_.t) (j r : Z)
    : Prop :=
  exists pr : Possible_result.t, In pr s /\ covers R other other_m pr j r.

(* What an answer of a table says on the lines that make another
   primitive: the operation is the negation, or the complement at the
   kind of the tagged immediates, of the other argument. The tables of
   the integers never answer a negation of floats. *)
Definition other_primitive_answer (a : answer Num.t)
    (result : Z -> option Z) : Prop :=
  match a with
  | Simplify.Simplify_binary_primitive.Negation_of_the_other_side =>
    forall j : Z, result j = eval_int_arith tagged_width Model.Sub 0 j
  | Simplify.Simplify_binary_primitive.Bitwise_not_of_the_other_side
      kind =>
    kind = K.Standard_int.Tagged_immediate
    /\ forall j : Z,
         result j
         = Some
             (eval_unary_int_arith
                FlambdaKind.Standard_tagged_immediate Model.Not j)
  | Simplify.Simplify_binary_primitive
      .Float_negation_of_the_other_side _ =>
    False
  | Simplify.Simplify_binary_primitive.Exactly _
  | Simplify.Simplify_binary_primitive.The_other_side
  | Simplify.Simplify_binary_primitive.Cannot_simplify
  | Simplify.Simplify_binary_primitive.Invalid =>
    True
  end.

(* Of a function on the elements of the set: it keeps the state, and
   answers a number of an element that is that number, and none of
   another element. *)
Definition keeps_numbers (f : Possible_result.t -> M (option Num.t))
    : Prop :=
  forall pr : Possible_result.t,
    exists o : option Num.t,
      f pr = ret o
      /\ forall e : Num.t, o = Some e <-> pr = Possible_result.Exactly e.

(* The text of the library's filter with such a function: not more
   numbers than elements, and where as many, each element is a number
   that is kept. *)
Lemma filter_numbers (f : Possible_result.t -> M (option Num.t)) :
  keeps_numbers f ->
  forall l : list Possible_result.t,
    if_returns (Simplify.contracts.List.filter_map_text f l)
      (fun numbers : list Num.t =>
         (Datatypes.length numbers <= Datatypes.length l)%nat
         /\ (Datatypes.length numbers = Datatypes.length l ->
             forall pr : Possible_result.t,
               In pr l ->
               exists e : Num.t,
                 pr = Possible_result.Exactly e /\ In e numbers)).
Proof.
  intros Hf. induction l as [ | pr0 l IH];
    cbn [Simplify.contracts.List.filter_map_text].
  - m_ret. split; [exact (le_n 0) | intros _ pr []].
  - destruct (Hf pr0) as (o & Hfo & Ho). rewrite Hfo. m_pure.
    destruct o as [e0 | ].
    + m_with IH as numbers [Hle Hall]. m_ret. cbn [Datatypes.length].
      split; [exact (le_n_S _ _ Hle) | ].
      intros Hlength pr [<- | Hpr].
      * exists e0. split; [exact (proj1 (Ho e0) eq_refl) | left; reflexivity].
      * injection Hlength as Hlength.
        destruct (Hall Hlength pr Hpr) as (e & -> & He).
        exists e. split; [reflexivity | right; exact He].
    + m_weaken IH as numbers [Hle Hall]. cbn [Datatypes.length].
      split; [exact (le_S _ _ Hle) | ].
      intros Hlength. exfalso. rewrite Hlength in Hle.
      exact (Nat.nle_succ_diag_l _ Hle).
Qed.

(* The term that the check of the possible results takes first, by the
   form of the set. *)
Definition named_for (R : readings) (term : Named.t) (dbg : Debuginfo.t)
    (s : Possible_result.Set_.t) (named : Named.t) : Prop :=
  match s with
  | [Possible_result.Exactly i] =>
    exists s0 : Simple.t,
      named = Simplify.decl.Flambda.Simple s0 /\ number_simple R i s0
  | [Possible_result.Prim p] => named = Simplify.decl.Flambda.Prim p dbg
  | [Possible_result.Simple s1] => named = Simplify.decl.Flambda.Simple s1
  | _ => named = term
  end.

(* The type and the simple that the check takes next. With a simple:
   the set is that one simple, or every element is a number whose
   reading is the integer of one number, of which the simple is the
   constant. Without: the reading of the type is the type of any tagged
   immediate, or the type of a list of integers, which is no alias and
   has the reading of every element. *)
Definition type_for (R : readings) (s : Possible_result.Set_.t)
    (p : T.t * option Simple.t) : Prop :=
  match snd p with
  | Some s0 =>
    s = [Possible_result.Simple s0]
    \/ exists c : Num.t,
         number_simple R c s0
         /\ forall pr : Possible_result.t,
              In pr s ->
              exists e : Num.t,
                pr = Possible_result.Exactly e
                /\ value_of R e = value_of R c
  | None =>
    type_reads R (fst p) FlambdaTypeGrammar.any_tagged_immediate
    \/ exists l : list Z,
         type_reads R (fst p) (FlambdaTypeGrammar.these_tagged_immediates l)
         /\ FlambdaTypeGrammar.get_alias_opt
              (FlambdaTypeGrammar.these_tagged_immediates l)
            = None
         /\ forall pr : Possible_result.t,
              In pr s ->
              exists e : Num.t,
                pr = Possible_result.Exactly e /\ In (value_of R e) l
  end.

(* The type of the integers of a list that is not of one integer is no
   alias. *)
Lemma these_is_no_alias (l : list Z) :
  (forall i : Z, l <> [i]) ->
  FlambdaTypeGrammar.get_alias_opt
    (FlambdaTypeGrammar.these_tagged_immediates l)
  = None.
Proof.
  intros Hl. destruct l as [ | i [ | i' l]];
    [reflexivity | exfalso; exact (Hl i eq_refl) | reflexivity].
Qed.

(* The model's [must_be_singleton] has an answer for the type of any
   tagged immediate, and for the type of the integers of a list. *)
Lemma any_has_an_answer :
  FlambdaTypeGrammar.must_be_singleton
    FlambdaTypeGrammar.any_tagged_immediate
  <> None.
Proof. discriminate. Qed.

Lemma these_have_an_answer (l : list Z) :
  FlambdaTypeGrammar.must_be_singleton
    (FlambdaTypeGrammar.these_tagged_immediates l)
  <> None.
Proof.
  destruct l as [ | i [ | i' l]]; [discriminate | discriminate | ].
  cbn -[FlambdaContainerTypesSpec.Keyed.get_singleton].
  destruct (FlambdaContainerTypesSpec.Keyed.get_singleton Z.eqb (i :: i' :: l));
    discriminate.
Qed.

(* A result of Simplify has a reading that is a decision that is right. *)
Definition answer_correct (R : readings) (term : Named.t) (x : Bound_var.t)
    (tenv : FlambdaTypingEnv.Typing_env.t) (d : FlambdaTermLanguage.named)
    (r : SPR.t) : Prop :=
  exists a : decision, result_reads R term x r a /\ decision_correct tenv d a.

Section Under_the_contracts.

  Context (R : readings).
  Context (HN : numbers R) (HS : sets R) (HL : lists) (HM : makers R)
    (HP : provers R).

  (* ---------------------------------------------------------------- *)
  (* The set of possible results, which is Rocq text                  *)
  (* ---------------------------------------------------------------- *)

  Section One_other_side.

    Context (other : Simple.t) (other_m : FlambdaIdentifiers.simple).

    (* Where the comparison of two elements answers 0, the second says
       what the first says. *)
    Lemma compare_zero (pr pr' : Possible_result.t) :
      element_ok R other other_m pr' ->
      if_returns (Possible_result.compare pr pr')
        (fun c =>
           c = 0 ->
           forall j r : Z,
             covers R other other_m pr j r -> covers R other other_m pr' j r).
    Proof.
      intros Hok.
      destruct pr as [s1 | p1 | e1], pr' as [s2 | p2 | e2];
        cbn [Possible_result.compare];
        try (apply if_returns_ret; intro Hc; compute in Hc; discriminate Hc).
      - apply if_returns_any. intros c _ j r [_ Hr].
        split; [exact Hok | exact Hr].
      - m_weaken (prim_compare R HM p1 p2) as c Hc.
        intros Hc0 j r [[Hd Hr] | [Hd Hr]]; [left | right];
          (split; [exact (Hc Hc0 _ Hd) | exact Hr]).
      - m_weaken (num_compare R HN e1 e2) as c Hc.
        intros Hc0 j r Hr. cbn [covers] in *. rewrite <- (Hc Hc0). exact Hr.
    Qed.

    (* The set after [add]: nothing is lost, nothing else is there, and
       an element says what the new one says. *)
    Lemma add_keeps (pr : Possible_result.t) :
      forall s : Possible_result.Set_.t,
        (forall pr' : Possible_result.t,
           In pr' s -> element_ok R other other_m pr') ->
        if_returns (Possible_result.Set_.add pr s)
          (fun s' =>
             (forall pr' : Possible_result.t, In pr' s -> In pr' s')
             /\ (forall pr' : Possible_result.t,
                   In pr' s' -> pr' = pr \/ In pr' s)
             /\ (forall j r : Z,
                   covers R other other_m pr j r ->
                   covered R other other_m s' j r)).
    Proof.
      induction s as [ | pr0 rest IH]; intros Hok;
        cbn [Possible_result.Set_.add].
      - m_ret. split; [intros pr' [] | split].
        + intros pr' [<- | []]. left. reflexivity.
        + intros j r H. exists pr. split; [left; reflexivity | exact H].
      - m_with (compare_zero pr pr0 (Hok pr0 (or_introl eq_refl))) as c Hc.
        destruct (c <? 0).
        + m_ret. split; [intros pr' H; right; exact H | split].
          * intros pr' [<- | H]; [left; reflexivity | right; exact H].
          * intros j r H. exists pr. split; [left; reflexivity | exact H].
        + destruct (Z.eqb_spec c 0) as [Hc0 | Hc0].
          * m_ret. split; [intros pr' H; exact H | split].
            -- intros pr' H. right. exact H.
            -- intros j r H. exists pr0.
               split; [left; reflexivity | exact (Hc Hc0 j r H)].
          * m_with (IH (fun pr' H => Hok pr' (or_intror H))) as rest'
              (Hkeep & Hnew & Hcov).
            m_ret. split; [ | split].
            -- intros pr' [<- | H];
                 [left; reflexivity | right; exact (Hkeep pr' H)].
            -- intros pr' [<- | H]; [right; left; reflexivity | ].
               destruct (Hnew pr' H) as [-> | H'];
                 [left; reflexivity | right; right; exact H'].
            -- intros j r H. destruct (Hcov j r H) as (pr' & Hin & Hc').
               exists pr'. split; [right; exact Hin | exact Hc'].
    Qed.

  End One_other_side.

  (* ---------------------------------------------------------------- *)
  (* The operation on two numbers                                     *)
  (* ---------------------------------------------------------------- *)

  (* On two numbers that fit and whose readings are in range: the reading
     of a number that is answered is the model's result, and where none
     is answered the model has no result. *)
  Lemma op_correct (machine_width : Target_system.Machine_width.t)
      (op : P.binary_int_arith_op) (c1 c2 : Num.t) :
    fits R c1 ->
    fits R c2 ->
    in_range tagged_width (value_of R c1) = true ->
    in_range tagged_width (value_of R c2) = true ->
    if_returns (Tagged.op machine_width op c1 c2)
      (fun answer =>
         match answer with
         | Some e =>
           forall r : Z,
             eval_int_arith tagged_width (int_arith_op_of_port op)
               (value_of R c1) (value_of R c2)
             = Some r ->
             r = value_of R e
         | None =>
           eval_int_arith tagged_width (int_arith_op_of_port op)
             (value_of R c1) (value_of R c2)
           = None
         end).
  Proof.
    intros Hf1 Hf2 Hr1 Hr2.
    assert (Hsome :
      forall (f : Num.t -> Num.t -> M Num.t) (o : P.binary_int_arith_op),
        result_is_sound (value_of R) (fits R) f o ->
        if_returns (bind (f c1 c2) (fun e => ret (Some e)))
          (fun answer =>
             match answer with
             | Some e =>
               forall r : Z,
                 eval_int_arith tagged_width (int_arith_op_of_port o)
                   (value_of R c1) (value_of R c2)
                 = Some r ->
                 r = value_of R e
             | None =>
               eval_int_arith tagged_width (int_arith_op_of_port o)
                 (value_of R c1) (value_of R c2)
               = None
             end)).
    { intros f o Hf. m_with (Hf c1 c2 Hf1 Hf2 Hr1 Hr2) as e He.
      m_ret. intros r Hr. rewrite He in Hr. injection Hr as <-. reflexivity. }
    assert (Hdiv :
      forall (f : Num.t -> Num.t -> M (option Num.t))
        (o : P.binary_int_arith_op),
        some_result_is_sound (value_of R) (fits R) f o ->
        none_is_no_result (value_of R) (fits R) f o ->
        if_returns (f c1 c2)
          (fun answer =>
             match answer with
             | Some e =>
               forall r : Z,
                 eval_int_arith tagged_width (int_arith_op_of_port o)
                   (value_of R c1) (value_of R c2)
                 = Some r ->
                 r = value_of R e
             | None =>
               eval_int_arith tagged_width (int_arith_op_of_port o)
                 (value_of R c1) (value_of R c2)
               = None
             end)).
    { intros f o Hsound Hnone.
      m_weaken
        (if_returns_both _ _ _ (Hsound c1 c2 Hf1 Hf2 Hr1 Hr2)
           (Hnone c1 c2 Hf1 Hf2 Hr1 Hr2))
        as answer [H1 H2].
      destruct answer as [e | ];
        [intros r Hr; exact (H1 e eq_refl r Hr) | exact (H2 eq_refl)]. }
    destruct op as [ | | | s | s | | | ]; try destruct s;
      unfold Tagged.op; cbv zeta beta.
    - exact (Hsome _ _ (num_add R HN)).
    - exact (Hsome _ _ (num_sub R HN)).
    - exact (Hsome _ _ (num_mul R HN)).
    - exact (Hdiv _ _ (num_div R HN) (num_div_none R HN)).
    - exact (Hdiv _ _ (num_unsigned_div R HN) (num_unsigned_div_none R HN)).
    - exact (Hdiv _ _ (num_mod R HN) (num_mod_none R HN)).
    - exact (Hdiv _ _ (num_unsigned_mod R HN) (num_unsigned_mod_none R HN)).
    - exact (Hsome _ _ (num_and R HN)).
    - exact (Hsome _ _ (num_or R HN)).
    - exact (Hsome _ _ (num_xor R HN)).
  Qed.

  (* ---------------------------------------------------------------- *)
  (* The tables on the lines that make another primitive              *)
  (* ---------------------------------------------------------------- *)

  Local Abbreviation mw64 := Target_system.Machine_width.mk_Sixty_four.

  (* One step through a table: the next test of a constant, an answer
     of a constant, the cases of a test, or another answer. *)
  Ltac table_walk :=
    repeat
      match goal with
      | |- pure_if_returns
             (bind (Num.zero _) (fun _ => bind (Num.equal _ _) _)) _ =>
        apply (test_of_a_constant _ _ (num_equal R HN) _ 0);
        [exact (num_zero R HN) | assumption | ]
      | |- pure_if_returns
             (bind (Num.one _) (fun _ => bind (Num.equal _ _) _)) _ =>
        apply (test_of_a_constant _ _ (num_equal R HN) _ 1);
        [exact (num_one R HN) | assumption | ]
      | |- pure_if_returns
             (bind (Num.minus_one _) (fun _ => bind (Num.equal _ _) _)) _ =>
        apply (test_of_a_constant _ _ (num_equal R HN) _ (-1));
        [exact (num_minus_one R HN) | assumption | ]
      | |- pure_if_returns (bind (Num.zero _) (fun _ => ret _)) _ =>
        apply (exactly_a_constant (value_of R) (fits R) _ 0);
        [exact (num_zero R HN) | intros ? ?]
      | |- pure_if_returns (bind (Num.minus_one _) (fun _ => ret _)) _ =>
        apply (exactly_a_constant (value_of R) (fits R) _ (-1));
        [exact (num_minus_one R HN) | intros ? ?]
      | |- pure_if_returns (if (?a =? ?b) && _ then _ else _) _ =>
        destruct (Z.eqb_spec a b); cbn [andb]
      | |- pure_if_returns (if ?a =? ?b then _ else _) _ =>
        destruct (Z.eqb_spec a b)
      | |- pure_if_returns (ret _) _ => apply pure_if_returns_ret
      end.

  (* The end of a case: [other_primitive_answer] of the answer is [True]
     here, or the operation is one of the identities of the model's
     lemma. *)
  Ltac other_end :=
    cbn [other_primitive_answer int_arith_op_of_port signedness_of_port];
    repeat split;
    first
      [ exact (int_kind_is_tagged R HM)
      | let j := fresh "j" in
        let H := fresh "H" in
        intro j;
        repeat match goal with
               | E : value_of R _ = _ |- _ => rewrite E
               end;
        pose proof
          (int_arith_prim_identities
             FlambdaKind.Standard_tagged_immediate j) as H;
        cbv zeta in H; fold tagged_width in H;
        destruct H as (Hmul_l & Hmul_r & Hdiv & Hxor_l & Hxor_r);
        first [assumption | reflexivity] ].

  Lemma symmetric_other (op : Tagged.symmetric_op) (this_side : Num.t) :
    fits R this_side ->
    let model_op :=
      match op with
      | Tagged.Add => FlambdaPrimitive.Add
      | Tagged.Mul => FlambdaPrimitive.Mul
      | Tagged.And => FlambdaPrimitive.And
      | Tagged.Or => FlambdaPrimitive.Or
      | Tagged.Xor => FlambdaPrimitive.Xor
      end
    in
    pure_if_returns
      (Tagged.symmetric_op_one_side_unknown mw64 op this_side)
      (fun a =>
         other_primitive_answer a
           (fun j =>
              eval_int_arith tagged_width model_op j (value_of R this_side))
         /\ other_primitive_answer a
              (fun j =>
                 eval_int_arith tagged_width model_op (value_of R this_side)
                   j)).
  Proof.
    intros Hthis model_op. subst model_op.
    destruct op; cbn [Tagged.symmetric_op_one_side_unknown];
      table_walk; other_end.
  Qed.

  Lemma lhs_other (op : P.binary_int_arith_op) (rhs : Num.t) :
    fits R rhs ->
    pure_if_returns (Tagged.op_lhs_unknown mw64 op rhs)
      (fun a =>
         other_primitive_answer a
           (fun j =>
              eval_int_arith tagged_width (int_arith_op_of_port op) j
                (value_of R rhs))).
  Proof.
    intros Hrhs.
    destruct op as [ | | | s | s | | | ]; cbn [Tagged.op_lhs_unknown];
      try (eapply pure_if_returns_weaken;
           [exact (symmetric_other _ rhs Hrhs) | intros a [Hl _]; exact Hl]);
      try destruct s; table_walk; other_end.
  Qed.

  Lemma rhs_other (op : P.binary_int_arith_op) (lhs : Num.t) :
    fits R lhs ->
    pure_if_returns (Tagged.op_rhs_unknown mw64 op lhs)
      (fun a =>
         other_primitive_answer a
           (fun j =>
              eval_int_arith tagged_width (int_arith_op_of_port op)
                (value_of R lhs) j)).
  Proof.
    intros Hlhs.
    destruct op as [ | | | s | s | | | ]; cbn [Tagged.op_rhs_unknown];
      try (eapply pure_if_returns_weaken;
           [exact (symmetric_other _ lhs Hlhs) | intros a [_ Hr]; exact Hr]);
      try destruct s; table_walk; other_end.
  Qed.

  (* The two tables, whole: the theorem in the tree for the answers of a
     number, of the other side and of no result, and the lemma above. *)
  Lemma lhs_table (op : P.binary_int_arith_op) (rhs : Num.t) :
    fits R rhs ->
    if_returns (Tagged.op_lhs_unknown mw64 op rhs)
      (fun a =>
         answer_is_sound tagged_width (value_of R) a
           (fun j =>
              eval_int_arith tagged_width (int_arith_op_of_port op) j
                (value_of R rhs))
         /\ other_primitive_answer a
              (fun j =>
                 eval_int_arith tagged_width (int_arith_op_of_port op) j
                   (value_of R rhs))).
  Proof.
    intros Hrhs. apply if_returns_both; apply pure_if_returns_if_returns.
    - exact
        (op_lhs_unknown_sound mw64 (value_of R) (fits R) (num_zero R HN)
           (num_one R HN) (num_minus_one R HN) (num_equal R HN) op rhs Hrhs).
    - exact (lhs_other op rhs Hrhs).
  Qed.

  Lemma rhs_table (op : P.binary_int_arith_op) (lhs : Num.t) :
    fits R lhs ->
    if_returns (Tagged.op_rhs_unknown mw64 op lhs)
      (fun a =>
         answer_is_sound tagged_width (value_of R) a
           (fun j =>
              eval_int_arith tagged_width (int_arith_op_of_port op)
                (value_of R lhs) j)
         /\ other_primitive_answer a
              (fun j =>
                 eval_int_arith tagged_width (int_arith_op_of_port op)
                   (value_of R lhs) j)).
  Proof.
    intros Hlhs. apply if_returns_both; apply pure_if_returns_if_returns.
    - exact
        (op_rhs_unknown_sound mw64 (value_of R) (fits R) (num_zero R HN)
           (num_one R HN) (num_minus_one R HN) (num_equal R HN) op lhs Hlhs).
    - exact (rhs_other op lhs Hlhs).
  Qed.

  (* ---------------------------------------------------------------- *)
  (* The function, on inputs that read                                *)
  (* ---------------------------------------------------------------- *)

  Section The_function.

    Context (op : P.binary_int_arith_op) (dacc : DA.t) (term : Named.t)
      (dbg : Debuginfo.t) (arg1 : Simple.t) (arg1_ty : T.t)
      (arg2 : Simple.t) (arg2_ty : T.t) (x : Bound_var.t)
      (tenv : FlambdaTypingEnv.Typing_env.t)
      (arg1_m : FlambdaIdentifiers.simple)
      (ty1_m : FlambdaTypeGrammar.flambda_type)
      (arg2_m : FlambdaIdentifiers.simple)
      (ty2_m : FlambdaTypeGrammar.flambda_type).
    Context
      (Hin :
         inputs_read R dacc term arg1 arg1_ty arg2 arg2_ty tenv
           (arith op arg1_m arg2_m) arg1_m ty1_m arg2_m ty2_m).
    Context (Hwidth : width_is_64 dacc).
    Context
      (Hfits1 : answer_fits R dacc arg1_ty)
      (Hfits2 : answer_fits R dacc arg2_ty).
    Context
      (Hbottom : FlambdaTypingEnv.Typing_env.is_bottom tenv = false)
      (Hfresh : type_of_variable R dacc x = None).
    Context
      (Hty1 : FlambdaSimplifyPrimitivesSpec.argument_type tenv arg1_m ty1_m)
      (Hty2 : FlambdaSimplifyPrimitivesSpec.argument_type tenv arg2_m ty2_m)
      (Hwf1 : FlambdaProversSpec.well_formed_input tenv ty1_m)
      (Hwf2 : FlambdaProversSpec.well_formed_input tenv ty2_m).

    Local Abbreviation d := (arith op arg1_m arg2_m).
    Local Abbreviation op_m := (int_arith_op_of_port op).
    Local Abbreviation is_correct := (answer_correct R term x tenv d).
    Local Abbreviation possible1 := (possible_tagged_immediate tenv ty1_m).
    Local Abbreviation possible2 := (possible_tagged_immediate tenv ty2_m).

    (* The environment is a reading of the accumulator. *)
    Lemma accumulator : accumulator_reads R dacc tenv.
    Proof. destruct Hin as (Hacc & _). exact Hacc. Qed.

    (* The term that Simplify is given is a primitive. *)
    Lemma term_is_a_primitive :
      exists (prim : P.t) (dbg' : Debuginfo.t),
        term = Simplify.decl.Flambda.Prim prim dbg'.
    Proof.
      destruct Hin as (_ & _ & _ & _ & _ & Hterm).
      destruct term as [s | prim dbg' | | | ]; cbn [term_reads] in Hterm;
        try contradiction.
      - destruct Hterm as (s_m & _ & Hd). discriminate Hd.
      - exists prim, dbg'. reflexivity.
    Qed.

    (* ------------------------------------------------------------ *)
    (* What is right in the model                                   *)
    (* ------------------------------------------------------------ *)

    Lemma of_the_model (o : FlambdaSimplifyPassSpec.outcome) :
      FlambdaSimplifyPassProofs.outcome_sound tenv d o ->
      outcome_correct tenv d o.
    Proof. exact (proj2 (outcome_correct_is_the_models tenv d o)). Qed.

    (* The type of any tagged immediate. *)
    Lemma any_correct :
      outcome_correct tenv d
        (FlambdaSimplifyPassSpec.Stays_with_type
           FlambdaTypeGrammar.any_tagged_immediate).
    Proof.
      apply of_the_model.
      exact
        (FlambdaSimplifyPassProofs.int_arith_tagged_any tenv op_m arg1_m
           arg2_m).
    Qed.

    (* No result: Invalid. *)
    Lemma invalid_correct :
      (forall i1 i2 r : Z,
         possible1 i1 ->
         possible2 i2 ->
         eval_int_arith tagged_width op_m i1 i2 = Some r ->
         False) ->
      outcome_correct tenv d FlambdaSimplifyPassSpec.Becomes_invalid.
    Proof.
      intros H. apply of_the_model.
      exact
        (FlambdaSimplifyPassProofs.check_possible_results_sound tenv op_m
           arg1_m arg2_m ty1_m ty2_m Hty1 Hty2 Hwf1 Hwf2 true []
           (fun i1 i2 r Hi1 Hi2 Heval =>
              False_ind _ (H i1 i2 r Hi1 Hi2 Heval))).
    Qed.

    (* One result: its constant. *)
    Lemma constant_correct (c : Z) :
      (forall i1 i2 r : Z,
         possible1 i1 ->
         possible2 i2 ->
         eval_int_arith tagged_width op_m i1 i2 = Some r ->
         r = c) ->
      outcome_correct tenv d
        (FlambdaSimplifyPassSpec.Becomes_simple
           (FlambdaIdentifiers.Const (FlambdaIdentifiers.Tagged_immediate c))).
    Proof.
      intros H. apply of_the_model.
      exact
        (FlambdaSimplifyPassProofs.check_possible_results_sound tenv op_m
           arg1_m arg2_m ty1_m ty2_m Hty1 Hty2 Hwf1 Hwf2 true
           [FlambdaSimplifyPassSpec.Result_exactly c]
           (fun i1 i2 r Hi1 Hi2 Heval =>
              or_introl
                (or_introl
                   (f_equal FlambdaSimplifyPassSpec.Result_exactly
                      (eq_sym (H i1 i2 r Hi1 Hi2 Heval)))))).
    Qed.

    (* Every result is in a list: the type of its integers. By the
       model's lemma for any such list, and not by the model's check,
       which answers a constant on a list of one integer twice. *)
    Lemma these_correct (l : list Z) :
      (forall i1 i2 r : Z,
         possible1 i1 ->
         possible2 i2 ->
         eval_int_arith tagged_width op_m i1 i2 = Some r ->
         In r l) ->
      outcome_correct tenv d
        (FlambdaSimplifyPassSpec.Stays_with_type
           (FlambdaTypeGrammar.these_tagged_immediates l)).
    Proof.
      intros H.
      exact
        (int_arith_tagged_these_typed tenv op_m arg1_m arg2_m ty1_m ty2_m l
           Hty1 Hty2 Hwf1 Hwf2 H).
    Qed.

    Section One_side.

      (* [first]: the argument that is not known is the first. *)
      Context (first : bool).

      Local Abbreviation other := (if first then arg1 else arg2).
      Local Abbreviation other_m := (if first then arg1_m else arg2_m).

      Lemma other_reads : simple_reads R other other_m.
      Proof.
        destruct Hin as (_ & Ha1 & _ & Ha2 & _ & _).
        destruct first; assumption.
      Qed.

      (* Every result is the other argument. *)
      Lemma other_correct :
        (forall i1 i2 r : Z,
           possible1 i1 ->
           possible2 i2 ->
           eval_int_arith tagged_width op_m i1 i2 = Some r ->
           r = (if first then i1 else i2)) ->
        outcome_correct tenv d
          (FlambdaSimplifyPassSpec.Becomes_simple other_m).
      Proof.
        intros H. apply of_the_model.
        exact
          (FlambdaSimplifyPassProofs.check_possible_results_sound tenv op_m
             arg1_m arg2_m ty1_m ty2_m Hty1 Hty2 Hwf1 Hwf2 first
             [FlambdaSimplifyPassSpec.Result_other_side]
             (fun i1 i2 r Hi1 Hi2 Heval =>
                or_intror
                  (conj (or_introl eq_refl) (H i1 i2 r Hi1 Hi2 Heval)))).
      Qed.

      (* Every result is the negation of the other argument. *)
      Lemma negation_correct :
        (forall i1 i2 r : Z,
           possible1 i1 ->
           possible2 i2 ->
           eval_int_arith tagged_width op_m i1 i2 = Some r ->
           eval_int_arith tagged_width Model.Sub 0 (if first then i1 else i2)
           = Some r) ->
        forall (y : FlambdaIdentifiers.variable)
          (declared : FlambdaKind.flambda_kind)
          (body : FlambdaTermLanguage.expr),
          FlambdaTypingEnvRefinementSpec.expr_refines_under tenv
            (FlambdaTermLanguage.Let y declared d body)
            (FlambdaTermLanguage.Let y declared (negation_of other_m) body).
      Proof.
        intros H y declared body.
        pose proof
          (let_int_arith_tagged_prim tenv y declared op_m arg1_m arg2_m
             ty1_m ty2_m body Hty1 Hty2 Hwf1 Hwf2) as Hlemma.
        cbv zeta in Hlemma.
        destruct Hlemma as (Hneg2 & Hneg1 & _ & _).
        destruct first.
        - apply Hneg1. intros i1 i2 Hi1 Hi2 r' Hr'.
          exact (H i1 i2 r' Hi1 Hi2 Hr').
        - apply Hneg2. intros i1 i2 Hi1 Hi2 r' Hr'.
          exact (H i1 i2 r' Hi1 Hi2 Hr').
      Qed.

      (* Every result is the complement of the other argument. *)
      Lemma complement_correct :
        (forall i1 i2 r : Z,
           possible1 i1 ->
           possible2 i2 ->
           eval_int_arith tagged_width op_m i1 i2 = Some r ->
           r
           = eval_unary_int_arith FlambdaKind.Standard_tagged_immediate
               Model.Not (if first then i1 else i2)) ->
        forall (y : FlambdaIdentifiers.variable)
          (declared : FlambdaKind.flambda_kind)
          (body : FlambdaTermLanguage.expr),
          FlambdaTypingEnvRefinementSpec.expr_refines_under tenv
            (FlambdaTermLanguage.Let y declared d body)
            (FlambdaTermLanguage.Let y declared (complement_of other_m) body).
      Proof.
        intros H y declared body.
        pose proof
          (let_int_arith_tagged_prim tenv y declared op_m arg1_m arg2_m
             ty1_m ty2_m body Hty1 Hty2 Hwf1 Hwf2) as Hlemma.
        cbv zeta in Hlemma.
        destruct Hlemma as (_ & _ & Hnot2 & Hnot1).
        destruct first.
        - apply Hnot1. intros i1 i2 Hi1 Hi2 r' Hr'.
          exact (H i1 i2 r' Hi1 Hi2 Hr').
        - apply Hnot2. intros i1 i2 Hi1 Hi2 r' Hr'.
          exact (H i1 i2 r' Hi1 Hi2 Hr').
      Qed.

    End One_side.

    (* ------------------------------------------------------------ *)
    (* What Simplify returns at the end                             *)
    (* ------------------------------------------------------------ *)

    (* A result made of the term of a simple. *)
    Lemma created_simple (dacc' : DA.t) (s0 : Simple.t)
        (s_m : FlambdaIdentifiers.simple) :
      simple_reads R s0 s_m ->
      outcome_correct tenv d (FlambdaSimplifyPassSpec.Becomes_simple s_m) ->
      if_returns
        (SPR.create (Simplify.decl.Flambda.Simple s0) false dacc')
        is_correct.
    Proof.
      intros Hreads Hright.
      m_weaken
        (make_result R HM (Simplify.decl.Flambda.Simple s0) false dacc')
        as r Hr.
      destruct r as [simplified | f]; [ | contradiction].
      destruct Hr as [_ Hnamed].
      destruct (SPR.simplified_named simplified) as [sn | ] eqn:Hsn;
        [ | contradiction].
      cbn [is_the_term] in Hnamed.
      exists (Decides (FlambdaSimplifyPassSpec.Becomes_simple s_m)).
      split; [ | exact Hright].
      unfold result_reads. rewrite Hsn. cbv beta iota. rewrite Hnamed.
      exists s_m. split; [exact Hreads | reflexivity].
    Qed.

    (* A result made of the term of a primitive, with an accumulator
       that has a type for the variable: the term that Simplify was
       given, or another primitive that reads. *)
    Lemma created_prim (dacc' : DA.t) (prim : P.t) (dbg0 : Debuginfo.t)
        (ty' : T.t) (ty_m : FlambdaTypeGrammar.flambda_type) (a : decision) :
      type_of_variable R dacc' x = Some ty' ->
      type_reads R ty' ty_m ->
      (term = Simplify.decl.Flambda.Prim prim dbg0
       /\ a = Decides (FlambdaSimplifyPassSpec.Stays_with_type ty_m))
      \/ (exists d' : FlambdaTermLanguage.named,
            primitive_reads R prim d' /\ a = Becomes_primitive d' ty_m) ->
      decision_correct tenv d a ->
      if_returns
        (SPR.create (Simplify.decl.Flambda.Prim prim dbg0) false dacc')
        is_correct.
    Proof.
      intros Hvar Hty' Hcase Hright.
      m_weaken
        (make_result R HM (Simplify.decl.Flambda.Prim prim dbg0) false
           dacc')
        as r Hr.
      destruct r as [simplified | f]; [ | contradiction].
      destruct Hr as [Hdacc Hnamed].
      destruct (SPR.simplified_named simplified) as [sn | ] eqn:Hsn;
        [ | contradiction].
      cbn [is_the_term] in Hnamed.
      exists a. split; [ | exact Hright].
      unfold result_reads. rewrite Hsn. cbv beta iota. rewrite Hnamed, Hdacc.
      exists ty', ty_m.
      split; [exact Hvar | split; [exact Hty' | exact Hcase]].
    Qed.

    (* The term stays, with a type that is right. *)
    Lemma stays_correct (dacc' : DA.t) (ty' : T.t)
        (ty_m : FlambdaTypeGrammar.flambda_type) :
      type_of_variable R dacc' x = Some ty' ->
      type_reads R ty' ty_m ->
      outcome_correct tenv d (FlambdaSimplifyPassSpec.Stays_with_type ty_m) ->
      if_returns (SPR.create term false dacc') is_correct.
    Proof.
      intros Hvar Hty' Hright.
      destruct term_is_a_primitive as (prim & dbg0 & Hterm).
      pose proof
        (created_prim dacc' prim dbg0 ty' ty_m _ Hvar Hty'
           (or_introl (conj Hterm eq_refl)) Hright) as H.
      rewrite <- Hterm in H. exact H.
    Qed.

    (* The answer that nothing is known: the term stays, with the type
       of any tagged immediate. *)
    Lemma unknown_correct (denv : DE.t) :
      if_returns
        (Tagged_arith.simplify_result_unknown op dacc term x denv tt)
        is_correct.
    Proof.
      unfold Tagged_arith.simplify_result_unknown.
      m_any machine_width. m_assoc.
      unfold Tagged.unknown, Tagged.arg_kind.
      rewrite (kind_is_tagged R HM). m_pure.
      m_with
        (variable_gets_a_type R HM dacc x _ tenv _ accumulator Hbottom
           Hfresh (type_any_tagged R HM) eq_refl any_has_an_answer)
        as dacc' (ty' & ty_m' & Hvar & Hty' & Hweaker).
      exact
        (stays_correct dacc' ty' _ Hvar Hty'
           (stays_with_a_weaker_type _ _ _ _ any_correct Hweaker)).
    Qed.

    (* The answer Invalid, where the operation has no result. *)
    Lemma invalid_result (kind : K.t) :
      (forall i1 i2 r : Z,
         possible1 i1 ->
         possible2 i2 ->
         eval_int_arith tagged_width op_m i1 i2 = Some r ->
         False) ->
      if_returns (Tagged_arith.simplify_result_invalid dacc x kind tt)
        is_correct.
    Proof.
      intros H.
      m_weaken (result_invalid_is_invalid kind dacc x (make_invalid R HM))
        as r Hr.
      exists (Decides FlambdaSimplifyPassSpec.Becomes_invalid).
      split; [ | exact (invalid_correct H)].
      destruct r as [simplified | f]; [ | contradiction].
      unfold result_reads. cbn [is_invalid_result] in Hr. rewrite Hr.
      reflexivity.
    Qed.

    (* A primitive does not read as a negation and as a complement. *)
    Lemma not_both_readings (p : P.t) (a b : FlambdaIdentifiers.simple) :
      primitive_reads R p (negation_of a) ->
      primitive_reads R p (complement_of b) ->
      False.
    Proof.
      intros Hn Hc.
      destruct p; try exact Hn; cbn [primitive_reads] in Hn, Hc;
        repeat
          match type of Hn with
          | context [match ?v with _ => _ end] => destruct v; try exact Hn
          end.
      - destruct Hn as (m & _ & E). discriminate E.
      - destruct Hc as (m1 & m2 & _ & _ & E). discriminate E.
    Qed.

    (* ------------------------------------------------------------ *)
    (* The check of the possible results                            *)
    (* ------------------------------------------------------------ *)

    (* On a set of which every element may be there, and which says of
       every pair of numbers that the two arguments may be what the
       operation gives: the result is right. *)
    (* The type where nothing more is known: that of any tagged
       immediate. *)
    Ltac unknown_type :=
      let machine_width := fresh "machine_width" in
      m_any machine_width;
      unfold Tagged.unknown, Tagged.arg_kind;
      rewrite (kind_is_tagged R HM); m_pure; m_ret;
      unfold type_for; cbn [fst snd]; left; exact (type_any_tagged R HM).

    Lemma check_correct (first : bool) (denv : DE.t) (kind : K.t) :
      forall s : Possible_result.Set_.t,
        (forall pr : Possible_result.t,
           In pr s ->
           element_ok R (if first then arg1 else arg2)
             (if first then arg1_m else arg2_m) pr) ->
        (forall i1 i2 r : Z,
           possible1 i1 ->
           possible2 i2 ->
           eval_int_arith tagged_width op_m i1 i2 = Some r ->
           covered R (if first then arg1 else arg2)
             (if first then arg1_m else arg2_m) s (if first then i1 else i2)
             r) ->
        if_returns
          (Tagged_arith.simplify_check_possible_results op dacc term dbg x
             denv kind
             (fun u : unit =>
                Tagged_arith.simplify_result_invalid dacc x kind u)
             s)
          is_correct.
    Proof.
      intros s Hok Hcover.
      pose proof (other_reads first) as Hother.
      unfold Tagged_arith.simplify_check_possible_results.
      destruct s as [ | pr1 rest]; cbn [Possible_result.Set_.is_empty];
        m_pure.
      { apply invalid_result. intros i1 i2 r Hi1 Hi2 Heval.
        destruct (Hcover i1 i2 r Hi1 Hi2 Heval) as (pr & [] & _). }
      (* The term. *)
      apply (if_returns_bind _ _ (named_for R term dbg (pr1 :: rest))).
      { destruct rest as [ | pr2 rest];
          cbn [Possible_result.Set_.get_singleton]; m_pure.
        - destruct pr1 as [s1 | p | i]; cbn [named_for].
          + exact (make_simple R HM s1).
          + exact (make_prim R HM p dbg).
          + exact (make_term_of_number R HM i).
        - m_ret. destruct pr1; reflexivity. }
      intros named Hnamed.
      (* The type and the simple. *)
      apply (if_returns_bind _ _ (type_for R (pr1 :: rest))).
      { apply
          (if_returns_bind _ _
             (fun numbers : list Num.t =>
                (Datatypes.length numbers <= Datatypes.length (pr1 :: rest))%nat
                /\ (Datatypes.length numbers = Datatypes.length (pr1 :: rest) ->
                    forall pr : Possible_result.t,
                      In pr (pr1 :: rest) ->
                      exists e : Num.t,
                        pr = Possible_result.Exactly e /\ In e numbers))).
        { unfold Possible_result.Set_.elements. m_pure.
          eapply if_returns_as_run;
            [intros n st; apply (list_filter_map HL) | ].
          apply filter_numbers.
          intros [s1 | p | e]; eexists; (split; [reflexivity | ]);
            intros e'; split; intros H; first [discriminate H | idtac].
          - injection H as <-. reflexivity.
          - injection H as <-. reflexivity. }
        intros numbers [_ Hall].
        unfold Possible_result.Set_.cardinal.
        m_with
          (if_returns_of_run _ _
             (Simplify.contracts.List.length_returns_the_length
                (list_length HL) _ (pr1 :: rest)))
          as tmp4 ->.
        m_with
          (if_returns_of_run _ _
             (Simplify.contracts.List.length_returns_the_length
                (list_length HL) _ numbers))
          as tmp5 ->.
        destruct
          (Z.eqb_spec (Z.of_nat (Datatypes.length numbers))
             (Z.of_nat (Datatypes.length (pr1 :: rest))))
          as [Hlength | Hlength].
        - (* Every element is a number. *)
          apply Nat2Z.inj in Hlength. specialize (Hall Hlength).
          m_with (set_of_list R HS numbers) as set Hset.
          unfold Tagged.these.
          m_with (type_these R HM set) as ty Hty.
          apply
            (if_returns_bind _ _
               (fun found : option Simple.t =>
                  match found with
                  | Some s0 =>
                    exists c : Num.t,
                      contents_of R set = [c] /\ number_simple R c s0
                  | None => forall c : Num.t, contents_of R set <> [c]
                  end)).
          { m_with (set_get_singleton R HS set) as answer Hanswer.
            destruct answer as [c | ].
            - apply
                (if_returns_bind_bind (Num.to_const c)
                   Simplify.decl.Simple.const).
              m_with (make_constant_of_number R HM c) as simple Hsimple.
              m_ret. exists c. split; [exact Hanswer | exact Hsimple].
            - m_ret. exact Hanswer. }
          intros [simple | ] Hsimple; m_ret; unfold type_for; cbn [fst snd].
          + right. destruct Hsimple as (c & Hc & Hsimple). exists c.
            split; [exact Hsimple | ].
            intros pr Hpr. destruct (Hall pr Hpr) as (e & -> & He).
            exists e. split; [reflexivity | ].
            destruct (Hset e He) as (c' & Hc' & Hv). rewrite Hc in Hc'.
            destruct Hc' as [<- | []]. symmetry. exact Hv.
          + right. exists (map (value_of R) (contents_of R set)).
            split; [exact Hty | split].
            * apply these_is_no_alias. intros i Hi.
              destruct (contents_of R set) as [ | c [ | c' l]] eqn:Hcontents;
                cbn [map] in Hi; try discriminate Hi.
              exact (Hsimple c eq_refl).
            * intros pr Hpr. destruct (Hall pr Hpr) as (e & -> & He).
              exists e. split; [reflexivity | ].
              destruct (Hset e He) as (c' & Hc' & Hv). rewrite <- Hv.
              exact (in_map (value_of R) _ _ Hc').
        - (* Not every element is a number. *)
          destruct rest as [ | pr2 rest];
            cbn [Possible_result.Set_.get_singleton]; m_pure.
          + destruct pr1 as [s1 | p | i].
            * m_any tmp8. m_ret. unfold type_for. cbn [snd]. left.
              reflexivity.
            * unknown_type.
            * unknown_type.
          + unknown_type. }
      intros [ty simple_opt] Htype. cbv beta iota.
      unfold type_for in Htype. cbn [fst snd] in Htype.
      (* The end. *)
      destruct simple_opt as [simple | ]; cbv beta iota.
      - (* A simple. *)
        m_any dacc'. m_with (make_simple R HM simple) as named' ->.
        destruct Htype as [Hs | (c & Hc & Hall)].
        + (* The set is that one simple, which is the other argument. *)
          injection Hs as -> ->.
          pose proof (Hok _ (or_introl eq_refl)) as Hs1.
          cbn [element_ok] in Hs1. subst simple.
          apply (created_simple dacc' _ _ Hother).
          apply (other_correct first). intros i1 i2 r Hi1 Hi2 Heval.
          destruct (Hcover i1 i2 r Hi1 Hi2 Heval) as (pr & [<- | []] & Hc).
          destruct Hc as [_ Hr]. exact Hr.
        + (* The reading of every element is the integer of one number. *)
          apply (created_simple dacc' simple _ Hc).
          apply constant_correct. intros i1 i2 r Hi1 Hi2 Heval.
          destruct (Hcover i1 i2 r Hi1 Hi2 Heval) as (pr & Hpr & Hcov).
          destruct (Hall pr Hpr) as (e & -> & He). cbn [covers] in Hcov.
          rewrite <- Hcov. exact He.
      - (* No simple. *)
        destruct rest as [ | pr2 rest].
        + destruct pr1 as [s1 | p | i]; cbn [named_for] in Hnamed.
          * (* The one simple, which is the other argument. *)
            subst named. m_any dacc'.
            pose proof (Hok _ (or_introl eq_refl)) as Hs1.
            cbn [element_ok] in Hs1. subst s1.
            apply (created_simple dacc' _ _ Hother).
            apply (other_correct first). intros i1 i2 r Hi1 Hi2 Heval.
            destruct (Hcover i1 i2 r Hi1 Hi2 Heval) as (pr & [<- | []] & Hc).
            destruct Hc as [_ Hr]. exact Hr.
          * (* The one primitive: the negation or the complement of the
               other argument. *)
            subst named.
            destruct Htype as [Hany | (l & _ & _ & Hall)].
            -- pose proof (Hok _ (or_introl eq_refl)) as Hp.
               cbn [element_ok] in Hp.
               m_with
                 (variable_gets_a_type R HM dacc x ty tenv _ accumulator
                    Hbottom Hfresh Hany eq_refl any_has_an_answer)
                 as dacc' (ty' & ty_m' & Hvar & Hty' & Hweaker).
               pose proof
                 (stays_with_a_weaker_type _ _ _ _ any_correct Hweaker)
                 as Hstays.
               destruct Hp as [Hp | Hp].
               ++ apply
                    (created_prim dacc' p dbg ty' _
                       (Becomes_primitive
                          (negation_of (if first then arg1_m else arg2_m))
                          ty_m')
                       Hvar Hty').
                  ** right. eexists. split; [exact Hp | reflexivity].
                  ** split; [ | exact Hstays].
                     apply (negation_correct first).
                     intros i1 i2 r Hi1 Hi2 Heval.
                     destruct (Hcover i1 i2 r Hi1 Hi2 Heval)
                       as (pr & [<- | []] & Hc).
                     destruct Hc as [[_ Hr] | [Hp' _]]; [exact Hr | ].
                     exfalso. exact (not_both_readings p _ _ Hp Hp').
               ++ apply
                    (created_prim dacc' p dbg ty' _
                       (Becomes_primitive
                          (complement_of (if first then arg1_m else arg2_m))
                          ty_m')
                       Hvar Hty').
                  ** right. eexists. split; [exact Hp | reflexivity].
                  ** split; [ | exact Hstays].
                     apply (complement_correct first).
                     intros i1 i2 r Hi1 Hi2 Heval.
                     destruct (Hcover i1 i2 r Hi1 Hi2 Heval)
                       as (pr & [<- | []] & Hc).
                     destruct Hc as [[Hp' _] | [_ Hr]]; [ | exact Hr].
                     exfalso. exact (not_both_readings p _ _ Hp' Hp).
            -- exfalso.
               destruct (Hall _ (or_introl eq_refl)) as (e & He & _).
               discriminate He.
          * (* The one number: its constant. *)
            destruct Hnamed as (s0 & -> & Hs0). m_any dacc'.
            apply (created_simple dacc' s0 _ Hs0).
            apply constant_correct. intros i1 i2 r Hi1 Hi2 Heval.
            destruct (Hcover i1 i2 r Hi1 Hi2 Heval) as (pr & [<- | []] & Hc).
            cbn [covers] in Hc. symmetry. exact Hc.
        + (* Two elements or more: the term stays. *)
          assert (Hterm : named = term) by (destruct pr1; exact Hnamed).
          subst named.
          destruct Htype as [Hany | (l & Hl & Halias & Hall)].
          * m_with
              (variable_gets_a_type R HM dacc x ty tenv _ accumulator
                 Hbottom Hfresh Hany eq_refl any_has_an_answer)
              as dacc' (ty' & ty_m' & Hvar & Hty' & Hweaker).
            exact
              (stays_correct dacc' ty' _ Hvar Hty'
                 (stays_with_a_weaker_type _ _ _ _ any_correct Hweaker)).
          * m_with
              (variable_gets_a_type R HM dacc x ty tenv _ accumulator
                 Hbottom Hfresh Hl Halias (these_have_an_answer l))
              as dacc' (ty' & ty_m' & Hvar & Hty' & Hweaker).
            apply (stays_correct dacc' ty' _ Hvar Hty').
            refine (stays_with_a_weaker_type _ _ _ _ _ Hweaker).
            apply these_correct.
            intros i1 i2 r Hi1 Hi2 Heval.
            destruct (Hcover i1 i2 r Hi1 Hi2 Heval) as (pr & Hpr & Hcov).
            destruct (Hall pr Hpr) as (e & -> & He). cbn [covers] in Hcov.
            rewrite <- Hcov. exact He.
    Qed.

    (* ------------------------------------------------------------ *)
    (* One argument known                                           *)
    (* ------------------------------------------------------------ *)

    (* [table] is the table of the side that is known, [result c j] the
       model's operation on the number [c] of that side and a number
       [j] of the other; [unknown] and [check] are what Simplify does
       where the fold gives no set, and with the set that it gives. *)
    Lemma one_side_correct (first : bool) (denv : DE.t)
        (unknown : unit -> M SPR.t)
        (check : Possible_result.Set_.t -> M SPR.t)
        (table : Num.t -> M (answer Num.t))
        (result : Num.t -> Z -> option Z) (nums : Num.Set_.t) :
      if_returns (unknown tt) is_correct ->
      (forall s : Possible_result.Set_.t,
         (forall pr : Possible_result.t,
            In pr s ->
            element_ok R (if first then arg1 else arg2)
              (if first then arg1_m else arg2_m) pr) ->
         (forall i1 i2 r : Z,
            possible1 i1 ->
            possible2 i2 ->
            eval_int_arith tagged_width op_m i1 i2 = Some r ->
            covered R (if first then arg1 else arg2)
              (if first then arg1_m else arg2_m) s
              (if first then i1 else i2) r) ->
         if_returns (check s) is_correct) ->
      (forall c : Num.t,
         fits R c ->
         if_returns (table c)
           (fun a =>
              answer_is_sound tagged_width (value_of R) a (result c)
              /\ other_primitive_answer a (result c))) ->
      (forall c : Num.t, In c (contents_of R nums) -> fits R c) ->
      (forall i1 i2 r : Z,
         possible1 i1 ->
         possible2 i2 ->
         eval_int_arith tagged_width op_m i1 i2 = Some r ->
         exists c : Num.t,
           In c (contents_of R nums)
           /\ in_range tagged_width (if first then i1 else i2) = true
           /\ result c (if first then i1 else i2) = Some r) ->
      if_returns
        (Tagged_arith.simplify_only_one_side_known denv unknown check table
           nums
           (@Num.Set_.fold (option Possible_result.Set_.t))
           (if first then arg1 else arg2))
        is_correct.
    Proof.
      intros Hunknown Hcheck Htable Hfits Hlink.
      pose proof (other_reads first) as Hother.
      unfold Tagged_arith.simplify_only_one_side_known.
      set (other := if first then arg1 else arg2) in *.
      set (other_m := if first then arg1_m else arg2_m) in *.
      pose
        (inv :=
           fun (seen : list Num.t) (acc : option Possible_result.Set_.t) =>
             match acc with
             | None => True
             | Some s =>
               (forall pr : Possible_result.t,
                  In pr s -> element_ok R other other_m pr)
               /\ forall c : Num.t,
                    In c seen ->
                    forall j r : Z,
                      in_range tagged_width j = true ->
                      result c j = Some r ->
                      covered R other other_m s j r
             end).
      eapply if_returns_bind.
      { eapply if_returns_as_run;
          [intros n st; apply (set_fold R HS) | ].
        apply (if_returns_fold_of_list _ inv (contents_of R nums))
          with (seen := []) (a := Some Possible_result.Set_.empty).
        - intros e seen acc He Hinv. cbv beta.
          destruct acc as [s | ]; [ | m_ret; exact I].
          destruct Hinv as [Hok Hcov].
          (* The set after one more element that may be there and that
             says what the operation is on the number [e]. *)
          assert (Hadd :
            forall pr : Possible_result.t,
              element_ok R other other_m pr ->
              (forall j r : Z,
                 in_range tagged_width j = true ->
                 result e j = Some r ->
                 covers R other other_m pr j r) ->
              if_returns (Possible_result.Set_.add pr s)
                (fun s' => inv (seen ++ [e]) (Some s'))).
          { intros pr Hpr Hnew.
            m_weaken (add_keeps other other_m pr s Hok) as s'
              (Hkeep & Hin' & Hcov').
            split.
            - intros pr' Hpr'.
              destruct (Hin' pr' Hpr') as [-> | Hold];
                [exact Hpr | exact (Hok pr' Hold)].
            - intros c Hc j r Hj Hr. apply in_app_or in Hc.
              destruct Hc as [Hc | [<- | []]].
              + destruct (Hcov c Hc j r Hj Hr) as (pr' & Hpr' & Hcovers).
                exists pr'. split; [exact (Hkeep pr' Hpr') | exact Hcovers].
              + exact (Hcov' j r (Hnew j r Hj Hr)). }
          m_with (Htable e (Hfits e He)) as a [Hsound Hprim].
          destruct a as [result_e | | | kind' | width | | ];
            cbn [answer_is_sound other_primitive_answer] in Hsound, Hprim.
          + (* A number. *)
            eapply if_returns_bind;
              [ | intros s' Hs'; m_ret; exact Hs'].
            apply Hadd; [exact I | ]. intros j r Hj Hr. cbn [covers].
            rewrite (Hsound j Hj) in Hr. injection Hr as <-. reflexivity.
          + (* The other argument. *)
            eapply if_returns_bind;
              [ | intros s' Hs'; m_ret; exact Hs'].
            apply Hadd; [reflexivity | ]. intros j r Hj Hr. cbn [covers].
            rewrite (Hsound j Hj) in Hr. injection Hr as <-.
            split; reflexivity.
          + (* The negation of the other argument. *)
            unfold Tagged.arg_kind. rewrite (kind_is_tagged R HM). m_pure.
            m_any machine_width.
            eapply if_returns_bind.
            { eapply if_returns_bind;
                [exact (make_zero R HM machine_width)
                | intros kind0 Hkind0; exact Hkind0]. }
            intros zero Hzero. cbv zeta.
            assert (Hreads :
              primitive_reads R
                (P.Binary (P.Int_arith_ K.Standard_int.Tagged_immediate P.Sub)
                   zero other)
                (negation_of other_m)).
            { cbn [primitive_reads].
              exists (FlambdaIdentifiers.Const (FlambdaIdentifiers.Tagged_immediate 0)),
                other_m.
              split; [exact Hzero | split; [exact Hother | reflexivity]]. }
            eapply if_returns_bind;
              [ | intros s' Hs'; m_ret; exact Hs'].
            apply Hadd; [left; exact Hreads | ].
            intros j r Hj Hr. cbn [covers]. left.
            split; [exact Hreads | ]. rewrite <- (Hprim j). exact Hr.
          + (* The complement of the other argument. *)
            destruct Hprim as [-> Hnot]. cbv zeta.
            assert (Hreads :
              primitive_reads R
                (P.Unary (P.Int_arith K.Standard_int.Tagged_immediate P.Not)
                   other)
                (complement_of other_m)).
            { cbn [primitive_reads]. exists other_m.
              split; [exact Hother | reflexivity]. }
            eapply if_returns_bind;
              [ | intros s' Hs'; m_ret; exact Hs'].
            apply Hadd; [right; exact Hreads | ].
            intros j r Hj Hr. cbn [covers]. right.
            split; [exact Hreads | ]. rewrite (Hnot j) in Hr.
            injection Hr as <-. reflexivity.
          + (* A negation of floats: no answer of these tables. *)
            contradiction.
          + (* Nothing is known. *)
            m_ret. exact I.
          + (* No result. *)
            m_ret. split; [exact Hok | ].
            intros c Hc j r Hj Hr. apply in_app_or in Hc.
            destruct Hc as [Hc | [<- | []]];
              [exact (Hcov c Hc j r Hj Hr) | ].
            rewrite (Hsound j Hj) in Hr. discriminate Hr.
        - split; [intros pr [] | intros c []]. }
      intros acc Hacc. cbn [app] in Hacc.
      destruct acc as [s | ]; [ | exact Hunknown].
      destruct Hacc as [Hok Hcov].
      apply (Hcheck s Hok).
      intros i1 i2 r Hi1 Hi2 Heval.
      destruct (Hlink i1 i2 r Hi1 Hi2 Heval) as (c & Hc & Hj & Hr).
      exact (Hcov c Hc _ r Hj Hr).
    Qed.

    (* ------------------------------------------------------------ *)
    (* The whole function                                           *)
    (* ------------------------------------------------------------ *)

    Lemma simplify_correct :
      if_returns
        (Tagged_arith.simplify op dacc term dbg arg1 arg1_ty arg2 arg2_ty x)
        is_correct.
    Proof.
      pose proof Hin as (Hacc & Ha1 & Ht1 & Ha2 & Ht2 & Hterm).
      unfold Tagged_arith.simplify.
      m_with
        (if_returns_both _ _ _ (if_returns_both _ _ _ Hacc Hwidth)
           (if_returns_both _ _ _ Hfits1 Hfits2))
        as denv [[Hte Hmw] [Hrun1 Hrun2]].
      m_with
        (if_returns_both _ _ _ Hte (if_returns_both _ _ _ Hrun1 Hrun2))
        as te (Henv & Hans1 & Hans2).
      (* What a prover answers, by the two claims and the premise that
         its numbers fit. *)
      assert (Hprover :
        forall (ty : T.t) (ty_m : FlambdaTypeGrammar.flambda_type),
          type_reads R ty ty_m ->
          FlambdaProversSpec.well_formed_input tenv ty_m ->
          if_returns
            (Simplify.decl.Number_adjuncts.For_tagged_immediates
               .unboxed_prover te ty)
            (fun answer =>
               forall nums : Num.Set_.t,
                 answer = T.Known_result nums ->
                 forall c : Num.t, In c (contents_of R nums) -> fits R c) ->
          if_returns
            (Simplify.decl.Number_adjuncts.For_tagged_immediates
               .unboxed_prover te ty)
            (fun answer =>
               match answer with
               | T.Known_result nums =>
                 (forall c : Num.t, In c (contents_of R nums) -> fits R c)
                 /\ forall i : Z,
                      possible_tagged_immediate tenv ty_m i ->
                      exists c : Num.t,
                        In c (contents_of R nums) /\ value_of R c = i
               | T.Need_meet => True
               | T.Invalid =>
                 forall i : Z, ~ possible_tagged_immediate tenv ty_m i
               end)).
      { intros ty ty_m Hty Hwf Hfit.
        m_weaken
          (if_returns_both _ _ _
             (prover_known R HP te ty tenv ty_m Henv Hty Hwf)
             (if_returns_both _ _ _ Hfit
                (prover_invalid R HP te ty tenv ty_m Henv Hty Hwf)))
          as answer (Hk & Hf & Hi).
        destruct answer as [nums | | ];
          [ split; [exact (Hf nums eq_refl) | exact (Hk nums eq_refl)]
          | exact I
          | exact (Hi eq_refl) ]. }
      m_with (Hprover arg1_ty ty1_m Ht1 Hwf1 Hans1) as proof1 Hp1.
      m_with (Hprover arg2_ty ty2_m Ht2 Hwf2 Hans2) as proof2 Hp2.
      cbv beta zeta.
      destruct proof1 as [nums1 | | ], proof2 as [nums2 | | ].
      - (* Both arguments known. *)
        destruct Hp1 as [Hfit1 Hknown1], Hp2 as [Hfit2 Hknown2].
        unfold Tagged.ok_to_evaluate. m_pure.
        m_any u1. m_any u2. m_any cardinal1. m_any more.
        destruct more; [exact (unknown_correct denv) | ].
        m_with (set_cross_product R HS nums1 nums2) as all_pairs Hpairs.
        pose
          (inv :=
             fun (seen : list (Num.t * Num.t))
               (acc : Possible_result.Set_.t) =>
               (forall pr : Possible_result.t,
                  In pr acc ->
                  exists e : Num.t, pr = Possible_result.Exactly e)
               /\ forall c1 c2 : Num.t,
                    In (c1, c2) seen ->
                    fits R c1 ->
                    fits R c2 ->
                    in_range tagged_width (value_of R c1) = true ->
                    in_range tagged_width (value_of R c2) = true ->
                    forall r : Z,
                      eval_int_arith tagged_width op_m (value_of R c1)
                        (value_of R c2)
                      = Some r ->
                      forall j : Z, covered R arg1 arg1_m acc j r).
        eapply if_returns_bind.
        { eapply if_returns_as_run;
            [intros n st; apply (pair_set_fold R HS) | ].
          apply (if_returns_fold_of_list _ inv (pair_contents_of R all_pairs))
            with (seen := []) (a := Possible_result.Set_.empty).
          - intros [c1 c2] seen acc _ [Hall Hcov]. cbv beta iota.
            m_any machine_width.
            m_with
              (if_returns_under
                 (fits R c1
                  /\ fits R c2
                  /\ in_range tagged_width (value_of R c1) = true
                  /\ in_range tagged_width (value_of R c2) = true)
                 _ _
                 (fun H =>
                    op_correct machine_width op c1 c2 (proj1 H)
                      (proj1 (proj2 H)) (proj1 (proj2 (proj2 H)))
                      (proj2 (proj2 (proj2 H)))))
              as answer Hanswer.
            assert (Hok :
              forall pr : Possible_result.t,
                In pr acc -> element_ok R arg1 arg1_m pr).
            { intros pr Hpr. destruct (Hall pr Hpr) as (e & ->). exact I. }
            destruct answer as [e | ].
            + m_weaken
                (add_keeps arg1 arg1_m (Possible_result.Exactly e) acc Hok)
                as acc' (Hkeep & Hnew & Hcov').
              split.
              * intros pr Hpr.
                destruct (Hnew pr Hpr) as [-> | Hold];
                  [exists e; reflexivity | exact (Hall pr Hold)].
              * intros c1' c2' Hc Hf1 Hf2 Hr1 Hr2 r Hr j.
                apply in_app_or in Hc. destruct Hc as [Hc | [Hc | []]].
                -- destruct (Hcov c1' c2' Hc Hf1 Hf2 Hr1 Hr2 r Hr j)
                     as (pr & Hpr & Hcovers).
                   exists pr. split; [exact (Hkeep pr Hpr) | exact Hcovers].
                -- injection Hc as <- <-. apply Hcov'. cbn [covers].
                   symmetry.
                   exact
                     (Hanswer (conj Hf1 (conj Hf2 (conj Hr1 Hr2))) r Hr).
            + m_ret. split; [exact Hall | ].
              intros c1' c2' Hc Hf1 Hf2 Hr1 Hr2 r Hr j.
              apply in_app_or in Hc. destruct Hc as [Hc | [Hc | []]];
                [exact (Hcov c1' c2' Hc Hf1 Hf2 Hr1 Hr2 r Hr j) | ].
              injection Hc as <- <-.
              rewrite (Hanswer (conj Hf1 (conj Hf2 (conj Hr1 Hr2)))) in Hr.
              discriminate Hr.
          - split; [intros pr [] | intros c1 c2 []]. }
        intros acc [Hall Hcov]. cbn [app] in Hcov.
        apply (check_correct true denv _ acc).
        + intros pr Hpr. destruct (Hall pr Hpr) as (e & ->). exact I.
        + intros i1 i2 r Hi1 Hi2 Heval.
          destruct (Hknown1 i1 Hi1) as (c1 & Hc1 & Hv1).
          destruct (Hknown2 i2 Hi2) as (c2 & Hc2 & Hv2).
          apply
            (Hcov c1 c2 (Hpairs c1 c2 Hc1 Hc2) (Hfit1 c1 Hc1) (Hfit2 c2 Hc2)).
          * rewrite Hv1. exact (proj1 Hi1).
          * rewrite Hv2. exact (proj1 Hi2).
          * rewrite Hv1, Hv2. exact Heval.
      - (* The first argument known, the second not. *)
        destruct Hp1 as [Hfit1 Hknown1].
        unfold Tagged.ok_to_evaluate. m_pure. m_any u1.
        m_with Hmw as machine_width ->.
        apply
          (one_side_correct false denv _ _ _
             (fun c j =>
                eval_int_arith tagged_width op_m (value_of R c) j)
             nums1).
        + exact (unknown_correct denv).
        + intros s Hok Hcov. exact (check_correct false denv _ s Hok Hcov).
        + intros c Hc. exact (rhs_table op c Hc).
        + exact Hfit1.
        + intros i1 i2 r Hi1 Hi2 Heval.
          destruct (Hknown1 i1 Hi1) as (c & Hc & Hv). exists c.
          split; [exact Hc | split; [exact (proj1 Hi2) | ]].
          rewrite Hv. exact Heval.
      - (* The second prover answers Invalid. *)
        apply invalid_result. intros i1 i2 r _ Hi2 _. exact (Hp2 i2 Hi2).
      - (* The second argument known, the first not. *)
        destruct Hp2 as [Hfit2 Hknown2].
        unfold Tagged.ok_to_evaluate. m_pure. m_any u1.
        m_with Hmw as machine_width ->.
        apply
          (one_side_correct true denv _ _ _
             (fun c j =>
                eval_int_arith tagged_width op_m j (value_of R c))
             nums2).
        + exact (unknown_correct denv).
        + intros s Hok Hcov. exact (check_correct true denv _ s Hok Hcov).
        + intros c Hc. exact (lhs_table op c Hc).
        + exact Hfit2.
        + intros i1 i2 r Hi1 Hi2 Heval.
          destruct (Hknown2 i2 Hi2) as (c & Hc & Hv). exists c.
          split; [exact Hc | split; [exact (proj1 Hi1) | ]].
          rewrite Hv. exact Heval.
      - (* Neither argument known. *)
        exact (unknown_correct denv).
      - apply invalid_result. intros i1 i2 r _ Hi2 _. exact (Hp2 i2 Hi2).
      - (* The first prover answers Invalid. *)
        apply invalid_result. intros i1 i2 r Hi1 _ _. exact (Hp1 i1 Hi1).
      - apply invalid_result. intros i1 i2 r Hi1 _ _. exact (Hp1 i1 Hi1).
      - apply invalid_result. intros i1 i2 r Hi1 _ _. exact (Hp1 i1 Hi1).
    Qed.

  End The_function.

End Under_the_contracts.

(* THE THEOREM. The readings, the five groups and the premises on the
   inputs are its premises. *)
Theorem simplify_arith_tagged_correct : simplify_arith_tagged_correct_statement.
Proof.
  intros R HN HS HL HM HP op dacc term dbg arg1 arg1_ty arg2 arg2_ty x tenv
    arg1_m ty1_m arg2_m ty2_m Hin Hwidth Hfits1 Hfits2 Hbottom Hfresh
    Hty1 Hty2 Hwf1 Hwf2.
  exact
    (simplify_correct R HN HS HL HM HP op dacc term dbg arg1 arg1_ty arg2
       arg2_ty x tenv arg1_m ty1_m arg2_m ty2_m Hin Hwidth Hfits1 Hfits2
       Hbottom Hfresh Hty1 Hty2 Hwf1 Hwf2).
Qed.
