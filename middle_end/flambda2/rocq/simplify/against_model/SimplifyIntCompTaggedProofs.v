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


(* The proof of the statement of SimplifyIntCompTaggedSpec.v. Nothing
   here needs review but that the theorem has the statement of its name.
   Nothing is assumed in this file: the readings, the seven groups of
   contracts and the premises of the statement are premises of the
   theorem, as the statement has them. This file follows no file of the
   compiler: it steps through the Rocq text of Simplify by the names of
   that text, and writes out no function of it.

   The way is that of SimplifyIntArithTaggedProofs.v, on Simplify's
   functor at another module of operations: the set of possible
   results, the operation on two numbers, the check of the possible
   results, one argument known, the whole function. Here every element
   of the set is a number, and the two tables always answer that they
   cannot simplify. *)

From Stdlib Require Import ZArith Bool List Lia.
From OxCamlFlambda2 Require Import FlambdaPrimitive
  FlambdaPrimitiveSpec.
From OxCamlFlambda2 Require FlambdaTermLanguage FlambdaKind.
From OxCamlFlambda2Types Require Import FlambdaSimplifyArithSpec.
From OxCamlFlambda2Types Require FlambdaTypeGrammar FlambdaTypingEnv
  FlambdaTypingEnvRefinementSpec FlambdaProversSpec
  FlambdaSimplifyPrimitivesSpec FlambdaSimplifyPassSpec
  FlambdaSimplifyPassProofs.
From Simplify Require Import Port_monad Kit_laws.
Require Simplify.Simplify_binary_primitive.
From Simplify.contracts Require List.
From Simplify.decl Require Bound_var Debuginfo Downwards_acc
  Downwards_env Flambda Flambda2_types Flambda_kind Flambda_primitive
  Number_adjuncts Or_invalid Reg_width_const Simple Simplified_named
  Simplify_primitive_result Target_ocaml_int Target_system.
From SimplifyAgainstModel Require Import FlambdaPortIntArithInvalidSpec
  FlambdaPortIntArithInvalidProofs FlambdaPortIntArithInvalidTermSpec
  FlambdaPortIntArithInvalidTermProofs
  FlambdaPortIntArithExactlyKernelProofs
  FlambdaModelIntCompPossibleSpec FlambdaModelIntCompPossibleProofs
  SimplifyOutcomeSpec SimplifyOutcomeProofs SimplifyReadingsSpec
  SimplifyContractsSpec SimplifyTactics SimplifyIntCompContractsSpec
  SimplifyIntCompTaggedSpec.
Import ListNotations.

Local Open Scope Z_scope.

(* ======================================================================== *)
(* 1. What a set of possible results says                                   *)
(* ======================================================================== *)

(* An element that Simplify puts in the set at a comparison: a number. *)
Definition is_number (pr : Comp_result.t) : Prop :=
  exists e : Imm.t, pr = Comp_result.Exactly e.

(* The set has a number whose reading is [r]. *)
Definition has (Q : result_readings) (s : Comp_result.Set_.t) (r : Z)
    : Prop :=
  exists e : Imm.t, In (Comp_result.Exactly e) s /\ result_value Q e = r.

(* Of a function on the elements of the set: it keeps the state, and
   answers a number of an element that is that number, and none of
   another element. *)
Definition keeps_numbers (f : Comp_result.t -> M (option Imm.t)) : Prop :=
  forall pr : Comp_result.t,
    exists o : option Imm.t,
      f pr = ret o
      /\ forall e : Imm.t, o = Some e <-> pr = Comp_result.Exactly e.

(* The text of the library's filter with such a function, on a list of
   numbers: as many numbers as elements, and each element is a number
   that is kept. *)
Lemma filter_numbers (f : Comp_result.t -> M (option Imm.t)) :
  keeps_numbers f ->
  forall l : list Comp_result.t,
    (forall pr : Comp_result.t, In pr l -> is_number pr) ->
    if_returns (Simplify.contracts.List.filter_map_text f l)
      (fun numbers : list Imm.t =>
         Datatypes.length numbers = Datatypes.length l
         /\ forall pr : Comp_result.t,
              In pr l ->
              exists e : Imm.t, pr = Comp_result.Exactly e /\ In e numbers).
Proof.
  intros Hf. induction l as [ | pr0 l IH]; intros Hnumbers;
    cbn [Simplify.contracts.List.filter_map_text].
  - m_ret. split; [reflexivity | intros pr []].
  - destruct (Hf pr0) as (o & Hfo & Ho). rewrite Hfo. m_pure.
    destruct (Hnumbers pr0 (or_introl eq_refl)) as (e0 & He0).
    destruct o as [e | ].
    + m_with (IH (fun pr H => Hnumbers pr (or_intror H))) as numbers
        [Hlength Hall].
      m_ret. cbn [Datatypes.length].
      split; [rewrite Hlength; reflexivity | ].
      intros pr [<- | Hpr].
      * exists e. split; [exact (proj1 (Ho e) eq_refl) | left; reflexivity].
      * destruct (Hall pr Hpr) as (e' & -> & He').
        exists e'. split; [reflexivity | right; exact He'].
    + exfalso. pose proof (proj2 (Ho e0) He0) as H. discriminate H.
Qed.

(* The term that the check of the possible results takes first, by the
   form of the set. *)
Definition named_for (R : readings) (Q : result_readings) (term : Named.t)
    (s : Comp_result.Set_.t) (named : Named.t) : Prop :=
  match s with
  | [Comp_result.Exactly i] =>
    exists s0 : Simple.t,
      named = Simplify.decl.Flambda.Simple s0
      /\ simple_reads R s0
           (FlambdaIdentifiers.Const
              (FlambdaIdentifiers.Naked_immediate (result_value Q i)))
  | _ => named = term
  end.

(* The type and the simple that the check takes next, on a set of
   numbers. With a simple: the reading of every element is the integer
   of one number, of which the simple is the constant. Without: the
   reading of the type is the type of a list of integers, which is no
   alias and has the reading of every element. *)
Definition type_for (R : readings) (Q : result_readings)
    (s : Comp_result.Set_.t) (p : T.t * option Simple.t) : Prop :=
  match snd p with
  | Some s0 =>
    exists c : Imm.t,
      simple_reads R s0
        (FlambdaIdentifiers.Const
           (FlambdaIdentifiers.Naked_immediate (result_value Q c)))
      /\ forall pr : Comp_result.t,
           In pr s ->
           exists e : Imm.t,
             pr = Comp_result.Exactly e
             /\ result_value Q e = result_value Q c
  | None =>
    exists l : list Z,
      type_reads R (fst p) (FlambdaTypeGrammar.these_naked_immediates l)
      /\ FlambdaTypeGrammar.get_alias_opt
           (FlambdaTypeGrammar.these_naked_immediates l)
         = None
      /\ forall pr : Comp_result.t,
           In pr s ->
           exists e : Imm.t,
             pr = Comp_result.Exactly e /\ In (result_value Q e) l
  end.

(* The type of the naked immediates of a list that is not of one
   integer is no alias. *)
Lemma these_naked_is_no_alias (l : list Z) :
  (forall i : Z, l <> [i]) ->
  FlambdaTypeGrammar.get_alias_opt
    (FlambdaTypeGrammar.these_naked_immediates l)
  = None.
Proof.
  intros Hl. destruct l as [ | i [ | i' l]];
    [reflexivity | exfalso; exact (Hl i eq_refl) | reflexivity].
Qed.

(* The model's [must_be_singleton] has an answer for the type of the
   naked immediates of a list. *)
Lemma these_naked_have_an_answer (l : list Z) :
  FlambdaTypeGrammar.must_be_singleton
    (FlambdaTypeGrammar.these_naked_immediates l)
  <> None.
Proof. destruct l as [ | i [ | i' l]]; discriminate. Qed.

(* What the sign of the integer of a compare function says of the five
   tests that Simplify makes of it. *)
Lemma sign_cases (c r1 r2 : Z) :
  sign_of c = match r1 ?= r2 with Lt => -1 | Eq => 0 | Gt => 1 end ->
  (c <? 0) = (r1 <? r2)
  /\ (c =? 0) = (r1 =? r2)
  /\ (c >? 0) = (r2 <? r1)
  /\ (c <=? 0) = (r1 <=? r2)
  /\ (c >=? 0) = (r2 <=? r1).
Proof.
  unfold sign_of. intros H. rewrite Z.gtb_ltb, Z.geb_leb.
  destruct (Z.compare_spec r1 r2) as [Heq | Hlt | Hgt];
    destruct (Z.ltb_spec c 0) as [Hc | Hc]; try discriminate H;
    destruct (Z.eqb_spec c 0) as [Hc0 | Hc0]; try discriminate H;
    repeat split;
    repeat
      match goal with
      | |- context [?a <? ?b] => destruct (Z.ltb_spec a b)
      | |- context [?a =? ?b] => destruct (Z.eqb_spec a b)
      | |- context [?a <=? ?b] => destruct (Z.leb_spec a b)
      end;
    try reflexivity; lia.
Qed.

Section Under_the_contracts.

  Context (R : readings) (Q : result_readings).
  Context (HS : sets R) (HL : lists) (HM : makers R) (HP : provers R)
    (HC : comparisons R) (HR : results Q) (HK : result_makers R Q).

  Local Abbreviation mw64 := Target_system.Machine_width.mk_Sixty_four.

  (* ---------------------------------------------------------------- *)
  (* The set of possible results, which is Rocq text                  *)
  (* ---------------------------------------------------------------- *)

  (* Where the comparison of a number with an element answers 0, the
     element is a number whose reading is the same integer. *)
  Lemma compare_zero (e : Imm.t) (pr' : Comp_result.t) :
    if_returns (Comp_result.compare (Comp_result.Exactly e) pr')
      (fun c =>
         c = 0 ->
         exists e' : Imm.t,
           pr' = Comp_result.Exactly e'
           /\ result_value Q e' = result_value Q e).
  Proof.
    destruct pr' as [s2 | p2 | e2]; cbn [Comp_result.compare];
      try (apply if_returns_ret; intro Hc; compute in Hc; discriminate Hc).
    m_weaken (result_compare Q HR e e2) as c Hc.
    intros Hc0. exists e2. split; [reflexivity | ].
    symmetry. exact (Hc Hc0).
  Qed.

  (* The set after [add] of a number: nothing is lost, nothing else is
     there, and the set has a number whose reading is that of the new
     one. *)
  Lemma add_keeps (e : Imm.t) :
    forall s : Comp_result.Set_.t,
      if_returns (Comp_result.Set_.add (Comp_result.Exactly e) s)
        (fun s' =>
           (forall pr' : Comp_result.t, In pr' s -> In pr' s')
           /\ (forall pr' : Comp_result.t,
                 In pr' s' -> pr' = Comp_result.Exactly e \/ In pr' s)
           /\ has Q s' (result_value Q e)).
  Proof.
    induction s as [ | pr0 rest IH]; cbn [Comp_result.Set_.add].
    - m_ret. split; [intros pr' [] | split].
      + intros pr' [<- | []]. left. reflexivity.
      + exists e. split; [left; reflexivity | reflexivity].
    - m_with (compare_zero e pr0) as c Hc.
      destruct (c <? 0).
      + m_ret. split; [intros pr' H; right; exact H | split].
        * intros pr' [<- | H]; [left; reflexivity | right; exact H].
        * exists e. split; [left; reflexivity | reflexivity].
      + destruct (Z.eqb_spec c 0) as [Hc0 | Hc0].
        * m_ret. split; [intros pr' H; exact H | split].
          -- intros pr' H. right. exact H.
          -- destruct (Hc Hc0) as (e' & -> & Hv).
             exists e'. split; [left; reflexivity | exact Hv].
        * m_with IH as rest' (Hkeep & Hnew & Hhas).
          m_ret. split; [ | split].
          -- intros pr' [<- | H];
               [left; reflexivity | right; exact (Hkeep pr' H)].
          -- intros pr' [<- | H]; [right; left; reflexivity | ].
             destruct (Hnew pr' H) as [-> | H'];
               [left; reflexivity | right; right; exact H'].
          -- destruct Hhas as (e' & Hin & Hv).
             exists e'. split; [right; exact Hin | exact Hv].
  Qed.

  (* ---------------------------------------------------------------- *)
  (* The operation on two numbers                                     *)
  (* ---------------------------------------------------------------- *)

  (* On two numbers that fit and whose readings are in range, at the
     64-bit width: a number is answered, and its reading is the model's
     comparison. *)
  Lemma op_correct (behaviour : P.comparison_behaviour P.signed_or_unsigned)
      (c1 c2 : Num.t) :
    fits R c1 ->
    fits R c2 ->
    in_range tagged_width (value_of R c1) = true ->
    in_range tagged_width (value_of R c2) = true ->
    if_returns (Tagged_comp_ops.op mw64 behaviour c1 c2)
      (fun answer =>
         exists e : Imm.t,
           answer = Some e
           /\ result_value Q e
              = eval_int_comp tagged_width
                  (model_behaviour behaviour) (value_of R c1)
                  (value_of R c2)).
  Proof.
    intros Hf1 Hf2 Hr1 Hr2.
    pose proof (compare_signed R HC c1 c2 Hf1 Hf2 Hr1 Hr2) as Hsigned.
    pose proof (compare_unsigned R HC c1 c2 Hf1 Hf2 Hr1 Hr2) as Hunsigned.
    destruct behaviour as [test | s].
    - (* A comparison that yields a boolean. *)
      destruct test as [ | | s | s | s | s]; try destruct s;
        cbn [Tagged_comp_ops.op]; cbv zeta;
        (first [m_with Hsigned as c Hc | m_with Hunsigned as c Hc]);
        (eapply if_returns_bind;
         [apply (result_bool Q HR) | intros e He]);
        m_ret; exists e; (split; [reflexivity | ]); rewrite He;
        cbn [model_behaviour model_int_comparison
             model_signedness eval_int_comp eval_int_comparison
             reading]
          in Hc |- *;
        destruct (sign_cases c _ _ Hc) as (Hlt & Heq & Hgt & Hle & Hge);
        unfold int_neq; rewrite ?Hlt, ?Heq, ?Hgt, ?Hle, ?Hge;
        reflexivity.
    - (* One that behaves as the compare functions do. *)
      destruct s; cbn [Tagged_comp_ops.op]; cbv zeta;
        (first [m_with Hsigned as c Hc | m_with Hunsigned as c Hc]);
        unfold sign_of in Hc;
        (destruct (c <? 0);
         [ m_with
             (result_of_int Q HR Simplify.Simplify_binary_primitive.im1
                (or_introl eq_refl))
             as e He
         | destruct (c =? 0);
           [ m_with (result_of_int Q HR 0 (or_intror (or_introl eq_refl)))
               as e He
           | m_with (result_of_int Q HR 1 (or_intror (or_intror eq_refl)))
               as e He ] ]);
        m_ret; exists e; (split; [reflexivity | ]); rewrite He; exact Hc.
  Qed.

  (* The type where nothing more is known, at the 64-bit width: its
     reading is the type of the naked immediates of a list that is no
     alias and has every result of the comparison. *)
  Lemma unknown_type
      (behaviour : P.comparison_behaviour P.signed_or_unsigned) :
    if_returns (Tagged_comp_ops.unknown mw64 behaviour)
      (fun ty =>
         exists l : list Z,
           type_reads R ty (FlambdaTypeGrammar.these_naked_immediates l)
           /\ FlambdaTypeGrammar.get_alias_opt
                (FlambdaTypeGrammar.these_naked_immediates l)
              = None
           /\ forall i1 i2 : Z,
                In
                  (eval_int_comp tagged_width
                     (model_behaviour behaviour) i1 i2)
                  l).
  Proof.
    destruct behaviour as [test | s]; cbn [Tagged_comp_ops.unknown].
    - m_with (result_all_bools Q HR) as set [H0 H1].
      m_weaken (type_these_naked R Q HK set) as ty Hty.
      exists (map (result_value Q) (result_contents Q set)).
      split; [exact Hty | split].
      + apply these_naked_is_no_alias. intros i Hi. rewrite Hi in H0, H1.
        destruct H0 as [H0 | []], H1 as [H1 | []]. rewrite H0 in H1.
        discriminate H1.
      + intros i1 i2.
        pose proof
          (int_comp_values tagged_width
             (model_behaviour (P.Yielding_bool test)) i1 i2)
          as H.
        cbv zeta in H. cbn [model_behaviour] in H |- *.
        destruct H as [H | H]; rewrite H; assumption.
    - m_with (result_zero_one_and_minus_one Q HR) as set (Hm1 & H0 & H1).
      m_weaken (type_these_naked R Q HK set) as ty Hty.
      exists (map (result_value Q) (result_contents Q set)).
      split; [exact Hty | split].
      + apply these_naked_is_no_alias. intros i Hi. rewrite Hi in H0, H1.
        destruct H0 as [H0 | []], H1 as [H1 | []]. rewrite H0 in H1.
        discriminate H1.
      + intros i1 i2.
        pose proof
          (int_comp_values tagged_width
             (model_behaviour
                (P.Yielding_int_like_compare_functions s))
             i1 i2)
          as H.
        cbv zeta in H. cbn [model_behaviour] in H |- *.
        destruct H as [H | [H | H]]; rewrite H; assumption.
  Qed.

  (* ---------------------------------------------------------------- *)
  (* The function, on inputs that read                                *)
  (* ---------------------------------------------------------------- *)

  Section The_function.

    Context (behaviour : P.comparison_behaviour P.signed_or_unsigned)
      (dacc : DA.t) (term : Named.t) (dbg : Debuginfo.t)
      (arg1 : Simple.t) (arg1_ty : T.t) (arg2 : Simple.t)
      (arg2_ty : T.t) (x : Bound_var.t)
      (tenv : FlambdaTypingEnv.Typing_env.t)
      (arg1_m : FlambdaIdentifiers.simple)
      (ty1_m : FlambdaTypeGrammar.flambda_type)
      (arg2_m : FlambdaIdentifiers.simple)
      (ty2_m : FlambdaTypeGrammar.flambda_type).
    Context
      (Hin :
         int_comp_inputs_read R dacc term behaviour arg1 arg1_ty arg2
           arg2_ty tenv arg1_m ty1_m arg2_m ty2_m).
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

    Local Abbreviation d := (comparison behaviour arg1_m arg2_m).
    Local Abbreviation b_m := (model_behaviour behaviour).
    Local Abbreviation is_correct :=
      (fun r : SPR.t =>
         exists a : decision,
           result_reads R term x r a /\ decision_correct tenv d a).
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
      destruct Hin as (_ & _ & _ & _ & _ & a1 & a2 & dbg' & Hterm & _).
      eexists. eexists. exact Hterm.
    Qed.

    (* ------------------------------------------------------------ *)
    (* What is right in the model                                   *)
    (* ------------------------------------------------------------ *)

    (* No pair of numbers: Invalid. *)
    Lemma invalid_correct :
      (forall i1 i2 : Z, possible1 i1 -> possible2 i2 -> False) ->
      outcome_correct tenv d FlambdaSimplifyPassSpec.Becomes_invalid.
    Proof.
      intros H.
      exact
        (let_int_comp_tagged_none tenv b_m arg1_m arg2_m ty1_m ty2_m Hty1
           Hty2 Hwf1 Hwf2 H).
    Qed.

    (* One result on every pair: its constant. *)
    Lemma constant_correct (c : Z) :
      (forall i1 i2 : Z,
         possible1 i1 ->
         possible2 i2 ->
         eval_int_comp tagged_width b_m i1 i2 = c) ->
      outcome_correct tenv d
        (FlambdaSimplifyPassSpec.Becomes_simple
           (FlambdaIdentifiers.Const (FlambdaIdentifiers.Naked_immediate c))).
    Proof.
      intros H.
      exact
        (let_int_comp_tagged_one tenv b_m arg1_m arg2_m ty1_m ty2_m c Hty1
           Hty2 Hwf1 Hwf2 H).
    Qed.

    (* Every result is in a list: the type of its integers. *)
    Lemma these_correct (l : list Z) :
      (forall i1 i2 : Z,
         possible1 i1 ->
         possible2 i2 ->
         In (eval_int_comp tagged_width b_m i1 i2) l) ->
      outcome_correct tenv d
        (FlambdaSimplifyPassSpec.Stays_with_type
           (FlambdaTypeGrammar.these_naked_immediates l)).
    Proof.
      intros H.
      exact
        (int_comp_tagged_these_typed tenv b_m arg1_m arg2_m ty1_m ty2_m l
           Hty1 Hty2 Hwf1 Hwf2 H).
    Qed.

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
      m_weaken (make_result R HM term false dacc') as r Hr.
      destruct r as [simplified | f]; [ | contradiction].
      destruct Hr as [Hdacc Hnamed].
      destruct (SPR.simplified_named simplified) as [sn | ] eqn:Hsn;
        [ | contradiction].
      rewrite Hterm in Hnamed. cbn [is_the_term] in Hnamed.
      exists (Decides (FlambdaSimplifyPassSpec.Stays_with_type ty_m)).
      split; [ | exact Hright].
      unfold result_reads. rewrite Hsn. cbv beta iota. rewrite Hnamed, Hdacc.
      exists ty', ty_m.
      split; [exact Hvar | split; [exact Hty' | ]].
      left. split; [exact Hterm | reflexivity].
    Qed.

    (* The answer that nothing is known: the term stays, with the type
       of the two booleans, or of -1, 0 and 1. *)
    Lemma unknown_correct (denv : DE.t) :
      if_returns (DE.machine_width denv) (fun w => w = mw64) ->
      if_returns
        (Tagged_comp.simplify_result_unknown behaviour dacc term x denv tt)
        is_correct.
    Proof.
      intros Hmw. unfold Tagged_comp.simplify_result_unknown.
      m_with Hmw as machine_width ->. m_assoc.
      m_with (unknown_type behaviour) as ty (l & Hty & Halias & Hl).
      m_with
        (variable_gets_a_type R HM dacc x ty tenv _ accumulator Hbottom
           Hfresh Hty Halias (these_naked_have_an_answer l))
        as dacc' (ty' & ty_m' & Hvar & Hty' & Hweaker).
      apply (stays_correct dacc' ty' _ Hvar Hty').
      refine (stays_with_a_weaker_type _ _ _ _ _ Hweaker).
      apply these_correct. intros i1 i2 _ _. exact (Hl i1 i2).
    Qed.

    (* The answer Invalid, where no pair of numbers is possible. *)
    Lemma invalid_result (kind : K.t) :
      (forall i1 i2 : Z, possible1 i1 -> possible2 i2 -> False) ->
      if_returns (Tagged_comp.simplify_result_invalid dacc x kind tt)
        is_correct.
    Proof.
      intros H. unfold Tagged_comp.simplify_result_invalid.
      m_any dacc'.
      m_weaken (make_invalid R HM dacc') as r Hr.
      exists (Decides FlambdaSimplifyPassSpec.Becomes_invalid).
      split; [ | exact (invalid_correct H)].
      destruct r as [simplified | f]; [ | contradiction].
      unfold result_reads. cbn [is_invalid_result] in Hr. rewrite Hr.
      reflexivity.
    Qed.

    (* ------------------------------------------------------------ *)
    (* The check of the possible results                            *)
    (* ------------------------------------------------------------ *)

    (* On a set of numbers that has, for every pair of numbers that the
       two arguments may be, a number whose reading is the comparison
       of the pair: the result is right. *)
    Lemma check_correct (denv : DE.t) (kind : K.t) :
      forall s : Comp_result.Set_.t,
        (forall pr : Comp_result.t, In pr s -> is_number pr) ->
        (forall i1 i2 : Z,
           possible1 i1 ->
           possible2 i2 ->
           has Q s (eval_int_comp tagged_width b_m i1 i2)) ->
        if_returns
          (Tagged_comp.simplify_check_possible_results behaviour dacc term
             dbg x denv kind
             (fun u : unit =>
                Tagged_comp.simplify_result_invalid dacc x kind u)
             s)
          is_correct.
    Proof.
      intros s Hok Hhas.
      unfold Tagged_comp.simplify_check_possible_results.
      destruct s as [ | pr1 rest]; cbn [Comp_result.Set_.is_empty];
        m_pure.
      { apply invalid_result. intros i1 i2 Hi1 Hi2.
        destruct (Hhas i1 i2 Hi1 Hi2) as (e & [] & _). }
      (* The term. *)
      apply (if_returns_bind _ _ (named_for R Q term (pr1 :: rest))).
      { destruct rest as [ | pr2 rest];
          cbn [Comp_result.Set_.get_singleton]; m_pure.
        - destruct (Hok pr1 (or_introl eq_refl)) as (i & ->).
          cbn [named_for]. unfold Tagged_comp_ops.term.
          m_with (make_naked_constant R Q HK i) as k Hk.
          m_with Hk as s0 Hs0.
          m_weaken (make_simple R HM s0) as named Hnamed.
          exists s0. split; [exact Hnamed | exact Hs0].
        - m_ret. destruct pr1; reflexivity. }
      intros named Hnamed.
      (* The type and the simple. *)
      apply (if_returns_bind _ _ (type_for R Q (pr1 :: rest))).
      { apply
          (if_returns_bind _ _
             (fun numbers : list Imm.t =>
                Datatypes.length numbers = Datatypes.length (pr1 :: rest)
                /\ forall pr : Comp_result.t,
                     In pr (pr1 :: rest) ->
                     exists e : Imm.t,
                       pr = Comp_result.Exactly e /\ In e numbers)).
        { unfold Comp_result.Set_.elements. m_pure.
          eapply if_returns_as_run;
            [intros n st; apply (list_filter_map HL) | ].
          apply filter_numbers; [ | exact Hok].
          intros [s1 | p | e]; eexists; (split; [reflexivity | ]);
            intros e'; split; intros H; first [discriminate H | idtac].
          - injection H as <-. reflexivity.
          - injection H as <-. reflexivity. }
        intros numbers [Hlength Hall].
        unfold Comp_result.Set_.cardinal.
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
          as [_ | Hne];
          [ | exfalso; apply Hne; rewrite Hlength; reflexivity].
        (* Every element is a number. *)
        m_with (result_set_of_list Q HR numbers) as set Hset.
        unfold Tagged_comp_ops.these.
        m_with (type_these_naked R Q HK set) as ty Hty.
        apply
          (if_returns_bind _ _
             (fun found : option Simple.t =>
                match found with
                | Some s0 =>
                  exists c : Imm.t,
                    result_contents Q set = [c]
                    /\ simple_reads R s0
                         (FlambdaIdentifiers.Const
                            (FlambdaIdentifiers.Naked_immediate
                               (result_value Q c)))
                | None => forall c : Imm.t, result_contents Q set <> [c]
                end)).
        { m_with (result_set_get_singleton Q HR set) as answer Hanswer.
          destruct answer as [c | ].
          - m_with (make_naked_constant R Q HK c) as k Hk.
            m_with Hk as simple Hsimple.
            m_ret. exists c. split; [exact Hanswer | exact Hsimple].
          - m_ret. exact Hanswer. }
        intros [simple | ] Hsimple; m_ret; unfold type_for; cbn [fst snd].
        + destruct Hsimple as (c & Hc & Hsimple). exists c.
          split; [exact Hsimple | ].
          intros pr Hpr. destruct (Hall pr Hpr) as (e & -> & He).
          exists e. split; [reflexivity | ].
          destruct (Hset e He) as (c' & Hc' & Hv). rewrite Hc in Hc'.
          destruct Hc' as [<- | []]. symmetry. exact Hv.
        + exists (map (result_value Q) (result_contents Q set)).
          split; [exact Hty | split].
          * apply these_naked_is_no_alias. intros i Hi.
            destruct (result_contents Q set) as [ | c [ | c' l]]
              eqn:Hcontents;
              cbn [map] in Hi; try discriminate Hi.
            exact (Hsimple c eq_refl).
          * intros pr Hpr. destruct (Hall pr Hpr) as (e & -> & He).
            exists e. split; [reflexivity | ].
            destruct (Hset e He) as (c' & Hc' & Hv). rewrite <- Hv.
            exact (in_map (result_value Q) _ _ Hc'). }
      intros [ty simple_opt] Htype. cbv beta iota.
      unfold type_for in Htype. cbn [fst snd] in Htype.
      (* The end. *)
      destruct simple_opt as [simple | ]; cbv beta iota.
      - (* A simple: the constant of one number. *)
        m_any dacc'. m_with (make_simple R HM simple) as named' ->.
        destruct Htype as (c & Hc & Hall).
        apply (created_simple dacc' simple _ Hc).
        apply constant_correct. intros i1 i2 Hi1 Hi2.
        destruct (Hhas i1 i2 Hi1 Hi2) as (e & He & Hv).
        destruct (Hall _ He) as (e' & Heq & Hv').
        injection Heq as <-. rewrite <- Hv. exact Hv'.
      - (* No simple. *)
        destruct Htype as (l & Hl & Halias & Hall).
        destruct rest as [ | pr2 rest].
        + (* The one number: its constant. *)
          destruct (Hok pr1 (or_introl eq_refl)) as (i & ->).
          cbn [named_for] in Hnamed.
          destruct Hnamed as (s0 & -> & Hs0). m_any dacc'.
          apply (created_simple dacc' s0 _ Hs0).
          apply constant_correct. intros i1 i2 Hi1 Hi2.
          destruct (Hhas i1 i2 Hi1 Hi2) as (e & [He | []] & Hv).
          injection He as <-. symmetry. exact Hv.
        + (* Two elements or more: the term stays. *)
          assert (Hterm : named = term) by (destruct pr1; exact Hnamed).
          subst named.
          m_with
            (variable_gets_a_type R HM dacc x ty tenv _ accumulator
               Hbottom Hfresh Hl Halias (these_naked_have_an_answer l))
            as dacc' (ty' & ty_m' & Hvar & Hty' & Hweaker).
          apply (stays_correct dacc' ty' _ Hvar Hty').
          refine (stays_with_a_weaker_type _ _ _ _ _ Hweaker).
          apply these_correct.
          intros i1 i2 Hi1 Hi2.
          destruct (Hhas i1 i2 Hi1 Hi2) as (e & He & Hv).
          destruct (Hall _ He) as (e' & Heq & Hin').
          injection Heq as <-. rewrite <- Hv. exact Hin'.
    Qed.

    (* ------------------------------------------------------------ *)
    (* One argument known                                           *)
    (* ------------------------------------------------------------ *)

    (* [table] is the table of the side that is known, which always
       answers that it cannot simplify; [unknown] and [check] are what
       Simplify does where the fold gives no set, and with the set that
       it gives. The fold gives a set only of a set of known numbers
       whose reading is empty, and then the empty one. *)
    Lemma one_side_correct (denv : DE.t) (unknown : unit -> M SPR.t)
        (check : Comp_result.Set_.t -> M SPR.t)
        (table : Num.t -> M (answer Imm.t)) (nums : Num.Set_.t)
        (other : Simple.t) :
      if_returns (unknown tt) is_correct ->
      (contents_of R nums = [] ->
       if_returns (check Comp_result.Set_.empty) is_correct) ->
      (forall c : Num.t,
         table c
         = ret Simplify.Simplify_binary_primitive.Cannot_simplify) ->
      if_returns
        (Tagged_comp.simplify_only_one_side_known denv unknown check table
           nums
           (@Num.Set_.fold (option Comp_result.Set_.t))
           other)
        is_correct.
    Proof.
      intros Hunknown Hcheck Htable.
      unfold Tagged_comp.simplify_only_one_side_known.
      pose
        (inv :=
           fun (seen : list Num.t) (acc : option Comp_result.Set_.t) =>
             match acc with
             | None => True
             | Some s => s = Comp_result.Set_.empty /\ seen = []
             end).
      eapply if_returns_bind.
      { eapply if_returns_as_run;
          [intros n st; apply (set_fold R HS) | ].
        apply (if_returns_fold_of_list _ inv (contents_of R nums))
          with (seen := []) (a := Some Comp_result.Set_.empty).
        - intros e seen acc He Hinv. cbv beta.
          destruct acc as [s | ]; [ | m_ret; exact I].
          rewrite (Htable e). m_pure. m_ret. exact I.
        - split; reflexivity. }
      intros acc Hacc. cbn [app] in Hacc.
      destruct acc as [s | ]; [ | exact Hunknown].
      destruct Hacc as [-> Hnil]. exact (Hcheck Hnil).
    Qed.

    (* ------------------------------------------------------------ *)
    (* The whole function                                           *)
    (* ------------------------------------------------------------ *)

    Lemma simplify_correct :
      if_returns
        (Tagged_comp.simplify behaviour dacc term dbg arg1 arg1_ty arg2
           arg2_ty x)
        is_correct.
    Proof.
      pose proof Hin as (Hacc & Ha1 & Ht1 & Ha2 & Ht2 & Hterm).
      unfold Tagged_comp.simplify.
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
        unfold Tagged_comp_ops.ok_to_evaluate. m_pure.
        m_any u1. m_any u2. m_any cardinal1. m_any more.
        destruct more; [exact (unknown_correct denv Hmw) | ].
        m_with (set_cross_product R HS nums1 nums2) as all_pairs Hpairs.
        pose
          (inv :=
             fun (seen : list (Num.t * Num.t)) (acc : Comp_result.Set_.t) =>
               (forall pr : Comp_result.t, In pr acc -> is_number pr)
               /\ forall c1 c2 : Num.t,
                    In (c1, c2) seen ->
                    fits R c1 ->
                    fits R c2 ->
                    in_range tagged_width (value_of R c1) = true ->
                    in_range tagged_width (value_of R c2) = true ->
                    has Q acc
                      (eval_int_comp tagged_width b_m (value_of R c1)
                         (value_of R c2))).
        eapply if_returns_bind.
        { eapply if_returns_as_run;
            [intros n st; apply (pair_set_fold R HS) | ].
          apply (if_returns_fold_of_list _ inv (pair_contents_of R all_pairs))
            with (seen := []) (a := Comp_result.Set_.empty).
          - intros [c1 c2] seen acc _ [Hall Hcov]. cbv beta iota.
            m_with Hmw as machine_width ->.
            m_with
              (if_returns_under
                 (fits R c1
                  /\ fits R c2
                  /\ in_range tagged_width (value_of R c1) = true
                  /\ in_range tagged_width (value_of R c2) = true)
                 _ _
                 (fun H =>
                    op_correct behaviour c1 c2 (proj1 H) (proj1 (proj2 H))
                      (proj1 (proj2 (proj2 H))) (proj2 (proj2 (proj2 H)))))
              as answer Hanswer.
            destruct answer as [e | ].
            + m_weaken (add_keeps e acc) as acc' (Hkeep & Hnew & Hhas).
              split.
              * intros pr Hpr.
                destruct (Hnew pr Hpr) as [-> | Hold];
                  [exists e; reflexivity | exact (Hall pr Hold)].
              * intros c1' c2' Hc Hf1 Hf2 Hr1 Hr2.
                apply in_app_or in Hc. destruct Hc as [Hc | [Hc | []]].
                -- destruct (Hcov c1' c2' Hc Hf1 Hf2 Hr1 Hr2)
                     as (e' & He' & Hv).
                   exists e'. split; [exact (Hkeep _ He') | exact Hv].
                -- injection Hc as <- <-.
                   destruct
                     (Hanswer (conj Hf1 (conj Hf2 (conj Hr1 Hr2))))
                     as (e' & Heq & Hv).
                   injection Heq as <-. rewrite <- Hv. exact Hhas.
            + m_ret. split; [exact Hall | ].
              intros c1' c2' Hc Hf1 Hf2 Hr1 Hr2.
              apply in_app_or in Hc. destruct Hc as [Hc | [Hc | []]];
                [exact (Hcov c1' c2' Hc Hf1 Hf2 Hr1 Hr2) | ].
              injection Hc as <- <-.
              destruct (Hanswer (conj Hf1 (conj Hf2 (conj Hr1 Hr2))))
                as (e' & Heq & _).
              discriminate Heq.
          - split; [intros pr [] | intros c1 c2 []]. }
        intros acc [Hall Hcov]. cbn [app] in Hcov.
        apply (check_correct denv _ acc Hall).
        intros i1 i2 Hi1 Hi2.
        destruct (Hknown1 i1 Hi1) as (c1 & Hc1 & Hv1).
        destruct (Hknown2 i2 Hi2) as (c2 & Hc2 & Hv2).
        rewrite <- Hv1, <- Hv2.
        apply
          (Hcov c1 c2 (Hpairs c1 c2 Hc1 Hc2) (Hfit1 c1 Hc1) (Hfit2 c2 Hc2)).
        + rewrite Hv1. exact (proj1 Hi1).
        + rewrite Hv2. exact (proj1 Hi2).
      - (* The first argument known, the second not. *)
        destruct Hp1 as [Hfit1 Hknown1].
        unfold Tagged_comp_ops.ok_to_evaluate. m_pure. m_any u1.
        m_with Hmw as machine_width ->.
        apply (one_side_correct denv _ _ _ nums1 arg2).
        + exact (unknown_correct denv Hmw).
        + intros Hnil. apply (check_correct denv _ Comp_result.Set_.empty).
          * intros pr [].
          * intros i1 i2 Hi1 _. destruct (Hknown1 i1 Hi1) as (c & Hc & _).
            rewrite Hnil in Hc. destruct Hc.
        + intros c. reflexivity.
      - (* The second prover answers Invalid. *)
        apply invalid_result. intros i1 i2 _ Hi2. exact (Hp2 i2 Hi2).
      - (* The second argument known, the first not. *)
        destruct Hp2 as [Hfit2 Hknown2].
        unfold Tagged_comp_ops.ok_to_evaluate. m_pure. m_any u1.
        m_with Hmw as machine_width ->.
        apply (one_side_correct denv _ _ _ nums2 arg1).
        + exact (unknown_correct denv Hmw).
        + intros Hnil. apply (check_correct denv _ Comp_result.Set_.empty).
          * intros pr [].
          * intros i1 i2 _ Hi2. destruct (Hknown2 i2 Hi2) as (c & Hc & _).
            rewrite Hnil in Hc. destruct Hc.
        + intros c. reflexivity.
      - (* Neither argument known. *)
        exact (unknown_correct denv Hmw).
      - apply invalid_result. intros i1 i2 _ Hi2. exact (Hp2 i2 Hi2).
      - (* The first prover answers Invalid. *)
        apply invalid_result. intros i1 i2 Hi1 _. exact (Hp1 i1 Hi1).
      - apply invalid_result. intros i1 i2 Hi1 _. exact (Hp1 i1 Hi1).
      - apply invalid_result. intros i1 i2 Hi1 _. exact (Hp1 i1 Hi1).
    Qed.

  End The_function.

End Under_the_contracts.

(* THE THEOREM. The readings, the seven groups and the premises on the
   inputs are its premises. *)
Theorem simplify_comp_tagged_correct : simplify_comp_tagged_correct_statement.
Proof.
  intros R Q HS HL HM HP HC HR HK behaviour dacc term dbg arg1 arg1_ty arg2
    arg2_ty x tenv arg1_m ty1_m arg2_m ty2_m Hin Hwidth Hfits1 Hfits2
    Hbottom Hfresh Hty1 Hty2 Hwf1 Hwf2.
  exact
    (simplify_correct R Q HS HL HM HP HC HR HK behaviour dacc term dbg arg1
       arg1_ty arg2 arg2_ty x tenv arg1_m ty1_m arg2_m ty2_m Hin Hwidth
       Hfits1 Hfits2 Hbottom Hfresh Hty1 Hty2 Hwf1 Hwf2).
Qed.
