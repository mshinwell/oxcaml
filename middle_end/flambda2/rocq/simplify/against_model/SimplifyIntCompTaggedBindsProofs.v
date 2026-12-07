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


(* The proof of the statement of SimplifyIntCompTaggedBindsSpec.v.
   Nothing here needs review but that the theorem has the statement of
   its name. Nothing is assumed in this file: the readings, the twelve
   groups of contracts and the premises of the statement are premises
   of the theorem, as the statement has them. This file follows no file
   of the compiler: it steps through the Rocq text of Simplify by the
   names of that text, and writes out no function of it.

   The way is that of SimplifyIntCompTaggedProofs.v, step for step, and
   its lemmas on the set of possible results, on the operation on two
   numbers and on the type where nothing is known are used as they
   are. Two things change. Where the text gives the variable a type,
   the theorem of SimplifyBindingProofs.v gives the start of the run
   ([add_variable_starts]). And what is right in the model is said of
   runs, by the three facts on the comparison of
   FlambdaModelPrimitiveRunsProofs.v. *)

From Stdlib Require Import ZArith Bool List Lia.
From Simplify Require Import Port_monad Kit_laws.
Require Simplify.Simplify_binary_primitive.
From Simplify.contracts Require List.
From Simplify.decl Require Bound_var Debuginfo Downwards_acc
  Downwards_env Flambda Flambda2_types Flambda_kind Flambda_primitive
  Name Number_adjuncts Or_invalid Reg_width_const Simple Simplified_named
  Simplify_primitive_result Target_ocaml_int Target_system Variable_.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaValueSpec FlambdaSemanticsSpec FlambdaSubkindSpec FlambdaPrimitiveSpec.
From OxCamlFlambda2 Require FlambdaPrimitive.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar FlambdaTypingEnv
  FlambdaTypingEnvInvariantSpec FlambdaMeetSpec FlambdaSimplifyArithSpec.
From OxCamlFlambda2Types Require FlambdaProversSpec.
From SimplifyAgainstModel Require Import FlambdaPortIntArithInvalidSpec
  FlambdaPortIntArithInvalidProofs FlambdaPortIntArithInvalidTermSpec
  FlambdaPortIntArithInvalidTermProofs
  FlambdaPortIntArithExactlyKernelProofs FlambdaModelIntCompPossibleSpec
  FlambdaModelPrimitiveRunsProofs FlambdaModelResultTypesFitProofs
  FlambdaModelTagsSpec SimplifyTactics SimplifyIntCompTaggedProofs
  SimplifyBindingProofs SimplifyIntCompTaggedBindsSpec.
Import ListNotations.

Local Open Scope Z_scope.

(* ======================================================================== *)
(* 1. The type of the naked immediates of a list                            *)
(* ======================================================================== *)

Lemma these_naked_kind (l : list Z) :
  FlambdaTypeGrammar.kind (these_naked_immediates l)
  = Naked_number Kind_naked_immediate.
Proof. destruct l as [ | i [ | i' l]]; reflexivity. Qed.

Lemma these_naked_no_variable (l : list Z) :
  free_variables (these_naked_immediates l) = [].
Proof. destruct l as [ | i [ | i' l]]; reflexivity. Qed.

Lemma these_naked_no_tag (l : list Z) :
  tag_names (these_naked_immediates l) = [].
Proof. destruct l as [ | i [ | i' l]]; reflexivity. Qed.

(* The type and the simple that the check of the possible results takes,
   on a set of numbers: the reading of the type is the type of a list of
   integers that has the reading of every element; and with a simple,
   the reading of every element is the integer of one number, of which
   the simple is the constant. *)
Definition type_of (R : readings) (Q : result_readings)
    (s : Comp_result.Set_.t) (p : T.t * option Simple.t) : Prop :=
  exists l : list Z,
    type_reads R (fst p) (these_naked_immediates l)
    /\ (forall pr : Comp_result.t,
          In pr s ->
          exists e : Imm.t,
            pr = Comp_result.Exactly e /\ In (result_value Q e) l)
    /\ match snd p with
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
       | None => True
       end.

Section Under_the_contracts.

  Context (R : readings) (Q : result_readings) (X : expr_readings)
    (name_of : Simplify.decl.Name.t -> option name)
    (var_of : Simplify.decl.Variable_.t -> variable)
    (kind_of : K.t -> flambda_kind)
    (subkind_of :
       K.With_subkind.t -> option (flambda_kind * param_subkind)).
  Context (HS : sets R) (HL : lists) (HM : makers R) (HP : provers R)
    (HC : comparisons R) (HR : results Q) (HK : result_makers R Q)
    (HT : texts X) (HB : binding_texts X)
    (HD : definitions R name_of var_of kind_of)
    (HE : environments R name_of subkind_of) (HF : result_flags).
  Context (good good' : Typing_env.t -> static_env -> env -> Prop)
    (behaviour : P.comparison_behaviour P.signed_or_unsigned)
    (dacc : DA.t) (term : Named.t) (dbg : Debuginfo.t)
    (arg1 : Simple.t) (arg1_ty : T.t) (arg2 : Simple.t)
    (arg2_ty : T.t) (x : Bound_var.t) (tenv : Typing_env.t)
    (arg1_m : simple) (ty1_m : flambda_type) (arg2_m : simple)
    (ty2_m : flambda_type) (x_m : variable).
  Context
    (Hin :
       int_comp_inputs_read R dacc term behaviour arg1 arg1_ty arg2
         arg2_ty tenv arg1_m ty1_m arg2_m ty2_m).
  Context (Hwidth : width_is_64 dacc).
  Context
    (Hfits1 : answer_fits R dacc arg1_ty)
    (Hfits2 : answer_fits R dacc arg2_ty).
  Context
    (Hx : bound_variable_reads var_of x x_m)
    (Hwf : typing_env_well_formed tenv = true)
    (Hfresh : Typing_env.mem None tenv (Name_var x_m) = false)
    (Hfitting : typing_env_fits tenv).
  Context
    (Hty1 : argument_typed tenv arg1_m ty1_m)
    (Hty2 : argument_typed tenv arg2_m ty2_m)
    (Hwf1 : FlambdaProversSpec.well_formed_input tenv ty1_m)
    (Hwf2 : FlambdaProversSpec.well_formed_input tenv ty2_m).
  Context
    (Hkeeps :
       forall (ty : T.t) (l : list Z),
         type_reads R ty (these_naked_immediates l) ->
         binding_keeps R X dacc x ty).
  Context (Hvalid : good_valid good).
  Context
    (Hgood :
       good_kept_by_binding good good' tenv x_m
         (Naked_number Kind_naked_immediate)
         (comparison behaviour arg1_m arg2_m)).

  Local Abbreviation mw64 := Target_system.Machine_width.mk_Sixty_four.
  Local Abbreviation d := (comparison behaviour arg1_m arg2_m).
  Local Abbreviation b_m := (model_behaviour behaviour).
  Local Abbreviation the_kind := (Naked_number Kind_naked_immediate).
  Local Abbreviation binds :=
    (fun r : SPR.t =>
       result_binds good good' R x_m the_kind tenv d r /\ does_not_reify r).
  Local Abbreviation possible1 := (possible_tagged_immediate tenv ty1_m).
  Local Abbreviation possible2 := (possible_tagged_immediate tenv ty2_m).

  (* The environment is a reading of the accumulator. *)
  Lemma accumulator : accumulator_reads R dacc tenv.
  Proof. destruct Hin as (Hacc & _). exact Hacc. Qed.

  (* -------------------------------------------------------------- *)
  (* What the runs of the comparison are                            *)
  (* -------------------------------------------------------------- *)

  (* One result on every pair: the comparison runs as its constant. *)
  Lemma constant_runs (c : Z) :
    (forall i1 i2 : Z,
       possible1 i1 ->
       possible2 i2 ->
       eval_int_comp tagged_width b_m i1 i2 = c) ->
    runs_as tenv d
      (FlambdaTermLanguage.Simple
         (FlambdaIdentifiers.Const (FlambdaIdentifiers.Naked_immediate c))).
  Proof.
    intros H.
    exact
      (int_comp_tagged_one_runs tenv b_m arg1_m arg2_m ty1_m ty2_m c Hty1
         Hty2 Hwf1 Hwf2 H).
  Qed.

  (* -------------------------------------------------------------- *)
  (* The variable of the result gets a type                         *)
  (* -------------------------------------------------------------- *)

  (* With a type whose reading is the type of the naked immediates of a
     list that has every result: the accumulator returned has a reading
     that is an environment under which a run starts once the comparison
     has run. *)
  Lemma variable_starts (ty : T.t) (l : list Z) :
    type_reads R ty (these_naked_immediates l) ->
    (forall i1 i2 : Z,
       possible1 i1 ->
       possible2 i2 ->
       In (eval_int_comp tagged_width b_m i1 i2) l) ->
    if_returns (DA.add_variable dacc x ty)
      (fun dacc' =>
         exists tenv' : Typing_env.t,
           accumulator_reads R dacc' tenv'
           /\ let_starts good good' tenv x_m the_kind d tenv').
  Proof.
    intros Hty Hl.
    rewrite <- (these_naked_kind l).
    apply
      (add_variable_starts R X name_of var_of kind_of subkind_of HT HB HD
         HE good good' dacc x ty tenv x_m (these_naked_immediates l) d
         accumulator Hx Hty Hwf Hfresh Hfitting).
    - exact (proj1 (proj2 (result_types_fit tenv l))).
    - intros y Hy. rewrite these_naked_no_variable in Hy. destruct Hy.
    - exact
        (int_comp_tagged_these_runs tenv b_m arg1_m arg2_m ty1_m ty2_m l
           Hty1 Hty2 Hwf1 Hwf2 Hl).
    - exact (Hkeeps ty l Hty).
    - exact Hvalid.
    - intros statics hp hp' rd rd' vars valuation v _ _ _ n w Hn.
      rewrite these_naked_no_tag in Hn. destruct Hn.
    - rewrite (these_naked_kind l). exact Hgood.
  Qed.

  (* -------------------------------------------------------------- *)
  (* What Simplify returns at the end                               *)
  (* -------------------------------------------------------------- *)

  (* A result made of the term of a simple. *)
  Lemma created_simple (dacc' : DA.t) (s0 : Simple.t) (s_m : simple)
      (tenv' : Typing_env.t) :
    simple_reads R s0 s_m ->
    runs_as tenv d (FlambdaTermLanguage.Simple s_m) ->
    accumulator_reads R dacc' tenv' ->
    let_starts good good' tenv x_m the_kind d tenv' ->
    if_returns
      (SPR.create (Simplify.decl.Flambda.Simple s0) false dacc') binds.
  Proof.
    intros Hreads Hruns Hacc Hstarts.
    m_weaken
      (if_returns_both _ _ _
         (make_result R HM (Simplify.decl.Flambda.Simple s0) false
            dacc')
         (flag_of_create HF (Simplify.decl.Flambda.Simple s0) false
            dacc'))
      as r [Hr Hflag].
    destruct r as [simplified | f]; [ | contradiction].
    destruct Hr as [Hdacc Hnamed].
    destruct (SPR.simplified_named simplified) as [sn | ] eqn:Hsn;
      [ | contradiction].
    cbn [is_the_term] in Hnamed.
    split.
    - unfold result_binds. rewrite Hsn. cbv beta iota.
      exists (FlambdaTermLanguage.Simple s_m), tenv'. rewrite Hnamed, Hdacc.
      split; [ | split; [exact Hruns | split; [exact Hacc | exact Hstarts]]].
      exists s_m. split; [exact Hreads | reflexivity].
    - unfold does_not_reify. rewrite Hsn. exact Hflag.
  Qed.

  (* A result made of the term given: the term stays. *)
  Lemma stays (dacc' : DA.t) (tenv' : Typing_env.t) :
    accumulator_reads R dacc' tenv' ->
    let_starts good good' tenv x_m the_kind d tenv' ->
    if_returns (SPR.create term false dacc') binds.
  Proof.
    intros Hacc Hstarts.
    pose proof Hin
      as (_ & _ & _ & _ & _ & a1 & a2 & dbg' & Hterm & Ha1 & Ha2).
    m_weaken
      (if_returns_both _ _ _ (make_result R HM term false dacc')
         (flag_of_create HF term false dacc'))
      as r [Hr Hflag].
    destruct r as [simplified | f]; [ | contradiction].
    destruct Hr as [Hdacc Hnamed].
    destruct (SPR.simplified_named simplified) as [sn | ] eqn:Hsn;
      [ | contradiction].
    rewrite Hterm in Hnamed. cbn [is_the_term] in Hnamed.
    split.
    - unfold result_binds. rewrite Hsn. cbv beta iota.
      exists d, tenv'. rewrite Hnamed, Hdacc.
      split; [ | split; [ | split; [exact Hacc | exact Hstarts]]].
      + cbn [result_term_reads]. right. left.
        exists (P.Int_comp K.Standard_int.Tagged_immediate behaviour), a1,
          a2,
          (FlambdaPrimitive.Int_comp Standard_tagged_immediate b_m),
          arg1_m, arg2_m.
        split; [reflexivity | ].
        split; [reflexivity | ].
        split; [exact Ha1 | split; [exact Ha2 | reflexivity]].
      + intros statics hp hp' rd rd' vars v _ Hrun. exact Hrun.
    - unfold does_not_reify. rewrite Hsn. exact Hflag.
  Qed.

  (* The answer that nothing is known: the term stays. *)
  Lemma unknown_binds (denv : DE.t) :
    if_returns (DE.machine_width denv) (fun w => w = mw64) ->
    if_returns
      (Tagged_comp.simplify_result_unknown behaviour dacc term x denv tt)
      binds.
  Proof.
    intros Hmw. unfold Tagged_comp.simplify_result_unknown.
    m_with Hmw as machine_width ->. m_assoc.
    m_with (unknown_type R Q HR HK behaviour) as ty (l & Hty & _ & Hl).
    m_with (variable_starts ty l Hty (fun i1 i2 _ _ => Hl i1 i2))
      as dacc' (tenv' & Hacc' & Hstarts).
    exact (stays dacc' tenv' Hacc' Hstarts).
  Qed.

  (* The answer Invalid, where no pair of numbers is possible: the
     comparison has no value. *)
  Lemma invalid_binds (kind : K.t) :
    (forall i1 i2 : Z, possible1 i1 -> possible2 i2 -> False) ->
    if_returns (Tagged_comp.simplify_result_invalid dacc x kind tt) binds.
  Proof.
    intros H. unfold Tagged_comp.simplify_result_invalid.
    m_any dacc'.
    m_weaken (make_invalid R HM dacc') as r Hr.
    destruct r as [simplified | f]; [ | contradiction].
    cbn [is_invalid_result] in Hr.
    split.
    - unfold result_binds. rewrite Hr.
      exact
        (int_comp_tagged_none_runs tenv b_m arg1_m arg2_m ty1_m ty2_m Hty1
           Hty2 Hwf1 Hwf2 H).
    - unfold does_not_reify. rewrite Hr. exact I.
  Qed.

  (* -------------------------------------------------------------- *)
  (* The check of the possible results                              *)
  (* -------------------------------------------------------------- *)

  (* On a set of numbers that has, for every pair of numbers that the
     two arguments may be, a number whose reading is the comparison of
     the pair. *)
  Lemma check_binds (denv : DE.t) (kind : K.t) :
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
        binds.
  Proof.
    intros s Hok Hhas.
    unfold Tagged_comp.simplify_check_possible_results.
    destruct s as [ | pr1 rest]; cbn [Comp_result.Set_.is_empty]; m_pure.
    { apply invalid_binds. intros i1 i2 Hi1 Hi2.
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
    apply (if_returns_bind _ _ (type_of R Q (pr1 :: rest))).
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
              | None => True
              end)).
      { m_with (result_set_get_singleton Q HR set) as answer Hanswer.
        destruct answer as [c | ].
        - m_with (make_naked_constant R Q HK c) as k Hk.
          m_with Hk as simple Hsimple.
          m_ret. exists c. split; [exact Hanswer | exact Hsimple].
        - m_ret. exact I. }
      intros found Hfound. m_ret. unfold type_of. cbn [fst snd].
      exists (map (result_value Q) (result_contents Q set)).
      split; [exact Hty | split].
      - intros pr Hpr. destruct (Hall pr Hpr) as (e & -> & He).
        exists e. split; [reflexivity | ].
        destruct (Hset e He) as (c' & Hc' & Hv). rewrite <- Hv.
        exact (in_map (result_value Q) _ _ Hc').
      - destruct found as [simple | ]; [ | exact I].
        destruct Hfound as (c & Hc & Hsimple). exists c.
        split; [exact Hsimple | ].
        intros pr Hpr. destruct (Hall pr Hpr) as (e & -> & He).
        exists e. split; [reflexivity | ].
        destruct (Hset e He) as (c' & Hc' & Hv). rewrite Hc in Hc'.
        destruct Hc' as [<- | []]. symmetry. exact Hv. }
    intros [ty simple_opt] Htype. cbv beta iota.
    unfold type_of in Htype. cbn [fst snd] in Htype.
    destruct Htype as (l & Hl & Hcover & Hsimple).
    (* The variable gets the type. *)
    assert (Hresults :
      forall i1 i2 : Z,
        possible1 i1 ->
        possible2 i2 ->
        In (eval_int_comp tagged_width b_m i1 i2) l).
    { intros i1 i2 Hi1 Hi2.
      destruct (Hhas i1 i2 Hi1 Hi2) as (e & He & Hv).
      destruct (Hcover _ He) as (e' & Heq & Hin').
      injection Heq as <-. rewrite <- Hv. exact Hin'. }
    m_with (variable_starts ty l Hl Hresults)
      as dacc' (tenv' & Hacc' & Hstarts).
    (* The end. *)
    destruct simple_opt as [simple | ]; cbv beta iota.
    - (* A simple: the constant of one number. *)
      m_with (make_simple R HM simple) as named' ->.
      destruct Hsimple as (c & Hc & Hall).
      apply (created_simple dacc' simple _ tenv' Hc);
        [ | exact Hacc' | exact Hstarts].
      apply constant_runs. intros i1 i2 Hi1 Hi2.
      destruct (Hhas i1 i2 Hi1 Hi2) as (e & He & Hv).
      destruct (Hall _ He) as (e' & Heq & Hv').
      injection Heq as <-. rewrite <- Hv. exact Hv'.
    - (* No simple. *)
      destruct rest as [ | pr2 rest].
      + (* The one number: its constant. *)
        destruct (Hok pr1 (or_introl eq_refl)) as (i & ->).
        cbn [named_for] in Hnamed.
        destruct Hnamed as (s0 & -> & Hs0).
        apply (created_simple dacc' s0 _ tenv' Hs0);
          [ | exact Hacc' | exact Hstarts].
        apply constant_runs. intros i1 i2 Hi1 Hi2.
        destruct (Hhas i1 i2 Hi1 Hi2) as (e & [He | []] & Hv).
        injection He as <-. symmetry. exact Hv.
      + (* Two elements or more: the term stays. *)
        assert (Hterm : named = term) by (destruct pr1; exact Hnamed).
        subst named.
        exact (stays dacc' tenv' Hacc' Hstarts).
  Qed.

  (* -------------------------------------------------------------- *)
  (* One argument known                                             *)
  (* -------------------------------------------------------------- *)

  (* As in SimplifyIntCompTaggedProofs.v: the table of the side that is
     known always answers that it cannot simplify, so the fold gives a
     set only of a set of known numbers whose reading is empty, and then
     the empty one. *)
  Lemma one_side_binds (denv : DE.t) (unknown : unit -> M SPR.t)
      (check : Comp_result.Set_.t -> M SPR.t)
      (table : Num.t -> M (answer Imm.t)) (nums : Num.Set_.t)
      (other : Simple.t) :
    if_returns (unknown tt) binds ->
    (contents_of R nums = [] ->
     if_returns (check Comp_result.Set_.empty) binds) ->
    (forall c : Num.t,
       table c
       = ret Simplify.Simplify_binary_primitive.Cannot_simplify) ->
    if_returns
      (Tagged_comp.simplify_only_one_side_known denv unknown check table
         nums
         (@Num.Set_.fold (option Comp_result.Set_.t))
         other)
      binds.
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

  (* -------------------------------------------------------------- *)
  (* The whole function                                             *)
  (* -------------------------------------------------------------- *)

  Lemma simplify_binds :
    if_returns
      (Tagged_comp.simplify behaviour dacc term dbg arg1 arg1_ty arg2
         arg2_ty x)
      binds.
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
      forall (ty : T.t) (ty_m : flambda_type),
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
    { intros ty ty_m Hty Hwfty Hfit.
      m_weaken
        (if_returns_both _ _ _
           (prover_known R HP te ty tenv ty_m Henv Hty Hwfty)
           (if_returns_both _ _ _ Hfit
              (prover_invalid R HP te ty tenv ty_m Henv Hty Hwfty)))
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
      destruct more; [exact (unknown_binds denv Hmw) | ].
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
                  op_correct R Q HC HR behaviour c1 c2 (proj1 H)
                    (proj1 (proj2 H)) (proj1 (proj2 (proj2 H)))
                    (proj2 (proj2 (proj2 H)))))
            as answer Hanswer.
          destruct answer as [e | ].
          + m_weaken (add_keeps Q HR e acc) as acc' (Hkeep & Hnew & Hhas).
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
      apply (check_binds denv _ acc Hall).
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
      apply (one_side_binds denv _ _ _ nums1 arg2).
      + exact (unknown_binds denv Hmw).
      + intros Hnil. apply (check_binds denv _ Comp_result.Set_.empty).
        * intros pr [].
        * intros i1 i2 Hi1 _. destruct (Hknown1 i1 Hi1) as (c & Hc & _).
          rewrite Hnil in Hc. destruct Hc.
      + intros c. reflexivity.
    - (* The second prover answers Invalid. *)
      apply invalid_binds. intros i1 i2 _ Hi2. exact (Hp2 i2 Hi2).
    - (* The second argument known, the first not. *)
      destruct Hp2 as [Hfit2 Hknown2].
      unfold Tagged_comp_ops.ok_to_evaluate. m_pure. m_any u1.
      m_with Hmw as machine_width ->.
      apply (one_side_binds denv _ _ _ nums2 arg1).
      + exact (unknown_binds denv Hmw).
      + intros Hnil. apply (check_binds denv _ Comp_result.Set_.empty).
        * intros pr [].
        * intros i1 i2 _ Hi2. destruct (Hknown2 i2 Hi2) as (c & Hc & _).
          rewrite Hnil in Hc. destruct Hc.
      + intros c. reflexivity.
    - (* Neither argument known. *)
      exact (unknown_binds denv Hmw).
    - apply invalid_binds. intros i1 i2 _ Hi2. exact (Hp2 i2 Hi2).
    - (* The first prover answers Invalid. *)
      apply invalid_binds. intros i1 i2 Hi1 _. exact (Hp1 i1 Hi1).
    - apply invalid_binds. intros i1 i2 Hi1 _. exact (Hp1 i1 Hi1).
    - apply invalid_binds. intros i1 i2 Hi1 _. exact (Hp1 i1 Hi1).
  Qed.

End Under_the_contracts.

(* THE THEOREM. The readings, the twelve groups and the premises on the
   inputs are its premises. *)
Theorem simplify_comp_tagged_binds : simplify_comp_tagged_binds_statement.
Proof.
  intros R Q X name_of var_of kind_of subkind_of HS HL HM HP HC HR HK HT HB
    HD HE HF good good' behaviour dacc term dbg arg1 arg1_ty arg2 arg2_ty x
    tenv arg1_m ty1_m arg2_m ty2_m x_m Hin Hwidth Hfits1 Hfits2 Hty1 Hty2
    Hwf1 Hwf2 Hbinds.
  destruct Hbinds
    as (Hx & Hfresh & Hwf & Hfitting & Hkeeps & Hvalid & Hgood).
  exact
    (simplify_binds R Q X name_of var_of kind_of subkind_of HS HL HM HP HC
       HR HK HT HB HD HE HF good good' behaviour dacc term dbg arg1 arg1_ty
       arg2 arg2_ty x tenv arg1_m ty1_m arg2_m ty2_m x_m Hin Hwidth Hfits1
       Hfits2 Hx Hwf Hfresh Hfitting Hty1 Hty2 Hwf1 Hwf2
       (fun ty l H => Hkeeps ty _ H (ex_intro _ l eq_refl)) Hvalid Hgood).
Qed.
