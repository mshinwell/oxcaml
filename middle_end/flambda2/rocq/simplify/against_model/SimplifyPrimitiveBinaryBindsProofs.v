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


(* The proof of the statement of SimplifyPrimitiveBinaryBindsSpec.v.
   Nothing here needs review but that the theorem has the statement of
   its name. Nothing is assumed in this file: the readings, the groups
   of contracts and the premises of the statement are premises of the
   theorem, as the statement has them. This file follows no file of the
   compiler: it steps through the Rocq text of Simplify by the names of
   that text, and writes out no function of it.

   The way. The name mode is the normal one. Each argument is
   simplified: the declared call runs as its text, and the theorem of
   SimplifySimpleSpec.v gives the type of the argument and its
   canonical element. The kinds that the primitive takes read as the
   model's. Where [arg_kind_mismatch] answers that a kind differs, the
   test of one argument returned that two kinds differ (the theorem of
   SimplifyArgKindMismatchSpec.v), so the type of that argument is not
   of the kind that the model's primitive takes,
   and the model's [kind_mismatch_never_runs] says that the primitive
   has no value. Where it answers that none differs, the two types are
   of those kinds. Physical equality of each argument and its
   canonical element leaves one primitive either way. [try_cse] finds
   nothing (the premise) and keeps the typing environment of the
   accumulator (by the three texts). The declared dispatcher runs as
   its text, and its theorem gives the conclusion for the term at the
   canonical elements. The model's [prim_canonical_runs] passes to the
   term that Simplify was given. *)

From Stdlib Require Import ZArith Bool List.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Simplify_binary_primitive SimplifyPort.Simplify_primitive
  SimplifyPort.Simplify_simple.
Require SimplifyPort.env.Downwards_acc SimplifyPort.env.Downwards_env.
From SimplifyPort.decl Require Bound_var Debuginfo Downwards_acc
  Downwards_env Flambda Flambda2_types Flambda_kind Flambda_primitive Name
  Name_mode Simple Simplify_binary_primitive Simplify_primitive_result
  Simplify_simple Variable_.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaMapSpec FlambdaValueSpec FlambdaHeapSpec FlambdaSemanticsSpec
  FlambdaSubkindSpec.
From OxCamlFlambda2 Require FlambdaPrimitiveModel FlambdaPrimitiveSpec.
From OxCamlFlambda2Types Require Import FlambdaBindingTime
  FlambdaTypeGrammar FlambdaTypingEnv FlambdaTypingEnvSpec
  FlambdaTypingEnvInvariantSpec FlambdaTypingEnvRefinementSpec
  FlambdaMeetSpec FlambdaSimplifyPrimitivesSpec.
From OxCamlFlambda2Types Require FlambdaProversSpec.
From SimplifyPortAgainstModel Require Import FlambdaPortIntArithInvalidSpec
  FlambdaPortIntArithInvalidProofs FlambdaPortIntArithInvalidTermProofs
  SimplifyTactics SimplifyApplyContProofs SimplifySimpleSpec
  SimplifySimpleProofs FlambdaModelExitsProofs
  FlambdaModelPrimitiveRunsProofs FlambdaModelKindMismatchRunsSpec
  FlambdaModelKindMismatchRunsProofs SimplifyBindingProofs
  SimplifyBinaryPrimitiveBindsProofs SimplifyArgKindMismatchProofs
  SimplifyPrimitiveBinaryBindsSpec.
Import ListNotations.

(* ======================================================================== *)
(* 1. The table of the dispatcher, by what the primitive reads as           *)
(* ======================================================================== *)

(* A primitive that does not read is not covered: nothing to show. *)
Lemma answer_not_covered (R : readings)
    (good good' : Typing_env.t -> static_env -> env -> Prop)
    (prim : P.binary_primitive) (a1 a2 : simple) (x_m : variable)
    (tenv : Typing_env.t) (r : SPR.t) :
  binary_primitive_reads prim = None ->
  binary_binds_answer R good good' prim a1 a2 x_m tenv r.
Proof.
  intros Hreads.
  destruct prim; cbn [binary_primitive_reads] in Hreads;
    repeat
      match type of Hreads with
      | match ?k with _ => _ end = _ => destruct k
      end;
    try discriminate Hreads; exact I.
Qed.

(* A primitive that reads: the answer of the table is [result_binds]
   and [does_not_reify], of the model's term of the primitive and at
   the kind of its results. *)
Lemma answer_unfolded (R : readings)
    (good good' : Typing_env.t -> static_env -> env -> Prop)
    (prim : P.binary_primitive)
    (prim_m : FlambdaPrimitiveModel.binary_primitive) (a1 a2 : simple)
    (x_m : variable) (tenv : Typing_env.t) (r : SPR.t) :
  binary_primitive_reads prim = Some prim_m ->
  binary_binds_answer R good good' prim a1 a2 x_m tenv r
  = (result_binds good good' R x_m
       (FlambdaPrimitiveLawsSpec.result_kind_of_binary_primitive prim_m) tenv
       (binary_term prim_m a1 a2) r
     /\ does_not_reify r).
Proof.
  intros Hreads.
  destruct prim; cbn [binary_primitive_reads] in Hreads;
    repeat
      match type of Hreads with
      | match ?k with _ => _ end = _ => destruct k
      end;
    try discriminate Hreads; injection Hreads as <-; reflexivity.
Qed.

(* ======================================================================== *)
(* 2. From the canonical elements to the arguments of the term              *)
(* ======================================================================== *)

(* What a result gives the [Let] of the primitive at the canonical
   elements of its arguments, it gives the [Let] of the primitive at
   the arguments: the two terms run the same. *)
Lemma binds_at_arguments (R : readings)
    (good good' : Typing_env.t -> static_env -> env -> Prop)
    (x_m : variable) (kind : flambda_kind) (tenv : Typing_env.t)
    (prim_m : FlambdaPrimitiveModel.binary_primitive)
    (o1_m o2_m c1_m c2_m : simple) (r : SPR.t) :
  canonical_in_terms tenv o1_m c1_m ->
  canonical_in_terms tenv o2_m c2_m ->
  result_binds good good' R x_m kind tenv (binary_term prim_m c1_m c2_m) r ->
  result_binds good good' R x_m kind tenv (binary_term prim_m o1_m o2_m) r.
Proof.
  intros Hcan1 Hcan2.
  assert (Hsame :
    forall (statics : static_env) (hp : heap) (rd : read_record)
      (vars : env),
      env_satisfies_strictly tenv statics vars ->
      exec_named statics hp rd vars (binary_term prim_m c1_m c2_m)
      = exec_named statics hp rd vars (binary_term prim_m o1_m o2_m)).
  { apply (prim_canonical_runs tenv (FlambdaPrimitiveModel.Binary prim_m)
             [o1_m; o2_m] [c1_m; c2_m]).
    constructor; [exact Hcan1 | constructor; [exact Hcan2 | constructor]]. }
  unfold result_binds. destruct r as [simplified | f]; [ | exact (fun H => H)].
  destruct (SPR.simplified_named simplified) as [sn | ].
  - intros (d' & tenv' & Hterm & Hruns & Hacc & Hstarts).
    exists d', tenv'. split; [exact Hterm | ].
    split; [ | split; [exact Hacc | ]].
    + intros statics hp hp' rd rd' vars v Hsat Hrun.
      apply (Hruns statics hp hp' rd rd' vars v Hsat).
      rewrite (Hsame statics hp rd vars Hsat). exact Hrun.
    + intros statics hp hp' rd rd' vars valuation v Hstart Hrange Hrun
        Hkind.
      apply (Hstarts statics hp hp' rd rd' vars valuation v Hstart Hrange);
        [ | exact Hkind].
      rewrite
        (Hsame statics hp rd vars
           (starts_satisfies good tenv statics vars valuation Hstart)).
      exact Hrun.
  - intros Hnever statics hp rd vars Hsat.
    rewrite <- (Hsame statics hp rd vars Hsat).
    exact (Hnever statics hp rd vars Hsat).
Qed.

(* ======================================================================== *)
(* 3. The test of the kinds                                                 *)
(* ======================================================================== *)

(* What holds of every value that a call returns holds of a value that
   it returned in some run. *)
Lemma returned_has {A : Type} (m : M A) (Q : A -> Prop) (a : A) :
  if_returns m Q -> returned m a -> Q a.
Proof.
  intros H (n & s & s' & Hrun). specialize (H n s). unfold wp, ends in H.
  unfold returned in Hrun. rewrite Hrun in H. exact H.
Qed.

(* The test of one argument answered [same]: that is whether the type
   of the argument is of the kind, in the model. *)
Lemma kind_test_reads (R : readings)
    (name_of : SimplifyPort.decl.Name.t -> option name)
    (var_of : SimplifyPort.decl.Variable_.t -> variable)
    (kind_of : K.t -> flambda_kind) (ty : T.t) (ty_m : flambda_type)
    (k : K.t) (same : bool) :
  definitions R name_of var_of kind_of ->
  primitive_checks kind_of ->
  type_reads R ty ty_m ->
  kind_tested ty k same ->
  (same = true <-> FlambdaTypeGrammar.kind ty_m = kind_of k).
Proof.
  intros HD HC Hty (k' & Hk' & Hsame).
  pose proof
    (returned_has _ _ _ (kind_of_type R name_of var_of kind_of HD ty ty_m Hty)
       Hk')
    as Hkind.
  pose proof (returned_has _ _ _ (kinds_equal kind_of HC k' k) Hsame) as Heq.
  cbv beta in Hkind, Heq. rewrite <- Hkind. exact Heq.
Qed.

(* Where the type of one argument is not of the kind that the model's
   primitive takes, the primitive has no value. *)
Lemma mismatch_never_runs (tenv : Typing_env.t)
    (prim_m : FlambdaPrimitiveModel.binary_primitive) (o1_m o2_m : simple)
    (ty1_m ty2_m : flambda_type) :
  argument_type tenv o1_m ty1_m ->
  argument_type tenv o2_m ty2_m ->
  FlambdaTypeGrammar.kind ty1_m
  <> fst (FlambdaPrimitiveLawsSpec.args_kind_of_binary_primitive prim_m)
  \/ FlambdaTypeGrammar.kind ty2_m
     <> snd (FlambdaPrimitiveLawsSpec.args_kind_of_binary_primitive prim_m) ->
  never_runs tenv (binary_term prim_m o1_m o2_m).
Proof.
  intros Hat1 Hat2 Hdiffer.
  apply (kind_mismatch_never_runs tenv (FlambdaPrimitiveModel.Binary prim_m)
           [o1_m; o2_m] [ty1_m; ty2_m]).
  - intros q Hq. discriminate Hq.
  - constructor; [exact (argument_typed_argument tenv o1_m ty1_m Hat1) | ].
    constructor; [exact (argument_typed_argument tenv o2_m ty2_m Hat2) | ].
    constructor.
  - cbn [map FlambdaPrimitiveLawsSpec.prim_args_well_kinded].
    apply andb_false_iff.
    destruct Hdiffer as [Hd | Hd]; [left | right]; unfold kind_eqb;
      destruct (kind_eq_dec _ _) as [E | E];
      [contradiction | reflexivity | contradiction | reflexivity].
Qed.

(* ======================================================================== *)
(* 4. The declared calls                                                    *)
(* ======================================================================== *)

(* An argument is simplified, at the normal mode: the type returned
   reads as the type of the argument, and the simple returned as its
   canonical element. *)
Lemma argument_simplified (R : readings) (X : expr_readings) :
  accumulator R -> simples R -> primitive_texts X ->
  forall (dacc : DA.t) (o : Simple.t) (tenv : Typing_env.t) (o_m : simple),
    accumulator_reads R dacc tenv ->
    simple_reads R o o_m ->
    Typing_env.mem_simple (Some Name_mode.normal) tenv o_m = true ->
    if_returns
      (SimplifyPort.decl.Simplify_simple.simplify_simple dacc o
         SimplifyPort.decl.Name_mode.normal)
      (fun answer =>
         exists (ty_m : flambda_type) (c_m : simple),
           type_reads R (fst answer) ty_m
           /\ simple_reads R (snd answer) c_m
           /\ argument_type tenv o_m ty_m
           /\ canonical_in_terms tenv o_m c_m).
Proof.
  intros HA HS HP dacc o tenv o_m Hacc Ho Hmem.
  apply
    (via_text _ _ _ _ _
       (text_simplify_simple X HP dacc o SimplifyPort.decl.Name_mode.normal)
       (simplify_simple_correct R HA HS dacc o
          SimplifyPort.decl.Name_mode.normal tenv o_m Hacc Ho
          (mem_simple_normal_none tenv o_m Hmem))).
  intros answer (ty_m & c_m & Hty & Hc & _ & Hnormal).
  destruct (Hnormal eq_refl Hmem) as [Hat Hcan].
  exists ty_m, c_m. exact (conj Hty (conj Hc (conj Hat Hcan))).
Qed.

(* [DE.add_cse] keeps the typing environment. *)
Lemma add_cse_keeps (X : expr_readings) :
  primitive_texts X ->
  forall (denv : SimplifyPort.decl.Downwards_env.t)
    (prim : P.Eligible_for_cse.t) (bound_to : Simple.t)
    (mode : SimplifyPort.decl.Name_mode.t),
    if_returns
      (SimplifyPort.decl.Downwards_env.add_cse denv prim bound_to mode)
      (fun denv' => denv_typing_env X denv' = denv_typing_env X denv).
Proof.
  intros HP denv prim bound_to mode.
  apply
    (via_text _ _ _ _
       (fun t : DEt.t => DEt.typing_env t = DEt.typing_env (de_text X denv))
       (text_de_add_cse X HP denv prim bound_to mode));
    [ | intros denv' H; exact H].
  unfold DEt.add_cse.
  m_any normal. cbv beta. destruct (negb normal); cbv beta iota.
  - m_ret. reflexivity.
  - m_any scope. m_any cse. m_any comparison_results. m_ret. reflexivity.
Qed.

(* [DA.map_denv] with [DE.add_cse] keeps the typing environment of the
   accumulator. *)
Lemma map_denv_add_cse_keeps (X : expr_readings) :
  primitive_texts X ->
  forall (dacc : DA.t) (prim : P.Eligible_for_cse.t) (bound_to : Simple.t)
    (mode : SimplifyPort.decl.Name_mode.t),
    if_returns
      (SimplifyPort.decl.Downwards_acc.map_denv dacc
         (fun denv =>
            SimplifyPort.decl.Downwards_env.add_cse denv prim bound_to mode))
      (fun dacc' =>
         accumulator_typing_env X dacc' = accumulator_typing_env X dacc).
Proof.
  intros HP dacc prim bound_to mode.
  apply
    (via_text _ _ _ _
       (fun t : DAt.t =>
          denv_typing_env X (DAt.denv t) = accumulator_typing_env X dacc)
       (text_da_map_denv X HP dacc _));
    [ | intros dacc' H; exact H].
  unfold DAt.map_denv.
  m_with (add_cse_keeps X HP (DAt.denv (da_text X dacc)) prim bound_to mode)
    as denv' Hdenv'.
  m_ret. exact Hdenv'.
Qed.

(* [DA.merge_debuginfo_rewrite] keeps it too. *)
Lemma merge_debuginfo_keeps (X : expr_readings) :
  primitive_texts X ->
  forall (dacc : DA.t) (bound_to : Simple.t) (dbg : Debuginfo.t),
    if_returns
      (SimplifyPort.decl.Downwards_acc.merge_debuginfo_rewrite dacc bound_to
         dbg)
      (fun dacc' =>
         accumulator_typing_env X dacc' = accumulator_typing_env X dacc).
Proof.
  intros HP dacc bound_to dbg.
  apply
    (via_text _ _ _ _
       (fun t : DAt.t =>
          denv_typing_env X (DAt.denv t) = accumulator_typing_env X dacc)
       (text_da_merge_debuginfo_rewrite X HP dacc bound_to dbg));
    [ | intros dacc' H; exact H].
  unfold DAt.merge_debuginfo_rewrite.
  m_any dbg'. m_any rewrites. m_ret. reflexivity.
Qed.

(* [try_cse], where [apply_cse] finds nothing: the answer is an
   accumulator, with the typing environment of the one given. *)
Lemma try_cse_keeps (X : expr_readings) :
  primitive_texts X ->
  forall (dacc : DA.t) (dbg : Debuginfo.t) (original_prim : P.t)
    (mode : SimplifyPort.decl.Name_mode.t) (x : Bound_var.t),
    if_returns (SP.apply_cse dacc original_prim) (fun found => found = None) ->
    if_returns (SP.try_cse dacc dbg original_prim mode x)
      (fun answer =>
         match answer with
         | SP.Applied _ => False
         | SP.Not_applied dacc' =>
           accumulator_typing_env X dacc' = accumulator_typing_env X dacc
         end).
Proof.
  intros HP dacc dbg original_prim mode x Hcse.
  unfold SP.try_cse.
  m_any normal. cbv beta. destruct (negb normal); cbv beta iota.
  - m_ret. reflexivity.
  - m_any v. m_with Hcse as found Hfound. cbv beta in Hfound. subst found.
    cbv beta iota. m_assoc. m_any eligible. cbv beta.
    destruct eligible as [eligible_prim | ]; cbv beta iota.
    + m_assoc. m_any bound_to. cbv beta. m_assoc.
      m_with (map_denv_add_cse_keeps X HP dacc eligible_prim bound_to mode)
        as dacc1 Hdacc1.
      m_with (merge_debuginfo_keeps X HP dacc1 bound_to dbg) as dacc2 Hdacc2.
      m_ret. cbv beta in Hdacc1, Hdacc2. cbv beta iota. rewrite Hdacc2.
      exact Hdacc1.
    + m_pure. m_ret. reflexivity.
Qed.

(* ======================================================================== *)
(* 5. The theorem                                                           *)
(* ======================================================================== *)

Theorem simplify_prim_binary_binds : simplify_prim_binary_binds_statement.
Proof.
  intros R Q X name_of var_of kind_of subkind_of Hn Hs Hl Hm Hp Hc Hrs Hrm
    Hac Hpe Hum Ht Hb Hd He Hf Hal Hsi Hpt Hpc Hmk Hset Hiter Hw good good'
    dacc prim o1 o2 dbg x tenv o1_m o2_m x_m Hacc Ho1 Ho2 Hmem1 Hmem2 Htwf Hx
    Hcse Hprem.
  destruct (binary_primitive_reads prim) as [prim_m | ] eqn:Hreads;
    [ | apply if_returns_any; intros r;
        exact (answer_not_covered R good good' prim o1_m o2_m x_m tenv r
                 Hreads)].
  apply
    (if_returns_weaken _
       (fun r : SPR.t =>
          result_binds good good' R x_m
            (FlambdaPrimitiveLawsSpec.result_kind_of_binary_primitive prim_m)
            tenv (binary_term prim_m o1_m o2_m) r
          /\ does_not_reify r));
    [ | intros r Hr; cbv beta;
        rewrite
          (answer_unfolded R good good' prim prim_m o1_m o2_m x_m tenv r
             Hreads);
        exact Hr].
  apply if_returns_from_state. intros s0.
  pose proof (accumulator_text_env R X Ht dacc tenv s0 Hacc) as Henv.
  fold (accumulator_typing_env X dacc) in Henv.
  unfold cse_finds_nothing, arguments_simplified in Hcse.
  unfold premises_after_cse, arguments_simplified in Hprem.
  unfold SP.simplify_primitive.
  (* The name mode is the normal one. *)
  m_with (proj2 Hx) as mode Hmode. cbv beta in Hmode. subst mode.
  cbv beta iota.
  (* The two arguments. *)
  m_with
    (if_returns_both _ _ _
       (argument_simplified R X Hac Hsi Hpt dacc o1 tenv o1_m Hacc Ho1 Hmem1)
       (if_returns_both _ _ _ Hcse Hprem))
    as answer1 Hanswer1.
  destruct answer1 as [ty1 a1]. cbn [fst snd] in Hanswer1. cbv beta iota.
  destruct Hanswer1
    as ((ty1_m & c1_m & Hty1 & Hc1 & Hat1 & Hcan1) & Hcse1 & Hprem1).
  m_with
    (if_returns_both _ _ _
       (argument_simplified R X Hac Hsi Hpt dacc o2 tenv o2_m Hacc Ho2 Hmem2)
       (if_returns_both _ _ _ Hcse1 Hprem1))
    as answer2 Hanswer2.
  destruct answer2 as [ty2 a2]. cbn [fst snd] in Hanswer2. cbv beta iota.
  destruct Hanswer2
    as ((ty2_m & c2_m & Hty2 & Hc2 & Hat2 & Hcan2) & Hcse2 & Hprem2).
  (* The kinds that the primitive takes, and the test. *)
  m_with (binary_arg_kinds kind_of Hpc prim prim_m Hreads) as kinds Hkinds.
  destruct kinds as [k1 k2]. cbn [fst snd] in Hkinds. cbv beta iota.
  m_with
    (arg_kind_mismatch_answer Hmk Hset Hiter Hw (P.Binary prim o1 o2)
       [(ty1, k1); (ty2, k2)])
    as mismatch Hmismatch.
  cbv beta in Hmismatch.
  destruct mismatch; cbv beta iota; cbv iota in Hmismatch.
  - (* A kind differs: the result is Invalid, and the primitive has no
       value. *)
    m_weaken (make_invalid R Hm dacc) as r Hr.
    destruct r as [simplified | f]; [ | contradiction].
    cbn [is_invalid_result] in Hr.
    split; [ | unfold does_not_reify; rewrite Hr; exact I].
    unfold result_binds. rewrite Hr.
    apply (mismatch_never_runs tenv prim_m o1_m o2_m ty1_m ty2_m Hat1 Hat2).
    rewrite <- Hkinds. cbn [fst snd].
    apply Exists_cons in Hmismatch. destruct Hmismatch as [H | H].
    + left. intro E.
      apply (proj2 (kind_test_reads R name_of var_of kind_of ty1 ty1_m k1
                      false Hd Hpc Hty1 H)) in E.
      discriminate E.
    + apply Exists_cons in H. destruct H as [H | H];
        [ | apply Exists_nil in H; contradiction].
      right. intro E.
      apply (proj2 (kind_test_reads R name_of var_of kind_of ty2 ty2_m k2
                      false Hd Hpc Hty2 H)) in E.
      discriminate E.
  - (* No kind differs: the two types are of the kinds. *)
    assert (Hk1 : FlambdaTypeGrammar.kind ty1_m = kind_of k1).
    { apply (proj1 (kind_test_reads R name_of var_of kind_of ty1 ty1_m k1
                      true Hd Hpc Hty1 (Forall_inv Hmismatch))).
      reflexivity. }
    assert (Hk2 : FlambdaTypeGrammar.kind ty2_m = kind_of k2).
    { apply (proj1 (kind_test_reads R name_of var_of kind_of ty2 ty2_m k2
                      true Hd Hpc Hty2
                      (Forall_inv (Forall_inv_tail Hmismatch)))).
      reflexivity. }
    (* The primitive that is passed on is the primitive on the two
       canonical elements, whatever physical equality answers. *)
    eapply
      (if_returns_bind _ _ (fun original => original = P.Binary prim a1 a2)).
    { m_with (same_simple kind_of Hpc o1 a1) as same1 Hsame1.
      destruct same1; cbv beta iota delta [and_then].
      - m_with (same_simple kind_of Hpc o2 a2) as same2 Hsame2.
        destruct same2; cbv beta iota; m_ret; [ | reflexivity].
        rewrite (Hsame1 eq_refl), (Hsame2 eq_refl). reflexivity.
      - m_pure. m_ret. reflexivity. }
    intros original ->. cbv beta.
    (* The common subexpressions: nothing is found, and the typing
       environment is kept. *)
    m_with
      (if_returns_both _ _ _
         (try_cse_keeps X Hpt dacc dbg (P.Binary prim a1 a2)
            SimplifyPort.decl.Name_mode.normal x Hcse2)
         Hprem2)
      as answer Hanswer.
    destruct answer as [result | dacc']; destruct Hanswer as [Hkeep Hprem3];
      [exfalso; exact Hkeep | ].
    cbv beta iota. cbv beta iota in Hkeep.
    assert (Hacc' : accumulator_reads R dacc' tenv).
    { apply (text_env_accumulator R X Ht dacc' tenv). rewrite Hkeep.
      exact Henv. }
    pose proof (argument_typed_canonical tenv o1_m c1_m ty1_m Hat1 Hcan1)
      as Hatd1.
    pose proof (argument_typed_canonical tenv o2_m c2_m ty2_m Hat2 Hcan2)
      as Hatd2.
    assert (Hkindseq :
      (FlambdaTypeGrammar.kind ty1_m, FlambdaTypeGrammar.kind ty2_m)
      = FlambdaPrimitiveLawsSpec.args_kind_of_binary_primitive prim_m).
    { rewrite Hk1, Hk2. exact Hkinds. }
    (* The dispatcher, by its text and its theorem. *)
    apply
      (via_text _ _ _ _
         (fun r : SPR.t =>
            binary_binds_answer R good good' prim c1_m c2_m x_m tenv r)
         (text_simplify_binary_primitive X Hpt dacc' (P.Binary prim a1 a2)
            prim a1 ty1 a2 ty2 dbg x)).
    + exact
        (binary_primitive_binds R Q X name_of var_of kind_of subkind_of Hn Hs
           Hl Hm Hp Hc Hrs Hrm Hac Hpe Hum Ht Hb Hd He Hf Hal good good' dacc'
           (P.Binary prim a1 a2) prim a1 a2 a1 ty1 a2 ty2 dbg x tenv c1_m
           ty1_m c2_m ty2_m x_m eq_refl Hc1 Hc2 Hacc' Hc1 Hty1 Hc2 Hty2
           Hatd1 Hatd2
           (conj Htwf (argument_typed_well_formed tenv c1_m ty1_m Hatd1))
           (conj Htwf (argument_typed_well_formed tenv c2_m ty2_m Hatd2))
           (Hprem3 prim_m c1_m c2_m ty1_m ty2_m Hreads Hc1 Hty1 Hc2 Hty2
              Hat1 Hcan1 Hat2 Hcan2 Hkindseq)).
    + intros r Hr. cbv beta in Hr.
      rewrite
        (answer_unfolded R good good' prim prim_m c1_m c2_m x_m tenv r Hreads)
        in Hr.
      destruct Hr as [Hbinds Hflag].
      exact
        (conj
           (binds_at_arguments R good good' x_m _ tenv prim_m o1_m o2_m c1_m
              c2_m r Hcan1 Hcan2 Hbinds)
           Hflag).
Qed.
