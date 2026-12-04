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


(* The proofs of the statements of
   SimplifyNamedBinaryBindsFullySpec.v. Nothing here needs review but
   that each theorem has the statement of its name. Nothing is assumed
   in this file: the readings, the groups of contracts and the
   premises of each statement are premises of its theorem, as the
   statement has them. This file follows no file of the compiler: it
   steps through the Rocq text of Simplify by the names of that text,
   and writes out no function of it.

   THE TWO PROOFS ARE THOSE OF SimplifyPrimitiveBinaryBindsProofs.v
   AND OF SimplifyNamedBinaryBindsProofs.v, LINE FOR LINE, and the
   lemmas of those two files are used as they are. What changes:
   - the theorem of the dispatcher and the one of [simplify_primitive]
     are those of the form with more (SimplifyBinaryBindsFullyProofs.v
     and this file);
   - the table of the dispatcher is the one with more, and the pass
     from the canonical elements to the arguments is shown of the form
     with more ([binds_at_arguments_fully]);
   - WHAT IS KEPT. [try_cse], where it finds nothing, hands on the
     accumulator given, or one that keeps it: it is what
     [DA.map_denv] returns with [DE.add_cse], which keeps the typing
     environment, and then [DA.merge_debuginfo_rewrite]
     ([try_cse_kept]). [simplify_named] notes the cost of
     specialization by [DA.map_denv] with
     [DE.map_specialization_cost], which keeps the typing environment.
     Each function that [DA.map_denv] is given is taken from the
     goal. With the transitivity of [kept], the accumulator of the
     result keeps the accumulator given. *)

From Stdlib Require Import ZArith Bool List.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.contracts.Printexc.
Require SimplifyPort.Simplify_binary_primitive SimplifyPort.Simplify_named
  SimplifyPort.Simplify_primitive SimplifyPort.Simplify_simple.
Require SimplifyPort.env.Downwards_acc SimplifyPort.env.Downwards_env.
From SimplifyPort.decl Require Bound_pattern Bound_var Debuginfo
  Downwards_acc Downwards_env Flambda Flambda2_types Flambda_kind
  Flambda_primitive Name Name_mode Or_invalid Removed_operations Simple
  Simplified_named Simplify_binary_primitive Simplify_common
  Simplify_named_result Simplify_primitive Simplify_primitive_result
  Simplify_simple Specialization_cost Variable_.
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
  SimplifyArgKindMismatchProofs SimplifyPrimitiveBinaryBindsProofs
  SimplifyNamedBinaryBindsProofs SimplifyBindsFullyProofs
  SimplifyBinaryBindsFullyProofs SimplifyNamedBinaryBindsFullySpec.
Import ListNotations.

(* ======================================================================== *)
(* 1. The table of the dispatcher, and the arguments of the term            *)
(* ======================================================================== *)

(* A primitive that does not read is not covered: nothing to show. *)
Lemma answer_not_covered_fully (R : readings) (U : up_readings)
    (kept : DA.t -> DA.t -> Prop)
    (good good' : Typing_env.t -> static_env -> env -> Prop)
    (prim : P.binary_primitive) (a1 a2 : simple) (x_m : variable)
    (tenv : Typing_env.t) (dacc : DA.t) (r : SPR.t) :
  binary_primitive_reads prim = None ->
  binary_binds_fully_answer R U kept good good' prim a1 a2 x_m tenv dacc r.
Proof.
  intros Hreads.
  destruct prim; cbn [binary_primitive_reads] in Hreads;
    repeat
      match type of Hreads with
      | match ?k with _ => _ end = _ => destruct k
      end;
    try discriminate Hreads; exact I.
Qed.

(* A primitive that reads: the answer of the table is
   [result_binds_fully] and [does_not_reify], of the model's term of
   the primitive and at the kind of its results. *)
Lemma answer_unfolded_fully (R : readings) (U : up_readings)
    (kept : DA.t -> DA.t -> Prop)
    (good good' : Typing_env.t -> static_env -> env -> Prop)
    (prim : P.binary_primitive)
    (prim_m : FlambdaPrimitiveModel.binary_primitive) (a1 a2 : simple)
    (x_m : variable) (tenv : Typing_env.t) (dacc : DA.t) (r : SPR.t) :
  binary_primitive_reads prim = Some prim_m ->
  binary_binds_fully_answer R U kept good good' prim a1 a2 x_m tenv dacc r
  = (result_binds_fully (result_term_reads R) U kept good good' R x_m
       (FlambdaPrimitiveLawsSpec.result_kind_of_binary_primitive prim_m) tenv
       (binary_term prim_m a1 a2) dacc r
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

(* What a result gives the [Let] of the primitive at the canonical
   elements of its arguments, in the form with more, it gives the
   [Let] of the primitive at the arguments: the two terms run the
   same from every start. *)
Lemma binds_at_arguments_fully (R : readings) (U : up_readings)
    (kept : DA.t -> DA.t -> Prop)
    (good good' : Typing_env.t -> static_env -> env -> Prop)
    (x_m : variable) (kind : flambda_kind) (tenv : Typing_env.t)
    (prim_m : FlambdaPrimitiveModel.binary_primitive)
    (o1_m o2_m c1_m c2_m : simple) (dacc : DA.t) (r : SPR.t) :
  canonical_in_terms tenv o1_m c1_m ->
  canonical_in_terms tenv o2_m c2_m ->
  result_binds_fully (result_term_reads R) U kept good good' R x_m kind tenv
    (binary_term prim_m c1_m c2_m) dacc r ->
  result_binds_fully (result_term_reads R) U kept good good' R x_m kind tenv
    (binary_term prim_m o1_m o2_m) dacc r.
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
  unfold result_binds_fully.
  destruct r as [simplified | f]; [ | exact (fun H => H)].
  destruct (SPR.simplified_named simplified) as [sn | ].
  - intros [(d' & Hterm & Has & Hnames)
              (Hk & tenv' & Hacc & Hkept & Hterms & Hstarts)].
    split.
    + exists d'. split; [exact Hterm | split; [ | exact Hnames]].
      intros statics hp hp' rd rd' vars valuation v Hstart Hrange Hrun
        Hkind.
      apply (Has statics hp hp' rd rd' vars valuation v Hstart Hrange);
        [ | exact Hkind].
      rewrite
        (Hsame statics hp rd vars
           (starts_satisfies good tenv statics vars valuation Hstart)).
      exact Hrun.
    + split; [exact Hk | ]. exists tenv'.
      split; [exact Hacc | split; [exact Hkept | split; [exact Hterms | ]]].
      intros outers Hknown statics hp hp' rd rd' vars valuation v Hstart
        Hrange Hrun Hkind.
      apply
        (Hstarts outers Hknown statics hp hp' rd rd' vars valuation v Hstart
           Hrange);
        [ | exact Hkind].
      rewrite
        (Hsame statics hp rd vars
           (starts_satisfies (within_all good outers) tenv statics vars
              valuation Hstart)).
      exact Hrun.
  - intros Hno statics hp hp' rc rc' vars valuation v Hstart Hrange Hexec.
    apply (Hno statics hp hp' rc rc' vars valuation v Hstart Hrange).
    rewrite
      (Hsame statics hp rc vars
         (starts_satisfies good tenv statics vars valuation Hstart)).
    exact Hexec.
Qed.

(* ======================================================================== *)
(* 2. What [try_cse] keeps                                                  *)
(* ======================================================================== *)

(* [try_cse], where [apply_cse] finds nothing: the answer is the
   accumulator given, or one that keeps it. *)
Lemma try_cse_kept (X : expr_readings) (kept : DA.t -> DA.t -> Prop) :
  primitive_texts X ->
  (forall d1 d2 d3 : DA.t, kept d1 d2 -> kept d2 d3 -> kept d1 d3) ->
  kept_by_map_denv X kept ->
  kept_by_merge_debuginfo kept ->
  forall (dacc : DA.t) (dbg : Debuginfo.t) (original_prim : P.t)
    (mode : SimplifyPort.decl.Name_mode.t) (x : Bound_var.t),
    if_returns (SP.apply_cse dacc original_prim) (fun found => found = None) ->
    if_returns (SP.try_cse dacc dbg original_prim mode x)
      (fun answer =>
         match answer with
         | SP.Applied _ => False
         | SP.Not_applied dacc' => dacc' = dacc \/ kept dacc dacc'
         end).
Proof.
  intros HP Htrans Hkmap Hkmerge dacc dbg original_prim mode x Hcse.
  unfold SP.try_cse.
  m_any normal. cbv beta. destruct (negb normal); cbv beta iota.
  - m_ret. left. reflexivity.
  - m_any v. m_with Hcse as found Hfound. cbv beta in Hfound. subst found.
    cbv beta iota. m_assoc. m_any eligible. cbv beta.
    destruct eligible as [eligible_prim | ]; cbv beta iota.
    + m_assoc. m_any bound_to. cbv beta. m_assoc.
      eapply if_returns_bind;
        [apply (Hkmap dacc); intros denv;
         apply (add_cse_keeps X HP denv eligible_prim bound_to mode)
        | intros dacc1 Hk1].
      m_with (Hkmerge dacc1 bound_to dbg) as dacc2 Hk2.
      m_ret. cbv beta in Hk1, Hk2. cbv beta iota. right.
      exact (Htrans dacc dacc1 dacc2 Hk1 Hk2).
    + m_pure. m_ret. left. reflexivity.
Qed.

(* ======================================================================== *)
(* 3. [simplify_primitive]                                                  *)
(* ======================================================================== *)

Theorem prim_binary_binds_fully : prim_binary_binds_fully_statement.
Proof.
  intros R Q X U name_of var_of kind_of subkind_of Hn Hs Hl Hm Hp Hc Hrs Hrm
    Hac Hpe Hum Ht Hb Hd He Hf Hal Hsi Hpt Hpc Hmk Hset Hiter Hw Hnm kept
    good good' dacc prim o1 o2 dbg x tenv o1_m o2_m x_m Htrans Hkadd Hkmap
    Hkmerge Hacc Ho1 Ho2 Hmem1 Hmem2 Htwf Hx Hcse Hprem.
  destruct (binary_primitive_reads prim) as [prim_m | ] eqn:Hreads;
    [ | apply if_returns_any; intros r;
        exact (answer_not_covered_fully R U kept good good' prim o1_m o2_m
                 x_m tenv dacc r Hreads)].
  apply
    (if_returns_weaken _
       (fun r : SPR.t =>
          result_binds_fully (result_term_reads R) U kept good good' R x_m
            (FlambdaPrimitiveLawsSpec.result_kind_of_binary_primitive prim_m)
            tenv (binary_term prim_m o1_m o2_m) dacc r
          /\ does_not_reify r));
    [ | intros r Hr; cbv beta;
        rewrite
          (answer_unfolded_fully R U kept good good' prim prim_m o1_m o2_m
             x_m tenv dacc r Hreads);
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
    apply
      (invalid_fully R U kept good good' x_m
         (FlambdaPrimitiveLawsSpec.result_kind_of_binary_primitive prim_m) tenv
         (binary_term prim_m o1_m o2_m) dacc r Hr).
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
         (if_returns_both _ _ _
            (try_cse_keeps X Hpt dacc dbg (P.Binary prim a1 a2)
               SimplifyPort.decl.Name_mode.normal x Hcse2)
            (try_cse_kept X kept Hpt Htrans Hkmap Hkmerge dacc dbg
               (P.Binary prim a1 a2) SimplifyPort.decl.Name_mode.normal x
               Hcse2))
         Hprem2)
      as answer Hanswer.
    destruct answer as [result | dacc'];
      destruct Hanswer as [[Hkeep Hkept] Hprem3];
      [exfalso; exact Hkeep | ].
    cbv beta iota in Hkept.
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
            binary_binds_fully_answer R U kept good good' prim c1_m c2_m x_m
              tenv dacc' r)
         (text_simplify_binary_primitive X Hpt dacc' (P.Binary prim a1 a2)
            prim a1 ty1 a2 ty2 dbg x)).
    + exact
        (binary_primitive_binds_fully R Q X U name_of var_of kind_of
           subkind_of Hn Hs Hl Hm Hp Hc Hrs Hrm Hac Hpe Hum Ht Hb Hd He Hf
           Hal Hnm kept good good' dacc' (P.Binary prim a1 a2) prim a1 a2 a1
           ty1 a2 ty2 dbg x tenv c1_m ty1_m c2_m ty2_m x_m Hkadd eq_refl Hc1
           Hc2 Hacc' Hc1 Hty1 Hc2 Hty2 Hatd1 Hatd2
           (conj Htwf (argument_typed_well_formed tenv c1_m ty1_m Hatd1))
           (conj Htwf (argument_typed_well_formed tenv c2_m ty2_m Hatd2))
           (Hprem3 prim_m c1_m c2_m ty1_m ty2_m Hreads Hc1 Hty1 Hc2 Hty2
              Hat1 Hcan1 Hat2 Hcan2 Hkindseq)).
    + intros r Hr. cbv beta in Hr.
      rewrite
        (answer_unfolded_fully R U kept good good' prim prim_m c1_m c2_m x_m
           tenv dacc' r Hreads)
        in Hr.
      destruct Hr as [Hbinds Hflag].
      split; [ | exact Hflag].
      apply
        (binds_at_arguments_fully R U kept good good' x_m _ tenv prim_m o1_m
           o2_m c1_m c2_m dacc r Hcan1 Hcan2).
      destruct Hkept as [-> | Hkept]; [exact Hbinds | ].
      exact
        (result_binds_fully_before (result_term_reads R) U kept good good' R
           x_m _ tenv _ dacc dacc' r Htrans Hkept Hbinds).
Qed.

(* ======================================================================== *)
(* 4. [simplify_named]                                                      *)
(* ======================================================================== *)

(* [simplify_named0] at a binary primitive that reads: the answer is
   not Rewritten, and with whatever count of operations removed it is
   [named_binds_fully]. *)
Lemma named0_binds_fully :
  forall (R : readings) (Q : result_readings) (X : expr_readings)
    (U : up_readings)
    (name_of : SimplifyPort.decl.Name.t -> option name)
    (var_of : SimplifyPort.decl.Variable_.t -> variable)
    (kind_of : K.t -> flambda_kind)
    (subkind_of :
       K.With_subkind.t -> option (flambda_kind * param_subkind)),
    numbers R -> sets R -> lists -> makers R -> provers R ->
    comparisons R -> results Q -> result_makers R Q ->
    accumulator R -> physical_equality R -> unary_makers R ->
    texts X -> binding_texts X -> definitions R name_of var_of kind_of ->
    environments R name_of subkind_of -> result_flags -> alias_types R ->
    simples R -> primitive_texts X -> primitive_checks kind_of ->
    SimplifyPort.contracts.Port_monad.mk_ref_holds ->
    SimplifyPort.contracts.Port_monad.set_holds ->
    SimplifyPort.contracts.List.iter_is_its_text ->
    writes_no_reference -> named_texts X -> named_results ->
    result_names R U ->
    forall (kept : DA.t -> DA.t -> Prop)
      (good good' : Typing_env.t -> static_env -> env -> Prop)
      (dacc : DA.t) (pattern : SimplifyPort.decl.Bound_pattern.t)
      (prim : P.binary_primitive)
      (prim_m : FlambdaPrimitiveModel.binary_primitive) (o1 o2 : Simple.t)
      (dbg : Debuginfo.t)
      (simplify_function_body :
         SimplifyPort.decl.Simplify_common.simplify_function_body)
      (x : Bound_var.t) (tenv : Typing_env.t) (o1_m o2_m : simple)
      (x_m : variable),
      (forall d1 d2 d3 : DA.t, kept d1 d2 -> kept d2 d3 -> kept d1 d3) ->
      kept_by_add_variable kept ->
      kept_by_map_denv X kept ->
      kept_by_merge_debuginfo kept ->
      binary_primitive_reads prim = Some prim_m ->
      accumulator_reads R dacc tenv ->
      simple_reads R o1 o1_m ->
      simple_reads R o2 o2_m ->
      Typing_env.mem_simple (Some Name_mode.normal) tenv o1_m = true ->
      Typing_env.mem_simple (Some Name_mode.normal) tenv o2_m = true ->
      types_well_formed tenv ->
      pattern_binds pattern x ->
      bound_variable_reads var_of x x_m ->
      primitive_premises R X var_of good good' dacc prim o1 o2 dbg x tenv
        x_m o1_m o2_m ->
      if_returns
        (SN.simplify_named0 dacc pattern
           (SimplifyPort.decl.Flambda.Prim (P.Binary prim o1 o2) dbg)
           simplify_function_body)
        (fun answer =>
           match answer with
           | SimplifyPort.decl.Simplified_named.Rewritten _ => False
           | SimplifyPort.decl.Simplified_named.Simplified outcome =>
             forall removed : SimplifyPort.decl.Removed_operations.t,
               named_binds_fully (result_term_reads R) U kept R good good'
                 x_m
                 (FlambdaPrimitiveLawsSpec.result_kind_of_binary_primitive
                    prim_m)
                 tenv (binary_term prim_m o1_m o2_m) pattern
                 (SimplifyPort.decl.Flambda.Prim (P.Binary prim o1 o2) dbg)
                 dacc
                 (SimplifyPort.decl.Simplified_named.Simplified
                    (outcome, removed))
           end).
Proof.
  intros R Q X U name_of var_of kind_of subkind_of Hn Hs Hl Hm Hp Hc Hrs Hrm
    Hac Hpe Hum Ht Hb Hd He Hf Hal Hsi Hpt Hpc Hmk Hset Hiter Hw Hnt Hnr Hnm
    kept good good' dacc pattern prim prim_m o1 o2 dbg
    simplify_function_body x tenv o1_m o2_m x_m Htrans Hkadd Hkmap Hkmerge
    Hreads Hacc Ho1 Ho2 Hmem1 Hmem2 Htwf Hpattern Hx Hprem.
  apply if_returns_from_state. intros s0.
  pose proof (accumulator_text_env R X Ht dacc tenv s0 Hacc) as Henv.
  fold (accumulator_typing_env X dacc) in Henv.
  unfold primitive_premises in Hprem.
  unfold SN.simplify_named0. cbv zeta.
  (* The machine width: nothing is needed of it. *)
  m_assoc. m_any denv0. m_any machine_width. cbv beta iota.
  (* The pattern is at the normal mode, and is the one variable. *)
  m_with (proj1 Hpattern) as mode Hmode. cbv beta in Hmode.
  m_with Hmode as normal Hnormal. cbv beta in Hnormal. subst normal.
  cbv beta iota delta [negb].
  m_with (proj2 Hpattern) as v Hv. cbv beta in Hv. subst v.
  (* The cost of specialization: the accumulator reads as before. *)
  unfold papp1, papp2. m_assoc. m_pure. m_assoc. m_pure.
  eapply if_returns_bind;
    [apply
       (if_returns_both _ _ _
          (if_returns_both _ _ _ (map_denv_cost_keeps X Hpt Hnt dacc _)
             (Hkmap dacc _ (map_cost_keeps X Hnt _)))
          Hprem)
    | intros dacc1 Hdacc1].
  destruct Hdacc1 as [[Hkeep Hkept1] Hprem1].
  cbv beta in Hkeep, Hkept1, Hprem1.
  assert (Hacc1 : accumulator_reads R dacc1 tenv).
  { apply (text_env_accumulator R X Ht dacc1 tenv). rewrite Hkeep.
    exact Henv. }
  (* The debugging information. *)
  m_assoc. m_with Hprem1 as denv1 Hdenv1. cbv beta in Hdenv1.
  m_with Hdenv1 as dbg1 Hdbg1. cbv beta in Hdbg1.
  destruct Hdbg1 as [Hcse Hprem2].
  (* [simplify_primitive], by its text and its theorem. *)
  m_with
    (via_text _ _ _ _ _
       (text_simplify_primitive X Hnt dacc1 (P.Binary prim o1 o2) dbg1 x)
       (prim_binary_binds_fully R Q X U name_of var_of kind_of
          subkind_of Hn Hs Hl Hm Hp Hc Hrs Hrm Hac Hpe Hum Ht Hb Hd He Hf Hal
          Hsi Hpt Hpc Hmk Hset Hiter Hw Hnm kept good good' dacc1 prim o1 o2
          dbg1 x tenv o1_m o2_m x_m Htrans Hkadd Hkmap Hkmerge Hacc1 Ho1 Ho2
          Hmem1 Hmem2 Htwf Hx Hcse Hprem2)
       (fun r H => H))
    as r Hr.
  cbv beta in Hr.
  rewrite
    (answer_unfolded_fully R U kept good good' prim prim_m o1_m o2_m x_m tenv
       dacc1 r Hreads)
    in Hr.
  destruct Hr as [Hbinds Hflag].
  destruct r as [simplified | f]; [ | exfalso; exact Hbinds].
  destruct simplified as [simplified_named try_reify dacc2].
  unfold result_binds_fully in Hbinds. unfold does_not_reify in Hflag.
  cbn [SPR.simplified_named SPR.try_reify SPR.dacc] in Hbinds, Hflag.
  cbv beta iota.
  destruct simplified_named as [sn | ]; cbv beta iota.
  - (* A result with a term. The check of the invariants returns
       nothing, or is a fatal error. *)
    unfold seq, fatal_errorf4. m_assoc. m_any check. m_assoc.
    m_any missing. cbv beta. destruct missing; cbv beta iota.
    + apply (if_returns_bind _ _ (fun _ : unit => False));
        [apply if_returns_fatal | intros u Hu; contradiction].
    + m_pure.
      (* The flag is false: the binding is kept as the result has
         it. *)
      rewrite Hflag. cbv beta iota delta [negb].
      destruct Hbinds as ((d' & Hterm & Has & Hnames) & Hafter).
      m_with
        (if_returns_both _ _ _
           (created_bindings Hnr dacc2
              (SimplifyPort.decl.Simplified_named.Keep_binding pattern sn
                 (Some
                    (SimplifyPort.decl.Flambda.Prim (P.Binary prim o1 o2)
                       dbg))))
           (created_dacc Hnr dacc2
              (SimplifyPort.decl.Simplified_named.Keep_binding pattern sn
                 (Some
                    (SimplifyPort.decl.Flambda.Prim (P.Binary prim o1 o2)
                       dbg)))))
        as result Hresult.
      destruct Hresult as [Hlist Hdacc]. cbv beta in Hlist, Hdacc.
      m_ret. intros removed. cbn [named_binds_fully]. split.
      * m_weaken Hlist as bindings Hbindings. cbv beta in Hbindings.
        exists sn, d'.
        exact (conj Hbindings (conj Hterm (conj Has Hnames))).
      * m_weaken Hdacc as dacc' Hdacc'. cbv beta in Hdacc'. subst dacc'.
        exact
          (binding_after_before kept R good good' tenv x_m _ _ dacc dacc1
             dacc2 Htrans Hkept1 Hafter).
  - (* An Invalid result: the answer is Invalid, and the primitive has
       no value. *)
    m_ret. intros removed. exact Hbinds.
Qed.

Theorem named_binary_binds_fully : named_binary_binds_fully_statement.
Proof.
  intros R Q X U name_of var_of kind_of subkind_of Hn Hs Hl Hm Hp Hc Hrs Hrm
    Hac Hpe Hum Ht Hb Hd He Hf Hal Hsi Hpt Hpc Hmk Hset Hiter Hw Hlib Hnt
    Hnr Hnm kept good good' dacc pattern prim o1 o2 dbg
    simplify_function_body x tenv o1_m o2_m x_m Htrans Hkadd Hkmap Hkmerge
    Hacc Ho1 Ho2 Hmem1 Hmem2 Htwf Hpattern Hx Hprem.
  unfold named_binary_fully_answer.
  destruct (binary_primitive_reads prim) as [prim_m | ] eqn:Hreads;
    [ | apply if_returns_any; intros answer; exact I].
  unfold SN.simplify_named.
  apply
    (SimplifySimpleProofs.if_returns_match_exn _ _ _ _ _ _
       (named0_binds_fully R Q X U name_of var_of kind_of subkind_of Hn Hs
          Hl Hm Hp Hc Hrs Hrm Hac Hpe Hum Ht Hb Hd He Hf Hal Hsi Hpt Hpc Hmk
          Hset Hiter Hw Hnt Hnr Hnm kept good good' dacc pattern prim prim_m
          o1 o2 dbg simplify_function_body x tenv o1_m o2_m x_m Htrans Hkadd
          Hkmap Hkmerge Hreads Hacc Ho1 Ho2 Hmem1 Hmem2 Htwf Hpattern Hx
          Hprem)).
  - (* What is returned: the operations removed are counted. *)
    intros answer Hanswer.
    destruct answer as [result | f]; [ | exfalso; exact Hanswer].
    m_any mode. m_any removed. m_ret. exact (Hanswer removed).
  - (* The handler raises the fatal error again: it never returns. *)
    intros p. m_any bt. m_any u. apply if_returns_of_none.
    intros n s a s'.
    exact
      (SimplifyPort.contracts.Printexc.raise_with_backtrace_never_returns
         (raise_again Hlib) _ _ bt n s a s').
Qed.
