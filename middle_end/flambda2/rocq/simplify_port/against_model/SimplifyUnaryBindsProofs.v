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

(* The proofs of the statements of SimplifyUnaryBindsSpec.v. Nothing
   here needs review but that each theorem has the statement of its
   name. Nothing is assumed in this file: the readings, the groups of
   contracts and the premises of each statement are premises of the
   theorem, as the statement has them. This file follows no file of the
   compiler: it steps through the Rocq text of Simplify by the names of
   that text, and writes out no function of it. *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaPrimitiveModel FlambdaValueSpec FlambdaSemanticsSpec
  FlambdaPrimitiveSpec.
From OxCamlFlambda2 Require Import FlambdaPrimitiveLawsSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaTypeMeaningProofs FlambdaTypeAliasKindsSpec
  FlambdaTypeAliasKindsProofs FlambdaMeetHeadsProofs FlambdaProvers
  FlambdaProversSpec FlambdaSimplifyPrimitivesSpec
  FlambdaSimplifyProjectionsProofs FlambdaSimplifyBoxingSpec
  FlambdaSimplifyBoxingProofs
  FlambdaTypeWellFormedSpec FlambdaTypeWellFormedProofs
  FlambdaTypeCreatorsProofs FlambdaTypingEnv FlambdaTypingEnvSpec
  FlambdaMeetSpec.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Simplify_unary_primitive.
From SimplifyPort.decl Require Bound_var Debuginfo Downwards_acc Flambda
  Flambda2_types Flambda_kind Flambda_primitive Number_adjuncts Or_invalid
  Simple Simplified_named Simplify_primitive_result.
From SimplifyPortAgainstModel Require Import FlambdaPortIntArithInvalidSpec
  FlambdaPortIntArithInvalidProofs FlambdaPortIntArithInvalidTermProofs
  FlambdaModelTagsSpec SimplifyReadingsSpec SimplifyContractsSpec
  SimplifyTactics SimplifyUnaryContractsSpec SimplifyUnaryKindsContractsSpec
  SimplifyUnaryKindsSpec SimplifyUnaryKindsProofs SimplifyBindingSpec
  SimplifyBindingProofs SimplifyResultBindsSpec
  SimplifyUnaryBindsContractsSpec SimplifyUnaryBindsSpec
  FlambdaModelPrimitiveRunsSpec FlambdaModelPrimitiveRunsProofs
  FlambdaModelArgumentFitsProofs FlambdaModelResultTypesFitProofs
  FlambdaModelIsIntProvedSpec FlambdaModelIsIntProvedProofs
  SimplifyUnaryPrimitivesSpec SimplifyUnaryPrimitivesProofs
  FlambdaModelUnaryPrimitiveRunsSpec FlambdaModelUnaryPrimitiveRunsProofs.
Import ListNotations.

Local Open Scope Z_scope.

(* A short name for the Rocq text of the file of Simplify. *)
Module U := SimplifyPort.Simplify_unary_primitive.

(* ======================================================================== *)
(* The unknown type of a kind                                               *)
(* ======================================================================== *)

Lemma free_variables_unknown (k : flambda_kind) :
  free_variables (unknown k) = [].
Proof. destruct k as [ | [] | | ]; reflexivity. Qed.

(* It fits every environment. *)
Lemma unknown_fits (tenv : Typing_env.t) (k : flambda_kind) :
  type_fits tenv (unknown k).
Proof.
  split; [apply unknown_well_formed | ]. split.
  { intros y Hin. rewrite free_variables_unknown in Hin. destruct Hin. }
  split.
  - intros s k' Hin.
    assert (Hnone : aliases_with_kinds (unknown k) = [])
      by (destruct k as [ | [] | | ]; reflexivity).
    rewrite Hnone in Hin. destruct Hin.
  - intros n k' Hin.
    assert (Hnone : equation_names_with_kinds (unknown k) = [])
      by (destruct k as [ | [] | | ]; reflexivity).
    rewrite Hnone in Hin. destruct Hin.
Qed.

(* No name of it is under a [Get_tag] relation. *)
Lemma unknown_tags_hold (good : start_property) (tenv : Typing_env.t)
    (x_m : variable) (d : FlambdaModel.named) (k : flambda_kind) :
  type_tags_hold good tenv x_m d (unknown k).
Proof.
  intros statics hp hp' rd rd' vars valuation v _ _ _ n w Hin.
  assert (Hnone : tag_names (unknown k) = [])
    by (destruct k as [ | [] | | ]; reflexivity).
  rewrite Hnone in Hin. destruct Hin.
Qed.

(* ======================================================================== *)
(* The types of the arguments and of the boxes                              *)
(* ======================================================================== *)

(* The type that Simplify has for an argument is an alias type: it has
   no name under a [Get_tag] relation, and its variables are in scope in
   terms. *)
Lemma argument_typed_tags (tenv : Typing_env.t) (arg : simple)
    (ty : flambda_type) :
  argument_typed tenv arg ty -> tag_names ty = [].
Proof.
  intros (a & (_ & canonical & Htype) & _).
  destruct (type_simple_in_term_alias _ _ _ _ _ Htype) as [k ->].
  destruct k as [ | [] | | ]; reflexivity.
Qed.

Lemma argument_typed_scope (tenv : Typing_env.t) (arg : simple)
    (ty : flambda_type) (y : variable) :
  argument_typed tenv arg ty ->
  In y (free_variables ty) -> in_scope_in_terms tenv y.
Proof.
  intros (a & Hty & _) Hy. exact (argument_type_in_scope tenv a ty y Hty Hy).
Qed.

(* Where every value of the unary primitive on an argument of the type
   has a type, so has every value on the canonical element. *)
Lemma runs_typed_canonical (tenv : Typing_env.t) (u : unary_primitive)
    (arg : simple) (ty ty' : flambda_type) :
  argument_typed tenv arg ty ->
  (forall a : simple,
     argument_type tenv a ty -> runs_typed tenv (Prim (Unary u) [a]) ty') ->
  runs_typed tenv (Prim (Unary u) [arg]) ty'.
Proof.
  intros (a & Hty & [<- | Hcanonical]) Hruns; [exact (Hruns a Hty) | ].
  intros statics hp hp' rd rd' vars v Hsat Hexec.
  rewrite (prim_canonical_runs tenv (Unary u) [a] [arg]
             (Forall2_cons _ _ Hcanonical (Forall2_nil _)) statics hp rd vars
             Hsat) in Hexec.
  exact (Hruns a Hty statics hp hp' rd rd' vars v Hsat Hexec).
Qed.

Lemma tag_names_tag_immediate (t : flambda_type) :
  tag_names (tag_immediate t) = tag_names t.
Proof. unfold tag_immediate. cbn. rewrite ?app_nil_r. reflexivity. Qed.

Lemma tag_names_box_number (k : boxable_number) (t : flambda_type)
    (m : Alloc_mode.t) :
  tag_names (box_number k t m) = tag_names t.
Proof. unfold box_number. cbn. rewrite ?app_nil_r. reflexivity. Qed.

Lemma free_variables_box_number (k : boxable_number) (t : flambda_type)
    (m : Alloc_mode.t) :
  free_variables (box_number k t m) = free_variables t.
Proof. unfold box_number. cbn. rewrite ?app_nil_r. reflexivity. Qed.

Lemma equation_names_box_number (k : boxable_number) (t : flambda_type)
    (m : Alloc_mode.t) :
  equation_names_with_kinds (box_number k t m) = equation_names_with_kinds t.
Proof. unfold box_number. cbn. rewrite ?app_nil_r. reflexivity. Qed.

(* The type of the boxed numbers whose contents have a type that fits
   fits, at the kind of the contents. *)
Lemma box_number_fits (tenv : Typing_env.t) (k : boxable_number)
    (t : flambda_type) (m : Alloc_mode.t) :
  FlambdaTypeGrammar.kind t = unboxed_kind k -> type_fits tenv t ->
  type_fits tenv (box_number k t m).
Proof.
  intros Hk (Hwf & Hfree & Hkinded & Heq).
  split; [apply (proj2 (box_number_well_formed k t m)); split; assumption
         | ].
  split.
  { intros y Hy. rewrite free_variables_box_number in Hy.
    exact (Hfree y Hy). }
  split.
  - intros s k' Hin. rewrite aliases_with_kinds_box_number in Hin.
    exact (Hkinded s k' Hin).
  - intros n k' Hin. rewrite equation_names_box_number in Hin.
    exact (Heq n k' Hin).
Qed.


Section Under_the_contracts.

  Context (R : readings) (X : expr_readings)
    (name_of : SimplifyPort.decl.Name.t -> option FlambdaTypeGrammar.name)
    (var_of : SimplifyPort.decl.Variable_.t -> variable)
    (kind_of : K.t -> flambda_kind)
    (subkind_of : K.With_subkind.t -> option (flambda_kind * param_subkind))
    (HM : makers R) (HB : unary_binders R) (HF : result_flags)
    (Htexts : texts X) (Hbt : binding_texts X)
    (Hdefs : definitions R name_of var_of kind_of)
    (Henvs : environments R name_of subkind_of).

  (* [DA.add_variable] with a type that reads as one of the types of
     the model that the premises name, which fits the environment,
     names only variables in scope and no name under a [Get_tag]
     relation, of the kind of the [Let], and that every value of [d]
     has: the accumulator returned reads as an environment under which
     a run starts once [d] has run. *)
  Lemma add_typed_starts (good good' : start_property) (dacc : DA.t)
      (x : Bound_var.t) (ty : T.t) (tenv : Typing_env.t) (x_m : variable)
      (d : FlambdaModel.named) (kind_m : flambda_kind)
      (types : flambda_type -> Prop) (ty_m : flambda_type) :
    accumulator_reads R dacc tenv ->
    type_reads R ty ty_m ->
    types ty_m ->
    FlambdaTypeGrammar.kind ty_m = kind_m ->
    type_fits tenv ty_m ->
    (forall y : variable,
       In y (free_variables ty_m) -> in_scope_in_terms tenv y) ->
    runs_typed tenv d ty_m ->
    tag_names ty_m = [] ->
    binds_premises R X var_of good good' dacc x tenv x_m d kind_m types ->
    if_returns (DA.add_variable dacc x ty)
      (fun dacc' =>
         exists tenv' : Typing_env.t,
           accumulator_reads R dacc' tenv'
           /\ let_starts good good' tenv x_m kind_m d tenv').
  Proof using All.
    intros Hacc Hty Htypes Hkind Hfit Hfree Hruns Htags
      (Hbv & Hmem & Hwf & Hfits & Hkeeps & Hgv & Hgk).
    subst kind_m.
    apply (add_variable_starts R X name_of var_of kind_of subkind_of Htexts
             Hbt Hdefs Henvs good good' dacc x ty tenv x_m ty_m d);
      [ exact Hacc | exact Hbv | exact Hty | exact Hwf | exact Hmem
      | exact Hfits | exact Hfit | exact Hfree | exact Hruns
      | exact (Hkeeps ty ty_m Hty Htypes) | exact Hgv | | exact Hgk ].
    intros statics hp hp' rd rd' vars valuation v _ _ _ n w Hin.
    rewrite Htags in Hin. destruct Hin.
  Qed.

  (* The same at the unknown type of the result kind of a primitive. *)
  Lemma add_unknown_starts_any (good good' : start_property) (dacc : DA.t)
      (x : Bound_var.t) (ty : T.t) (tenv : Typing_env.t) (x_m : variable)
      (p : prim) (args : list simple) (types : flambda_type -> Prop) :
    accumulator_reads R dacc tenv ->
    type_reads R ty (unknown (prim_result_kind p)) ->
    types (unknown (prim_result_kind p)) ->
    binds_premises R X var_of good good' dacc x tenv x_m (Prim p args)
      (prim_result_kind p) types ->
    if_returns (DA.add_variable dacc x ty)
      (fun dacc' =>
         exists tenv' : Typing_env.t,
           accumulator_reads R dacc' tenv'
           /\ let_starts good good' tenv x_m (prim_result_kind p)
                (Prim p args) tenv').
  Proof using All.
    intros Hacc Hty Htypes Hbinds.
    apply (add_typed_starts good good' dacc x ty tenv x_m (Prim p args)
             (prim_result_kind p) types (unknown (prim_result_kind p)) Hacc
             Hty Htypes (kind_unknown _) (unknown_fits tenv _));
      [ | exact (unknown_kind_correct tenv p args)
      | destruct (prim_result_kind p) as [ | [] | | ]; reflexivity
      | exact Hbinds ].
    intros y Hin. rewrite free_variables_unknown in Hin. destruct Hin.
  Qed.

  Lemma add_unknown_starts (good good' : start_property) (dacc : DA.t)
      (x : Bound_var.t) (ty : T.t) (tenv : Typing_env.t) (x_m : variable)
      (p : prim) (args : list simple) :
    accumulator_reads R dacc tenv ->
    type_reads R ty (unknown (prim_result_kind p)) ->
    binds_premises R X var_of good good' dacc x tenv x_m (Prim p args)
      (prim_result_kind p) (only (unknown (prim_result_kind p))) ->
    if_returns (DA.add_variable dacc x ty)
      (fun dacc' =>
         exists tenv' : Typing_env.t,
           accumulator_reads R dacc' tenv'
           /\ let_starts good good' tenv x_m (prim_result_kind p)
                (Prim p args) tenv').
  Proof using All.
    intros Hacc Hty Hbinds.
    exact (add_unknown_starts_any good good' dacc x ty tenv x_m p args _ Hacc
             Hty eq_refl Hbinds).
  Qed.

  (* [SPR.create] of a primitive with any flag, on an accumulator that
     reads as an environment under which a run starts: the result
     binds, and where the flag is false it does not reify. *)
  Lemma create_binds_any (good good' : start_property) (x_m : variable)
      (kind_m : flambda_kind) (tenv tenv' : Typing_env.t)
      (d : FlambdaModel.named) (prim : P.t) (dbg : Debuginfo.t) (b : bool)
      (dacc' : DA.t) :
    result_term_reads R (SimplifyPort.decl.Simplified_named.Prim prim dbg) d ->
    accumulator_reads R dacc' tenv' ->
    let_starts good good' tenv x_m kind_m d tenv' ->
    if_returns (SPR.create (SimplifyPort.decl.Flambda.Prim prim dbg) b dacc')
      (fun r =>
         result_binds good good' R x_m kind_m tenv d r
         /\ (b = false -> does_not_reify r)).
  Proof using All.
    intros Hterm Hacc' Hstarts.
    m_weaken
      (if_returns_both _ _ _
         (make_result R HM (SimplifyPort.decl.Flambda.Prim prim dbg) b dacc')
         (flag_of_create HF (SimplifyPort.decl.Flambda.Prim prim dbg) b
            dacc'))
      as r [Hr Hflag].
    destruct r as [simplified | f]; [ | contradiction].
    destruct Hr as [Hdacc Hnamed].
    unfold result_binds, does_not_reify.
    destruct (SPR.simplified_named simplified) as [sn | ] eqn:Hsn;
      [ | contradiction].
    cbn [is_the_term] in Hnamed.
    split; [ | intros ->; exact Hflag].
    exists d, tenv'. rewrite Hnamed, Hdacc.
    split; [exact Hterm | ].
    split; [intros statics hp hp' rd rd' vars v _ Hexec; exact Hexec | ].
    split; [exact Hacc' | exact Hstarts].
  Qed.

  (* The term of a primitive that reads, by the reading of either unit,
     reads as the term of a result. *)
  Lemma kinds_result_term (term : Named.t) (d : FlambdaModel.named) :
    kinds_term_reads R term d ->
    exists (prim : P.t) (dbg : Debuginfo.t),
      term = SimplifyPort.decl.Flambda.Prim prim dbg
      /\ result_term_reads R
           (SimplifyPort.decl.Simplified_named.Prim prim dbg) d.
  Proof.
    destruct term; cbn [kinds_term_reads]; try contradiction.
    intros H. eexists _, _. split; [reflexivity | ].
    right; right; right; exact H.
  Qed.

  Lemma unary_result_term (term : Named.t) (d : FlambdaModel.named) :
    unary_term_reads R term d ->
    exists (prim : P.t) (dbg : Debuginfo.t),
      term = SimplifyPort.decl.Flambda.Prim prim dbg
      /\ result_term_reads R
           (SimplifyPort.decl.Simplified_named.Prim prim dbg) d.
  Proof.
    destruct term; cbn [unary_term_reads]; try contradiction.
    intros H. eexists _, _. split; [reflexivity | ].
    right; right; left; exact H.
  Qed.

  (* [SPR.create] of the term with the flag false (the reading of the
     kinds). *)
  Lemma create_binds (good good' : start_property) (x_m : variable)
      (kind_m : flambda_kind) (tenv tenv' : Typing_env.t)
      (d : FlambdaModel.named) (term : Named.t) (dacc' : DA.t) :
    kinds_term_reads R term d ->
    accumulator_reads R dacc' tenv' ->
    let_starts good good' tenv x_m kind_m d tenv' ->
    if_returns (SPR.create term false dacc')
      (fun r =>
         result_binds good good' R x_m kind_m tenv d r /\ does_not_reify r).
  Proof using All.
    intros Hterm Hacc' Hstarts.
    destruct (kinds_result_term term d Hterm) as (prim & dbg & -> & Hres).
    m_weaken (create_binds_any good good' x_m kind_m tenv tenv' d prim dbg
                false dacc' Hres Hacc' Hstarts) as r [Hr Hflag].
    exact (conj Hr (Hflag eq_refl)).
  Qed.

  (* [SPR.create_unknown] of a primitive at a kind that reads as the
     result kind of the model's primitive: the result binds, and does
     not reify. *)
  Lemma create_unknown_binds_any (good good' : start_property) (dacc : DA.t)
      (x : Bound_var.t) (tenv : Typing_env.t) (x_m : variable)
      (cprim : P.t) (dbg : Debuginfo.t) (p : prim) (args : list simple)
      (kind : K.t) (types : flambda_type -> Prop) :
    result_term_reads R (SimplifyPort.decl.Simplified_named.Prim cprim dbg)
      (Prim p args) ->
    kind_of_compiler kind = prim_result_kind p ->
    accumulator_reads R dacc tenv ->
    types (unknown (prim_result_kind p)) ->
    binds_premises R X var_of good good' dacc x tenv x_m (Prim p args)
      (prim_result_kind p) types ->
    if_returns
      (SPR.create_unknown dacc x kind
         (SimplifyPort.decl.Flambda.Prim cprim dbg))
      (fun r =>
         result_binds good good' R x_m (prim_result_kind p) tenv
           (Prim p args) r
         /\ does_not_reify r).
  Proof using All.
    intros Hterm Hkind Hacc Htypes Hbinds.
    m_weaken
      (if_returns_both _ _ _
         (create_unknown_adds R HB dacc x kind
            (SimplifyPort.decl.Flambda.Prim cprim dbg) _
            (if_returns_weaken _ _ _ (type_unknown R HB kind)
               (fun ty Hty =>
                  add_unknown_starts_any good good' dacc x ty tenv x_m p args
                    types Hacc
                    (eq_rect _ (fun k => type_reads R ty (unknown k)) Hty _
                       Hkind)
                    Htypes Hbinds)))
         (flag_of_create_unknown HF dacc x kind
            (SimplifyPort.decl.Flambda.Prim cprim dbg)))
      as r [Hr Hflag].
    destruct r as [simplified | f]; [ | contradiction].
    destruct Hr as [(tenv' & Hacc' & Hstarts) Hnamed].
    unfold result_binds, does_not_reify.
    destruct (SPR.simplified_named simplified) as [sn | ] eqn:Hsn;
      [ | contradiction].
    cbn [is_the_term] in Hnamed. split; [ | exact Hflag].
    exists (Prim p args), tenv'. rewrite Hnamed.
    split; [exact Hterm | ].
    split; [intros statics hp hp' rd rd' vars v _ Hexec; exact Hexec | ].
    split; [exact Hacc' | exact Hstarts].
  Qed.

  (* The same, of a term that reads by the reading of the kinds, at the
     one unknown type. *)
  Lemma create_unknown_binds (good good' : start_property) (dacc : DA.t)
      (x : Bound_var.t) (tenv : Typing_env.t) (x_m : variable)
      (term : Named.t) (p : prim) (args : list simple) (kind : K.t) :
    kinds_term_reads R term (Prim p args) ->
    kind_of_compiler kind = prim_result_kind p ->
    accumulator_reads R dacc tenv ->
    binds_premises R X var_of good good' dacc x tenv x_m (Prim p args)
      (prim_result_kind p) (only (unknown (prim_result_kind p))) ->
    if_returns (SPR.create_unknown dacc x kind term)
      (fun r =>
         result_binds good good' R x_m (prim_result_kind p) tenv
           (Prim p args) r
         /\ does_not_reify r).
  Proof using All.
    intros Hterm Hkind Hacc Hbinds.
    destruct (kinds_result_term term _ Hterm) as (cprim & dbg & -> & Hres).
    exact (create_unknown_binds_any good good' dacc x tenv x_m cprim dbg p
             args kind _ Hres Hkind Hacc eq_refl Hbinds).
  Qed.

End Under_the_contracts.

(* ======================================================================== *)
(* [Opaque_identity]                                                        *)
(* ======================================================================== *)

Theorem opaque_identity_binds : opaque_identity_binds_statement.
Proof.
  intros R X name_of var_of kind_of subkind_of
    (HM & HU & HK & HB & HF & Htexts & Hbt & Hdefs & Henvs) good good' x_m
    dacc kind term arg arg_ty x tenv arg_m u d (Hacc & Harg & Hterm) Hbinds.
  unfold U.simplify_opaque_identity.
  exact (create_unknown_binds R X name_of var_of kind_of subkind_of HM HB HF
           Htexts Hbt Hdefs Henvs good good' dacc x tenv x_m term _ [arg_m]
           kind Hterm eq_refl Hacc Hbinds).
Qed.

(* ======================================================================== *)
(* [Int_arith]                                                              *)
(* ======================================================================== *)

Theorem unary_int_arith_binds : unary_int_arith_binds_statement.
Proof.
  intros R X name_of var_of kind_of subkind_of
    (HM & HU & HK & HB & HF & Htexts & Hbt & Hdefs & Henvs) good good' x_m
    Num_t Num_Set_t is_empty map swap_byte_endianness not_ kind prover these
    kind_m op dacc term arg arg_ty x tenv arg_m Hkind u d
    (Hacc & Harg & Hterm) Hbinds Hprover.
  unfold U.Unary_int_arith.simplify.
  apply if_returns_bind_assoc_rev.
  eapply if_returns_bind;
    [exact (if_returns_bind _ _ _ _ Hprover (fun _ H => H)) | ].
  intros answer Hanswer. cbv beta in Hanswer. subst answer. cbv beta iota.
  m_with (to_kind_int_or_float R HK kind) as result_kind Hresult_kind.
  exact (create_unknown_binds R X name_of var_of kind_of subkind_of HM HB HF
           Htexts Hbt Hdefs Henvs good good' dacc x tenv x_m term _ [arg_m]
           result_kind Hterm
           (eq_trans Hresult_kind (kind_of_int_or_float_int kind kind_m Hkind))
           Hacc Hbinds).
Qed.

Theorem int_arith_tagged_binds : int_arith_tagged_binds_statement.
Proof.
  intros R X name_of var_of kind_of subkind_of HG good good' x_m op dacc
    term arg arg_ty x tenv arg_m u d Hinputs Hbinds Hprover.
  pose proof HG as (HM & HU & HK & _).
  unfold U.Unary_int_arith_tagged_immediate.simplify.
  apply (unary_int_arith_binds R X name_of var_of kind_of subkind_of HG);
    [ rewrite (kind_is_tagged R HM); reflexivity
    | exact Hinputs
    | exact Hbinds
    | exact Hprover ].
Qed.

Theorem int_arith_naked_imm_binds : int_arith_naked_imm_binds_statement.
Proof.
  intros R X name_of var_of kind_of subkind_of HG good good' x_m op dacc
    term arg arg_ty x tenv arg_m u d Hinputs Hbinds Hprover.
  pose proof HG as (HM & HU & HK & _).
  unfold U.Unary_int_arith_naked_immediate.simplify.
  apply (unary_int_arith_binds R X name_of var_of kind_of subkind_of HG);
    [ rewrite (kind_naked_immediates R HK); reflexivity
    | exact Hinputs
    | exact Hbinds
    | exact Hprover ].
Qed.

Theorem int_arith_int8_binds : int_arith_int8_binds_statement.
Proof.
  intros R X name_of var_of kind_of subkind_of HG good good' x_m op dacc
    term arg arg_ty x tenv arg_m u d Hinputs Hbinds Hprover.
  pose proof HG as (HM & HU & HK & _).
  unfold U.Unary_int_arith_naked_int8.simplify.
  apply (unary_int_arith_binds R X name_of var_of kind_of subkind_of HG);
    [ rewrite (kind_int8s R HK); reflexivity
    | exact Hinputs
    | exact Hbinds
    | exact Hprover ].
Qed.

Theorem int_arith_int16_binds : int_arith_int16_binds_statement.
Proof.
  intros R X name_of var_of kind_of subkind_of HG good good' x_m op dacc
    term arg arg_ty x tenv arg_m u d Hinputs Hbinds Hprover.
  pose proof HG as (HM & HU & HK & _).
  unfold U.Unary_int_arith_naked_int16.simplify.
  apply (unary_int_arith_binds R X name_of var_of kind_of subkind_of HG);
    [ rewrite (kind_int16s R HK); reflexivity
    | exact Hinputs
    | exact Hbinds
    | exact Hprover ].
Qed.

Theorem int_arith_int32_binds : int_arith_int32_binds_statement.
Proof.
  intros R X name_of var_of kind_of subkind_of HG good good' x_m op dacc
    term arg arg_ty x tenv arg_m u d Hinputs Hbinds Hprover.
  pose proof HG as (HM & HU & HK & _).
  unfold U.Unary_int_arith_naked_int32.simplify.
  apply (unary_int_arith_binds R X name_of var_of kind_of subkind_of HG);
    [ rewrite (kind_int32s R HK); reflexivity
    | exact Hinputs
    | exact Hbinds
    | exact Hprover ].
Qed.

Theorem int_arith_int64_binds : int_arith_int64_binds_statement.
Proof.
  intros R X name_of var_of kind_of subkind_of HG good good' x_m op dacc
    term arg arg_ty x tenv arg_m u d Hinputs Hbinds Hprover.
  pose proof HG as (HM & HU & HK & _).
  unfold U.Unary_int_arith_naked_int64.simplify.
  apply (unary_int_arith_binds R X name_of var_of kind_of subkind_of HG);
    [ rewrite (kind_int64s R HK); reflexivity
    | exact Hinputs
    | exact Hbinds
    | exact Hprover ].
Qed.

Theorem int_arith_nativeint_binds : int_arith_nativeint_binds_statement.
Proof.
  intros R X name_of var_of kind_of subkind_of HG good good' x_m op dacc
    term arg arg_ty x tenv arg_m u d Hinputs Hbinds Hprover.
  pose proof HG as (HM & HU & HK & _).
  unfold U.Unary_int_arith_naked_nativeint.simplify.
  apply (unary_int_arith_binds R X name_of var_of kind_of subkind_of HG);
    [ rewrite (kind_nativeints R HK); reflexivity
    | exact Hinputs
    | exact Hbinds
    | exact Hprover ].
Qed.

(* ======================================================================== *)
(* [String_length]                                                          *)
(* ======================================================================== *)

Theorem string_length_binds : string_length_binds_statement.
Proof.
  intros R X name_of var_of kind_of subkind_of
    (HM & HU & HK & HB & HF & Htexts & Hbt & Hdefs & Henvs) good good' x_m
    dacc term arg arg_ty x tenv arg_m u d (Hacc & Harg & Hterm) Hbinds
    Hprover.
  unfold U.simplify_string_length.
  apply if_returns_bind_assoc_rev.
  eapply if_returns_bind;
    [exact (if_returns_bind _ _ _ _ Hprover (fun _ H => H)) | ].
  intros answer Hanswer. cbv beta in Hanswer. subst answer. cbv beta iota.
  exact (create_unknown_binds R X name_of var_of kind_of subkind_of HM HB HF
           Htexts Hbt Hdefs Henvs good good' dacc x tenv x_m term _ [arg_m]
           K.naked_immediate Hterm
           (f_equal kind_of_compiler (kind_naked_immediate R HU)) Hacc
           Hbinds).
Qed.

(* ======================================================================== *)
(* [Num_conv]                                                               *)
(* ======================================================================== *)

(* The steps of the shared function of [Num_conv] where the kinds differ
   and the prover knows nothing, the same for each instance. *)
Ltac int_conv_binds_steps R X name_of var_of kind_of subkind_of HG good
    good' x_m dst dst_m dacc term arg x tenv arg_m Hdst Hinputs Hbinds
    Hdiffer Hprover :=
  let HM := fresh "HM" in
  let HU := fresh "HU" in
  let HK := fresh "HK" in
  let HB := fresh "HB" in
  let HF := fresh "HF" in
  let Htexts := fresh "Htexts" in
  let Hbt := fresh "Hbt" in
  let Hdefs := fresh "Hdefs" in
  let Henvs := fresh "Henvs" in
  let Hacc := fresh "Hacc" in
  let Harg := fresh "Harg" in
  let Hterm := fresh "Hterm" in
  destruct HG as (HM & HU & HK & HB & HF & Htexts & Hbt & Hdefs & Henvs);
  destruct Hinputs as (Hacc & Harg & Hterm);
  unfold U.Make_simplify_int_conv.simplify; cbv beta;
  eapply if_returns_bind; [exact Hdiffer | ];
  intros same Hsame; cbv beta in Hsame; subst same; cbv iota;
  eapply if_returns_bind;
  [exact (if_returns_bind _ _ _ _ Hprover (fun _ H => H)) | ];
  intros answer Hanswer; cbv beta in Hanswer; subst answer; cbv beta iota;
  eapply if_returns_bind; [exact (to_kind_int_or_float R HK dst) | ];
  intros result_kind Hresult_kind;
  exact (create_unknown_binds R X name_of var_of kind_of subkind_of HM HB HF
           Htexts Hbt Hdefs Henvs good good' dacc x tenv x_m term _ [arg_m]
           result_kind Hterm
           (eq_trans Hresult_kind (kind_of_int_or_float_int dst dst_m Hdst))
           Hacc Hbinds).

Theorem int_conv_tagged_binds : int_conv_tagged_binds_statement.
Proof.
  intros R X name_of var_of kind_of subkind_of HG good good' x_m dst dst_m
    dacc term arg arg_ty x tenv arg_m Hdst u d Hinputs Hbinds Hdiffer
    Hprover.
  unfold U.Simplify_int_conv_tagged_immediate.simplify.
  int_conv_binds_steps R X name_of var_of kind_of subkind_of HG good good'
    x_m dst dst_m dacc term arg x tenv arg_m Hdst Hinputs Hbinds Hdiffer
    Hprover.
Qed.

Theorem int_conv_naked_imm_binds : int_conv_naked_imm_binds_statement.
Proof.
  intros R X name_of var_of kind_of subkind_of HG good good' x_m dst dst_m
    dacc term arg arg_ty x tenv arg_m Hdst u d Hinputs Hbinds Hdiffer
    Hprover.
  unfold U.Simplify_int_conv_naked_immediate.simplify.
  int_conv_binds_steps R X name_of var_of kind_of subkind_of HG good good'
    x_m dst dst_m dacc term arg x tenv arg_m Hdst Hinputs Hbinds Hdiffer
    Hprover.
Qed.

Theorem int_conv_int8_binds : int_conv_int8_binds_statement.
Proof.
  intros R X name_of var_of kind_of subkind_of HG good good' x_m dst dst_m
    dacc term arg arg_ty x tenv arg_m Hdst u d Hinputs Hbinds Hdiffer
    Hprover.
  unfold U.Simplify_int_conv_naked_int8.simplify.
  int_conv_binds_steps R X name_of var_of kind_of subkind_of HG good good'
    x_m dst dst_m dacc term arg x tenv arg_m Hdst Hinputs Hbinds Hdiffer
    Hprover.
Qed.

Theorem int_conv_int16_binds : int_conv_int16_binds_statement.
Proof.
  intros R X name_of var_of kind_of subkind_of HG good good' x_m dst dst_m
    dacc term arg arg_ty x tenv arg_m Hdst u d Hinputs Hbinds Hdiffer
    Hprover.
  unfold U.Simplify_int_conv_naked_int16.simplify.
  int_conv_binds_steps R X name_of var_of kind_of subkind_of HG good good'
    x_m dst dst_m dacc term arg x tenv arg_m Hdst Hinputs Hbinds Hdiffer
    Hprover.
Qed.

Theorem int_conv_int32_binds : int_conv_int32_binds_statement.
Proof.
  intros R X name_of var_of kind_of subkind_of HG good good' x_m dst dst_m
    dacc term arg arg_ty x tenv arg_m Hdst u d Hinputs Hbinds Hdiffer
    Hprover.
  unfold U.Simplify_int_conv_naked_int32.simplify.
  int_conv_binds_steps R X name_of var_of kind_of subkind_of HG good good'
    x_m dst dst_m dacc term arg x tenv arg_m Hdst Hinputs Hbinds Hdiffer
    Hprover.
Qed.

Theorem int_conv_int64_binds : int_conv_int64_binds_statement.
Proof.
  intros R X name_of var_of kind_of subkind_of HG good good' x_m dst dst_m
    dacc term arg arg_ty x tenv arg_m Hdst u d Hinputs Hbinds Hdiffer
    Hprover.
  unfold U.Simplify_int_conv_naked_int64.simplify.
  int_conv_binds_steps R X name_of var_of kind_of subkind_of HG good good'
    x_m dst dst_m dacc term arg x tenv arg_m Hdst Hinputs Hbinds Hdiffer
    Hprover.
Qed.

Theorem int_conv_nativeint_binds : int_conv_nativeint_binds_statement.
Proof.
  intros R X name_of var_of kind_of subkind_of HG good good' x_m dst dst_m
    dacc term arg arg_ty x tenv arg_m Hdst u d Hinputs Hbinds Hdiffer
    Hprover.
  unfold U.Simplify_int_conv_naked_nativeint.simplify.
  int_conv_binds_steps R X name_of var_of kind_of subkind_of HG good good'
    x_m dst dst_m dacc term arg x tenv arg_m Hdst Hinputs Hbinds Hdiffer
    Hprover.
Qed.

(* ======================================================================== *)
(* The reinterpretation of a tagged integer as a naked [int64]              *)
(* ======================================================================== *)

Theorem reinterp_tagged_int64_binds : reinterp_tagged_int64_binds_statement.
Proof.
  intros R X name_of var_of kind_of subkind_of
    (HM & HU & HK & HB & HF & Htexts & Hbt & Hdefs & Henvs) good good' x_m
    dacc term arg arg_ty x tenv arg_m u d (Hacc & Harg & Hterm) Hbinds
    Hprover.
  unfold U.Simplify_reinterpret_tagged_int63_as_unboxed_int64.simplify,
    U.Make_simplify_reinterpret_64_bit_word.simplify.
  m_with Hprover as denv Hdenv. m_with Hdenv as te Hte.
  m_any machine_width.
  eapply if_returns_bind; [exact Hte | ].
  intros answer Hanswer. cbv beta in Hanswer. subst answer. cbv beta iota.
  m_with
    (add_unknown_starts R X name_of var_of kind_of subkind_of HM HB HF
       Htexts Hbt Hdefs Henvs good good' dacc x T.any_naked_int64 tenv x_m
       (Unary u) [arg_m] Hacc (type_any_naked_int64 R HK) Hbinds)
    as dacc' (tenv' & Hacc' & Hstarts).
  exact (create_binds R X name_of var_of kind_of subkind_of HM HB HF Htexts
           Hbt Hdefs Henvs good good' x_m _ tenv tenv' d term dacc' Hterm
           Hacc' Hstarts).
Qed.

(* ======================================================================== *)
(* [Tag_immediate]                                                          *)
(* ======================================================================== *)

Theorem simplify_tag_immediate_binds : simplify_tag_immediate_binds_statement.
Proof.
  intros R X name_of var_of kind_of subkind_of
    (HM & HU & HK & HB & HF & Htexts & Hbt & Hdefs & Henvs) good good' x_m
    dacc term arg arg_ty x tenv arg_m ty_m u d (Hacc & Harg & Hty & Hterm)
    Hargty Hkind Hbinds.
  pose proof Hbinds as (_ & _ & _ & Hfits & _).
  destruct (unary_result_term R term d Hterm) as (prim & dbg & -> & Hres).
  unfold U.simplify_tag_immediate.
  m_with (type_tag_immediate R HU arg_ty ty_m Hty) as ty Hty'.
  m_with
    (add_typed_starts R X name_of var_of kind_of subkind_of HM HB HF Htexts
       Hbt Hdefs Henvs good good' dacc x ty tenv x_m d (unary_kind u) _
       (tag_immediate ty_m) Hacc Hty' eq_refl eq_refl
       (proj2 (tag_immediate_fits tenv ty_m)
          (conj Hkind
             (proj1 (proj2 (argument_typed_fits tenv arg_m ty_m Hfits
                              Hargty)))))
       (fun y Hy =>
          argument_typed_scope tenv arg_m ty_m y Hargty
            (tag_immediate_free_variables ty_m y Hy))
       (runs_typed_canonical tenv u arg_m ty_m _ Hargty
          (fun a Hta =>
             stays_correct_of_eval tenv u a _ eq_refl
               (fun statics vars v Hsat Hev =>
                  tag_immediate_typed tenv statics vars a ty_m v Hsat Hta
                    Hev)))
       (eq_trans (tag_names_tag_immediate ty_m)
          (argument_typed_tags tenv arg_m ty_m Hargty))
       Hbinds)
    as dacc' (tenv' & Hacc' & Hstarts).
  m_weaken
    (create_binds_any R X name_of var_of kind_of subkind_of HM HB HF Htexts
       Hbt Hdefs Henvs good good' x_m _ tenv tenv' d prim dbg true dacc' Hres
       Hacc' Hstarts)
    as r [Hr _].
  exact Hr.
Qed.

(* ======================================================================== *)
(* [Box_number]                                                             *)
(* ======================================================================== *)

Theorem simplify_box_number_binds : simplify_box_number_binds_statement.
Proof.
  intros R X name_of var_of kind_of subkind_of
    (HM & HU & HK & HB & HF & Htexts & Hbt & Hdefs & Henvs) good good' x_m
    kind alloc_mode dacc term arg arg_ty x tenv arg_m ty_m u d
    (Hacc & Harg & Hty & Hterm) Hargty Hkind Hbinds.
  pose proof Hbinds as (_ & _ & _ & Hfits & _).
  destruct (unary_result_term R term d Hterm) as (prim & dbg & -> & Hres).
  unfold U.simplify_box_number.
  m_assoc. m_any mode.
  destruct kind;
    [ m_with (type_box_float32 R HU arg_ty ty_m mode Hty) as ty Hbox
    | m_with (type_box_float R HU arg_ty ty_m mode Hty) as ty Hbox
    | m_with (type_box_int32 R HU arg_ty ty_m mode Hty) as ty Hbox
    | m_with (type_box_int64 R HU arg_ty ty_m mode Hty) as ty Hbox
    | m_with (type_box_nativeint R HU arg_ty ty_m mode Hty) as ty Hbox
    | m_with (type_box_vec128 R HU arg_ty ty_m mode Hty) as ty Hbox
    | m_with (type_box_vec256 R HU arg_ty ty_m mode Hty) as ty Hbox
    | m_with (type_box_vec512 R HU arg_ty ty_m mode Hty) as ty Hbox
    | m_with (type_box_mask R HU arg_ty ty_m mode Hty) as ty Hbox ].
  all:
    destruct Hbox as (mode_m & Hty');
    m_with
      (add_typed_starts R X name_of var_of kind_of subkind_of HM HB HF
         Htexts Hbt Hdefs Henvs good good' dacc x ty tenv x_m d
         (unary_kind u) _ (box_number _ ty_m mode_m) Hacc Hty'
         (ex_intro _ mode_m eq_refl) eq_refl
         (box_number_fits tenv _ ty_m mode_m Hkind
            (proj1 (proj2 (argument_typed_fits tenv arg_m ty_m Hfits
                             Hargty))))
         (fun y Hy =>
            argument_typed_scope tenv arg_m ty_m y Hargty
              (box_number_free_variables _ ty_m mode_m y Hy))
         (runs_typed_canonical tenv u arg_m ty_m _ Hargty
            (fun a Hta =>
               stays_correct_of_eval tenv u a _ eq_refl
                 (fun statics vars v Hsat Hev =>
                    proj2 (box_number_satisfied statics vars v _ ty_m mode_m)
                      (proj1 (box_number_satisfied statics vars v _ ty_m
                                Alloc_mode.Heap)
                         (box_number_typed tenv statics vars _ a ty_m v Hsat
                            Hta Hev)))))
         (eq_trans (tag_names_box_number _ ty_m mode_m)
            (argument_typed_tags tenv arg_m ty_m Hargty))
         Hbinds)
      as dacc' (tenv' & Hacc' & Hstarts);
    m_weaken
      (create_binds_any R X name_of var_of kind_of subkind_of HM HB HF Htexts
         Hbt Hdefs Henvs good good' x_m _ tenv tenv' d prim dbg true dacc'
         Hres Hacc' Hstarts)
      as r [Hr _];
    exact Hr.
Qed.

(* ======================================================================== *)
(* [Is_int]                                                                 *)
(* ======================================================================== *)

Theorem simplify_is_int_binds : simplify_is_int_binds_statement.
Proof.
  intros R X name_of var_of kind_of subkind_of
    (HM & HU & HK & HB & HF & Htexts & Hbt & Hdefs & Henvs) HA HP good good'
    x_m dacc term arg arg_ty x tenv arg_m ty_m u d
    (Hacc & Harg & Hty & Hterm) Hargty Hwf Hbinds.
  destruct (unary_result_term R term d Hterm) as (prim & dbg & -> & Hres).
  unfold U.simplify_is_int.
  m_with (typing_env_of_accumulator R HA dacc tenv Hacc) as te Hte.
  m_with
    (if_returns_both _ _ _
       (prove_is_int_proved R HP te arg_ty tenv ty_m true Hte Hty Hwf)
       (prove_is_int_proved R HP te arg_ty tenv ty_m false Hte Hty Hwf))
    as answer [Htrue Hfalse].
  destruct answer as [b | ].
  - (* Proved: the variable gets the alias type of the boolean. *)
    assert (Hprover :
      Provers.prove_is_int tenv ty_m = Some (Proof_of_property.Proved b)).
    { destruct b; [exact (Htrue eq_refl) | exact (Hfalse eq_refl)]. }
    m_assoc. m_any denv. m_any machine_width.
    m_assoc. m_with (type_this_bool R HU machine_width b) as i Hi.
    m_with Hi as ty Hty'.
    m_with
      (add_typed_starts R X name_of var_of kind_of subkind_of HM HB HF
         Htexts Hbt Hdefs Henvs good good' dacc x ty tenv x_m d
         (unary_kind u) _ (this_naked_immediate (if b then 1 else 0)) Hacc
         Hty'
         (or_intror
            (if b as b' return
                 this_naked_immediate (if b' then 1 else 0)
                 = this_naked_immediate 0
                 \/ this_naked_immediate (if b' then 1 else 0)
                    = this_naked_immediate 1
             then or_intror eq_refl else or_introl eq_refl))
         eq_refl (this_const_fits tenv _)
         (fun y Hy => False_ind _ Hy)
         (runs_typed_canonical tenv u arg_m ty_m _ Hargty
            (fun a Hta => is_int_proved_typed tenv a ty_m b Hta Hprover))
         eq_refl Hbinds)
      as dacc' (tenv' & Hacc' & Hstarts).
    m_weaken
      (create_binds_any R X name_of var_of kind_of subkind_of HM HB HF Htexts
         Hbt Hdefs Henvs good good' x_m _ tenv tenv' d prim dbg false dacc'
         Hres Hacc' Hstarts)
      as r [Hr Hflag].
    exact (conj Hr (Hflag eq_refl)).
  - (* Unknown: the variable gets the unknown type of its kind. *)
    exact (create_unknown_binds_any R X name_of var_of kind_of subkind_of HM
             HB HF Htexts Hbt Hdefs Henvs good good' dacc x tenv x_m prim dbg
             _ [arg_m] K.naked_immediate is_int_types Hres
             (f_equal kind_of_compiler (kind_naked_immediate R HU)) Hacc
             (or_introl eq_refl) Hbinds).
Qed.

(* ======================================================================== *)
(* Every answer of the prover                                               *)
(* ======================================================================== *)

Theorem unary_int_arith_cases : unary_int_arith_cases_statement.
Proof.
  intros R X name_of var_of kind_of subkind_of
    (HM & HU & HK & HB & HF & Htexts & Hbt & Hdefs & Henvs) good good' x_m
    Num_t Num_Set_t is_empty map swap_byte_endianness not_ kind prover these
    kind_m op dacc term arg arg_ty x tenv arg_m Hkind u d
    (Hacc & Harg & Hterm) Hbinds.
  pose proof (kinds_term_is_prim R term d Hterm) as Hprim.
  unfold U.Unary_int_arith.simplify.
  m_any te. m_any answer.
  destruct answer as [ints | | ].
  - (* Known: NOT COVERED, Simplify computes. *)
    unfold seq. m_assoc. m_any is_empty_answer. m_any unit_answer.
    cbv zeta. m_any possible_results. m_any ty. m_any dacc'.
    m_weaken (create_computed R HM term true dacc' Hprim) as r Hr.
    right; left; exact Hr.
  - (* Need_meet: only the kind. *)
    m_with (to_kind_int_or_float R HK kind) as result_kind Hresult_kind.
    m_weaken
      (create_unknown_binds R X name_of var_of kind_of subkind_of HM HB HF
         Htexts Hbt Hdefs Henvs good good' dacc x tenv x_m term _ [arg_m]
         result_kind Hterm
         (eq_trans Hresult_kind (kind_of_int_or_float_int kind kind_m Hkind))
         Hacc Hbinds)
      as r Hr.
    left; exact Hr.
  - (* Invalid: NOT COVERED. *)
    m_weaken (create_invalid_not_shown R HM dacc) as r Hr.
    right; right; exact Hr.
Qed.

Theorem int_arith_tagged_cases : int_arith_tagged_cases_statement.
Proof.
  intros R X name_of var_of kind_of subkind_of HG good good' x_m op dacc
    term arg arg_ty x tenv arg_m u d Hinputs Hbinds.
  pose proof HG as (HM & HU & HK & _).
  unfold U.Unary_int_arith_tagged_immediate.simplify.
  apply (unary_int_arith_cases R X name_of var_of kind_of subkind_of HG);
    [ rewrite (kind_is_tagged R HM); reflexivity
    | exact Hinputs
    | exact Hbinds ].
Qed.

Theorem int_arith_naked_imm_cases : int_arith_naked_imm_cases_statement.
Proof.
  intros R X name_of var_of kind_of subkind_of HG good good' x_m op dacc
    term arg arg_ty x tenv arg_m u d Hinputs Hbinds.
  pose proof HG as (HM & HU & HK & _).
  unfold U.Unary_int_arith_naked_immediate.simplify.
  apply (unary_int_arith_cases R X name_of var_of kind_of subkind_of HG);
    [ rewrite (kind_naked_immediates R HK); reflexivity
    | exact Hinputs
    | exact Hbinds ].
Qed.

Theorem int_arith_int8_cases : int_arith_int8_cases_statement.
Proof.
  intros R X name_of var_of kind_of subkind_of HG good good' x_m op dacc
    term arg arg_ty x tenv arg_m u d Hinputs Hbinds.
  pose proof HG as (HM & HU & HK & _).
  unfold U.Unary_int_arith_naked_int8.simplify.
  apply (unary_int_arith_cases R X name_of var_of kind_of subkind_of HG);
    [ rewrite (kind_int8s R HK); reflexivity
    | exact Hinputs
    | exact Hbinds ].
Qed.

Theorem int_arith_int16_cases : int_arith_int16_cases_statement.
Proof.
  intros R X name_of var_of kind_of subkind_of HG good good' x_m op dacc
    term arg arg_ty x tenv arg_m u d Hinputs Hbinds.
  pose proof HG as (HM & HU & HK & _).
  unfold U.Unary_int_arith_naked_int16.simplify.
  apply (unary_int_arith_cases R X name_of var_of kind_of subkind_of HG);
    [ rewrite (kind_int16s R HK); reflexivity
    | exact Hinputs
    | exact Hbinds ].
Qed.

Theorem int_arith_int32_cases : int_arith_int32_cases_statement.
Proof.
  intros R X name_of var_of kind_of subkind_of HG good good' x_m op dacc
    term arg arg_ty x tenv arg_m u d Hinputs Hbinds.
  pose proof HG as (HM & HU & HK & _).
  unfold U.Unary_int_arith_naked_int32.simplify.
  apply (unary_int_arith_cases R X name_of var_of kind_of subkind_of HG);
    [ rewrite (kind_int32s R HK); reflexivity
    | exact Hinputs
    | exact Hbinds ].
Qed.

Theorem int_arith_int64_cases : int_arith_int64_cases_statement.
Proof.
  intros R X name_of var_of kind_of subkind_of HG good good' x_m op dacc
    term arg arg_ty x tenv arg_m u d Hinputs Hbinds.
  pose proof HG as (HM & HU & HK & _).
  unfold U.Unary_int_arith_naked_int64.simplify.
  apply (unary_int_arith_cases R X name_of var_of kind_of subkind_of HG);
    [ rewrite (kind_int64s R HK); reflexivity
    | exact Hinputs
    | exact Hbinds ].
Qed.

Theorem int_arith_nativeint_cases : int_arith_nativeint_cases_statement.
Proof.
  intros R X name_of var_of kind_of subkind_of HG good good' x_m op dacc
    term arg arg_ty x tenv arg_m u d Hinputs Hbinds.
  pose proof HG as (HM & HU & HK & _).
  unfold U.Unary_int_arith_naked_nativeint.simplify.
  apply (unary_int_arith_cases R X name_of var_of kind_of subkind_of HG);
    [ rewrite (kind_nativeints R HK); reflexivity
    | exact Hinputs
    | exact Hbinds ].
Qed.

Theorem string_length_cases : string_length_cases_statement.
Proof.
  intros R X name_of var_of kind_of subkind_of
    (HM & HU & HK & HB & HF & Htexts & Hbt & Hdefs & Henvs) good good' x_m
    dacc term arg arg_ty x tenv arg_m u d (Hacc & Harg & Hterm) Hbinds.
  pose proof (kinds_term_is_prim R term d Hterm) as Hprim.
  unfold U.simplify_string_length.
  m_any te. m_any answer.
  destruct answer as [str_infos | | ].
  - (* Known: NOT COVERED, Simplify computes the lengths, or knows no
       string. *)
    m_any is_empty. destruct is_empty.
    + m_weaken (create_invalid_not_shown R HM dacc) as r Hr.
      right; right; exact Hr.
    + repeat (first [m_assoc | m_any ?]).
      eapply if_returns_weaken;
      [exact (create_computed R HM term _ _ Hprim) | intros r Hr].
      right; left; exact Hr.
  - (* Need_meet: only the kind. *)
    m_weaken
      (create_unknown_binds R X name_of var_of kind_of subkind_of HM HB HF
         Htexts Hbt Hdefs Henvs good good' dacc x tenv x_m term _ [arg_m]
         K.naked_immediate Hterm
         (f_equal kind_of_compiler (kind_naked_immediate R HU)) Hacc Hbinds)
      as r Hr.
    left; exact Hr.
  - (* Invalid: NOT COVERED. *)
    m_weaken (create_invalid_not_shown R HM dacc) as r Hr.
    right; right; exact Hr.
Qed.

(* The steps of the shared function [Make_simplify_int_conv.simplify]
   with every answer, the same for each instance. *)
Ltac int_conv_cases_steps R X name_of var_of kind_of subkind_of HG good
    good' x_m dst dst_m dacc term arg x tenv arg_m Hdst d Hinputs Hbinds :=
  let HM := fresh "HM" in
  let HU := fresh "HU" in
  let HK := fresh "HK" in
  let HB := fresh "HB" in
  let HF := fresh "HF" in
  let Htexts := fresh "Htexts" in
  let Hbt := fresh "Hbt" in
  let Hdefs := fresh "Hdefs" in
  let Henvs := fresh "Henvs" in
  let Hacc := fresh "Hacc" in
  let Harg := fresh "Harg" in
  let Hterm := fresh "Hterm" in
  let Hprim := fresh "Hprim" in
  destruct HG as (HM & HU & HK & HB & HF & Htexts & Hbt & Hdefs & Henvs);
  destruct Hinputs as (Hacc & Harg & Hterm);
  pose proof (kinds_term_is_prim R term d Hterm) as Hprim;
  unfold U.Make_simplify_int_conv.simplify; cbv beta;
  apply if_returns_bind_any; intros [ | ];
  [ (* The same kind: NOT COVERED, the term becomes the argument. *)
    apply if_returns_bind_any; intros dacc';
    eapply if_returns_bind; [exact (make_simple R HM arg) | intros t ->];
    eapply if_returns_weaken;
    [ exact
        (make_result R HM (SimplifyPort.decl.Flambda.Simple arg) false dacc')
    | ];
    intros r Hr;
    right; left;
    destruct r as [simplified | f]; [ | contradiction];
    destruct Hr as [_ Hnamed]; unfold argument_not_shown;
    destruct (SPR.simplified_named simplified) as [sn | ];
    [exact Hnamed | contradiction]
  | m_assoc; apply if_returns_bind_any; intros te;
    apply if_returns_bind_any; intros [is_ | | ];
    [ (* Known: NOT COVERED, Simplify computes. *)
      unfold seq; m_assoc; apply if_returns_bind_any; intros cardinal;
      apply if_returns_bind_any; intros unit_answer;
      m_assoc; apply if_returns_bind_any; intros denv;
      apply if_returns_bind_any; intros machine_width;
      destruct dst; try discriminate Hdst;
      unfold U.Make_simplify_int_conv.simplify_For_kind_result;
      repeat (first [m_assoc | m_any ?]);
      refine
        (if_returns_weaken _ _ _ (create_computed R HM term _ _ Hprim) _);
      intros r Hr;
      right; right; left; exact Hr
    | (* Need_meet: only the kind. *)
      eapply if_returns_bind;
      [exact (to_kind_int_or_float R HK dst) | ];
      intros result_kind Hresult_kind;
      eapply if_returns_weaken;
      [ exact
          (create_unknown_binds R X name_of var_of kind_of subkind_of HM HB
             HF Htexts Hbt Hdefs Henvs good good' dacc x tenv x_m term _
             [arg_m] result_kind Hterm
             (eq_trans Hresult_kind
                (kind_of_int_or_float_int dst dst_m Hdst))
             Hacc Hbinds)
      | ];
      intros r Hr;
      left; exact Hr
    | (* Invalid: NOT COVERED. *)
      eapply if_returns_weaken;
      [exact (create_invalid_not_shown R HM dacc) | ];
      intros r Hr;
      right; right; right; exact Hr ] ].

Theorem int_conv_tagged_cases : int_conv_tagged_cases_statement.
Proof.
  intros R X name_of var_of kind_of subkind_of HG good good' x_m dst dst_m
    dacc term arg arg_ty x tenv arg_m Hdst u d Hinputs Hbinds.
  unfold U.Simplify_int_conv_tagged_immediate.simplify.
  int_conv_cases_steps R X name_of var_of kind_of subkind_of HG good good'
    x_m dst dst_m dacc term arg x tenv arg_m Hdst d Hinputs Hbinds.
Qed.

Theorem int_conv_naked_imm_cases : int_conv_naked_imm_cases_statement.
Proof.
  intros R X name_of var_of kind_of subkind_of HG good good' x_m dst dst_m
    dacc term arg arg_ty x tenv arg_m Hdst u d Hinputs Hbinds.
  unfold U.Simplify_int_conv_naked_immediate.simplify.
  int_conv_cases_steps R X name_of var_of kind_of subkind_of HG good good'
    x_m dst dst_m dacc term arg x tenv arg_m Hdst d Hinputs Hbinds.
Qed.

Theorem int_conv_int8_cases : int_conv_int8_cases_statement.
Proof.
  intros R X name_of var_of kind_of subkind_of HG good good' x_m dst dst_m
    dacc term arg arg_ty x tenv arg_m Hdst u d Hinputs Hbinds.
  unfold U.Simplify_int_conv_naked_int8.simplify.
  int_conv_cases_steps R X name_of var_of kind_of subkind_of HG good good'
    x_m dst dst_m dacc term arg x tenv arg_m Hdst d Hinputs Hbinds.
Qed.

Theorem int_conv_int16_cases : int_conv_int16_cases_statement.
Proof.
  intros R X name_of var_of kind_of subkind_of HG good good' x_m dst dst_m
    dacc term arg arg_ty x tenv arg_m Hdst u d Hinputs Hbinds.
  unfold U.Simplify_int_conv_naked_int16.simplify.
  int_conv_cases_steps R X name_of var_of kind_of subkind_of HG good good'
    x_m dst dst_m dacc term arg x tenv arg_m Hdst d Hinputs Hbinds.
Qed.

Theorem int_conv_int32_cases : int_conv_int32_cases_statement.
Proof.
  intros R X name_of var_of kind_of subkind_of HG good good' x_m dst dst_m
    dacc term arg arg_ty x tenv arg_m Hdst u d Hinputs Hbinds.
  unfold U.Simplify_int_conv_naked_int32.simplify.
  int_conv_cases_steps R X name_of var_of kind_of subkind_of HG good good'
    x_m dst dst_m dacc term arg x tenv arg_m Hdst d Hinputs Hbinds.
Qed.

Theorem int_conv_int64_cases : int_conv_int64_cases_statement.
Proof.
  intros R X name_of var_of kind_of subkind_of HG good good' x_m dst dst_m
    dacc term arg arg_ty x tenv arg_m Hdst u d Hinputs Hbinds.
  unfold U.Simplify_int_conv_naked_int64.simplify.
  int_conv_cases_steps R X name_of var_of kind_of subkind_of HG good good'
    x_m dst dst_m dacc term arg x tenv arg_m Hdst d Hinputs Hbinds.
Qed.

Theorem int_conv_nativeint_cases : int_conv_nativeint_cases_statement.
Proof.
  intros R X name_of var_of kind_of subkind_of HG good good' x_m dst dst_m
    dacc term arg arg_ty x tenv arg_m Hdst u d Hinputs Hbinds.
  unfold U.Simplify_int_conv_naked_nativeint.simplify.
  int_conv_cases_steps R X name_of var_of kind_of subkind_of HG good good'
    x_m dst dst_m dacc term arg x tenv arg_m Hdst d Hinputs Hbinds.
Qed.

Theorem reinterp_tagged_int64_cases : reinterp_tagged_int64_cases_statement.
Proof.
  intros R X name_of var_of kind_of subkind_of
    (HM & HU & HK & HB & HF & Htexts & Hbt & Hdefs & Henvs) good good' x_m
    dacc term arg arg_ty x tenv arg_m u d (Hacc & Harg & Hterm) Hbinds.
  pose proof (kinds_term_is_prim R term d Hterm) as Hprim.
  unfold U.Simplify_reinterpret_tagged_int63_as_unboxed_int64.simplify,
    U.Make_simplify_reinterpret_64_bit_word.simplify.
  m_any denv. m_any te. m_any machine_width. m_any answer.
  destruct answer as [src | | ].
  - (* Known: NOT COVERED, Simplify computes. *)
    repeat (first [m_assoc | m_any ?]).
    eapply if_returns_weaken;
      [exact (create_computed R HM term _ _ Hprim) | intros r Hr].
    right; left; exact Hr.
  - (* Need_meet: the type of any naked [int64]. *)
    m_with
      (add_unknown_starts R X name_of var_of kind_of subkind_of HM HB HF
         Htexts Hbt Hdefs Henvs good good' dacc x T.any_naked_int64 tenv x_m
         (Unary u) [arg_m] Hacc (type_any_naked_int64 R HK) Hbinds)
      as dacc' (tenv' & Hacc' & Hstarts).
    m_weaken
      (create_binds R X name_of var_of kind_of subkind_of HM HB HF Htexts
         Hbt Hdefs Henvs good good' x_m _ tenv tenv' d term dacc' Hterm
         Hacc' Hstarts)
      as r Hr.
    left; exact Hr.
  - (* Invalid: NOT COVERED. *)
    m_weaken (create_invalid_not_shown R HM dacc) as r Hr.
    right; right; exact Hr.
Qed.

Theorem simplify_is_int_cases : simplify_is_int_cases_statement.
Proof.
  intros R X name_of var_of kind_of subkind_of HG HA HP good good' x_m
    variant_only dacc term arg arg_ty x tenv arg_m ty_m u d Hinputs Hargty
    Hwf Hbinds.
  pose proof HG as (HM & _).
  destruct variant_only.
  - (* The relation: NOT COVERED, the term is kept. *)
    destruct Hinputs as (_ & _ & _ & Hterm).
    unfold U.simplify_is_int,
      U.simplify_relational_primitive.
    m_any dacc'.
    m_weaken (create_kept R HM term d true dacc' Hterm) as r Hr.
    right. split; [reflexivity | exact Hr].
  - eapply if_returns_weaken;
      [ exact (simplify_is_int_binds R X name_of var_of kind_of subkind_of HG
                 HA HP good good' x_m dacc term arg arg_ty x tenv arg_m ty_m
                 Hinputs Hargty Hwf Hbinds)
      | intros r Hr; left; exact Hr ].
Qed.

(* ======================================================================== *)
(* [Get_tag]                                                                *)
(* ======================================================================== *)

Theorem simplify_get_tag_cases : simplify_get_tag_cases_statement.
Proof.
  intros R HM HA HP good good' x_m dacc term arg arg_ty x tenv arg_m ty_m u
    d (Hacc & Harg & Hty & Hterm) Hargty Hwf.
  unfold U.simplify_get_tag.
  m_with (typing_env_of_accumulator R HA dacc tenv Hacc) as te Hte.
  m_with (prove_is_int_proved R HP te arg_ty tenv ty_m true Hte Hty Hwf)
    as answer Htrue.
  destruct answer as [[ | ] | ].
  - (* Proved an immediate: Invalid, and [d] has no value. *)
    m_weaken (make_invalid R HM dacc) as r Hr. left.
    destruct r as [simplified | f]; [ | contradiction].
    cbn [is_invalid_result] in Hr. unfold result_binds, does_not_reify.
    rewrite Hr. split; [ | exact I].
    exact (get_tag_of_immediate_runs tenv arg_m ty_m Hargty (Htrue eq_refl)).
  - (* The relation: NOT COVERED, the term is kept. *)
    unfold U.simplify_relational_primitive.
    m_any dacc'.
    m_weaken (create_kept R HM term d true dacc' Hterm) as r Hr.
    right. exact Hr.
  - unfold U.simplify_relational_primitive.
    m_any dacc'.
    m_weaken (create_kept R HM term d true dacc' Hterm) as r Hr.
    right. exact Hr.
Qed.
