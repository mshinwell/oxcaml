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


(* The proof of the statement of SimplifyBindsFullySpec.v, and the
   lemmas that the proofs of the stronger theorems share. Nothing here
   needs review but that the theorem has the statement of its name.
   Nothing is assumed in this file: the readings, the groups of
   contracts and the premises of each lemma are its premises. This
   file follows no file of the compiler, and writes out no function of
   the Rocq text of Simplify.

   The theorem unfolds the two forms and weakens what is asked of the
   getter of the bindings if it returns.

   THE LEMMAS.
   - [add_variable_binds_fully]: under the premises of the theorem
     of the binding (SimplifyBindingTermsSpec.v), and where [kept] is
     kept by [DA.add_variable], what [DA.add_variable] returns reads
     as an environment of which the form holds ([after_binding], the
     form with the environment given). It is that theorem, without
     what it says of the record of the uses and of the variable.
   - [created_fully]: a result that [SPR.create] makes of a term that
     reads by [binary_result_reads], with an accumulator that has
     [binding_after], has [result_binds_fully] and does not ask for
     reification. The free names are the claim of [result_names];
     what [binary_result_reads] reads, [result_term_reads] reads (the
     lemma [binary_result_reads_wider]).
   - [invalid_fully]: an Invalid result of a term that never runs.
   - [binding_after_before], [result_binds_fully_before]: where
     [kept] is transitive, the form of an accumulator is the form of
     an accumulator that it keeps. *)

From Stdlib Require Import ZArith Bool List.
From SimplifyPort Require Import Port_monad Kit_laws.
From SimplifyPort.decl Require Bound_var Downwards_acc Flambda
  Flambda2_types Flambda_kind Name Or_invalid Simplified_named
  Simplify_primitive_result Variable_.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaMapSpec FlambdaValueSpec FlambdaHeapSpec FlambdaSemanticsSpec
  FlambdaClosuresSpec FlambdaSubkindSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaBindingTime FlambdaTypingEnv
  FlambdaTypingEnvSpec FlambdaTypingEnvInvariantSpec FlambdaMeetSpec
  FlambdaMeetKeepsSpec.
From SimplifyPortAgainstModel Require Import FlambdaPortIntArithInvalidSpec
  FlambdaPortIntArithInvalidProofs FlambdaPortIntArithInvalidTermProofs
  SimplifyTactics FlambdaModelExitsProofs SimplifyNamedBindsAsProofs
  SimplifyBindingFullySpec SimplifyBindingTermsProofs SimplifyBindsFullySpec.
Import ListNotations.

(* ======================================================================== *)
(* 1. The statement                                                         *)
(* ======================================================================== *)

Theorem named_binds_fully_gives_as : named_binds_fully_gives_as_statement.
Proof.
  intros rd U kept R good good' x_m kind tenv d pattern original dacc answer.
  unfold named_binds_fully, named_binds_as.
  destruct answer as [[outcome removed] | rewrite]; [ | exact (fun H => H)].
  destruct outcome as [named_result | ]; [ | exact (fun H => H)].
  intros [Hplace _]. apply (if_returns_weaken _ _ _ Hplace).
  intros bindings (sn & d' & Hbindings & Hrd & Has & _).
  exists sn, d'. exact (conj Hbindings (conj Hrd Has)).
Qed.

(* ======================================================================== *)
(* 2. The binding                                                           *)
(* ======================================================================== *)

(* WHAT [binding_after] SAYS, WITH THE ENVIRONMENT GIVEN: the form in
   which the proofs carry it, beside the reading of the accumulator. *)
Definition after_binding (kept : DA.t -> DA.t -> Prop)
    (good good' : Typing_env.t -> static_env -> env -> Prop)
    (tenv : Typing_env.t) (x_m : variable) (kind : flambda_kind) (d : named)
    (dacc : DA.t) (tenv' : Typing_env.t) (dacc' : DA.t) : Prop :=
  kept dacc dacc'
  /\ typing_env_kept tenv tenv'
  /\ terms_kept tenv tenv'
  /\ let_starts_all good good' tenv x_m kind d tenv'.

Lemma after_binding_gives (kept : DA.t -> DA.t -> Prop) (R : readings)
    (good good' : Typing_env.t -> static_env -> env -> Prop)
    (tenv : Typing_env.t) (x_m : variable) (kind : flambda_kind) (d : named)
    (dacc : DA.t) (tenv' : Typing_env.t) (dacc' : DA.t) :
  accumulator_reads R dacc' tenv' ->
  after_binding kept good good' tenv x_m kind d dacc tenv' dacc' ->
  binding_after kept R good good' tenv x_m kind d dacc dacc'.
Proof.
  intros Hreads (Hk & Hrest).
  split; [exact Hk | ]. exists tenv'. exact (conj Hreads Hrest).
Qed.

(* Under the premises of the theorem of the binding, and where [kept]
   is kept by [DA.add_variable]: the accumulator that [DA.add_variable]
   returns reads as an environment of which [after_binding] holds. THE
   PREMISES ARE IN THE ORDER OF [add_variable_starts], so that a proof
   that used that theorem uses this lemma in its place. *)
Lemma add_variable_binds_fully (R : readings) (X : expr_readings)
    (name_of : SimplifyPort.decl.Name.t -> option name)
    (var_of : SimplifyPort.decl.Variable_.t -> variable)
    (kind_of : K.t -> flambda_kind)
    (subkind_of :
       K.With_subkind.t -> option (flambda_kind * param_subkind))
    (HT : texts X) (HB : binding_texts X)
    (HD : definitions R name_of var_of kind_of)
    (HE : environments R name_of subkind_of)
    (kept : DA.t -> DA.t -> Prop) (Hkadd : kept_by_add_variable kept)
    (good good' : Typing_env.t -> static_env -> env -> Prop)
    (dacc : SimplifyPort.decl.Downwards_acc.t)
    (x : SimplifyPort.decl.Bound_var.t) (ty : T.t) (tenv : Typing_env.t)
    (x_m : variable) (ty_m : flambda_type) (d : named) :
  accumulator_reads R dacc tenv ->
  bound_variable_reads var_of x x_m ->
  type_reads R ty ty_m ->
  typing_env_well_formed tenv = true ->
  Typing_env.mem None tenv (Name_var x_m) = false ->
  typing_env_fits tenv ->
  type_fits tenv ty_m ->
  (forall y : variable,
     In y (free_variables ty_m) -> in_scope_in_terms tenv y) ->
  runs_typed tenv d ty_m ->
  binding_keeps R X dacc x ty ->
  good_valid good ->
  type_tags_hold good tenv x_m d ty_m ->
  good_kept_by_binding good good' tenv x_m (FlambdaTypeGrammar.kind ty_m) d ->
  if_returns (SimplifyPort.decl.Downwards_acc.add_variable dacc x ty)
    (fun dacc' =>
       exists tenv' : Typing_env.t,
         accumulator_reads R dacc' tenv'
         /\ after_binding kept good good' tenv x_m
              (FlambdaTypeGrammar.kind ty_m) d dacc tenv' dacc').
Proof.
  intros Hacc Hx Hty Hwf Hfresh Hfits Htyfits Hfv Hruns Hkeeps Hgv Htags Hgk.
  apply
    (if_returns_weaken _ _ _
       (if_returns_both _ _ _
          (add_variable_keeps_terms R X name_of var_of kind_of subkind_of HT
             HB HD HE good good' dacc x ty tenv x_m ty_m d Hacc Hx Hty Hwf
             Hfresh Hfits Htyfits Hfv Hruns Hkeeps Hgv Htags Hgk)
          (Hkadd dacc x ty))).
  intros dacc' [(_ & tenv' & Hreads & Hkept & Hterms & _ & Hstarts) Hk].
  exists tenv'.
  exact (conj Hreads (conj Hk (conj Hkept (conj Hterms Hstarts)))).
Qed.

(* [binding_after] of an accumulator [dacc1] is [binding_after] of an
   accumulator [dacc] that [dacc1] keeps, where [kept] is transitive. *)
Lemma binding_after_before (kept : DA.t -> DA.t -> Prop) (R : readings)
    (good good' : Typing_env.t -> static_env -> env -> Prop)
    (tenv : Typing_env.t) (x_m : variable) (kind : flambda_kind) (d : named)
    (dacc dacc1 dacc2 : DA.t) :
  (forall d1 d2 d3 : DA.t, kept d1 d2 -> kept d2 d3 -> kept d1 d3) ->
  kept dacc dacc1 ->
  binding_after kept R good good' tenv x_m kind d dacc1 dacc2 ->
  binding_after kept R good good' tenv x_m kind d dacc dacc2.
Proof.
  intros Htrans Hk (Hk' & Hrest).
  exact (conj (Htrans dacc dacc1 dacc2 Hk Hk') Hrest).
Qed.

(* The same of a result. *)
Lemma result_binds_fully_before
    (rd : SimplifyPort.decl.Simplified_named.simplified_named -> named ->
          Prop)
    (U : up_readings) (kept : DA.t -> DA.t -> Prop)
    (good good' : Typing_env.t -> static_env -> env -> Prop) (R : readings)
    (x_m : variable) (kind : flambda_kind) (tenv : Typing_env.t) (d : named)
    (dacc dacc1 : DA.t) (r : SPR.t) :
  (forall d1 d2 d3 : DA.t, kept d1 d2 -> kept d2 d3 -> kept d1 d3) ->
  kept dacc dacc1 ->
  result_binds_fully rd U kept good good' R x_m kind tenv d dacc1 r ->
  result_binds_fully rd U kept good good' R x_m kind tenv d dacc r.
Proof.
  intros Htrans Hk. unfold result_binds_fully.
  destruct r as [simplified | f]; [ | exact (fun H => H)].
  destruct (SPR.simplified_named simplified) as [sn | ];
    [ | exact (fun H => H)].
  intros [Hterm Hafter]. split; [exact Hterm | ].
  exact
    (binding_after_before kept R good good' tenv x_m kind d dacc dacc1
       (SPR.dacc simplified) Htrans Hk Hafter).
Qed.

(* ======================================================================== *)
(* 3. The results                                                           *)
(* ======================================================================== *)

(* What [binary_result_reads] reads, [result_term_reads] reads. *)
Lemma binary_result_reads_wider (R : readings)
    (sn : SimplifyPort.decl.Simplified_named.simplified_named)
    (d' : named) :
  binary_result_reads R sn d' -> result_term_reads R sn d'.
Proof.
  destruct sn as [s | prim dbg | closures mode | info];
    cbn [binary_result_reads result_term_reads];
    try exact (fun H => H).
  intros [H | H]; [left; exact H | right; left; exact H].
Qed.

Section Results.

  Context (R : readings) (U : up_readings) (HM : makers R)
    (HF : result_flags) (HNm : result_names R U).
  Context (kept : DA.t -> DA.t -> Prop)
    (good good' : Typing_env.t -> static_env -> env -> Prop)
    (x_m : variable) (kind : flambda_kind) (tenv : Typing_env.t) (d : named)
    (dacc : DA.t).

  Local Abbreviation binds :=
    (fun r : SPR.t =>
       result_binds_fully (result_term_reads R) U kept good good' R x_m kind
         tenv d dacc r
       /\ does_not_reify r).

  (* A result made of a term that reads as [d'] by
     [binary_result_reads], which does as [d] does, with an
     accumulator that has [binding_after]. *)
  Lemma created_fully (term : Named.t) (d' : named) (dacc' : DA.t) :
    (forall sn : SimplifyPort.decl.Simplified_named.simplified_named,
       is_the_term term sn -> binary_result_reads R sn d') ->
    named_as good tenv kind d d' ->
    binding_after kept R good good' tenv x_m kind d dacc dacc' ->
    if_returns (SPR.create term false dacc') binds.
  Proof.
    intros Hreads Has Hafter.
    m_weaken
      (if_returns_both _ _ _
         (if_returns_both _ _ _ (make_result R HM term false dacc')
            (flag_of_create HF term false dacc'))
         (names_of_create R U HNm term false dacc'))
      as r [[Hr Hflag] Hnames].
    destruct r as [simplified | f]; [ | contradiction].
    destruct Hr as [Hdacc Hnamed].
    destruct (SPR.simplified_named simplified) as [sn | ] eqn:Hsn;
      [ | contradiction].
    pose proof (Hreads _ Hnamed) as Hrd.
    split.
    - unfold result_binds_fully. rewrite Hsn. cbv beta iota.
      split; [ | rewrite Hdacc; exact Hafter].
      exists d'.
      exact
        (conj (binary_result_reads_wider R _ d' Hrd)
           (conj Has (Hnames d' Hrd))).
    - unfold does_not_reify. rewrite Hsn. exact Hflag.
  Qed.

  (* An Invalid result, of a term that never runs. *)
  Lemma invalid_fully (r : SPR.t) :
    is_invalid_result r -> never_runs tenv d -> binds r.
  Proof.
    intros Hr Hnever.
    destruct r as [simplified | f]; [ | contradiction].
    cbn [is_invalid_result] in Hr.
    split.
    - unfold result_binds_fully. rewrite Hr.
      exact (never_runs_no_value good tenv kind d Hnever).
    - unfold does_not_reify. rewrite Hr. exact I.
  Qed.

End Results.
