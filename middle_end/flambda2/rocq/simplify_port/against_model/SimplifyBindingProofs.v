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


(* The proof of the statement of SimplifyBindingSpec.v. Nothing here
   needs review but that the theorem has the statement of its name.
   Nothing is assumed in this file: the readings, the groups of
   contracts and the premises of the statement are premises of the
   theorem, as the statement has them. This file follows no file of the
   compiler: it steps through the Rocq text of Simplify by the names of
   that text, and writes out no function of it.

   The way: [DA.add_variable] and [DE.add_variable] run as their texts;
   the text defines the variable, and the claims of the definition give
   an environment and a valuation with the variable bound; it adds the
   equation, and the claims of the equation give the environment that
   the accumulator returned reads as and a valuation that keeps that
   one; the model's rule [let_starts_extended] makes the start. *)

From Stdlib Require Import ZArith Bool List.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.env.Downwards_acc SimplifyPort.env.Downwards_env.
From SimplifyPort.decl Require Bound_name Bound_var Downwards_acc
  Downwards_env Flambda2_types Flambda_kind Int_ids Name.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaMapSpec FlambdaValueSpec FlambdaHeapSpec FlambdaSemanticsSpec
  FlambdaClosuresSpec FlambdaSubkindSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaBindingTime FlambdaTypingEnv
  FlambdaTypingEnvSpec FlambdaTypingEnvInvariantSpec FlambdaMeetSpec
  FlambdaMeetKeepsSpec.
From SimplifyPortAgainstModel Require Import FlambdaPortIntArithInvalidSpec
  FlambdaPortIntArithInvalidProofs SimplifyTactics SimplifyApplyContProofs
  FlambdaModelExitsProofs FlambdaModelPrimitiveRunsProofs
  SimplifyDefineVariableLemmas SimplifyBindingSpec.
Import ListNotations.

Module DAt := SimplifyPort.env.Downwards_acc.
Module DEt := SimplifyPort.env.Downwards_env.

(* A declared function that runs as a text: what the text returns says
   what the function returns. *)
Lemma via_text {A C : Type} (m : M A) (read : A -> C) (text : M C)
    (Q : A -> Prop) (Q' : C -> Prop) :
  runs_as_text m read text ->
  if_returns text Q' ->
  (forall a : A, Q' (read a) -> Q a) ->
  if_returns m Q.
Proof.
  intros Htext Hreturns Hgives.
  eapply if_returns_weaken;
    [exact (rat_if_returns m read text Q' Htext Hreturns) | exact Hgives].
Qed.

(* An accumulator whose typing environment, as its text has it, reads
   as [tenv], reads as [tenv]. *)
Lemma text_env_accumulator (R : readings) (X : expr_readings) :
  texts X ->
  forall (dacc : SimplifyPort.decl.Downwards_acc.t) (tenv : Typing_env.t),
    env_reads R (accumulator_typing_env X dacc) tenv ->
    accumulator_reads R dacc tenv.
Proof.
  intros HT dacc tenv Henv. unfold accumulator_reads.
  eapply if_returns_weaken; [exact (rat_ret _ _ _ (text_da_denv X HT dacc)) | ].
  intros denv Hdenv. cbv beta in Hdenv. subst denv.
  eapply if_returns_weaken;
    [exact (rat_ret _ _ _ (text_de_typing_env X HT _)) | ].
  intros te Hte. cbv beta in Hte. subst te. exact Henv.
Qed.

(* THE DEFINITION: what the claims say of the environment that it
   answers, together, with what else is known of it ([rest]). *)
Lemma definition_step (R : readings)
    (name_of : SimplifyPort.decl.Name.t -> option name)
    (var_of : SimplifyPort.decl.Variable_.t -> variable)
    (kind_of : K.t -> flambda_kind)
    (HD : definitions R name_of var_of kind_of) (te : T.Typing_env.t)
    (x : SimplifyPort.decl.Bound_var.t) (k : K.t) (tenv : Typing_env.t)
    (x_m : variable) (rest : T.Typing_env.t -> Prop) :
  definition_asked R var_of te x tenv x_m ->
  typing_env_fits tenv ->
  if_returns (SimplifyPort.decl.Bound_name.create_var x)
    (fun the_name =>
       if_returns (T.Typing_env.add_definition te the_name k) rest) ->
  if_returns (SimplifyPort.decl.Bound_name.create_var x)
    (fun the_name =>
       if_returns (T.Typing_env.add_definition te the_name k)
         (fun te' =>
            rest te'
            /\ exists tenv' : Typing_env.t,
                 env_reads R te' tenv'
                 /\ typing_env_kept tenv tenv'
                 /\ (forall (statics : static_env) (valuation : env)
                       (v : value),
                       typing_env_satisfied_strictly statics valuation tenv ->
                       kind_of_value v = kind_of k ->
                       typing_env_satisfied_strictly statics
                         ((x_m, v) :: valuation) tenv'
                       /\ (tags_of_blocks valuation tenv ->
                           tags_of_blocks ((x_m, v) :: valuation) tenv'))
                 /\ (forall s : simple,
                       Typing_env.mem_simple (Some Name_mode.normal) tenv' s
                       = Typing_env.mem_simple (Some Name_mode.normal)
                           (variable_defined tenv x_m (kind_of k)) s)
                 /\ (forall n : name,
                       Typing_env.mem None tenv' n
                       = Typing_env.mem None
                           (variable_defined tenv x_m (kind_of k)) n))).
Proof.
  intros Hasked Hfits Hrest.
  pose proof (definition_answer_reads R name_of var_of kind_of HD te x k tenv
                x_m Hasked) as H1.
  pose proof (definition_ok R name_of var_of kind_of HD te x k tenv x_m Hasked)
    as H2.
  pose proof (definition_terms R name_of var_of kind_of HD te x k tenv x_m
                Hasked) as H3.
  pose proof (definition_names R name_of var_of kind_of HD te x k tenv x_m
                Hasked) as H4.
  pose proof (definition_kept R name_of var_of kind_of HD te x k tenv x_m
                Hasked) as H5.
  eapply if_returns_weaken;
    [exact
       (if_returns_conj _ _ _ H1
          (if_returns_conj _ _ _ H2
             (if_returns_conj _ _ _ H3
                (if_returns_conj _ _ _ H4
                   (if_returns_conj _ _ _ H5 Hrest))))) | ].
  intros the_name (K1 & K2 & K3 & K4 & K5 & K6). cbv beta in *.
  eapply if_returns_weaken;
    [exact
       (if_returns_conj _ _ _ K1
          (if_returns_conj _ _ _ K2
             (if_returns_conj _ _ _ K3
                (if_returns_conj _ _ _ K4
                   (if_returns_conj _ _ _ K5 K6))))) | ].
  intros te' ((tenv' & Hreads) & L2 & L3 & L4 & L5 & L6). cbv beta in *.
  split; [exact L6 | ]. exists tenv'.
  exact
    (conj Hreads
       (conj (L5 tenv' Hreads Hfits)
          (conj (L2 tenv' Hreads) (conj (L3 tenv' Hreads) (L4 tenv' Hreads))))).
Qed.

(* THE EQUATION: what the shared claims and the premise about the run
   say of the environment that it answers, together. *)
Lemma equation_step (R : readings)
    (name_of : SimplifyPort.decl.Name.t -> option name)
    (subkind_of :
       K.With_subkind.t -> option (flambda_kind * param_subkind))
    (HE : environments R name_of subkind_of) (te : T.Typing_env.t)
    (nm : SimplifyPort.decl.Name.t) (ty : T.t) (tenv : Typing_env.t)
    (n : name) (t : flambda_type) :
  equation_asked R name_of te nm ty tenv n t ->
  equation_keeps R te nm ty ->
  if_returns (T.Typing_env.add_equation te nm ty)
    (fun te' =>
       exists tenv' : Typing_env.t,
         env_reads R te' tenv'
         /\ typing_env_kept tenv tenv'
         /\ (forall (statics : static_env) (valuation : env) (v : value),
               statics_valid statics ->
               typing_env_satisfied_strictly statics valuation tenv ->
               tags_of_blocks valuation tenv ->
               type_tags_of_blocks valuation t ->
               value_of_name valuation n = Some v ->
               type_satisfied statics valuation v t ->
               exists valuation' : env,
                 extended_from tenv valuation valuation'
                 /\ typing_env_satisfied_strictly statics valuation' tenv'
                 /\ tags_of_blocks valuation' tenv')
         /\ forall s : simple,
              Typing_env.mem_simple (Some Name_mode.normal) tenv' s
              = Typing_env.mem_simple (Some Name_mode.normal) tenv s).
Proof.
  intros Hasked Hkeeps.
  pose proof (equation_answer_reads R name_of subkind_of HE te nm ty tenv n t
                Hasked) as H1.
  pose proof (equation_ok R name_of subkind_of HE te nm ty tenv n t Hasked)
    as H2.
  pose proof (equation_terms R name_of subkind_of HE te nm ty tenv n t Hasked)
    as H3.
  destruct Hasked as (Henv & _).
  eapply if_returns_weaken;
    [exact
       (if_returns_conj _ _ _ H1
          (if_returns_conj _ _ _ H2 (if_returns_conj _ _ _ H3 Hkeeps))) | ].
  intros te' ((tenv' & Hreads) & L2 & L3 & L4). cbv beta in *.
  exists tenv'.
  exact
    (conj Hreads
       (conj (L4 tenv tenv' Henv Hreads)
          (conj (L2 tenv' Hreads) (L3 tenv' Hreads)))).
Qed.

Theorem add_variable_starts : add_variable_starts_statement.
Proof.
  intros R X name_of var_of kind_of subkind_of HT HBT HD HE good good' dacc x
    ty tenv x_m ty_m d Hacc Hx Hty Hwf Hfresh Hfits Htyfits Hfv Hruns Hkeeps
    Hgv Htags Hgk.
  apply if_returns_from_state. intros s0.
  pose proof (accumulator_text_env R X HT dacc tenv s0 Hacc) as Henv.
  fold (accumulator_typing_env X dacc) in Henv.
  (* The two functions run as their texts. *)
  apply
    (via_text _ _ _ _
       (fun t' : DAt.t =>
          exists tenv' : Typing_env.t,
            env_reads R (denv_typing_env X (DAt.denv t')) tenv'
            /\ let_starts good good' tenv x_m (FlambdaTypeGrammar.kind ty_m) d
                 tenv')
       (text_da_add_variable X HBT dacc x ty));
    [ | intros dacc' (tenv' & Hreads & Hstarts); exists tenv';
        exact (conj (text_env_accumulator R X HT dacc' tenv' Hreads) Hstarts)].
  unfold DAt.add_variable.
  eapply if_returns_bind;
    [ | intros denv' Hdenv'; unfold DAt.with_denv; apply if_returns_ret;
        exact Hdenv'].
  apply
    (via_text _ _ _ _
       (fun t' : DEt.t =>
          exists tenv' : Typing_env.t,
            env_reads R (DEt.typing_env t') tenv'
            /\ let_starts good good' tenv x_m (FlambdaTypeGrammar.kind ty_m) d
                 tenv')
       (text_de_add_variable X HBT (DAt.denv (da_text X dacc)) x ty));
    [ | intros denv' H; exact H].
  unfold DEt.add_variable, DEt.add_variable0.
  (* The kind of the type. *)
  m_assoc.
  m_with (if_returns_conj _ _ _
            (kind_of_type R name_of var_of kind_of HD ty ty_m Hty) Hkeeps)
    as k Hk.
  cbv beta in Hk. destruct Hk as (Hk & Hekeeps).
  (* The definition. *)
  m_with (define_variable0_typing_env false
            (de_text X (DAt.denv (da_text X dacc))) x k _
            (definition_step R name_of var_of kind_of HD
               (accumulator_typing_env X dacc) x k tenv x_m
               (fun te' =>
                  if_returns (SimplifyPort.decl.Bound_var.var x)
                    (fun v =>
                       if_returns (SimplifyPort.decl.Name.var v)
                         (fun nm => equation_keeps R te' nm ty)))
               (conj Henv (conj Hx Hfresh)) Hfits Hekeeps))
    as t1 Ht1.
  cbv beta in Ht1. rewrite Hk in Ht1.
  destruct Ht1
    as (Hrest & tenv1 & Hreads1 & Hkept1 & Hok1 & Hterms1 & Hnames1).
  destruct Hkept1 as (Hfits1 & Htyfits1 & _ & _).
  (* The name of the variable, and the equation. *)
  destruct Hx as (Hxvar & _).
  m_with (if_returns_conj _ _ _ Hxvar Hrest) as v Hv.
  cbv beta in Hv. destruct Hv as (Hv & Hrest').
  m_with (if_returns_conj _ _ _
            (variable_name R name_of var_of kind_of HD v) Hrest')
    as nm Hnm.
  cbv beta in Hnm. destruct Hnm as (Hnm & Heqkeeps). rewrite Hv in Hnm.
  m_with (equation_step R name_of subkind_of HE (DEt.typing_env t1) nm ty
            tenv1 (Name_var x_m) ty_m
            (conj Hreads1
               (conj Hnm (conj Hty (conj Hfits1 (Htyfits1 ty_m Htyfits)))))
            Heqkeeps)
    as te2 Hte2.
  m_ret.
  destruct Hte2 as (tenv2 & Hreads2 & _ & Hok2 & Hterms2).
  exists tenv2. split; [exact Hreads2 | ].
  (* The start, by the model's rule. *)
  apply (let_starts_extended good good' tenv x_m (FlambdaTypeGrammar.kind ty_m)
           (FlambdaTypeGrammar.kind ty_m) d tenv2 Hwf).
  - intros s. rewrite (Hterms2 s). exact (Hterms1 s).
  - intros statics hp hp' rd rd' vars valuation v' Hstart Hrange Hrun Hkind.
    destruct (proj1 (starts_parts good tenv statics vars valuation) Hstart)
      as (_ & Hsat & Hagrees & Hgood).
    destruct (Hgv tenv statics valuation Hgood) as (Hvalid & Htagsenv).
    destruct (Hok1 statics valuation v' Hsat Hkind) as (Hsat1 & Htags1).
    pose proof
      (Hruns statics hp hp' rd rd' vars v'
         (starts_satisfies good tenv statics vars valuation Hstart) Hrun)
      as Hhas.
    pose proof
      (proj1
         (type_satisfied_in_valuation tenv statics vars valuation x_m v' v'
            ty_m Hfresh Hfv Hagrees)
         Hhas)
      as Hhas'.
    assert (Hvalue :
              value_of_name ((x_m, v') :: valuation) (Name_var x_m) = Some v').
    { unfold value_of_name. cbn. rewrite Pos.eqb_refl. reflexivity. }
    destruct
      (Hok2 statics ((x_m, v') :: valuation) v' Hvalid Hsat1
         (Htags1 Htagsenv)
         (Htags statics hp hp' rd rd' vars valuation v' Hstart Hrange Hrun)
         Hvalue
         Hhas')
      as (valuation' & Hext & Hsat2 & Htags2).
    assert (Hext' :
              extended_from
                (variable_defined tenv x_m (FlambdaTypeGrammar.kind ty_m))
                ((x_m, v') :: valuation) valuation').
    { intros y Hy. apply Hext. rewrite (Hnames1 (Name_var y)). exact Hy. }
    exists valuation'.
    exact
      (conj Hext'
         (conj Hsat2
            (Hgk tenv2 statics hp hp' rd rd' vars valuation valuation' v'
               Hstart Hrange Hrun Hkind Hext' Hsat2 Htags2))).
Qed.
