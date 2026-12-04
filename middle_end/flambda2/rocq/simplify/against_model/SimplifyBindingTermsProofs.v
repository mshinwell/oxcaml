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


(* The proof of the statement of SimplifyBindingTermsSpec.v. Nothing
   here needs review but that the theorem has the statement of its
   name. Nothing is assumed in this file: the readings, the groups of
   contracts and the premises of the statement are premises of the
   theorem, as the statement has them. This file follows no file of the
   compiler: it steps through the Rocq text of Simplify by the names of
   that text, and writes out no function of it.

   THE PROOF IS THAT OF SimplifyBindingFullyProofs.v, LINE FOR LINE,
   with one part more: see the head of that file for the way. The
   lemmas of that file on a property with a list of outer places kept
   are used from it. THE PART THAT IS MORE: the claims of the
   definition and of the equation say that the simples that may occur
   in terms under the environment returned are those of the model's
   environment with the variable defined at the normal name mode; and
   the definition of a variable takes no simple away (the lemma
   [defined_keeps_terms]: a variable by the model's
   [add_variable_definition_in_scope]; a symbol, because the
   definition does not change the symbols that are defined; a
   constant may occur under every environment). *)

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
  FlambdaTypingEnvSpec FlambdaTypingEnvInvariantSpec
  FlambdaTypingEnvRefinementProofs FlambdaMeetSpec FlambdaMeetKeepsSpec.
From SimplifyPortAgainstModel Require Import FlambdaPortIntArithInvalidSpec
  FlambdaPortIntArithInvalidProofs SimplifyTactics SimplifyApplyContProofs
  FlambdaModelExitsProofs FlambdaModelPrimitiveRunsProofs
  SimplifyDefineVariableLemmas SimplifyBindingProofs
  SimplifyBindingFullySpec SimplifyBindingFullyProofs
  SimplifyBindingTermsSpec.
Import ListNotations.

(* ======================================================================== *)
(* 1. The definition of a variable takes no simple away                     *)
(* ======================================================================== *)

(* A simple that may occur in terms under a well-formed environment
   may occur in terms under that environment with a variable defined
   at the normal name mode. A variable: the model's
   [add_variable_definition_in_scope]. A symbol: the definition does
   not change the symbols that are defined. A constant may occur
   under every environment. *)
Lemma defined_keeps_terms (tenv : Typing_env.t) (x : variable)
    (kind : flambda_kind) :
  typing_env_well_formed tenv = true ->
  terms_kept tenv (variable_defined tenv x kind).
Proof.
  intros Hwf s Hs. destruct s as [y | sym | c].
  - apply (proj2 (add_variable_definition_in_scope tenv x kind y Hwf)).
    destruct (Pos.eq_dec y x) as [Heq | Hne]; [left; exact Heq | right].
    exact (conj Hne Hs).
  - exact Hs.
  - reflexivity.
Qed.

(* ======================================================================== *)
(* 2. The theorem                                                           *)
(* ======================================================================== *)

Theorem add_variable_keeps_terms : add_variable_keeps_terms_statement.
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
          DAt.continuation_uses_env t'
          = DAt.continuation_uses_env (da_text X dacc)
          /\ exists tenv' : Typing_env.t,
               env_reads R (denv_typing_env X (DAt.denv t')) tenv'
               /\ typing_env_kept tenv tenv'
               /\ terms_kept tenv tenv'
               /\ in_scope_in_terms tenv' x_m
               /\ let_starts_all good good' tenv x_m
                    (FlambdaTypeGrammar.kind ty_m) d tenv')
       (text_da_add_variable X HBT dacc x ty)).
  2: { intros dacc'
         (Huses & tenv' & Hreads & Hkept & Hterms & Hscope & Hstarts).
       split; [unfold cue_of; rewrite Huses; reflexivity | ].
       exists tenv'.
       exact
         (conj (text_env_accumulator R X HT dacc' tenv' Hreads)
            (conj Hkept (conj Hterms (conj Hscope Hstarts)))). }
  unfold DAt.add_variable.
  eapply if_returns_bind;
    [ | intros denv' Hdenv'; unfold DAt.with_denv; apply if_returns_ret;
        split; [reflexivity | exact Hdenv']].
  apply
    (via_text _ _ _ _
       (fun t' : DEt.t =>
          exists tenv' : Typing_env.t,
            env_reads R (DEt.typing_env t') tenv'
            /\ typing_env_kept tenv tenv'
            /\ terms_kept tenv tenv'
            /\ in_scope_in_terms tenv' x_m
            /\ let_starts_all good good' tenv x_m
                 (FlambdaTypeGrammar.kind ty_m) d tenv')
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
  destruct Hkept1 as (Hfits1 & Htyfits1 & Hkinds1 & Hmem1).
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
  destruct Hte2 as (tenv2 & Hreads2 & Hkept2 & Hok2 & Hterms2).
  destruct Hkept2 as (Hfits2 & Htyfits2 & Hkinds2 & Hmem2).
  exists tenv2. split; [exact Hreads2 | ]. split.
  { (* What the two environments keep, one after the other. *)
    split; [exact Hfits2 | ].
    split; [intros t Ht; exact (Htyfits2 t (Htyfits1 t Ht)) | ].
    split; [intros s k' Hs; exact (Hkinds2 s k' (Hkinds1 s k' Hs)) | ].
    intros n Hn. exact (Hmem2 n (Hmem1 n Hn)). }
  split.
  { (* What may occur in terms: the two steps keep which simples may,
       and the definition of a variable takes none away. *)
    intros s Hs. rewrite (Hterms2 s), (Hterms1 s).
    exact
      (defined_keeps_terms tenv x_m (FlambdaTypeGrammar.kind ty_m) Hwf s
         Hs). }
  split.
  { (* The variable may occur in terms: the two steps keep which
       simples may, and the definition is at the normal name mode. *)
    unfold in_scope_in_terms.
    pose proof (Hterms2 (Var x_m)) as H2. pose proof (Hterms1 (Var x_m)) as H1.
    cbn [Typing_env.mem_simple] in H2, H1. rewrite H2, H1.
    apply
      (proj2
         (add_variable_definition_in_scope tenv x_m
            (FlambdaTypeGrammar.kind ty_m) x_m Hwf)).
    left. reflexivity. }
  (* THE ENVIRONMENT IS ONE, WHATEVER THE TWO PROPERTIES ARE: the start,
     by the model's rule, for every two properties that have the three
     premises. *)
  assert
    (Hevery :
       forall G G' : Typing_env.t -> static_env -> env -> Prop,
         good_valid G ->
         type_tags_hold G tenv x_m d ty_m ->
         good_kept_by_binding G G' tenv x_m (FlambdaTypeGrammar.kind ty_m) d ->
         let_starts G G' tenv x_m (FlambdaTypeGrammar.kind ty_m) d tenv2).
  { clear good good' Hgv Htags Hgk. intros good good' Hgv Htags Hgk.
    apply
      (let_starts_extended good good' tenv x_m (FlambdaTypeGrammar.kind ty_m)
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
      assert
        (Hvalue :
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
                 Hstart Hrange Hrun Hkind Hext' Hsat2 Htags2))). }
  (* With a list of outer places kept: the three premises hold of the
     two properties with the list kept. *)
  intros outers Hknown.
  apply Hevery.
  - exact (good_valid_at_a_list good outers Hgv).
  - exact (type_tags_at_a_list good outers tenv x_m d ty_m Htags).
  - apply
      (good_kept_at_a_list good good' outers tenv x_m
         (FlambdaTypeGrammar.kind ty_m) d Hknown Hfresh);
      [ | exact Hgk].
    intros n Hn. rewrite <- (Hnames1 n). exact (Hmem1 n Hn).
Qed.
