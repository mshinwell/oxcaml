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


(* The proof of the statement of SimplifyBindingFullySpec.v. Nothing
   here needs review but that the theorem has the statement of its
   name. Nothing is assumed in this file: the readings, the groups of
   contracts and the premises of the statement are premises of the
   theorem, as the statement has them. This file follows no file of the
   compiler: it steps through the Rocq text of Simplify by the names of
   that text, and writes out no function of it.

   The way is that of SimplifyBindingProofs.v, whose lemmas about the
   definition and the equation are used as they are. [DA.add_variable]
   and [DE.add_variable] run as their texts; the text changes the
   environment of the accumulator and nothing else of it, so the
   record of the uses is that of before. The claims of the definition
   and of the equation give ONE environment that the accumulator
   returned reads as, BEFORE THE TWO PROPERTIES OF THE VALUATION ARE
   LOOKED AT: each step keeps what the environment before it knew
   ([typing_env_kept]) and which simples may occur in terms, so the
   variable, defined at the normal name mode, may occur in terms
   under it; and the model's rule [let_starts_extended] makes the
   start for every two properties that have the three premises on
   them. With a list of outer places kept, the three
   premises hold of the two properties with the list kept: a property
   with a list kept has no more starts than the property; and where
   the valuation of a start with the variable bound is extended, the
   list is kept (the model's [within_all_defined] and
   [within_all_extended]), the environment with the variable defined
   knowing every name that the environment before knows. The theorem
   of SimplifyBindingSpec.v follows from this one, with the list of no
   place: the lemma at the end. *)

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
  SimplifyBindingFullySpec.
Import ListNotations.

(* ======================================================================== *)
(* 1. The three premises on the properties, with a list kept               *)
(* ======================================================================== *)

(* A start at a property with a list of outer places kept is a start
   at the property. *)
Lemma starts_at_a_list (good : Typing_env.t -> static_env -> env -> Prop)
    (outers : list (Typing_env.t * env)) (tenv : Typing_env.t)
    (statics : static_env) (vars valuation : env) :
  starts (within_all good outers) tenv statics vars valuation ->
  starts good tenv statics vars valuation.
Proof.
  apply
    (starts_weaker (within_all good outers) good tenv statics vars valuation).
  intros Hwithin.
  exact
    (proj1 (proj1 (within_all_parts good outers tenv statics valuation)
              Hwithin)).
Qed.

Lemma good_valid_at_a_list (good : Typing_env.t -> static_env -> env -> Prop)
    (outers : list (Typing_env.t * env)) :
  good_valid good -> good_valid (within_all good outers).
Proof.
  intros Hgv tenv statics valuation Hwithin.
  apply (Hgv tenv statics valuation).
  exact
    (proj1 (proj1 (within_all_parts good outers tenv statics valuation)
              Hwithin)).
Qed.

Lemma type_tags_at_a_list (good : Typing_env.t -> static_env -> env -> Prop)
    (outers : list (Typing_env.t * env)) (tenv : Typing_env.t)
    (x_m : variable) (d : named) (ty_m : flambda_type) :
  type_tags_hold good tenv x_m d ty_m ->
  type_tags_hold (within_all good outers) tenv x_m d ty_m.
Proof.
  intros Htags statics hp hp' rd rd' vars valuation v Hstart.
  exact
    (Htags statics hp hp' rd rd' vars valuation v
       (starts_at_a_list good outers tenv statics vars valuation Hstart)).
Qed.

(* Where the valuation of a start with the variable bound is extended,
   the list is kept: the variable is one that the environment does not
   know, and the environment with the variable defined knows every
   name that the environment before knows. *)
Lemma good_kept_at_a_list
    (good good' : Typing_env.t -> static_env -> env -> Prop)
    (outers : list (Typing_env.t * env)) (tenv : Typing_env.t)
    (x_m : variable) (kind_m : flambda_kind) (d : named) :
  outers_known tenv outers ->
  Typing_env.mem None tenv (Name_var x_m) = false ->
  knows_names_of tenv (variable_defined tenv x_m kind_m) ->
  good_kept_by_binding good good' tenv x_m kind_m d ->
  good_kept_by_binding (within_all good outers) (within_all good' outers)
    tenv x_m kind_m d.
Proof.
  intros Hknown Hfresh Hnames Hgk tenv' statics hp hp' rd rd' vars valuation
    valuation' v Hstart Hrange Hrun Hkind Hext Hsat Htags.
  pose proof (starts_at_a_list good outers tenv statics vars valuation Hstart)
    as Hstart'.
  destruct
    (proj1 (starts_parts (within_all good outers) tenv statics vars valuation)
       Hstart)
    as (_ & _ & _ & Hwithin).
  apply
    (within_all_extended good_always good' outers
       (variable_defined tenv x_m kind_m) tenv' statics
       ((x_m, v) :: valuation) valuation').
  - apply (outers_known_more tenv (variable_defined tenv x_m kind_m) outers);
      [ | exact Hknown].
    intros y. exact (Hnames (Name_var y)).
  - exact Hext.
  - exact
      (within_all_defined good good_always outers tenv
         (variable_defined tenv x_m kind_m) statics valuation x_m v Hknown
         Hfresh Hwithin I).
  - exact
      (Hgk tenv' statics hp hp' rd rd' vars valuation valuation' v Hstart'
         Hrange Hrun Hkind Hext Hsat Htags).
Qed.

(* ======================================================================== *)
(* 2. The theorem                                                           *)
(* ======================================================================== *)

Theorem add_variable_starts_fully : add_variable_starts_fully_statement.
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
               /\ in_scope_in_terms tenv' x_m
               /\ let_starts_all good good' tenv x_m
                    (FlambdaTypeGrammar.kind ty_m) d tenv')
       (text_da_add_variable X HBT dacc x ty)).
  2: { intros dacc' (Huses & tenv' & Hreads & Hkept & Hscope & Hstarts).
       split; [unfold cue_of; rewrite Huses; reflexivity | ].
       exists tenv'.
       exact
         (conj (text_env_accumulator R X HT dacc' tenv' Hreads)
            (conj Hkept (conj Hscope Hstarts))). }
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

(* ======================================================================== *)
(* 3. The theorem of SimplifyBindingSpec.v follows                          *)
(* ======================================================================== *)

Lemma add_variable_starts_follows : add_variable_starts_statement.
Proof.
  intros R X name_of var_of kind_of subkind_of HT HBT HD HE good good' dacc x
    ty tenv x_m ty_m d Hacc Hx Hty Hwf Hfresh Hfits Htyfits Hfv Hruns Hkeeps
    Hgv Htags Hgk.
  apply
    (if_returns_weaken _ _ _
       (add_variable_starts_fully R X name_of var_of kind_of subkind_of HT HBT
          HD HE good good' dacc x ty tenv x_m ty_m d Hacc Hx Hty Hwf Hfresh
          Hfits Htyfits Hfv Hruns Hkeeps Hgv Htags Hgk)).
  intros dacc' (_ & tenv' & Hreads & _ & _ & Hstarts).
  exists tenv'. split; [exact Hreads | ].
  exact (Hstarts [] (outers_known_nil tenv)).
Qed.
