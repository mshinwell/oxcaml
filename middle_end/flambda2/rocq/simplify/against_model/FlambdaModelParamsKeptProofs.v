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

(* The proofs of the statements of FlambdaModelParamsKeptSpec.v. Nothing
   here needs review but that each theorem has the statement of its
   name. This file names the model only. Nothing is assumed.

   How the proofs go. Each step is shown to extend the environment
   ([tenv_extends], types/meet/FlambdaMeetEnvProofs.v: the same scope,
   the same earlier levels, the same symbols, every [Simple] of the
   kinds that it had, and every name with its binding time, its name
   mode and a type of the same kind) and to leave an environment of
   which [typing_env_fits] holds. From the two, [kept_of_extends] has
   [typing_env_kept] and [simples_in_terms_kept]. The steps are put
   together by the transitivity of [tenv_extends].

   Where the proofs come from. They apply, by name, theorems and
   lemmas of the model:
   - a variable is defined: FlambdaMeetEnvProofs.
     add_variable_definition_keeps at [Meet_env.create] of the
     environment, and FlambdaTypingEnvKindedProofs.
     add_variable_definition_simple_of_kind;
   - a variable is given a type: the lemmas of the section
     [Replace_equation] of FlambdaMeetEnvProofs.v, and the theorems
     of the model that say what [Typing_env.replace_equation] keeps
     (FlambdaTypingEnvInvariantProofs.v,
     FlambdaTypingEnvKindedProofs.v,
     FlambdaTypingEnvOperationsProofs.v);
   - a [Simple] that may occur in terms: FlambdaJoinUsesProofs.
     tenv_extends_in_scope_in_terms.
   Two proofs follow a proof of the model line by line where they
   can. [equation_extends] follows the lemma [replace_equation_fits]
   of FlambdaMeetEnvProofs.v, which asks that the type is not
   obviously unknown: here the last premise of the model's
   [replace_equation_invariant_statement] is given as it stands. And
   [declared_extends] follows the theorem
   [add_definitions_of_params_invariant] of
   FlambdaTypingEnvInvariantProofs.v. The files of the model named
   here have the head of this one. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaContainerTypesSpec
  FlambdaContainerTypesProofs.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeGrammarProofs FlambdaBindingTime FlambdaEnvAliases
  FlambdaEnvAliasesSpec FlambdaTypingEnv FlambdaTypingEnvSpec
  FlambdaTypingEnvInvariantSpec FlambdaTypingEnvInvariantProofs
  FlambdaTypingEnvOperationsSpec FlambdaTypingEnvOperationsProofs
  FlambdaTypingEnvKindedSpec FlambdaTypingEnvKindedProofs FlambdaMeetEnv
  FlambdaMeetSpec FlambdaMeetEnvSpec FlambdaMeetEnvProofs
  FlambdaMeetKeepsSpec.
From OxCamlFlambda2Types Require FlambdaJoinUsesProofs.
From SimplifyAgainstModel Require Import FlambdaModelParamsKeptSpec.
Import ListNotations.

(* ======================================================================== *)
(* An environment that extends another and fits                             *)
(* ======================================================================== *)

Lemma kept_of_extends (tenv tenv' : Typing_env.t) :
  tenv_extends tenv tenv' ->
  typing_env_fits tenv' ->
  typing_env_kept tenv tenv' ∧ simples_in_terms_kept tenv tenv'.
Proof.
  intros Hextends Hfits. split.
  - split; [ exact Hfits | ]. split; [ | split ].
    + intros ty Hty. exact (tenv_extends_type_fits _ _ ty Hextends Hty).
    + exact (proj1 (proj2 (proj2 (proj2 (proj2 Hextends))))).
    + intros n Hmem. exact (tenv_extends_mem _ _ n Hextends Hmem).
  - intros s Hmem. destruct s as [ x | sym | c ].
    + exact (FlambdaJoinUsesProofs.tenv_extends_in_scope_in_terms tenv tenv'
               x Hextends Hmem).
    + destruct Hextends as (_ & _ & _ & Hsymbols & _).
      unfold Typing_env.mem_simple, Typing_env.mem in *.
      rewrite Hsymbols. exact Hmem.
    + reflexivity.
Qed.

(* The earlier levels are the same. *)
Lemma extends_no_earlier_equation (tenv tenv' : Typing_env.t)
    (y : variable) :
  tenv_extends tenv tenv' ->
  no_earlier_equation tenv y -> no_earlier_equation tenv' y.
Proof.
  intros (_ & Hprev & _) Hnone. unfold no_earlier_equation in *.
  rewrite Hprev. exact Hnone.
Qed.

(* No level has an equation on a variable that is not bound: an
   equation of a level is on a name that has a type
   ([levels_agree]). *)
Lemma unbound_no_earlier_equation (tenv : Typing_env.t) (x : variable) :
  typing_env_invariant tenv ->
  Typing_env.mem None tenv (Name_var x) = false ->
  no_earlier_equation tenv x.
Proof.
  intros [_ Hagree] Hfresh. unfold no_earlier_equation.
  destruct (Keyed.lookup name_eqb (Name_var x)
              (flat_map Typing_env_level.equations
                 (map Typing_env.One_level.level
                    (Typing_env.prev_levels tenv))))
    as [ ty | ] eqn:Hprev; [ | reflexivity ].
  exfalso.
  assert (Hsome :
    ∃ ty' : flambda_type,
      Keyed.lookup name_eqb (Name_var x) (all_equations tenv) = Some ty').
  { change (all_equations tenv)
      with (Typing_env_level.equations
              (Typing_env.One_level.level (Typing_env.current_level tenv))
            ++ flat_map Typing_env_level.equations
                 (map Typing_env.One_level.level
                    (Typing_env.prev_levels tenv))).
    rewrite keyed_lookup_app.
    destruct (Keyed.lookup name_eqb (Name_var x)
                (Typing_env_level.equations
                   (Typing_env.One_level.level
                      (Typing_env.current_level tenv))))
      as [ ty0 | ]; [ exists ty0; reflexivity | exists ty; exact Hprev ]. }
  destruct Hsome as [ty' Hsome].
  destruct (Hagree (Name_var x) ty' Hsome) as [binding_time_and_mode Hlookup].
  rewrite (proj2 (mem_var_lookup tenv x)) in Hfresh;
    [ discriminate Hfresh | ].
  exists ty', binding_time_and_mode. exact Hlookup.
Qed.

(* ======================================================================== *)
(* A variable is defined                                                    *)
(* ======================================================================== *)

Lemma defined_extends (tenv : Typing_env.t) (x : variable)
    (kind : flambda_kind) :
  typing_env_fits tenv ->
  Typing_env.mem None tenv (Name_var x) = false ->
  tenv_extends tenv
    (Typing_env.add_variable_definition tenv x kind Name_mode.normal)
  ∧ typing_env_fits
      (Typing_env.add_variable_definition tenv x kind Name_mode.normal).
Proof.
  intros Hfits Hfresh.
  destruct (add_variable_definition_keeps (Meet_env.create tenv) x kind
              Name_mode.normal Hfits Hfresh) as [Hextends Hfits'].
  split; [ | exact Hfits' ].
  exact (meet_env_extends_tenv _ _ Hextends).
Qed.

Lemma defined_of_kind (tenv : Typing_env.t) (x : variable)
    (kind : flambda_kind) :
  simple_of_kind
    (Typing_env.add_variable_definition tenv x kind Name_mode.normal) (Var x)
    kind.
Proof.
  apply add_variable_definition_simple_of_kind. left.
  split; reflexivity.
Qed.

(* The parameters are defined, the first first. *)
Lemma declared_extends (params : list (variable * flambda_kind)) :
  ∀ tenv : Typing_env.t,
    typing_env_fits tenv ->
    distinct (map fst params) = true ->
    (∀ x : variable,
      x ∈ map fst params -> Typing_env.mem None tenv (Name_var x) = false) ->
    tenv_extends tenv (Typing_env.add_definitions_of_params tenv params)
    ∧ typing_env_fits (Typing_env.add_definitions_of_params tenv params)
    ∧ ∀ (x : variable) (k : flambda_kind),
        (x, k) ∈ params ->
        simple_of_kind (Typing_env.add_definitions_of_params tenv params)
          (Var x) k
        ∧ no_earlier_equation
            (Typing_env.add_definitions_of_params tenv params) x.
Proof.
  induction params as [ | [x kind] params IH ];
    intros tenv Hfits Hdistinct Hfresh.
  { split; [ exact (tenv_extends_refl tenv) | ]. split; [ exact Hfits | ].
    intros y k []. }
  change (negb (among x (map fst params)) && distinct (map fst params)
          = true) in Hdistinct.
  apply andb_true_iff in Hdistinct. destruct Hdistinct as [Hx Hdistinct].
  apply negb_true_iff in Hx.
  assert (Hfresh_x : Typing_env.mem None tenv (Name_var x) = false).
  { apply Hfresh. left. reflexivity. }
  destruct (defined_extends tenv x kind Hfits Hfresh_x)
    as [Hextends1 Hfits1].
  change (Typing_env.add_definitions_of_params tenv ((x, kind) :: params))
    with (Typing_env.add_definitions_of_params
            (Typing_env.add_variable_definition tenv x kind Name_mode.normal)
            params).
  set (tenv1 :=
         Typing_env.add_variable_definition tenv x kind Name_mode.normal)
    in *.
  assert (Hfresh1 :
    ∀ y : variable,
      y ∈ map fst params -> Typing_env.mem None tenv1 (Name_var y) = false).
  { intros y Hin. unfold tenv1. rewrite mem_add_variable_definition.
    - apply Hfresh. right. exact Hin.
    - intros ->. apply among_In in Hin. congruence. }
  destruct (IH tenv1 Hfits1 Hdistinct Hfresh1)
    as (Hextends & Hfits' & Hparams).
  split; [ exact (tenv_extends_trans _ _ _ Hextends1 Hextends) | ].
  split; [ exact Hfits' | ].
  intros y k [Heq | Hin]; [ | exact (Hparams y k Hin) ].
  injection Heq as <- <-. split.
  - exact (proj1 (proj2 (proj2 (proj2 (proj2 Hextends)))) (Var x) kind
             (defined_of_kind tenv x kind)).
  - apply (extends_no_earlier_equation tenv1 _ x Hextends).
    apply (extends_no_earlier_equation tenv tenv1 x Hextends1).
    exact (unbound_no_earlier_equation tenv x (proj1 Hfits) Hfresh_x).
Qed.

Theorem declared_kept : declared_kept_statement.
Proof.
  intros tenv params Hfits Hdistinct Hfresh tenv'.
  destruct (declared_extends params tenv Hfits Hdistinct Hfresh)
    as (Hextends & Hfits' & Hparams).
  destruct (kept_of_extends tenv tenv' Hextends Hfits')
    as [Hkept Hsimples].
  split; [ exact Hkept | ]. split; [ exact Hsimples | exact Hparams ].
Qed.

(* ======================================================================== *)
(* A variable is given a type                                               *)
(* ======================================================================== *)

Lemma equation_extends (tenv : Typing_env.t) (x : variable)
    (ty : flambda_type) :
  typing_env_fits tenv ->
  type_fits tenv ty ->
  simple_of_kind tenv (Var x) (kind ty) ->
  (∀ alias : simple,
     get_alias_opt ty = Some alias ->
     ~ is_canonical (Typing_env.aliases tenv) (Var x)) ->
  is_obviously_bottom ty = false ->
  is_obviously_unknown ty = false ∨ no_earlier_equation tenv x ->
  tenv_extends tenv (Typing_env.replace_equation tenv (Name_var x) ty)
  ∧ typing_env_fits (Typing_env.replace_equation tenv (Name_var x) ty).
Proof.
  intros Hfits Hty Hkind Halias Hnot_bottom Hunknown.
  assert (Hinvariant := proj1 Hfits).
  split.
  { exact (replace_equation_tenv_extends tenv (Name_var x) ty Hinvariant
             Hkind). }
  destruct Hfits as (_ & Hwf & Hkinded & Hequations & Hbottom).
  destruct Hty as (Hty_wf & Hty_closed & Hty_kinded & Hty_equations).
  split.
  { exact (replace_equation_invariant tenv (Name_var x) ty Hinvariant
             (simple_of_kind_mem tenv (Name_var x) (kind ty) Hinvariant
                Hkind)
             Hty_closed
             (fun ty0 binding_time_and_mode Hlookup =>
                replace_equation_same_kind tenv (Name_var x) ty Hkind ty0
                  binding_time_and_mode Hlookup)
             Halias Hunknown). }
  split.
  { exact (replace_equation_types_well_formed tenv (Name_var x) ty Hty_wf
             Hwf). }
  split.
  { exact (replace_equation_kinded tenv (Name_var x) ty Hkind Hty_kinded
             Hkinded). }
  split.
  { exact (replace_equation_equations_kinded tenv (Name_var x) ty Hkind
             Hty_equations Hequations). }
  intros His_bottom m ty0 binding_time_and_mode Hlookup.
  destruct (name_eqb m (Name_var x)) eqn:Hm.
  - apply name_eqb_eq in Hm. subst m.
    rewrite replace_equation_lookup in Hlookup. cbv beta iota in Hlookup.
    destruct (Keyed.lookup name_eqb (Name_var x)
                (Typing_env.names_to_types tenv)) as [ entry | ];
      [ | discriminate Hlookup ].
    injection Hlookup as <- _. exact Hnot_bottom.
  - rewrite replace_equation_lookup_other in Hlookup.
    + apply (Hbottom) with (n := m)
        (binding_time_and_mode := binding_time_and_mode);
        [ | exact Hlookup ].
      assert (Hframe := replace_equation_frame tenv (Name_var x) ty).
      cbv zeta in Hframe.
      destruct Hframe as (_ & _ & _ & _ & _ & _ & _ & Hsame & _).
      rewrite Hsame in His_bottom. exact His_bottom.
    + intros ->. rewrite (proj2 (name_eqb_eq _ _) eq_refl) in Hm.
      discriminate Hm.
Qed.

Theorem equation_kept : equation_kept_statement.
Proof.
  intros tenv x ty Hfits Hty Hkind Halias Hnot_bottom Hunknown tenv'.
  destruct (equation_extends tenv x ty Hfits Hty Hkind Halias Hnot_bottom
              Hunknown) as [Hextends Hfits'].
  destruct (kept_of_extends tenv tenv' Hextends Hfits')
    as [Hkept Hsimples].
  split; [ exact Hkept | ]. split; [ exact Hsimples | ].
  intros y Hnone.
  exact (extends_no_earlier_equation tenv tenv' y Hextends Hnone).
Qed.

(* ======================================================================== *)
(* The environment of a use                                                 *)
(* ======================================================================== *)

Lemma forall2_cons_inv {A B : Type} (R : A -> B -> Prop) (a : A) (b : B)
    (l : list A) (l' : list B) :
  Forall2 R (a :: l) (b :: l') -> R a b ∧ Forall2 R l l'.
Proof. intros H. inversion H; subst. split; assumption. Qed.

(* What each parameter needs for its equation: it is of the kind of
   its type, and no earlier level has an equation on it. *)
Definition ready (tenv : Typing_env.t) (x : variable) (ty : flambda_type)
    : Prop :=
  simple_of_kind tenv (Var x) (kind ty) ∧ no_earlier_equation tenv x.

Lemma ready_kept (tenv tenv' : Typing_env.t) (xs : list variable)
    (tys : list flambda_type) :
  tenv_extends tenv tenv' ->
  Forall2 (ready tenv) xs tys -> Forall2 (ready tenv') xs tys.
Proof.
  intros Hextends Hready.
  induction Hready as [ | x ty xs' tys' [Hkind Hnone] _ IH ];
    constructor; [ | exact IH ].
  split.
  - exact (proj1 (proj2 (proj2 (proj2 (proj2 Hextends)))) (Var x) (kind ty)
             Hkind).
  - exact (extends_no_earlier_equation tenv tenv' x Hextends Hnone).
Qed.

(* The parameters that have been defined, with types of their kinds. *)
Lemma params_ready (tenv : Typing_env.t)
    (params : list (variable * flambda_kind)) :
  ∀ tys : list flambda_type,
    map snd params = map kind tys ->
    (∀ (x : variable) (k : flambda_kind),
       (x, k) ∈ params ->
       simple_of_kind tenv (Var x) k ∧ no_earlier_equation tenv x) ->
    Forall2 (ready tenv) (map fst params) tys.
Proof.
  induction params as [ | [x k] params IH ]; intros [ | ty tys ] Hkinds
    Hparams.
  - constructor.
  - discriminate Hkinds.
  - discriminate Hkinds.
  - change (k :: map snd params = kind ty :: map kind tys) in Hkinds.
    injection Hkinds as Hk Hkinds.
    change (Forall2 (ready tenv) (x :: map fst params) (ty :: tys)).
    constructor.
    + unfold ready. rewrite <- Hk. apply Hparams. left. reflexivity.
    + apply IH; [ exact Hkinds | ].
      intros y k' Hin. apply Hparams. right. exact Hin.
Qed.

(* The equations are added, the first first. The types fit the
   environment at the call, which the current one extends. *)
Lemma equations_extend (tenv0 : Typing_env.t) (xs : list variable) :
  ∀ (tys : list flambda_type) (tenv : Typing_env.t),
    tenv_extends tenv0 tenv ->
    typing_env_fits tenv ->
    Forall2 (ready tenv) xs tys ->
    Forall
      (fun ty : flambda_type =>
         type_fits tenv0 ty
         ∧ get_alias_opt ty = None
         ∧ is_obviously_bottom ty = false)
      tys ->
    tenv_extends tenv0 (with_equations tenv xs tys)
    ∧ typing_env_fits (with_equations tenv xs tys).
Proof.
  induction xs as [ | x xs IH ]; intros tys tenv Hextends Hfits Hready Htys.
  { split; [ exact Hextends | exact Hfits ]. }
  destruct tys as [ | ty tys ];
    [ split; [ exact Hextends | exact Hfits ] | ].
  destruct (forall2_cons_inv _ _ _ _ _ Hready) as [[Hkind Hnone] Hrest].
  destruct (Forall_inv Htys) as (Hty & Halias & Hnot_bottom).
  assert (Htys' := Forall_inv_tail Htys).
  assert (Halias' :
    ∀ alias : simple,
      get_alias_opt ty = Some alias ->
      ~ is_canonical (Typing_env.aliases tenv) (Var x)).
  { intros alias Hsome. rewrite Halias in Hsome. discriminate Hsome. }
  destruct (equation_extends tenv x ty Hfits
              (tenv_extends_type_fits _ _ ty Hextends Hty) Hkind Halias'
              Hnot_bottom (or_intror Hnone)) as [Hextends1 Hfits1].
  change (with_equations tenv (x :: xs) (ty :: tys))
    with (with_equations (Typing_env.replace_equation tenv (Name_var x) ty)
            xs tys).
  apply IH.
  - exact (tenv_extends_trans _ _ _ Hextends Hextends1).
  - exact Hfits1.
  - exact (ready_kept _ _ xs tys Hextends1 Hrest).
  - exact Htys'.
Qed.

Theorem use_env_kept : use_env_kept_statement.
Proof.
  intros tenv params tys Hfits Hdistinct Hfresh Hkinds Htys tenv'.
  destruct (declared_extends params tenv Hfits Hdistinct Hfresh)
    as (Hextends0 & Hfits0 & Hparams).
  destruct (equations_extend tenv (map fst params) tys
              (Typing_env.add_definitions_of_params tenv params) Hextends0
              Hfits0 (params_ready _ params tys Hkinds Hparams) Htys)
    as [Hextends Hfits'].
  exact (kept_of_extends tenv tenv' Hextends Hfits').
Qed.
