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

(* THE ORIGIN OF THIS FILE. The proofs are written for the statements
   of FlambdaModelCallUseTypedSpec.v. The proof of
   [call_use_typed] follows those of
   FlambdaModelCallsProofs.apply_exits_shown and
   results_start_declared, files of this folder, with the types
   given one by one after the definitions; it applies by name lemmas
   of that file, of FlambdaModelExitsProofs.v, of
   FlambdaModelParamsKeptProofs.v and of the model. No file of the
   compiler was read for this file. *)

(* The proofs of FlambdaModelCallUseTypedSpec.v. This file needs no
   review. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec FlambdaContainerTypesProofs FlambdaValueSpec FlambdaPrimitiveSpec
  FlambdaHeapSpec FlambdaSemanticsSpec FlambdaSubkindSpec
  FlambdaExitWorldSpec FlambdaRunUnderSpec FlambdaRangeSpec FlambdaRangeProofs.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaTypeMeaningProofs FlambdaTypeWellFormedSpec
  FlambdaBindingTime FlambdaTypingEnv FlambdaTypingEnvSpec
  FlambdaTypingEnvInvariantSpec FlambdaTypingEnvKindedSpec
  FlambdaTypingEnvRefinementProofs FlambdaMeetSpec FlambdaMeetKeepsSpec.
From OxCamlFlambda2 Require FlambdaInlineProofs FlambdaWrapReturnsProofs.
From SimplifyAgainstModel Require Import FlambdaModelTagsSpec
  FlambdaModelExitsSpec FlambdaModelExitsProofs FlambdaModelCallsSpec
  FlambdaModelCallsProofs FlambdaModelParamsKeptSpec
  FlambdaModelParamsKeptProofs FlambdaModelCallUseTypedSpec.
Import ListNotations.

(* ======================================================================== *)
(* The types                                                                *)
(* ======================================================================== *)

Theorem names_nothing_fits : names_nothing_fits_statement.
Proof.
  intros tenv t (Hfree & _ & _ & Hequations & Haliases) Hwf.
  split; [ exact Hwf | ]. split; [ | split ].
  - intros x Hx. rewrite Hfree in Hx. destruct Hx.
  - intros s kind Hin. destruct (Haliases s kind Hin) as (c & -> & Hkind).
    exact Hkind.
  - intros n kind Hin. rewrite Hequations in Hin. destruct Hin.
Qed.

(* The kinds are those of the types. *)
Lemma use_types_kinds (ts : list flambda_type) (kinds : list flambda_kind) :
  use_types_fit ts kinds -> kinds = map kind ts.
Proof.
  intros Hfit.
  induction Hfit as [ | t k ts kinds (Hk & _) _ IH]; [ reflexivity | ].
  simpl. rewrite Hk, IH. reflexivity.
Qed.

(* No variable occurs in a type of the list. *)
Lemma use_types_closed (ts : list flambda_type) (kinds : list flambda_kind) :
  use_types_fit ts kinds ->
  ∀ t : flambda_type, t ∈ ts -> free_variables t = [].
Proof.
  intros Hfit.
  induction Hfit as [ | t0 k ts kinds (_ & _ & (Hfree & _) & _) _ IH];
    intros t Hin; [ destruct Hin | ].
  destruct Hin as [<- | Hin]; [ exact Hfree | exact (IH t Hin) ].
Qed.

(* Each type fits the environment, is no alias and is not obviously
   bottom. *)
Lemma use_types_all (tenv : Typing_env.t) (ts : list flambda_type)
    (kinds : list flambda_kind) :
  use_types_fit ts kinds ->
  Forall (fun t : flambda_type => is_obviously_bottom t = false) ts ->
  Forall
    (fun ty : flambda_type =>
       type_fits tenv ty
       ∧ get_alias_opt ty = None
       ∧ is_obviously_bottom ty = false)
    ts.
Proof.
  intros Hfit.
  induction Hfit as [ | t k ts kinds (_ & Halias & Hnames & Hwf) _ IH];
    intros Hbottom; [ constructor | ].
  inversion Hbottom as [ | t' ts' Hhead Hrest]; subst.
  constructor; [ | exact (IH Hrest) ].
  split; [ exact (names_nothing_fits tenv t Hnames Hwf) | ].
  split; assumption.
Qed.

(* The environment of the use, as the equations of
   FlambdaModelParamsKeptSpec.v. *)
Lemma typed_use_env_equations (params : list (variable * flambda_kind)) :
  ∀ (ts : list flambda_type) (tenv : Typing_env.t),
    List.fold_left
      (fun (te : Typing_env.t) (pt : variable * flambda_kind * flambda_type)
       => Typing_env.replace_equation te (Name_var (fst (fst pt))) (snd pt))
      (combine params ts) tenv
    = with_equations tenv (map fst params) ts.
Proof.
  induction params as [ | [x k] params IH]; intros [ | t ts] tenv; simpl;
    try reflexivity.
  apply IH.
Qed.

(* THE SECOND PART: the environment of the use keeps the environment
   of the call. *)
Lemma use_env_keeps (tenv : Typing_env.t)
    (params : list (variable * flambda_kind)) (ts : list flambda_type) :
  typing_env_fits tenv ->
  distinct (map fst params) = true ->
  (∀ x : variable,
    x ∈ map fst params -> Typing_env.mem None tenv (Name_var x) = false) ->
  use_types_fit ts (map snd params) ->
  Forall (fun t : flambda_type => is_obviously_bottom t = false) ts ->
  use_envs_keep tenv
    [(typed_use_env tenv params ts, map Var (map fst params))].
Proof.
  intros Hfits Hdistinct Hfresh Htypes Hbottom.
  pose proof
    (use_env_kept tenv params ts Hfits Hdistinct Hfresh
       (use_types_kinds ts (map snd params) Htypes)
       (use_types_all tenv ts (map snd params) Htypes Hbottom))
    as Hkept.
  cbv zeta in Hkept. destruct Hkept as [Hkept Hsimples].
  constructor; [ | constructor ].
  unfold typed_use_env. cbn [fst]. rewrite typed_use_env_equations.
  split; [ exact Hkept | exact Hsimples ].
Qed.

(* ======================================================================== *)
(* The start                                                                *)
(* ======================================================================== *)

(* Distinct parameters bound to values that are related, one by one,
   to types: the value that the pairs give a parameter is related to
   the type that is paired with it. *)
Lemma combine_lookup_related {P : value -> flambda_type -> Prop} (vars : env) :
  ∀ (params : list (variable * flambda_kind)) (vs : list value)
    (ts : list flambda_type),
    distinct (map fst params) = true ->
    Forall2 P vs ts ->
    ∀ (x : variable) (kind : flambda_kind) (t : flambda_type) (v : value),
      (x, kind, t) ∈ combine params ts ->
      lookup x (combine (map fst params) vs ++ vars) = Some v ->
      P v t.
Proof.
  induction params as [ | [x0 k0] params IH];
    intros vs ts Hdistinct Hall x kind t v Hin Hlookup; [ destruct Hin | ].
  destruct Hall as [ | v0 t0 vs ts Hhead Hall]; [ destruct Hin | ].
  change
    (lookup x ((x0, v0) :: (combine (map fst params) vs ++ vars)) = Some v)
    in Hlookup.
  change (negb (among x0 (map fst params)) && distinct (map fst params)
          = true) in Hdistinct.
  apply andb_true_iff in Hdistinct as [Hx0 Hdistinct].
  apply negb_true_iff in Hx0.
  destruct Hin as [Heq | Hin].
  - injection Heq as -> -> ->. rewrite lookup_head in Hlookup.
    injection Hlookup as <-. exact Hhead.
  - assert (Hne : x <> x0).
    { intros ->.
      pose proof
        (in_map fst params (x0, kind) (in_combine_l params ts (x0, kind) t Hin))
        as Hmem.
      apply among_In in Hmem. simpl in Hmem. congruence. }
    rewrite (lookup_other x x0 v0 _ Hne) in Hlookup.
    exact (IH vs ts Hdistinct Hall x kind t v Hin Hlookup).
Qed.

(* Variables in scope are given types that their values have, one
   after the other: the same variables and the same valuation
   ([starts_typed], once for each). *)
Lemma starts_equations (statics : static_env) (vars valuation : env) :
  ∀ (pts : list (variable * flambda_kind * flambda_type))
    (tenv : Typing_env.t),
    (∀ (x : variable) (kind : flambda_kind) (t : flambda_type),
      (x, kind, t) ∈ pts ->
      in_scope_in_terms tenv x
      ∧ free_variables t = []
      ∧ ∀ v : value,
          lookup x vars = Some v -> type_satisfied statics vars v t) ->
    starts good_always tenv statics vars valuation ->
    starts good_always
      (List.fold_left
         (fun (te : Typing_env.t)
            (pt : variable * flambda_kind * flambda_type) =>
            Typing_env.replace_equation te (Name_var (fst (fst pt))) (snd pt))
         pts tenv)
      statics vars valuation.
Proof.
  induction pts as [ | [[x kind] t] pts IH]; intros tenv Hall Hstart;
    [ exact Hstart | ].
  simpl. apply IH.
  - intros x' kind' t' Hin.
    destruct (Hall x' kind' t' (or_intror Hin)) as (Hscope & Hfree & Hty).
    split; [ | split; assumption ].
    apply (proj2 (replace_equation_in_scope tenv x t x')). exact Hscope.
  - destruct (Hall x kind t (or_introl eq_refl)) as (Hscope & Hfree & Hty).
    apply
      (starts_typed good_always good_always tenv statics vars valuation x t
         Hscope);
      [ | exact Hty | exact Hstart | exact I ].
    intros y Hy. rewrite Hfree in Hy. destruct Hy.
Qed.

(* ======================================================================== *)
(* The use of a call at types                                               *)
(* ======================================================================== *)

Theorem call_use_typed : call_use_typed_statement.
Proof.
  intros good tenv ap k metadata params ts Hfits Hdistinct Hfresh Hkinds
    Htypes Hbottom Hdeclares Hexits.
  split;
    [ | exact (use_env_keeps tenv params ts Hfits Hdistinct Hfresh Htypes
                 Hbottom) ].
  intros outers Hknown vars statics hp rd w valuation Hstart Hstatics Hrange
    Hw Hk Hvs Hsubkinds.
  pose proof (quiet_keeps_statics (Apply ap) vars statics hp rd w eq_refl Hw)
    as Hsame.
  pose proof
    (Hexits (within_all good outers) vars statics hp rd w valuation Hstart
       Hstatics Hrange Hw Hk Hvs Hsubkinds)
    as Hsat.
  rewrite Hsame in Hsat. rewrite Hsame.
  destruct (exit_in_range (Apply ap) vars statics hp rd w Hrange Hw)
    as [Hvalues _].
  apply start_in_range_parts in Hrange as (_ & Hvars & _).
  rewrite <- Hkinds in Hvs.
  assert (Hlength : length (map fst params) = length (exit_values w)).
  { rewrite length_map, <- (length_map snd params), <- Hvs, length_map.
    reflexivity. }
  destruct
    (FlambdaInlineProofs.bind_params_some (map fst params) (exit_values w)
       vars Hlength)
    as [vars' Hbind].
  destruct
    (FlambdaInlineProofs.bind_params_some (map fst params) (exit_values w)
       valuation Hlength)
    as [valuation' Hbind'].
  exists (typed_use_env tenv params ts, map Var (map fst params)), vars',
    valuation'.
  split; [ left; reflexivity | ]. split; [ | split ].
  - assert
      (Hdeclared :
        starts good_always (Typing_env.add_definitions_of_params tenv params)
          statics vars' valuation').
    { exact
        (starts_params good_always statics params (within_all good outers)
           tenv vars valuation vars' valuation' (exit_values w) (proj1 Hfits)
           Hdistinct Hfresh Hvs Hbind Hbind' Hstart I). }
    assert
      (Htyped :
        starts good_always (typed_use_env tenv params ts) statics vars'
          valuation').
    { apply starts_equations; [ | exact Hdeclared ].
      intros x kind t Hin.
      pose proof
        (use_types_closed ts (map snd params) Htypes t
           (in_combine_r params ts (x, kind) t Hin))
        as Hfree.
      split; [ | split; [ exact Hfree | ] ].
      - apply (declared_in_scope tenv params x (proj1 Hfits) Hdistinct Hfresh).
        exact
          (in_map fst params (x, kind)
             (in_combine_l params ts (x, kind) t Hin)).
      - intros v Hv.
        rewrite
          (bind_params_lookup (map fst params) (exit_values w) vars vars' x
             Hdistinct Hbind)
          in Hv.
        pose proof
          (combine_lookup_related
             (P := fun (v : value) (t : flambda_type) =>
                     type_satisfied statics valuation v t)
             vars params (exit_values w) ts Hdistinct Hsat x kind t v Hin Hv)
          as Hty.
        assert
          (Hclosed :
            ∀ y : variable,
              y ∈ free_variables t -> lookup y valuation = lookup y vars').
        { intros y Hy. rewrite Hfree in Hy. destruct Hy. }
        exact
          (proj1 (type_satisfied_coincide statics valuation vars' v t Hclosed)
             Hty). }
    apply
      (starts_weaker good_always (within_all good outers)
         (typed_use_env tenv params ts) statics vars' valuation');
      [ | exact Htyped ].
    intros _. apply within_all_parts.
    destruct (proj1 (starts_parts _ _ _ _ _) Hstart) as (_ & _ & _ & Hwithin).
    destruct (proj1 (within_all_parts good outers tenv statics valuation)
                Hwithin)
      as [Hgood Houters].
    split.
    + apply (Hdeclares statics vars valuation valuation' (exit_values w));
        [ | exact Hvs | exact Hsat | exact Hvalues | exact Hbind' ].
      exact
        (starts_weaker (within_all good outers) good tenv statics vars
           valuation (fun _ => Hgood) Hstart).
    + assert
        (Hkept : within_all good_always outers tenv statics valuation').
      { apply
          (within_all_bound outers tenv statics (map fst params)
             (exit_values w) valuation valuation' Hknown Hfresh Hbind').
        apply within_all_parts. split; [ exact I | exact Houters ]. }
      exact
        (proj2
           (proj1
              (within_all_parts good_always outers tenv statics valuation')
              Hkept)).
  - exact
      (FlambdaWrapReturnsProofs.eval_params_bound (map fst params)
         (exit_values w) vars vars' Hdistinct Hbind).
  - exact
      (bind_params_in_range (map fst params) (exit_values w) vars vars'
         Hvalues Hvars Hbind).
Qed.
