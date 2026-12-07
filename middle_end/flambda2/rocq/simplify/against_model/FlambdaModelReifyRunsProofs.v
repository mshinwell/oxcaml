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


(* The proofs of the statements of FlambdaModelReifyRunsSpec.v.
   Nothing here needs review but that each theorem has the statement
   of its name. This file imports the model only, and four files
   that move to the model with it: FlambdaModelTagsSpec.v,
   FlambdaModelExitsSpec.v, FlambdaModelExitsProofs.v and its own
   Spec file.
   Nothing is assumed. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec FlambdaValueSpec FlambdaHeapSpec FlambdaHeapLawsProofs
  FlambdaSemanticsSpec FlambdaSemanticsLawsProofs FlambdaClosuresSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeWellFormedSpec FlambdaTypeWellFormedProofs
  FlambdaTypeMeaningSpec FlambdaTypeMeaningProofs FlambdaBindingTime
  FlambdaTypingEnv FlambdaTypingEnvSpec FlambdaTypingEnvInvariantSpec
  FlambdaProversSpec FlambdaMeetSpec.
From SimplifyAgainstModel Require Import FlambdaModelTagsSpec
  FlambdaModelExitsSpec FlambdaModelExitsProofs FlambdaModelReifyRunsSpec.
Import ListNotations.

(* ======================================================================== *)
(* The value of a variable has the type found                               *)
(* ======================================================================== *)

Theorem found_type_holds : found_type_holds_statement.
Proof.
  intros statics valuation tenv x kind t v (Hnot_bottom & Hnames & _) Hfind
    Hlookup.
  unfold Typing_env.find, Typing_env.find_with_binding_time_and_mode' in Hfind.
  destruct (Keyed.lookup name_eqb (Name_var x) (Typing_env.names_to_types tenv))
    as [[ty mode] | ] eqn:Hty; [ | discriminate Hfind].
  destruct (Typing_env.check_optional_kind_matches ty kind);
    [ | discriminate Hfind].
  rewrite Hnot_bottom in Hfind. cbn in Hfind. injection Hfind as <-.
  destruct (Hnames (Name_var x) ty mode v Hty Hlookup) as [[[] _] | H].
  exact H.
Qed.

Theorem found_type_well_formed : found_type_well_formed_statement.
Proof.
  intros tenv x kind t Htypes Hfind. split; [exact Htypes | ].
  unfold Typing_env.find, Typing_env.find_with_binding_time_and_mode' in Hfind.
  destruct (Keyed.lookup name_eqb (Name_var x) (Typing_env.names_to_types tenv))
    as [[ty mode] | ] eqn:Hty; [ | discriminate Hfind].
  destruct (Typing_env.check_optional_kind_matches ty kind);
    [ | discriminate Hfind].
  destruct (Typing_env.is_bottom tenv); cbn in Hfind; injection Hfind as <-.
  - apply bottom_well_formed.
  - exact (Htypes (Name_var x) ty mode Hty).
Qed.

(* ======================================================================== *)
(* The variable, at a start after the [Let]                                 *)
(* ======================================================================== *)

(* A name that the environment has at a name mode, it has. *)
Lemma mem_at_a_mode (tenv : Typing_env.t) (mode : Name_mode.t) (n : name) :
  Typing_env.mem (Some mode) tenv n = true -> Typing_env.mem None tenv n = true.
Proof.
  unfold Typing_env.mem. destruct n as [x | sym]; [ | intro H; exact H].
  destruct (Keyed.lookup name_eqb (Name_var x) (Typing_env.names_to_types tenv))
    as [[ty m] | ]; [intros _; reflexivity | intro H; exact H].
Qed.

(* At a start under [tenv1] with the variable bound to [v], the
   valuation gives the variable the value [v], and [v] has the type
   that [tenv1] finds for the variable. *)
Lemma variable_at_start (good' : Typing_env.t -> static_env -> env -> Prop)
    (tenv1 : Typing_env.t) (statics : static_env) (vars valuation1 : env)
    (x : variable) (v : value) (found_at : option flambda_kind)
    (t : flambda_type) :
  starts good' tenv1 statics ((x, v) :: vars) valuation1 ->
  in_scope_in_terms tenv1 x ->
  Typing_env.find tenv1 (Name_var x) found_at = Some t ->
  lookup x valuation1 = Some v ∧ type_satisfied statics valuation1 v t.
Proof.
  intros Hstart Hscope Hfind.
  destruct
    (proj1 (starts_parts good' tenv1 statics ((x, v) :: vars) valuation1)
       Hstart)
    as (_ & Hsat & Hagrees & _).
  assert (Hx : lookup x valuation1 = Some v).
  { rewrite (Hagrees x Hscope). cbn. rewrite Pos.eqb_refl. reflexivity. }
  split; [exact Hx | ].
  exact
    (found_type_holds statics valuation1 tenv1 x found_at t v Hsat Hfind Hx).
Qed.

(* ======================================================================== *)
(* The defining expression                                                  *)
(* ======================================================================== *)

Theorem reified_simple_does_as : reified_simple_does_as_statement.
Proof.
  intros good good' tenv tenv1 x kind d found_at t s Hlet Hscope Hfind Honly
    Hother Hterms Hheap statics hp hp' rd rd' vars valuation v Hstart Hrange
    Hrun Hkind.
  destruct
    (Hlet statics hp hp' rd rd' vars valuation v Hstart Hrange Hrun Hkind)
    as (valuation1 & Hstart1).
  destruct
    (variable_at_start good' tenv1 statics vars valuation1 x v found_at t
       Hstart1 Hscope Hfind)
    as (_ & Hhas).
  destruct
    (proj1 (starts_parts good' tenv1 statics ((x, v) :: vars) valuation1)
       Hstart1)
    as (_ & Hsat & Hagrees & _).
  pose proof (Honly statics valuation1 v Hsat Hhas) as Hvalue.
  assert (Hs : eval_simple vars s = Some v).
  { destruct s as [y | sym | c]; cbn in Hvalue |- *;
      [ | exact Hvalue | exact Hvalue].
    rewrite (Hagrees y Hterms) in Hvalue. cbn in Hvalue.
    destruct (Pos.eqb y x) eqn:Hyx; [ | exact Hvalue].
    apply Pos.eqb_eq in Hyx. subst y. exfalso. exact (Hother eq_refl). }
  rewrite (exec_named_same_heap statics hp hp' rd rd' vars d v Hheap Hrun).
  rewrite (exec_named_keeps_reads statics hp hp' rd rd' vars d v Hrun).
  unfold exec_named. cbn. rewrite Hs. reflexivity.
Qed.

Theorem reified_invalid_no_value : reified_invalid_no_value_statement.
Proof.
  intros good good' tenv tenv1 x kind d found_at t Hlet Hscope Hfind Hnone
    statics hp hp' rd rd' vars valuation v Hstart Hrange Hrun Hkind.
  destruct
    (Hlet statics hp hp' rd rd' vars valuation v Hstart Hrange Hrun Hkind)
    as (valuation1 & Hstart1).
  destruct
    (variable_at_start good' tenv1 statics vars valuation1 x v found_at t
       Hstart1 Hscope Hfind)
    as (_ & Hhas).
  destruct
    (proj1 (starts_parts good' tenv1 statics ((x, v) :: vars) valuation1)
       Hstart1)
    as (_ & Hsat & _).
  exact (Hnone statics valuation1 v Hsat Hhas).
Qed.

(* ======================================================================== *)
(* The environment after the equation                                       *)
(* ======================================================================== *)

Theorem equation_keeps_start : equation_keeps_start_statement.
Proof.
  intros good' tenv1 tenv2 statics vars valuation1 valuation2 Hstart Hterms
    Hext Hsat2 Hgood2.
  destruct (proj1 (starts_parts good' tenv1 statics vars valuation1) Hstart)
    as (Hbound & _ & Hagrees & _).
  assert (Hscope : ∀ y : variable,
            in_scope_in_terms tenv2 y -> in_scope_in_terms tenv1 y).
  { intros y Hy. unfold in_scope_in_terms in Hy |- *.
    change
      (Typing_env.mem_simple (Some Name_mode.normal) tenv1 (Var y) = true).
    rewrite <- (Hterms (Var y)). exact Hy. }
  apply (proj2 (starts_parts good' tenv2 statics vars valuation2)).
  split; [ | split; [exact Hsat2 | split; [ | exact Hgood2]]].
  - intros y Hy. exact (Hbound y (Hscope y Hy)).
  - intros y Hy.
    rewrite (Hext y (mem_at_a_mode tenv1 Name_mode.normal (Name_var y)
                       (Hscope y Hy))).
    exact (Hagrees y (Hscope y Hy)).
Qed.

(* The alias type of a simple has no name under a [Get_tag]
   relation. *)
Lemma alias_no_tag_names (k : flambda_kind) (s : simple) :
  tag_names (alias_type_of k s) = [].
Proof. destruct k as [ | n | | ]; [ | destruct n | | ]; reflexivity. Qed.

Theorem let_starts_after_alias : let_starts_after_alias_statement.
Proof.
  intros good good' tenv tenv1 tenv2 x kind d found_at t s Hlet Hscope Hfind
    Honly Hvalid Hkept Hterms Hok statics hp hp' rd rd' vars valuation v
    Hstart Hrange Hrun Hkind.
  destruct
    (Hlet statics hp hp' rd rd' vars valuation v Hstart Hrange Hrun Hkind)
    as (valuation1 & Hstart1).
  destruct
    (variable_at_start good' tenv1 statics vars valuation1 x v found_at t
       Hstart1 Hscope Hfind)
    as (Hx & Hhas).
  destruct
    (proj1 (starts_parts good' tenv1 statics ((x, v) :: vars) valuation1)
       Hstart1)
    as (_ & Hsat & _ & Hgood).
  destruct (Hvalid tenv1 statics valuation1 Hgood) as (Hstatics & Htags).
  assert (Halias : type_satisfied statics valuation1 v
                     (alias_type_of (FlambdaTypeGrammar.kind t) s)).
  { apply (proj2 (alias_satisfied statics valuation1 v _ s)).
    split; [exact (Honly statics valuation1 v Hsat Hhas) | ].
    exact (type_satisfied_kind statics valuation1 v t Hhas). }
  assert (Hnotags : type_tags_of_blocks valuation1
                      (alias_type_of (FlambdaTypeGrammar.kind t) s)).
  { intros n w Hin. rewrite alias_no_tag_names in Hin. destruct Hin. }
  destruct (Hok statics valuation1 v Hstatics Hsat Htags Hnotags Hx Halias)
    as (valuation2 & Hext & Hsat2 & Htags2).
  exists valuation2.
  apply (equation_keeps_start good' tenv1 tenv2 statics ((x, v) :: vars)
           valuation1 valuation2 Hstart1 Hterms Hext Hsat2).
  exact (Hkept tenv2 statics valuation1 valuation2 Hgood Hext Hsat2 Htags2).
Qed.
