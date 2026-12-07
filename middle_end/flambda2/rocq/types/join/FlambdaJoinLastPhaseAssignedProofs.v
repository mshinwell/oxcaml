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

(* The proof of the statement of FlambdaJoinLastPhaseAssignedSpec.v:
   [last_phase_satisfied_completed] (FlambdaJoinLastPhaseCompletedProofs.v)
   at the valuation [tv ++ assign]. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaContainerTypesSpec
  FlambdaContainerTypesProofs FlambdaSemanticsSpec FlambdaClosuresSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaTypeMeaningProofs FlambdaTypeWellFormedSpec
  FlambdaBindingTime FlambdaTypingEnv FlambdaTypingEnvSpec
  FlambdaTypingEnvInvariantSpec FlambdaTypingEnvKindedSpec FlambdaJoinEnv
  FlambdaJoinSpec FlambdaJoinEnvSpec FlambdaJoinStateSpec
  FlambdaJoinDefineSpec FlambdaJoinDefineProofs FlambdaJoinFitsSpec
  FlambdaJoinAddsSpec FlambdaJoinAddsProofs FlambdaJoinKindsSpec
  FlambdaJoinNamesSpec FlambdaTypeAliasKindsSpec FlambdaMeetGrammar
  FlambdaMeetEnv FlambdaMeet FlambdaMeetSpec FlambdaMeetEnvSpec
  FlambdaJoinMeet FlambdaJoinMeetSpec.
From OxCamlFlambda2Types Require Import
  FlambdaJoinLastPhaseCompletedSpec FlambdaJoinLastPhaseCompletedProofs
  FlambdaJoinLastPhaseAssignedSpec.
Import ListNotations.

(* A value that [tv] gives a name, [tv ++ assign] gives it. *)
Lemma value_of_name_app (tv assign : env) (n : name) (v : value) :
  value_of_name tv n = Some v -> value_of_name (tv ++ assign) n = Some v.
Proof.
  destruct n as [x | sym]; unfold value_of_name;
    cbn [simple_of_name eval_simple]; [ | tauto ].
  rewrite lookup_app. intros ->. reflexivity.
Qed.

(* A list of equations, true at [tv] where its names have values, of
   which each name without a value in [tv] has, at [tv ++ assign], a
   value of the type of its equation there, is satisfied at
   [tv ++ assign]. *)
Lemma equations_satisfied_assigned (statics : static_env) (tv assign : env)
    (equations added : list (name * flambda_type)) :
  equations_true_at statics tv equations ->
  (∀ (n : name) (ty : flambda_type),
     (n, ty) ∈ equations -> (n, ty) ∈ added) ->
  (∀ (n : name) (ty : flambda_type),
     (n, ty) ∈ added ->
     value_of_name tv n = None ->
     ∃ v : value,
       value_of_name (tv ++ assign) n = Some v
       ∧ type_satisfied statics (tv ++ assign) v ty) ->
  env_extension_satisfied statics (tv ++ assign) (Env_extension equations).
Proof.
  intros Htrue Hsub Hassigned.
  apply equations_true_with_values.
  - intros n ty v Hin Hv.
    destruct (value_of_name tv n) as [w | ] eqn:Htv.
    + (* A name with a value in [tv]: the equation is true there. *)
      rewrite (value_of_name_app tv assign n w Htv) in Hv.
      injection Hv as <-.
      apply (type_satisfied_monotone statics tv (tv ++ assign));
        [ | exact (Htrue n ty w Hin Htv) ].
      intros x w' _ Hw'. rewrite lookup_app, Hw'. reflexivity.
    + (* A name without one: [assign] gives it its value. *)
      destruct (Hassigned n ty (Hsub n ty Hin) Htv) as [w [Hw Hsat]].
      rewrite Hv in Hw. injection Hw as <-. exact Hsat.
  - intros n ty Hin.
    destruct (value_of_name tv n) as [w | ] eqn:Htv.
    + exists w. exact (value_of_name_app tv assign n w Htv).
    + destruct (Hassigned n ty (Hsub n ty Hin) Htv) as [w [Hw _]].
      exists w. exact Hw.
Qed.

Theorem last_phase_satisfied_assigned : last_phase_satisfied_assigned_statement.
Proof.
  intros tenv fuel source s relations mh menv menv1 target kept equations
    relation_equations definitions index use statics valuation Htrue
    Hrelations Hnonempty Hscoped Hstate Hinvariant Henvs Hsymbols HX HR
    Hsource Hfits Hnames Hadds defined menv0 Hrest Hmh Hsound Hadd1 Hadd2
    Huse Hstatics Hsat_source Hsat_use Htags Haliases Hscrutinees tv
    [assign [Hunknown [Hkinds Hassigned]]].
  destruct (last_phase_adds_true tenv fuel source s relations kept equations
              relation_equations definitions Htrue Hstate Henvs Hrelations
              Hnonempty Hadds index use statics valuation Huse Hsat_use Htags
              Haliases Hscrutinees) as [Htrue1 [Htrue2 _]].
  fold tv in Htrue1, Htrue2.
  apply (last_phase_satisfied_completed tenv fuel source s relations mh menv
           menv1 target kept equations relation_equations definitions index
           use statics valuation Htrue Hrelations Hnonempty Hscoped Hstate
           Hinvariant Henvs Hsymbols HX HR Hsource Hfits Hnames Hadds Hrest
           Hmh Hsound Hadd1 Hadd2 Huse Hstatics Hsat_source Hsat_use Htags
           Haliases Hscrutinees).
  (* The completion is [tv ++ assign]. *)
  exists (tv ++ assign).
  split; [ split; [ | split ] | split ].
  - intros x v Hv. fold tv in Hv. rewrite lookup_app, Hv. reflexivity.
  - intros x Hx. fold tv. rewrite lookup_app.
    destruct (lookup x tv) as [v | ]; [ reflexivity | exact (Hunknown x Hx) ].
  - intros x k v Hin Hnone Hv. fold tv in Hnone.
    rewrite lookup_app, Hnone in Hv.
    exact (Hkinds x k v Hin Hv).
  - apply (equations_satisfied_assigned statics tv assign equations
             (equations ++ relation_equations) Htrue1); [ | exact Hassigned ].
    intros n ty Hin. exact (in_or_app _ _ _ (or_introl Hin)).
  - apply (equations_satisfied_assigned statics tv assign relation_equations
             (equations ++ relation_equations) Htrue2); [ | exact Hassigned ].
    intros n ty Hin. exact (in_or_app _ _ _ (or_intror Hin)).
Qed.
