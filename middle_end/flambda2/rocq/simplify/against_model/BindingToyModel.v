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


(* THE MODEL'S SIDE OF THE TOY OF SimplifyBindingJointExample.v: what
   the model's definition of a variable has, of an environment that
   has the model's invariant and no name under a [Get_tag] relation;
   and ONE INSTANCE of the nine premises of the binding theorem that
   are of the model alone ([binding_model_premises],
   SimplifyBindingMachineSpec.v). A CLOSED FILE OF THE MODEL: no
   machine, no state and no call is in it. NOT A RESULT ABOUT THE
   COMPILER.

   THE INSTANCE ([toy_model_premises]): the model's empty environment;
   the variable [x0], which it has not; the unknown type of the kind
   of the naked immediates; the defining expression that is the
   constant 7 of that kind, which runs to that constant. The property
   of a start ([toy_good]) is what [good_valid] asks, and no more; the
   property after ([toy_good']) holds of everything, so
   [good_kept_by_binding] asks nothing of it.

   This file follows no file of the compiler. *)

From Stdlib Require Import ZArith Bool List Arith.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec FlambdaValueSpec FlambdaHeapSpec FlambdaSemanticsSpec
  FlambdaClosuresSpec FlambdaImportsSpec.
From OxCamlFlambda2Types Require Import FlambdaBindingTime
  FlambdaTypeGrammar FlambdaEnvAliases FlambdaEnvAliasesSpec
  FlambdaEnvAliasesProofs FlambdaTypeMeaningSpec FlambdaTypeMeaningProofs
  FlambdaTypingEnv FlambdaTypingEnvSpec FlambdaTypingEnvInvariantSpec
  FlambdaTypingEnvInvariantProofs FlambdaTypingEnvKindedSpec
  FlambdaTypingEnvKindedProofs FlambdaTypingEnvOperationsSpec
  FlambdaTypingEnvOperationsProofs FlambdaMeetEnv FlambdaMeetSpec
  FlambdaMeetEnvSpec FlambdaMeetEnvProofs FlambdaMeetKeepsSpec.
From SimplifyAgainstModel Require Import FlambdaModelTagsSpec
  FlambdaModelExitsSpec FlambdaModelPrimitiveRunsSpec
  FlambdaModelPrimitiveRunsProofs SimplifyBindingSpec
  SimplifyUnaryBindsProofs SimplifyDefinitionsMachineSpec
  SimplifyBindingMachineSpec.
Import ListNotations.

Module MM := FlambdaBindingTime.Name_mode.

(* ======================================================================== *)
(* 1. The definition of a variable                                          *)
(* ======================================================================== *)

(* No type of the environment has a name under a [Get_tag] relation. *)
Definition tag_free (tenv : Typing_env.t) : Prop :=
  forall (n : name) (ty : flambda_type)
    (mode : Binding_time.With_name_mode.t),
    Keyed.lookup name_eqb n (Typing_env.names_to_types tenv)
    = Some (ty, mode) ->
    tag_names ty = [].

(* The name mode of a boolean. *)
Definition mode_of (b : bool) : MM.t :=
  if b then MM.normal else MM.in_types.

Lemma tag_names_unknown (k : flambda_kind) : tag_names (unknown k) = [].
Proof. destruct k as [ | [] | | ]; reflexivity. Qed.

(* The definition of a variable is free of tags where the environment
   is. *)
Lemma defined_tag_free (tenv : Typing_env.t) (x : variable)
    (k : flambda_kind) :
  tag_free tenv -> tag_free (variable_defined tenv x k).
Proof.
  intros Htf n ty mode Hl. unfold variable_defined in Hl.
  rewrite add_variable_definition_lookup in Hl.
  destruct (name_eqb n (Name_var x)).
  - injection Hl as <- _. apply tag_names_unknown.
  - exact (Htf n ty mode Hl).
Qed.

(* An environment that is free of tags asks nothing of a valuation. *)
Lemma tag_free_tags (valuation : env) (tenv : Typing_env.t) :
  tag_free tenv -> tags_of_blocks valuation tenv.
Proof.
  intros Htf n ty mode Hl x w Hx. rewrite (Htf n ty mode Hl) in Hx.
  destruct Hx.
Qed.

(* The definition loses no valuation. *)
Lemma defined_ok (tenv : Typing_env.t) (x : variable) (k : flambda_kind) :
  typing_env_invariant tenv ->
  tag_free tenv ->
  Typing_env.mem None tenv (Name_var x) = false ->
  forall (statics : static_env) (valuation : env) (v : value),
    typing_env_satisfied_strictly statics valuation tenv ->
    kind_of_value v = k ->
    typing_env_satisfied_strictly statics ((x, v) :: valuation)
      (variable_defined tenv x k)
    /\ (tags_of_blocks valuation tenv ->
        tags_of_blocks ((x, v) :: valuation) (variable_defined tenv x k)).
Proof.
  intros [Hwf _] Htf Hmem statics valuation v Hsat Hkind. split.
  - exact (add_variable_definition_satisfied_bind (fun _ => False) statics
             valuation tenv x k MM.normal v Hsat
             (well_formed_not_mentioned tenv x Hwf Hmem) Hkind).
  - intros _. apply tag_free_tags. exact (defined_tag_free tenv x k Htf).
Qed.

(* The definition keeps an environment of which [typing_env_fits] holds. *)
Lemma defined_kept (tenv : Typing_env.t) (x : variable) (k : flambda_kind) :
  Typing_env.mem None tenv (Name_var x) = false ->
  typing_env_fits tenv ->
  typing_env_kept tenv (variable_defined tenv x k).
Proof.
  intros Hmem Hfits.
  destruct (add_variable_definition_keeps (Meet_env.create tenv) x k
              MM.normal Hfits Hmem) as [Hext Hfits'].
  pose proof (meet_env_extends_tenv _ _ Hext) as Htenv.
  change (tenv_extends tenv (variable_defined tenv x k)) in Htenv.
  split; [exact Hfits' | ]. split; [ | split].
  - intros ty Hty. exact (tenv_extends_type_fits _ _ ty Htenv Hty).
  - exact (proj1 (proj2 (proj2 (proj2 (proj2 Htenv))))).
  - intros n Hn. exact (tenv_extends_mem _ _ n Htenv Hn).
Qed.

(* THE FOUR PROPERTIES TOGETHER ([definition_holds],
   SimplifyDefinitionsMachineSpec.v), of the model's definition. *)
Lemma defined_holds (tenv : Typing_env.t) (x : variable) (k : flambda_kind) :
  typing_env_invariant tenv ->
  tag_free tenv ->
  Typing_env.mem None tenv (Name_var x) = false ->
  definition_holds tenv x k (variable_defined tenv x k).
Proof.
  intros Hinv Htf Hmem. split; [ | split; [ | split]].
  - exact (defined_ok tenv x k Hinv Htf Hmem).
  - intro s. reflexivity.
  - intro n. reflexivity.
  - intro Hfits. exact (defined_kept tenv x k Hmem Hfits).
Qed.

(* ======================================================================== *)
(* 2. The values of the instance                                            *)
(* ======================================================================== *)

Definition x0 : variable := 1%positive.

(* A second variable of the model, for a state of another history. *)
Definition x1 : variable := 2%positive.

Definition kni : flambda_kind := Naked_number Kind_naked_immediate.

Lemma create_tag_free : tag_free Typing_env.create.
Proof. intros n ty mode Hl. destruct n; discriminate Hl. Qed.

Lemma create_fits : typing_env_fits Typing_env.create.
Proof.
  split; [exact create_invariant | ].
  split; [exact create_types_well_formed | ].
  split; [exact create_kinded | ].
  split; [exact create_equations_kinded | ].
  intros _ n ty mode Hl. destruct n; discriminate Hl.
Qed.

(* The property of a start: what [good_valid] asks. *)
Definition toy_good (tenv : Typing_env.t) (statics : static_env)
    (valuation : env) : Prop :=
  statics_valid statics /\ tags_of_blocks valuation tenv.

(* The property after: it holds of everything. *)
Definition toy_good' (_ : Typing_env.t) (_ : static_env) (_ : env) : Prop :=
  True.

(* The defining expression: the constant 7 of the naked immediates. *)
Definition toy_d : named := Simple (Const (Naked_immediate 7)).

(* THE NINE PREMISES OF THE MODEL ALONE HOLD of the empty environment,
   the variable [x0], the unknown type of the naked immediates and
   that expression. *)
Lemma toy_model_premises :
  binding_model_premises toy_good toy_good' Typing_env.create x0 (unknown kni)
    toy_d.
Proof.
  split; [reflexivity | ]. split; [reflexivity | ].
  split; [exact create_fits | ].
  split; [exact (unknown_fits Typing_env.create kni) | ].
  split.
  { intros y Hy. rewrite free_variables_unknown in Hy. destruct Hy. }
  split.
  { intros statics hp hp' rd rd' vars v _ Hrun. unfold toy_d in Hrun.
    rewrite exec_named_simple in Hrun. cbn in Hrun.
    injection Hrun as <- _ _.
    apply (proj2 (unknown_satisfied statics vars _ kni)). reflexivity. }
  split; [intros tenv statics valuation H; exact H | ].
  split.
  { intros statics hp hp' rd rd' vars valuation v _ _ _ x w Hx.
    rewrite tag_names_unknown in Hx. destruct Hx. }
  intros tenv' statics hp hp' rd rd' vars valuation valuation' v _ _ _ _ _ _
    _.
  exact I.
Qed.
