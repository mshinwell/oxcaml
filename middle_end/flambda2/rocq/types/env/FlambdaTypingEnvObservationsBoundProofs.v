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



(* Proofs of the statements of FlambdaTypingEnvObservationsBoundSpec.v.
   Nothing here needs review.

   A well-formed environment has an entry for a variable only if one of
   its levels defines it, and for a symbol only if the symbol is
   defined. The observations carry the earlier levels, the variables of
   the current level and the defined symbols from [t] to [t0]. *)

From Stdlib Require Import ZArith List Bool Permutation.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaBindingTime FlambdaCodeAgeRelation FlambdaEnvAliases
  FlambdaTypingEnv FlambdaTypingEnvInvariantSpec
  FlambdaTypingEnvInvariantProofs FlambdaTypingEnvObservationsSpec
  FlambdaTypingEnvObservationsBoundSpec.
Import ListNotations.

(* [among] is membership in the list. *)
Lemma among_iff_in (m : positive) (l : list positive) :
  among m l = true <-> m ∈ l.
Proof.
  unfold among. rewrite existsb_exists. split.
  - intros (m' & Hin & Heq). apply Pos.eqb_eq in Heq. subst m'. exact Hin.
  - intros Hin. exists m. split; [ exact Hin | apply Pos.eqb_refl ].
Qed.

(* [t0] has no earlier level and [t] is well formed. A variable that
   has an entry in [t] is defined by the current level of [t] and by
   that of [t0]. *)
Lemma one_level_binds_only_defined_variables (P : name -> Prop)
    (t0 t : Typing_env.t) (x : variable) :
  same_observations_on P t0 t ->
  Typing_env.prev_levels t0 = [] ->
  typing_env_well_formed t = true ->
  (Typing_env.mem None t (Name_var x) = true
   \/ Keyed.lookup name_eqb (Name_var x) (Typing_env.names_to_types t)
      <> None) ->
  is_bound x
    (Typing_env_level.defined_vars
       (Typing_env.One_level.level (Typing_env.current_level t)))
  = true
  /\ is_bound x
       (Typing_env_level.defined_vars
          (Typing_env.One_level.level (Typing_env.current_level t0)))
     = true.
Proof.
  intros Hsame Hprev0 Hwf Hentry.
  unfold same_observations_on in Hsame. cbv zeta in Hsame.
  destruct Hsame
    as (_ & _ & _ & _ & _ & _ & _ & _ & Hprev & _ & Hvars & _).
  apply typing_env_well_formed_iff in Hwf.
  destruct Hwf as [_ [[_ [_ [_ [_ [_ [_ Hdefined]]]]]] _]].
  assert (Hlookup :
    ∃ (ty : flambda_type)
      (binding_time_and_mode : Binding_time.With_name_mode.t),
      Keyed.lookup name_eqb (Name_var x) (Typing_env.names_to_types t)
      = Some (ty, binding_time_and_mode)).
  { destruct Hentry as [Hmem | Hnone].
    - apply (proj1 (mem_var_lookup t x)). exact Hmem.
    - destruct (Keyed.lookup name_eqb (Name_var x)
                  (Typing_env.names_to_types t))
        as [[ty btm] | ]; [ | contradiction ].
      exists ty, btm. reflexivity. }
  destruct Hlookup as (ty & btm & Hlookup).
  destruct (Hdefined x ty btm Hlookup) as (level & Hlevel & Hbound).
  unfold all_levels in Hlevel. rewrite <- Hprev, Hprev0 in Hlevel.
  cbn [map In] in Hlevel.
  destruct Hlevel as [<- | []].
  split; [ exact Hbound | ].
  unfold is_bound in Hbound |- *. rewrite Hvars. exact Hbound.
Qed.

(* [t] is well formed. A symbol that has an entry in [t] is among the
   defined symbols of [t] and of [t0]. *)
Lemma entries_only_of_defined_symbols (P : name -> Prop)
    (t0 t : Typing_env.t) (m : symbol) :
  same_observations_on P t0 t ->
  typing_env_well_formed t = true ->
  Keyed.lookup name_eqb (Name_symbol m) (Typing_env.names_to_types t)
  <> None ->
  among m (Typing_env.defined_symbols t) = true
  /\ among m (Typing_env.defined_symbols t0) = true.
Proof.
  intros Hsame Hwf Hentry.
  unfold same_observations_on in Hsame. cbv zeta in Hsame.
  destruct Hsame
    as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hsymbols & _).
  apply typing_env_well_formed_iff in Hwf.
  destruct Hwf as [[_ [_ [_ [_ [Hdefined _]]]]] _].
  destruct (Keyed.lookup name_eqb (Name_symbol m)
              (Typing_env.names_to_types t))
    as [[ty btm] | ] eqn:Hlookup; [ | contradiction ].
  pose proof (Hdefined m ty btm Hlookup) as Hamong.
  split; [ exact Hamong | ].
  apply among_iff_in. apply among_iff_in in Hamong.
  apply (Permutation_in _ (Permutation_sym Hsymbols)). exact Hamong.
Qed.

(* A variable that the current level
   of [t0] does not define has no entry in [t]. *)
Theorem undefined_variable_not_bound : undefined_variable_not_bound_statement.
Proof.
  intros P t0 t x Hsame Hprev0 Hwf Hunbound.
  assert (Hnot :
    ~ (Typing_env.mem None t (Name_var x) = true
       \/ Keyed.lookup name_eqb (Name_var x) (Typing_env.names_to_types t)
          <> None)).
  { intros Hentry.
    destruct (one_level_binds_only_defined_variables P t0 t x Hsame Hprev0
                Hwf Hentry) as [_ Hbound].
    congruence. }
  split.
  - destruct (Typing_env.mem None t (Name_var x)); [ | reflexivity ].
    exfalso. apply Hnot. left. reflexivity.
  - destruct (Keyed.lookup name_eqb (Name_var x)
                (Typing_env.names_to_types t)); [ | reflexivity ].
    exfalso. apply Hnot. right. discriminate.
Qed.

(* A symbol that [t0] does not define
   has no entry in [t]. *)
Theorem undefined_symbol_not_bound : undefined_symbol_not_bound_statement.
Proof.
  intros P t0 t m Hsame Hwf Hundefined.
  destruct (Keyed.lookup name_eqb (Name_symbol m)
              (Typing_env.names_to_types t)) eqn:Hlookup; [ | reflexivity ].
  exfalso.
  assert (Hentry :
    Keyed.lookup name_eqb (Name_symbol m) (Typing_env.names_to_types t)
    <> None) by (rewrite Hlookup; discriminate).
  destruct (entries_only_of_defined_symbols P t0 t m Hsame Hwf Hentry)
    as [_ Hamong].
  congruence.
Qed.
