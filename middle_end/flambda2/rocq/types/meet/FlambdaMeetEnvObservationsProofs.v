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




(* Proofs of the statements of FlambdaMeetEnvObservationsSpec.v.
   Nothing here needs review.

   Each step is a sequence of functions of [Typing_env] whose laws are
   in FlambdaTypingEnvObservationsKeptProofs.v. The answers of the
   equations come from the theorems of the meet that give them for one
   environment, applied at the two environments; the premises at the
   second environment come from the observations. *)

From Stdlib Require Import ZArith List Bool Lia Permutation.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec FlambdaContainerTypesProofs.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeGrammarProofs FlambdaBindingTime FlambdaCodeAgeRelation
  FlambdaEnvAliases FlambdaEnvAliasesSpec FlambdaEnvAliasesProofs
  FlambdaTypingEnv FlambdaMeetGrammar FlambdaExpandHead FlambdaMeetEnv
  FlambdaMeet FlambdaMeetSpec FlambdaMeetDepthSpec
  FlambdaTypingEnvObservationsSpec FlambdaTypingEnvObservationsProofs
  FlambdaTypingEnvObservationsKeptSpec FlambdaTypingEnvObservationsKeptProofs
  FlambdaTypingEnvAfterAliasSpec FlambdaTypingEnvAfterAliasProofs
  FlambdaMeetEnvAliasToSymbolSpec FlambdaMeetEnvAliasStepSpec
  FlambdaMeetEnvAliasStepProofs FlambdaMeetEnvAliasOfBlockSpec
  FlambdaMeetEnvAliasOfBlockProofs FlambdaMeetEnvUnknownOfNewVariableSpec
  FlambdaMeetEnvUnknownOfNewVariableProofs FlambdaMeetEnvObservationsSpec.
Import ListNotations.

(* ======================================================================== *)
(* A new variable made an alias of a symbol                                 *)
(* ======================================================================== *)

(* After the definition of [x], the name mode stored for [x] is the one
   it was defined with, on any environment. *)
Lemma mode_after_add_variable_definition (t : Typing_env.t) (x : variable)
    (k : flambda_kind) (mode : Name_mode.t) :
  Aliases.compute_name_mode_unscoped
    (Typing_env.names_to_types (Typing_env.add_variable_definition t x k mode))
    (Var x)
  = mode.
Proof.
  unfold Aliases.compute_name_mode_unscoped,
    Aliases.binding_time_and_name_mode.
  cbn. rewrite Pos.eqb_refl. reflexivity.
Qed.

Theorem alias_step_of_new_variable_same_observations :
  alias_step_of_new_variable_same_observations_statement.
Proof.
  intros P t1 t2 t1' x k m Hsame (r1 & Hadd & Hdemoted & Hcanonical & ->).
  pose proof (add_variable_definition_same_observations P t1 t2 x k
                Name_mode.normal Hsame) as Hdefined.
  destruct (add_alias_variable_symbol_same_observations P
              (Typing_env.add_variable_definition t1 x k Name_mode.normal)
              (Typing_env.add_variable_definition t2 x k Name_mode.normal)
              x m r1 Hdefined
              (eq_trans (mode_after_add_variable_definition _ _ _ _)
                 (eq_sym (mode_after_add_variable_definition _ _ _ _)))
              Hadd)
    as (r2 & Hadd2 & Hdemoted2 & Hcanonical2 & Hafter).
  exists (Typing_env.replace_equation (Typing_env.add_alias_result_t r2)
            (Name_var x) (alias_type_of k (Symbol m))).
  split.
  - exists r2. split; [ exact Hadd2 | ].
    split; [ rewrite Hdemoted2; exact Hdemoted | ].
    split; [ rewrite Hcanonical2; exact Hcanonical | reflexivity ].
  - apply replace_equation_same_observations. exact Hafter.
Qed.


(* ======================================================================== *)
(* The equation of that step                                                *)
(* ======================================================================== *)

(* The premise that [Var x] is its own canonical element is kept by the
   relation, by part 6 alone. *)
Lemma canonical_variable_same (P : name -> Prop) (t1 t2 : Typing_env.t)
    (x : variable) :
  same_observations_on P t1 t2 ->
  Typing_env.get_canonical_simple_ignoring_name_mode t1 (Var x)
  = Typing_env.get_canonical_simple_ignoring_name_mode t2 (Var x).
Proof.
  intros Hsame.
  unfold_same_observations_in Hsame.
  destruct Hsame as (_ & _ & _ & _ & _ & Hpart6 & _).
  exact (canonical_simple_of_canonical_elements t1 t2 Hpart6 (Name_var x)).
Qed.

(* The canonical element of [Symbol m] is the same in two environments
   with the same observations, by part 6 alone. *)
Lemma canonical_symbol_same (P : name -> Prop) (t1 t2 : Typing_env.t)
    (m : symbol) :
  same_observations_on P t1 t2 ->
  Typing_env.get_canonical_simple_ignoring_name_mode t1 (Symbol m)
  = Typing_env.get_canonical_simple_ignoring_name_mode t2 (Symbol m).
Proof.
  intros Hsame.
  unfold_same_observations_in Hsame.
  destruct Hsame as (_ & _ & _ & _ & _ & Hpart6 & _).
  exact (canonical_simple_of_canonical_elements t1 t2 Hpart6 (Name_symbol m)).
Qed.

(* [simple_type_found] at a symbol that has [P] is carried from [t1] to
   [t2] by part 1. *)
Lemma simple_type_found_symbol_same (P : name -> Prop) (t1 t2 : Typing_env.t)
    (k : flambda_kind) (m : symbol) :
  same_observations_on P t1 t2 -> P (Name_symbol m) ->
  simple_type_found t1 k (Symbol m) -> simple_type_found t2 k (Symbol m).
Proof.
  intros Hsame Hm (ty & e & Hf & He & Hd).
  exists ty, e. split; [ | split; assumption ].
  rewrite <- (find_same_observations P t1 t2 _ (Some k) Hsame Hm). exact Hf.
Qed.

(* If the premises of types_add_equation_alias_of_new_variable, at
   [s = Symbol m], hold of [t1], they hold of [t2]; the environments
   that the theorem answers have the same observations. The relation is
   asked of the names that have [P], and [P] is asked of [Name_var x]
   (the premise that [x] has no entry) and of [Name_symbol m] (the
   premise [simple_type_found]). *)
Lemma alias_of_new_variable_conditions_same_observations
    (P : name -> Prop) (t1 t2 : Typing_env.t) (x : variable)
    (k : flambda_kind) (m : symbol) (r1 : Typing_env.add_alias_result) :
  same_observations_on P t1 t2 ->
  P (Name_var x) -> P (Name_symbol m) ->
  Typing_env.is_bottom t1 = false ->
  Keyed.lookup name_eqb (Name_var x) (Typing_env.names_to_types t1) = None ->
  Typing_env.get_canonical_simple_ignoring_name_mode t1 (Var x) = Var x ->
  Typing_env.get_canonical_simple_ignoring_name_mode t1 (Symbol m)
  = Symbol m ->
  Typing_env.add_alias
    (Typing_env.add_variable_definition t1 x k Name_mode.normal) (Var x)
    (Symbol m)
  = Some (Ok r1) ->
  Typing_env.demoted_name r1 = Name_var x ->
  Typing_env.canonical_element r1 = Symbol m ->
  simple_type_found t1 k (Symbol m) ->
  ∃ r2 : Typing_env.add_alias_result,
    Typing_env.is_bottom t2 = false
    ∧ Keyed.lookup name_eqb (Name_var x) (Typing_env.names_to_types t2)
      = None
    ∧ Typing_env.get_canonical_simple_ignoring_name_mode t2 (Var x) = Var x
    ∧ Typing_env.get_canonical_simple_ignoring_name_mode t2 (Symbol m)
      = Symbol m
    ∧ Typing_env.add_alias
        (Typing_env.add_variable_definition t2 x k Name_mode.normal) (Var x)
        (Symbol m)
      = Some (Ok r2)
    ∧ Typing_env.demoted_name r2 = Name_var x
    ∧ Typing_env.canonical_element r2 = Symbol m
    ∧ simple_type_found t2 k (Symbol m)
    ∧ same_observations_on P
        (Typing_env.replace_equation (Typing_env.add_alias_result_t r1)
           (Name_var x) (alias_type_of k (Symbol m)))
        (Typing_env.replace_equation (Typing_env.add_alias_result_t r2)
           (Name_var x) (alias_type_of k (Symbol m))).
Proof.
  intros Hsame Hx Hm Hbottom Hunbound Hcx Hcm Hadd Hdemoted Hcanonical Hfound.
  destruct (alias_step_of_new_variable_same_observations P t1 t2
              (Typing_env.replace_equation (Typing_env.add_alias_result_t r1)
                 (Name_var x) (alias_type_of k (Symbol m)))
              x k m Hsame
              (ex_intro _ r1 (conj Hadd (conj Hdemoted (conj Hcanonical
                 eq_refl)))))
    as (t2' & (r2 & Hadd2 & Hdemoted2 & Hcanonical2 & ->) & Hafter).
  exists r2.
  pose proof Hsame as Hsame'. unfold_same_observations_in Hsame'.
  destruct Hsame' as (Hpart1 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ &
    _ & _ & Hpart16 & _).
  split; [ rewrite <- Hpart16; exact Hbottom | ].
  split.
  { apply variable_entry_find. rewrite <- (Hpart1 _ Hx).
    apply variable_entry_find. exact Hunbound. }
  split; [ rewrite <- (canonical_variable_same P t1 t2 x Hsame); exact Hcx | ].
  split; [ rewrite <- (canonical_symbol_same P t1 t2 m Hsame); exact Hcm | ].
  split; [ exact Hadd2 | ].
  split; [ exact Hdemoted2 | ].
  split; [ exact Hcanonical2 | ].
  split;
    [ exact (simple_type_found_symbol_same P t1 t2 k m Hsame Hm Hfound) | ].
  exact Hafter.
Qed.

Theorem alias_equation_of_new_variable_same_observations :
  alias_equation_of_new_variable_same_observations_statement.
Proof.
  intros P t1 t2 join choices fuel x k m r1 Hsame Hx Hm Hfuel Hbottom
    Hunbound Hcx Hcm Hadd Hfound.
  destruct (add_alias_to_symbol_result _ x m r1 Hadd)
    as (Hdemoted & Hcanonical).
  destruct (alias_of_new_variable_conditions_same_observations P t1 t2 x k m
              r1 Hsame Hx Hm Hbottom Hunbound Hcx Hcm Hadd Hdemoted
              Hcanonical Hfound)
    as (r2 & Hbottom2 & Hunbound2 & Hcx2 & Hcm2 & Hadd2 & Hdemoted2 &
        Hcanonical2 & Hfound2 & Hsame_after).
  eexists _, _.
  split;
    [ exact (types_add_equation_alias_of_new_variable join choices fuel t1 x
               k (Symbol m) r1 Hfuel Hbottom Hunbound Hcx Hcm Hadd Hdemoted
               Hcanonical Hfound) | ].
  split;
    [ exact (types_add_equation_alias_of_new_variable join choices fuel t2 x
               k (Symbol m) r2 Hfuel Hbottom2 Hunbound2 Hcx2 Hcm2 Hadd2
               Hdemoted2 Hcanonical2 Hfound2) | ].
  exact Hsame_after.
Qed.

(* ======================================================================== *)
(* The head of a type                                                       *)
(* ======================================================================== *)

(* At the name mode [In_types] the canonical element always may be
   used. *)
Lemma canonical_simple_in_types (t : Typing_env.t) (s : simple) :
  Typing_env.get_canonical_simple_exn t (Some Name_mode.in_types) None s
  = option_map
      (fun _ => Some (canonical_element_of (Typing_env.aliases t) s))
      (Typing_env.binding_time_and_mode_of_simple t s).
Proof.
  unfold Typing_env.get_canonical_simple_exn.
  destruct (Typing_env.binding_time_and_mode_of_simple t s) as [b | ];
    [ | reflexivity ].
  cbn [option_map]. f_equal.
  unfold Aliases.get_canonical_element_exn, canonical_element_of.
  destruct (Aliases.canonical (Typing_env.aliases t) s) as [ | c ].
  - destruct (Binding_time.With_name_mode.name_mode b); reflexivity.
  - cbv beta iota zeta.
    destruct (Aliases.compute_name_mode _ c _); reflexivity.
Qed.

(* Two structures of aliases whose canonical elements answer the same at
   every name give every simple the same canonical element. *)
Lemma canonical_element_of_same (t1 t2 : Typing_env.t) (s : simple) :
  same_lookups name_eqb (Aliases.canonical_elements (Typing_env.aliases t1))
    (Aliases.canonical_elements (Typing_env.aliases t2)) ->
  canonical_element_of (Typing_env.aliases t1) s
  = canonical_element_of (Typing_env.aliases t2) s.
Proof.
  intros Hpart6. unfold canonical_element_of, Aliases.canonical.
  destruct (name_of_simple s) as [n | ]; [ rewrite Hpart6 | ]; reflexivity.
Qed.

(* [expand_head] needs the observations at the name that the type is an
   alias of and at its canonical element. *)
Theorem expand_head_same_observations : expand_head_same_observations_statement.
Proof.
  intros P t1 t2 ty Hsame HP.
  pose proof Hsame as Hsame'.
  unfold_same_observations_in Hsame'.
  destruct Hsame' as (_ & _ & _ & _ & _ & Hpart6 & _).
  unfold expand_head.
  destruct (get_alias_opt ty) as [s | ] eqn:Halias; [ | reflexivity ].
  rewrite !canonical_simple_in_types,
    (btm_of_simple_same_observations P t1 t2 s Hsame
       (fun n Hn => HP s n eq_refl (or_introl Hn))).
  pose proof (fun n Hn => HP s n eq_refl (or_intror Hn)) as Hcanonical.
  rewrite (canonical_element_of_same t1 t2 s Hpart6) in Hcanonical |- *.
  destruct (Typing_env.binding_time_and_mode_of_simple t2 s);
    [ | reflexivity ].
  cbn [option_map].
  unfold expand_head_of_alias_type.
  destruct (canonical_element_of (Typing_env.aliases t2) s) as [x | sym | c];
    [ | | reflexivity ];
    rewrite (find_same_observations P t1 t2 _ _ Hsame (Hcanonical _ eq_refl));
    reflexivity.
Qed.


(* ======================================================================== *)
(* A new variable given the unknown type                                    *)
(* ======================================================================== *)

Theorem unknown_of_new_variable_same_observations :
  unknown_of_new_variable_same_observations_statement.
Proof.
  intros P t1 t2 join choices fuel x k name_mode Hsame Hfuel Hx.
  assert (Hx2 :
    Typing_env.get_canonical_simple_ignoring_name_mode t2 (Var x) = Var x)
    by (rewrite <- (canonical_variable_same P t1 t2 x Hsame); exact Hx).
  split; [ exact Hx2 | ].
  exists (Typing_env.add_variable_definition t1 x k name_mode),
    (Typing_env.add_variable_definition t2 x k name_mode).
  split;
    [ exact (types_add_equation_unknown_of_new_variable join choices fuel t1
               x k name_mode Hfuel Hx) | ].
  split;
    [ exact (types_add_equation_unknown_of_new_variable join choices fuel t2
               x k name_mode Hfuel Hx2) | ].
  exact (add_variable_definition_same_observations P t1 t2 x k name_mode
           Hsame).
Qed.

(* ======================================================================== *)
(* A variable with a block type made an alias of a new symbol               *)
(* ======================================================================== *)

(* A name listed among the aliases of an element in [a1] is listed among
   them in [a2], where the maps of aliases answer the same (parts 7 and
   8). *)
Lemma listed_alias_same (a1 a2 : Aliases.t) (ce : simple) (n : name) :
  same_alias_sets_by_key name_eqb (Aliases.aliases_of_canonical_names a1)
    (Aliases.aliases_of_canonical_names a2) ->
  same_alias_sets_by_key const_eqb (Aliases.aliases_of_consts a1)
    (Aliases.aliases_of_consts a2) ->
  listed_alias a1 ce n -> listed_alias a2 ce n.
Proof.
  intros Hpart7 Hpart8. unfold listed_alias.
  rewrite (mem_same _ _ n (get_aliases_same a1 a2 Hpart7 Hpart8 ce)). auto.
Qed.

(* A name that the aliases of [t2] mention is mentioned by the aliases of
   [t1], where parts 6, 7 and 8 hold. *)
Lemma aliases_mention_same (t1 t2 : Typing_env.t) (n : name) :
  same_lookups name_eqb (Aliases.canonical_elements (Typing_env.aliases t1))
    (Aliases.canonical_elements (Typing_env.aliases t2)) ->
  same_alias_sets_by_key name_eqb
    (Aliases.aliases_of_canonical_names (Typing_env.aliases t1))
    (Aliases.aliases_of_canonical_names (Typing_env.aliases t2)) ->
  same_alias_sets_by_key const_eqb
    (Aliases.aliases_of_consts (Typing_env.aliases t1))
    (Aliases.aliases_of_consts (Typing_env.aliases t2)) ->
  aliases_mention (Typing_env.aliases t2) n ->
  aliases_mention (Typing_env.aliases t1) n.
Proof.
  intros Hpart6 Hpart7 Hpart8 [(ce & D) | [(n' & D) | [(ce & L) | (n' & L)]]];
    unfold aliases_mention, demoted_to in *.
  - left. exists ce. rewrite Hpart6. exact D.
  - right. left. exists n'. rewrite Hpart6. exact D.
  - right. right. left. exists ce.
    exact (listed_alias_same _ _ ce n (same_alias_sets_sym _ _ _ Hpart7)
             (same_alias_sets_sym _ _ _ Hpart8) L).
  - right. right. right. exists n'.
    exact (listed_alias_same _ _ _ n' (same_alias_sets_sym _ _ _ Hpart7)
             (same_alias_sets_sym _ _ _ Hpart8) L).
Qed.

Theorem block_to_new_symbol_then_alias_same_observations :
  block_to_new_symbol_then_alias_same_observations_statement.
Proof.
  intros P t1 t2 join choices fuel x m tag symbols. cbv zeta.
  intros Hsame Hx Hmin Hnothing Hfuel Hm1 Hm2 Hc1 Ha1 Hfind1.
  pose proof Hsame as Hparts. unfold_same_observations_in Hparts.
  destruct Hparts as (_ & _ & _ & _ & _ & Hpart6 & Hpart7 & Hpart8 & _).
  assert (Hc2 :
    Typing_env.get_canonical_simple_ignoring_name_mode t2 (Symbol m)
    = Symbol m)
    by (rewrite <- (canonical_symbol_same P t1 t2 m Hsame); exact Hc1).
  assert (Ha2 : ~ aliases_mention (Typing_env.aliases t2) (Name_var x))
    by (intros Hmention;
        exact (Ha1 (aliases_mention_same t1 t2 _ Hpart6 Hpart7 Hpart8
                      Hmention))).
  assert (Hfind2 :
    Typing_env.find t2 (Name_var x) (Some Value)
    = Some (block_of_symbols tag symbols))
    by (rewrite <- (find_same_observations P t1 t2 _ _ Hsame Hx);
        exact Hfind1).
  split; [ split; [ exact Hc2 | split; [ exact Ha2 | exact Hfind2 ] ] | ].
  pose proof (block_to_new_symbol_then_alias join choices fuel t1 x m tag
                symbols Hnothing Hfuel Hm1 Hc1 Ha1 Hfind1) as Hanswers1.
  pose proof (block_to_new_symbol_then_alias join choices fuel t2 x m tag
                symbols Hnothing Hfuel Hm2 Hc2 Ha2 Hfind2) as Hanswers2.
  cbv zeta in Hanswers1, Hanswers2.
  destruct Hanswers1 as (Hdefined1 & r1 & Hadd1 & _ & _ & Halias1).
  destruct Hanswers2 as (Hdefined2 & r2 & Hadd2 & _ & _ & Halias2).
  exists r1, r2.
  split; [ exact Hdefined1 | ]. split; [ exact Hdefined2 | ].
  split; [ exact Hadd1 | ]. split; [ exact Hadd2 | ].
  split; [ exact Halias1 | ]. split; [ exact Halias2 | ].
  pose proof (replace_equation_same_observations P
                (Typing_env.add_symbol_definition t1 m)
                (Typing_env.add_symbol_definition t2 m) (Name_symbol m)
                (block_of_symbols tag symbols)
                (add_symbol_definition_same_observations P t1 t2 m Hsame))
    as Htyped.
  destruct (add_alias_variable_symbol_early_min P _ _ x m r1 Htyped Hx Hmin
              Hadd1)
    as (r2' & Hadd2' & _ & _ & Hsame_alias).
  rewrite Hadd2 in Hadd2'. injection Hadd2' as <-.
  exact (replace_equation_same_observations P _ _ (Name_var x)
           (alias_type_of Value (Symbol m)) Hsame_alias).
Qed.
