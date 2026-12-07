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


(* Proofs of the statements of FlambdaAlphaRefinesSpec.v. Nothing here
   needs review.

   Two terms that are the same up to bound names give equivalent states
   (FlambdaAlphaProofs.alpha_equivalent_sound). An equivalence is a
   refinement each way, and refinement is transitive, so a state may be
   replaced by an equivalent one at either end of a refinement. Each
   statement is this step at the states that the relation compares. *)

From Stdlib Require Import ZArith List.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaValueSpec
  FlambdaSemanticsSpec FlambdaSemanticsLawsProofs FlambdaImportsSpec
  FlambdaUnusedStaticsSpec FlambdaContextWhereSpec FlambdaUpToLocationsSpec
  FlambdaUpToLocationsProofs FlambdaNominalSpec FlambdaAlphaSpec
  FlambdaAlphaProofs FlambdaAlphaRefinesSpec.
Import ListNotations.

(* ======================================================================== *)
(* The common step                                                          *)
(* ======================================================================== *)

(* Two terms that are the same up to bound names give equivalent states
   with the same environments, heap and read record. *)
Lemma alpha_state_equivalent (e e' : expr) (vars : env) (conts : cont_env)
    (statics : static_env) (hp : heap) (rd : read_record) :
  alpha_equivalent e e' ->
  equivalent (State e vars conts statics hp rd)
    (State e' vars conts statics hp rd).
Proof.
  intros Halpha. exact (alpha_equivalent_sound e e' Halpha vars conts
                          statics hp rd).
Qed.

(* A state equivalent to the source of a refinement refines its target. *)
Lemma refines_from_equivalent (s s' t : state) :
  equivalent s s' -> refines s' t -> refines s t.
Proof.
  intros Hequiv Hrefines.
  exact (refines_trans _ _ _ (equivalent_refines _ _ Hequiv) Hrefines).
Qed.

(* A state equivalent to the target of a refinement refines its source. *)
Lemma refines_to_equivalent (s t t' : state) :
  equivalent t' t -> refines s t' -> refines s t.
Proof.
  intros Hequiv Hrefines.
  exact (refines_trans _ _ _ Hrefines (equivalent_refines _ _ Hequiv)).
Qed.

(* ======================================================================== *)
(* Two states that differ only in the term                                  *)
(* ======================================================================== *)

Theorem refines_from_variant : refines_from_variant_statement.
Proof.
  intros source variant target vars conts statics hp rd Halpha Hrefines.
  exact (refines_from_equivalent _ _ _
           (alpha_state_equivalent _ _ vars conts statics hp rd Halpha)
           Hrefines).
Qed.

Theorem refines_from_target_variant : refines_from_target_variant_statement.
Proof.
  intros source target variant vars conts statics hp rd Halpha Hrefines.
  exact (refines_to_equivalent _ _ _
           (equivalent_sym _ _
              (alpha_state_equivalent _ _ vars conts statics hp rd Halpha))
           Hrefines).
Qed.

Theorem equivalent_from_variant : equivalent_from_variant_statement.
Proof.
  intros e variant e' vars conts statics hp rd Halpha Hequiv.
  exact (equivalent_trans _ _ _
           (alpha_state_equivalent _ _ vars conts statics hp rd Halpha)
           Hequiv).
Qed.

Theorem equivalent_from_target_variant :
  equivalent_from_target_variant_statement.
Proof.
  intros e e' variant vars conts statics hp rd Halpha Hequiv.
  exact (equivalent_trans _ _ _ Hequiv
           (equivalent_sym _ _
              (alpha_state_equivalent _ _ vars conts statics hp rd Halpha))).
Qed.

(* ======================================================================== *)
(* Two terms under all environments                                         *)
(* ======================================================================== *)

Theorem expr_refines_from_variant : expr_refines_from_variant_statement.
Proof.
  intros source variant target Halpha Hrefines vars conts statics hp rd.
  exact (refines_from_variant source variant target vars conts statics hp
           rd Halpha (Hrefines vars conts statics hp rd)).
Qed.

Theorem expr_refines_from_target_variant :
  expr_refines_from_target_variant_statement.
Proof.
  intros source target variant Halpha Hrefines vars conts statics hp rd.
  exact (refines_from_target_variant source target variant vars conts statics hp
           rd Halpha (Hrefines vars conts statics hp rd)).
Qed.

Theorem expr_equivalent_from_variant : expr_equivalent_from_variant_statement.
Proof.
  intros e variant e' Halpha Hequiv vars conts statics hp rd.
  exact (equivalent_from_variant e variant e' vars conts statics hp rd
           Halpha (Hequiv vars conts statics hp rd)).
Qed.

Theorem expr_equivalent_from_target_variant :
  expr_equivalent_from_target_variant_statement.
Proof.
  intros e e' variant Halpha Hequiv vars conts statics hp rd.
  exact (equivalent_from_target_variant e e' variant vars conts statics hp rd
           Halpha (Hequiv vars conts statics hp rd)).
Qed.

(* ======================================================================== *)
(* Two terms, each run on its own                                           *)
(* ======================================================================== *)

Theorem unit_refines_from_variant : unit_refines_from_variant_statement.
Proof.
  intros imports source variant target Halpha Hrefines.
  exact (refines_from_variant source variant target [] []
           (imports_statics imports) empty_heap no_reads Halpha Hrefines).
Qed.

Theorem unit_refines_from_target_variant :
  unit_refines_from_target_variant_statement.
Proof.
  intros imports source target variant Halpha Hrefines.
  exact (refines_from_target_variant source target variant [] []
           (imports_statics imports) empty_heap no_reads Halpha Hrefines).
Qed.

Theorem program_refines_from_variant : program_refines_from_variant_statement.
Proof.
  intros source variant target Halpha Hrefines.
  exact (refines_from_variant source variant target [] [] empty_static_env
           empty_heap no_reads Halpha Hrefines).
Qed.

Theorem program_refines_from_target_variant :
  program_refines_from_target_variant_statement.
Proof.
  intros source target variant Halpha Hrefines.
  exact (refines_from_target_variant source target variant [] []
           empty_static_env empty_heap no_reads Halpha Hrefines).
Qed.

(* ======================================================================== *)
(* Up to locations                                                          *)
(* ======================================================================== *)

(* The condition on the heap does not read the term of the state, so the
   condition of a state is that of the state with another term. *)
Theorem expr_refines_up_to_locations_from_variant :
  expr_refines_up_to_locations_from_variant_statement.
Proof.
  intros source variant target Halpha Hrefines vars conts statics hp rd
    Hbound.
  apply (refines_up_to_locations_trans _
           (State variant vars conts statics hp rd)).
  - apply refines_up_to_locations_of_refines, equivalent_refines,
      alpha_state_equivalent, Halpha.
  - apply Hrefines. exact Hbound.
Qed.

Theorem expr_refines_up_to_locations_from_target_variant :
  expr_refines_up_to_locations_from_target_variant_statement.
Proof.
  intros source target variant Halpha Hrefines vars conts statics hp rd
    Hbound.
  apply (refines_up_to_locations_trans _
           (State variant vars conts statics hp rd)).
  - apply Hrefines, Hbound.
  - apply refines_up_to_locations_of_refines, equivalent_refines,
      equivalent_sym, alpha_state_equivalent, Halpha.
Qed.

(* ======================================================================== *)
(* From the states that have a predicate                                    *)
(* ======================================================================== *)

(* What the three relations ask of one state: that [inv] holds of the
   two terms together, and that the first refines the second where it
   holds. This is kept when the first term is replaced by a variant of
   it of which [inv] holds alike. *)
Lemma inv_refines_from_variant (inv : state -> Prop)
    (source variant target : expr) (vars : env) (conts : cont_env)
    (statics : static_env) (hp : heap) (rd : read_record) :
  alpha_equivalent source variant ->
  (inv (State source vars conts statics hp rd)
   <-> inv (State variant vars conts statics hp rd)) ->
  (inv (State variant vars conts statics hp rd)
   <-> inv (State target vars conts statics hp rd))
  ∧ (inv (State variant vars conts statics hp rd) ->
     refines (State variant vars conts statics hp rd)
       (State target vars conts statics hp rd)) ->
  (inv (State source vars conts statics hp rd)
   <-> inv (State target vars conts statics hp rd))
  ∧ (inv (State source vars conts statics hp rd) ->
     refines (State source vars conts statics hp rd)
       (State target vars conts statics hp rd)).
Proof.
  intros Halpha Hsame [Hinv Hrefines]. split; [ tauto | ].
  intros Hsource.
  apply (refines_from_variant source variant target); [ exact Halpha | ].
  apply Hrefines, Hsame, Hsource.
Qed.

(* The same where the second term is replaced by a variant of it. *)
Lemma inv_refines_from_target_variant (inv : state -> Prop)
    (source target variant : expr) (vars : env) (conts : cont_env)
    (statics : static_env) (hp : heap) (rd : read_record) :
  alpha_equivalent target variant ->
  (inv (State target vars conts statics hp rd)
   <-> inv (State variant vars conts statics hp rd)) ->
  (inv (State source vars conts statics hp rd)
   <-> inv (State variant vars conts statics hp rd))
  ∧ (inv (State source vars conts statics hp rd) ->
     refines (State source vars conts statics hp rd)
       (State variant vars conts statics hp rd)) ->
  (inv (State source vars conts statics hp rd)
   <-> inv (State target vars conts statics hp rd))
  ∧ (inv (State source vars conts statics hp rd) ->
     refines (State source vars conts statics hp rd)
       (State target vars conts statics hp rd)).
Proof.
  intros Halpha Hsame [Hinv Hrefines]. split; [ tauto | ].
  intros Hsource.
  apply (refines_from_target_variant source target variant); [ exact Halpha | ].
  apply Hrefines, Hsource.
Qed.

Theorem handler_refines_from_from_variant :
  handler_refines_from_from_variant_statement.
Proof.
  intros inv params kinds def_vars source variant target Halpha Halike
    Hrefines vs handler_vars conts statics hp rd Hkinds Hbind.
  apply (inv_refines_from_variant inv source variant target);
    [ exact Halpha | exact (Halike _ _ _ _ _) | ].
  exact (Hrefines vs handler_vars conts statics hp rd Hkinds Hbind).
Qed.

Theorem handler_refines_from_from_target_variant :
  handler_refines_from_from_target_variant_statement.
Proof.
  intros inv params kinds def_vars source target variant Halpha Halike
    Hrefines vs handler_vars conts statics hp rd Hkinds Hbind.
  apply (inv_refines_from_target_variant inv source target variant);
    [ exact Halpha | exact (Halike _ _ _ _ _) | ].
  exact (Hrefines vs handler_vars conts statics hp rd Hkinds Hbind).
Qed.

Theorem code_refines_from_from_variant :
  code_refines_from_from_variant_statement.
Proof.
  intros inv params my_closure ret exn metadata source variant target Halpha
    Halike Hrefines vs callee callee_vars return_to exn_to statics hp rd
    Hbind Hkinds Hcallee.
  apply (inv_refines_from_variant inv source variant target);
    [ exact Halpha | exact (Halike _ _ _ _ _) | ].
  exact (Hrefines vs callee callee_vars return_to exn_to statics hp rd Hbind
           Hkinds Hcallee).
Qed.

Theorem code_refines_from_from_target_variant :
  code_refines_from_from_target_variant_statement.
Proof.
  intros inv params my_closure ret exn metadata source target variant Halpha
    Halike Hrefines vs callee callee_vars return_to exn_to statics hp rd
    Hbind Hkinds Hcallee.
  apply (inv_refines_from_target_variant inv source target variant);
    [ exact Halpha | exact (Halike _ _ _ _ _) | ].
  exact (Hrefines vs callee callee_vars return_to exn_to statics hp rd Hbind
           Hkinds Hcallee).
Qed.

Theorem code_refines_from_called_from_variant :
  code_refines_from_called_from_variant_statement.
Proof.
  intros inv id params my_closure ret exn metadata source variant target
    Halpha Halike Hrefines vs callee callee_vars return_to exn_to statics hp
    rd value_slots Hbind Hkinds Hcallee Hclosure.
  apply (inv_refines_from_variant inv source variant target);
    [ exact Halpha | exact (Halike _ _ _ _ _) | ].
  exact (Hrefines vs callee callee_vars return_to exn_to statics hp rd
           value_slots Hbind Hkinds Hcallee Hclosure).
Qed.

Theorem code_refines_from_called_from_target_variant :
  code_refines_from_called_from_target_variant_statement.
Proof.
  intros inv id params my_closure ret exn metadata source target variant
    Halpha Halike Hrefines vs callee callee_vars return_to exn_to statics hp
    rd value_slots Hbind Hkinds Hcallee Hclosure.
  apply (inv_refines_from_target_variant inv source target variant);
    [ exact Halpha | exact (Halike _ _ _ _ _) | ].
  exact (Hrefines vs callee callee_vars return_to exn_to statics hp rd
           value_slots Hbind Hkinds Hcallee Hclosure).
Qed.
