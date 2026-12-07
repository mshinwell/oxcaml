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


(* Proofs of the statements of FlambdaAlphaRefinesModuloSpec.v. Nothing
   here needs review.

   From one start, an exit of a term is answered by an exit of a term
   that is the same up to bound names, in a world that matches it in
   both orders (FlambdaAlphaExitsProofs.exits_world_match, with the
   uniqueness of the world that a state leaves); the two terms have the
   same behaviours (FlambdaAlphaProofs.alpha_equivalent_sound). The
   statements at a relation between worlds follow, and the others are
   their instances. The witness of the existential binds one piece of
   closed code, renamed in the variant, and exits at once. *)

From Stdlib Require Import ZArith List.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaValueSpec
  FlambdaSemanticsSpec FlambdaHeapSpec FlambdaImportsSpec
  FlambdaExitWorldSpec FlambdaExitWorldProofs FlambdaLocationsSpec
  FlambdaLocationsMachineSpec FlambdaNominalSpec FlambdaAlphaSpec
  FlambdaAlphaProofs FlambdaAlphaExitsSpec FlambdaAlphaExitsProofs
  FlambdaRefinesModuloRenamingSpec FlambdaRefinesModuloSpec
  FlambdaRefinesModuloProofs FlambdaRefinesModuloRenamingFixingSpec
  FlambdaContextModuloSpec FlambdaAlphaRefinesSpec
  FlambdaAlphaRefinesModuloSpec.
Import ListNotations.

(* ======================================================================== *)
(* The exits of two terms that are the same up to bound names               *)
(* ======================================================================== *)

(* From one start, a world that the first term leaves is answered by a
   world that the second term leaves and that matches it in both
   orders. *)
Lemma alpha_exit_matched (e e' : expr) (vars : env) (conts : cont_env)
    (statics : static_env) (hp : heap) (rd : read_record)
    (w : exit_world) :
  alpha_equivalent e e' ->
  exits_world (State e vars conts statics hp rd) w ->
  ∃ w' : exit_world,
    exits_world (State e' vars conts statics hp rd) w'
    ∧ world_match w w' ∧ world_match w' w.
Proof.
  intros Halpha Hexit.
  destruct (exits_world_match e e' vars conts statics hp rd w Halpha Hexit)
    as (w' & Hexit' & Hmatch).
  destruct (exits_world_match e' e vars conts statics hp rd w'
              (Alpha_sym e e' Halpha) Hexit')
    as (u & Hexit_u & Hmatch_back).
  pose proof (exits_world_unique _ _ _ Hexit_u Hexit) as Hsame.
  subst u.
  exists w'. split; [ exact Hexit' | split; assumption ].
Qed.

(* From one start, two terms that are the same up to bound names go
   wrong together and diverge together. *)
Lemma alpha_behaves (e e' : expr) (vars : env) (conts : cont_env)
    (statics : static_env) (hp : heap) (rd : read_record) (b : behaviour) :
  alpha_equivalent e e' ->
  behaves (State e vars conts statics hp rd) b
  <-> behaves (State e' vars conts statics hp rd) b.
Proof.
  intros Halpha. exact (alpha_equivalent_sound e e' Halpha vars conts statics
                          hp rd b).
Qed.

(* ======================================================================== *)
(* At a relation between worlds                                             *)
(* ======================================================================== *)

Theorem refines_world_from_variant : refines_world_from_variant_statement.
Proof.
  intros R source variant target vars conts statics hp rd Hkeep Halpha
    [Hanswer Hend].
  split.
  - intros w Hexit.
    destruct (alpha_exit_matched _ _ _ _ _ _ _ _ Halpha Hexit)
      as (w' & Hexit' & _ & Hmatch).
    destruct (Hanswer w' Hexit') as (w'' & Hexit'' & Hrel).
    exists w''. split; [ exact Hexit'' | exact (Hkeep w' w w'' Hmatch Hrel) ].
  - intros b Hnot_div Hbehaves.
    destruct (Hend b Hnot_div Hbehaves) as [Hwrong | (w' & Hexit')].
    + left. apply (alpha_behaves _ _ _ _ _ _ _ _ Halpha). exact Hwrong.
    + right.
      destruct (alpha_exit_matched _ _ _ _ _ _ _ _ (Alpha_sym _ _ Halpha)
                  Hexit')
        as (w & Hexit & _).
      exists w. exact Hexit.
Qed.

Theorem refines_world_from_target_variant :
  refines_world_from_target_variant_statement.
Proof.
  intros R source target variant vars conts statics hp rd Hkeep Halpha
    [Hanswer Hend].
  split.
  - intros w Hexit.
    destruct (Hanswer w Hexit) as (w' & Hexit' & Hrel).
    destruct (alpha_exit_matched _ _ _ _ _ _ _ _ (Alpha_sym _ _ Halpha)
                Hexit')
      as (v & Hexit_v & Hmatch & _).
    exists v. split; [ exact Hexit_v | exact (Hkeep w w' v Hmatch Hrel) ].
  - intros b Hnot_div Hbehaves.
    apply (Hend b Hnot_div).
    apply (alpha_behaves _ _ _ _ _ _ _ _ Halpha). exact Hbehaves.
Qed.

Theorem equivalent_world_from_variant
    : equivalent_world_from_variant_statement.
Proof.
  intros R e variant e' vars conts statics hp rd Hkeep Halpha
    (Hwrong & Hdiv & Hforward & Hbackward).
  pose proof (alpha_behaves e variant vars conts statics hp rd Goes_wrong
                Halpha).
  pose proof (alpha_behaves e variant vars conts statics hp rd Diverges
                Halpha).
  split; [ tauto | split; [ tauto | split ] ].
  - intros w Hexit.
    destruct (alpha_exit_matched _ _ _ _ _ _ _ _ Halpha Hexit)
      as (w' & Hexit' & _ & Hmatch).
    destruct (Hforward w' Hexit') as (w'' & Hexit'' & Hrel).
    exists w''. split; [ exact Hexit'' | exact (Hkeep w' w w'' Hmatch Hrel) ].
  - intros w'' Hexit''.
    destruct (Hbackward w'' Hexit'') as (w' & Hexit' & Hrel).
    destruct (alpha_exit_matched _ _ _ _ _ _ _ _ (Alpha_sym _ _ Halpha)
                Hexit')
      as (u & Hexit_u & Hmatch & _).
    exists u. split; [ exact Hexit_u | exact (Hkeep w' u w'' Hmatch Hrel) ].
Qed.

Theorem equivalent_world_from_target_variant :
  equivalent_world_from_target_variant_statement.
Proof.
  intros R e e' variant vars conts statics hp rd Hkeep Halpha
    (Hwrong & Hdiv & Hforward & Hbackward).
  pose proof (alpha_behaves e' variant vars conts statics hp rd Goes_wrong
                Halpha).
  pose proof (alpha_behaves e' variant vars conts statics hp rd Diverges
                Halpha).
  split; [ tauto | split; [ tauto | split ] ].
  - intros w Hexit.
    destruct (Hforward w Hexit) as (w' & Hexit' & Hrel).
    destruct (alpha_exit_matched _ _ _ _ _ _ _ _ (Alpha_sym _ _ Halpha)
                Hexit')
      as (v & Hexit_v & Hmatch & _).
    exists v. split; [ exact Hexit_v | exact (Hkeep w w' v Hmatch Hrel) ].
  - intros v Hexit_v.
    destruct (alpha_exit_matched _ _ _ _ _ _ _ _ Halpha Hexit_v)
      as (w' & Hexit' & _ & Hmatch).
    destruct (Hbackward w' Hexit') as (w & Hexit & Hrel).
    exists w. split; [ exact Hexit | exact (Hkeep w w' v Hmatch Hrel) ].
Qed.

(* The condition on the heap of a start does not read the term, so it
   holds of the state with a term exactly when it holds of the state
   with any other term. *)
Lemma state_locations_bound_other_term (e e' : expr) (vars : env)
    (conts : cont_env) (statics : static_env) (hp : heap)
    (rd : read_record) :
  state_locations_bound (State e vars conts statics hp rd) ->
  state_locations_bound (State e' vars conts statics hp rd).
Proof. intros Hbound. exact Hbound. Qed.

Theorem expr_refines_world_from_variant
    : expr_refines_world_from_variant_statement.
Proof.
  intros R source variant target Hkeep Halpha Hrefines vars conts statics hp
    rd Hbound.
  apply (refines_world_from_variant R source variant target vars conts
           statics hp rd Hkeep Halpha).
  apply Hrefines. exact (state_locations_bound_other_term _ variant _ _ _ _ _
                           Hbound).
Qed.

Theorem expr_refines_world_from_target_variant
    : expr_refines_world_from_target_variant_statement.
Proof.
  intros R source target variant Hkeep Halpha Hrefines vars conts statics hp
    rd Hbound.
  apply (refines_world_from_target_variant R source target variant vars conts
           statics hp rd Hkeep Halpha).
  apply Hrefines. exact Hbound.
Qed.

Theorem expr_equivalent_world_from_variant
    : expr_equivalent_world_from_variant_statement.
Proof.
  intros R e variant e' Hkeep Halpha Hequivalent vars conts statics hp rd
    Hbound.
  apply (equivalent_world_from_variant R e variant e' vars conts statics hp
           rd Hkeep Halpha).
  apply Hequivalent. exact (state_locations_bound_other_term _ variant _ _ _ _
                              _ Hbound).
Qed.

Theorem expr_equivalent_world_from_target_variant
    : expr_equivalent_world_from_target_variant_statement.
Proof.
  intros R e e' variant Hkeep Halpha Hequivalent vars conts statics hp rd
    Hbound.
  apply (equivalent_world_from_target_variant R e e' variant vars conts statics
           hp rd Hkeep Halpha).
  apply Hequivalent. exact Hbound.
Qed.

(* ======================================================================== *)
(* The witness that the premise on the relation is needed                   *)
(* ======================================================================== *)

(* Closed code with one parameter, whose body is [Invalid]. *)
Definition witness_code : code :=
  Code [1%positive] 2%positive 3%positive 4%positive
    (make_code_metadata [Singleton Value] [Singleton Value]) Invalid.

(* The renaming that exchanges the parameter of the code with another
   variable. *)
Definition witness_renaming : renaming :=
  Renaming [(1%positive, 5%positive)] [].

(* The application of a continuation that nothing binds, to no
   argument. *)
Definition witness_body : expr :=
  Apply_cont (Apply_cont_expr 1%positive [] None).

Definition witness_source : expr :=
  Let_static [Bind_code 1%positive witness_code] witness_body.

Definition witness_variant : expr :=
  Let_static [Bind_code 1%positive (rename_code witness_renaming witness_code)]
    witness_body.

Lemma witness_alpha : alpha_equivalent witness_source witness_variant.
Proof.
  apply (Alpha_code witness_renaming [] 1%positive witness_code []
           witness_body).
  vm_compute. reflexivity.
Qed.

(* A term that binds one piece of code and then applies the continuation
   that nothing binds leaves, from the empty start, the world whose
   static environment binds that code alone. *)
Lemma witness_exits (c : code) :
  exits_world
    (State (Let_static [Bind_code 1%positive c] witness_body) [] []
       empty_static_env empty_heap no_reads)
    (Exit_world 1%positive [] (Static_env [(1%positive, c)] []) empty_heap
       no_reads).
Proof.
  exists 1%nat,
    (State witness_body [] [] (Static_env [(1%positive, c)] []) empty_heap
       no_reads).
  split; [ reflexivity | split; reflexivity ].
Qed.

Theorem refines_world_same_world_not_from_variant
    : refines_world_same_world_not_from_variant_statement.
Proof.
  exists witness_source, witness_variant.
  split; [ exact witness_alpha | split ].
  - apply refines_world_refl. intros w. reflexivity.
  - intros [Hanswer _].
    destruct (Hanswer _ (witness_exits witness_code)) as (w' & Hexit' & Heq).
    pose proof (exits_world_unique _ _ _ Hexit'
                  (witness_exits (rename_code witness_renaming witness_code)))
      as Hsame.
    rewrite Hsame in Heq.
    apply (f_equal exit_statics) in Heq.
    vm_compute in Heq. congruence.
Qed.

(* ======================================================================== *)
(* Modulo a comparison of exits                                             *)
(* ======================================================================== *)

Theorem worlds_modulo_kept_by_match : worlds_modulo_kept_by_match_statement.
Proof.
  intros E. split.
  - intros w v w' (Hcont & Hvalues & Hheap & _) (Hcont' & Hcompared).
    unfold worlds_modulo.
    rewrite <- Hcont, <- Hvalues, <- Hheap. split; assumption.
  - intros w w' v' (Hcont & Hvalues & Hheap & _) (Hcont' & Hcompared).
    unfold worlds_modulo.
    rewrite <- Hcont, <- Hvalues, <- Hheap. split; assumption.
Qed.

Theorem refines_modulo_from_variant : refines_modulo_from_variant_statement.
Proof.
  intros E source variant target vars conts statics hp rd Halpha Hrefines.
  exact (refines_world_from_variant (worlds_modulo E) source variant target
           vars conts statics hp rd (proj1 (worlds_modulo_kept_by_match E))
           Halpha Hrefines).
Qed.

Theorem refines_modulo_from_target_variant :
  refines_modulo_from_target_variant_statement.
Proof.
  intros E source target variant vars conts statics hp rd Halpha Hrefines.
  exact (refines_world_from_target_variant (worlds_modulo E) source target
           variant
           vars conts statics hp rd (proj2 (worlds_modulo_kept_by_match E))
           Halpha Hrefines).
Qed.

Theorem equivalent_modulo_from_variant
    : equivalent_modulo_from_variant_statement.
Proof.
  intros E e variant e' vars conts statics hp rd Halpha Hequivalent.
  exact (equivalent_world_from_variant (worlds_modulo E) e variant e' vars
           conts statics hp rd (proj1 (worlds_modulo_kept_by_match E))
           Halpha Hequivalent).
Qed.

Theorem equivalent_modulo_from_target_variant :
  equivalent_modulo_from_target_variant_statement.
Proof.
  intros E e e' variant vars conts statics hp rd Halpha Hequivalent.
  exact (equivalent_world_from_target_variant (worlds_modulo E) e e' variant
           vars conts statics hp rd (proj2 (worlds_modulo_kept_by_match E))
           Halpha Hequivalent).
Qed.

Theorem expr_refines_modulo_from_variant
    : expr_refines_modulo_from_variant_statement.
Proof.
  intros E source variant target Halpha Hrefines.
  exact (expr_refines_world_from_variant (worlds_modulo E) source variant
           target (proj1 (worlds_modulo_kept_by_match E)) Halpha Hrefines).
Qed.

Theorem expr_refines_modulo_from_target_variant
    : expr_refines_modulo_from_target_variant_statement.
Proof.
  intros E source target variant Halpha Hrefines.
  exact (expr_refines_world_from_target_variant (worlds_modulo E) source target
           variant (proj2 (worlds_modulo_kept_by_match E)) Halpha Hrefines).
Qed.

Theorem expr_equivalent_modulo_from_variant
    : expr_equivalent_modulo_from_variant_statement.
Proof.
  intros E e variant e' Halpha Hequivalent.
  exact (expr_equivalent_world_from_variant (worlds_modulo E) e variant e'
           (proj1 (worlds_modulo_kept_by_match E)) Halpha Hequivalent).
Qed.

Theorem expr_equivalent_modulo_from_target_variant
    : expr_equivalent_modulo_from_target_variant_statement.
Proof.
  intros E e e' variant Halpha Hequivalent.
  exact (expr_equivalent_world_from_target_variant (worlds_modulo E) e e'
           variant (proj2 (worlds_modulo_kept_by_match E)) Halpha Hequivalent).
Qed.

Theorem unit_refines_modulo_from_variant
    : unit_refines_modulo_from_variant_statement.
Proof.
  intros E imports source variant target Halpha Hrefines.
  exact (refines_modulo_from_variant E source variant target [] []
           (imports_statics imports) empty_heap no_reads Halpha Hrefines).
Qed.

Theorem unit_refines_modulo_from_target_variant
    : unit_refines_modulo_from_target_variant_statement.
Proof.
  intros E imports source target variant Halpha Hrefines.
  exact (refines_modulo_from_target_variant E source target variant [] []
           (imports_statics imports) empty_heap no_reads Halpha Hrefines).
Qed.

(* ======================================================================== *)
(* Modulo a renaming of locations                                           *)
(* ======================================================================== *)

Theorem expr_refines_modulo_renaming_from_variant
    : expr_refines_modulo_renaming_from_variant_statement.
Proof.
  intros source variant target Halpha Hrefines.
  apply expr_refines_modulo_renaming_modulo.
  apply (expr_refines_modulo_from_variant exits_modulo_renaming source
           variant target Halpha).
  apply expr_refines_modulo_renaming_modulo. exact Hrefines.
Qed.

Theorem expr_refines_modulo_renaming_from_target_variant
    : expr_refines_modulo_renaming_from_target_variant_statement.
Proof.
  intros source target variant Halpha Hrefines.
  apply expr_refines_modulo_renaming_modulo.
  apply (expr_refines_modulo_from_target_variant exits_modulo_renaming source
           target variant Halpha).
  apply expr_refines_modulo_renaming_modulo. exact Hrefines.
Qed.

Theorem expr_equivalent_modulo_renaming_from_variant
    : expr_equivalent_modulo_renaming_from_variant_statement.
Proof.
  intros e variant e' Halpha Hequivalent.
  apply expr_equivalent_modulo_renaming_modulo.
  apply (expr_equivalent_modulo_from_variant exits_modulo_renaming e variant
           e' Halpha).
  apply expr_equivalent_modulo_renaming_modulo. exact Hequivalent.
Qed.

Theorem expr_equivalent_modulo_renaming_from_target_variant
    : expr_equivalent_modulo_renaming_from_target_variant_statement.
Proof.
  intros e e' variant Halpha Hequivalent.
  apply expr_equivalent_modulo_renaming_modulo.
  apply (expr_equivalent_modulo_from_target_variant exits_modulo_renaming e e'
           variant Halpha).
  apply expr_equivalent_modulo_renaming_modulo. exact Hequivalent.
Qed.

(* The refinement modulo a renaming that fixes the locations of the
   start is [refines_modulo] at a comparison, and the locations of the
   start do not depend on the term. *)
Theorem expr_refines_renaming_fixing_from_variant
    : expr_refines_renaming_fixing_from_variant_statement.
Proof.
  intros source variant target Halpha Hrefines vars conts statics hp rd
    Hbound.
  exact (refines_modulo_from_variant
           (exits_modulo_renaming_fixing
              (locations_of_state (State source vars conts statics hp rd)))
           source variant target vars conts statics hp rd Halpha
           (Hrefines vars conts statics hp rd Hbound)).
Qed.

Theorem expr_refines_renaming_fixing_from_target_variant
    : expr_refines_renaming_fixing_from_target_variant_statement.
Proof.
  intros source target variant Halpha Hrefines vars conts statics hp rd
    Hbound.
  exact (refines_modulo_from_target_variant
           (exits_modulo_renaming_fixing
              (locations_of_state (State source vars conts statics hp rd)))
           source target variant vars conts statics hp rd Halpha
           (Hrefines vars conts statics hp rd Hbound)).
Qed.

(* ======================================================================== *)
(* From the states that have a predicate                                    *)
(* ======================================================================== *)

Theorem handler_refines_modulo_from_from_variant
    : handler_refines_modulo_from_from_variant_statement.
Proof.
  intros E inv params kinds def_vars source variant target Halpha Halike
    Hrefines vs handler_vars conts statics hp rd Hkinds Hbind.
  destruct (Hrefines vs handler_vars conts statics hp rd Hkinds Hbind)
    as (Hinv & Hrel).
  pose proof (Halike handler_vars conts statics hp rd) as Hsame.
  split.
  - tauto.
  - intros Hholds.
    apply (refines_modulo_from_variant E source variant target handler_vars
             conts statics hp rd Halpha).
    apply Hrel. apply Hsame. exact Hholds.
Qed.

Theorem handler_refines_modulo_from_from_target_variant
    : handler_refines_modulo_from_from_target_variant_statement.
Proof.
  intros E inv params kinds def_vars source target variant Halpha Halike
    Hrefines vs handler_vars conts statics hp rd Hkinds Hbind.
  destruct (Hrefines vs handler_vars conts statics hp rd Hkinds Hbind)
    as (Hinv & Hrel).
  pose proof (Halike handler_vars conts statics hp rd) as Hsame.
  split.
  - tauto.
  - intros Hholds.
    apply (refines_modulo_from_target_variant E source target variant
             handler_vars conts statics hp rd Halpha).
    apply Hrel. exact Hholds.
Qed.

Theorem code_refines_modulo_from_from_variant
    : code_refines_modulo_from_from_variant_statement.
Proof.
  intros E inv params my_closure ret exn metadata source variant target
    Halpha Halike Hrefines vs callee callee_vars return_to exn_to statics hp
    rd Hbind Hkinds Hcallee.
  destruct (Hrefines vs callee callee_vars return_to exn_to statics hp rd
              Hbind Hkinds Hcallee)
    as (Hinv & Hrel).
  pose proof (Halike callee_vars [(ret, return_to); (exn, exn_to)] statics hp
                rd)
    as Hsame.
  split.
  - tauto.
  - intros Hholds.
    apply (refines_modulo_from_variant E source variant target callee_vars
             [(ret, return_to); (exn, exn_to)] statics hp rd Halpha).
    apply Hrel. apply Hsame. exact Hholds.
Qed.

Theorem code_refines_modulo_from_from_target_variant
    : code_refines_modulo_from_from_target_variant_statement.
Proof.
  intros E inv params my_closure ret exn metadata source target variant
    Halpha Halike Hrefines vs callee callee_vars return_to exn_to statics hp
    rd Hbind Hkinds Hcallee.
  destruct (Hrefines vs callee callee_vars return_to exn_to statics hp rd
              Hbind Hkinds Hcallee)
    as (Hinv & Hrel).
  pose proof (Halike callee_vars [(ret, return_to); (exn, exn_to)] statics hp
                rd)
    as Hsame.
  split.
  - tauto.
  - intros Hholds.
    apply (refines_modulo_from_target_variant E source target variant
             callee_vars
             [(ret, return_to); (exn, exn_to)] statics hp rd Halpha).
    apply Hrel. exact Hholds.
Qed.
