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

(* Proofs of the statements of FlambdaRefinesModuloStaticNamesSpec.v.
   Nothing here needs review.

   The relations of this file are those of the group of renamings: the
   identity, the inverse and the composite give reflexivity, symmetry
   and transitivity. A renaming of symbols and code ids commutes with
   the permutation of locations and moves no location, so the four
   comparisons of the statement are kept by it. The machine commutes
   with a renaming (FlambdaStaticNamesMachineProofs.v), so a state renamed
   refines the state with each world renamed, and back by the inverse;
   composed with a refinement, this gives the refinements with either
   state renamed. For two units, a static variant is a term renamed
   and then taken up to bound names, and the start state of a unit
   renamed is the start state renamed. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaContainerTypesSpec
  FlambdaValueSpec FlambdaHeapSpec FlambdaSemanticsStateSpec
  FlambdaSemanticsSpec
  FlambdaHeapLawsSpec FlambdaHeapLawsProofs FlambdaImportsSpec
  FlambdaExitWorldSpec FlambdaExitWorldProofs FlambdaNominalSpec
  FlambdaLocationsSpec FlambdaLocationsPrimitiveSpec FlambdaUpToLocationsSpec
  FlambdaRefinesModuloRenamingSpec FlambdaRefinesModuloSpec
  FlambdaRefinesModuloRenamingFixingSpec FlambdaObserversSpec
  FlambdaAlphaSpec FlambdaAlphaRefinesModuloSpec
  FlambdaAlphaRefinesModuloProofs FlambdaStaticNamesSpec
  FlambdaStaticNamesProofs FlambdaStaticNamesMachineSpec
  FlambdaStaticNamesMachineProofs FlambdaStaticNamesObserversSpec
  FlambdaStaticNamesObserversProofs FlambdaStaticNamesVariantSpec
  FlambdaStaticNamesVariantProofs FlambdaRefinesModuloStaticNamesSpec.
Import ListNotations.

(* ======================================================================== *)
(* The renamings that fix two lists                                         *)
(* ======================================================================== *)

(* The composite of two renamings that fix the members of two lists
   fixes them. *)
Lemma compose_fixes (second first : static_renaming)
    (symbols : list symbol) (code_ids : list code_id) :
  (∀ s : symbol, s ∈ symbols -> relabel_symbol second s = s) ->
  (∀ id : code_id, id ∈ code_ids -> relabel_code_id second id = id) ->
  (∀ s : symbol, s ∈ symbols -> relabel_symbol first s = s) ->
  (∀ id : code_id, id ∈ code_ids -> relabel_code_id first id = id) ->
  (∀ s : symbol, s ∈ symbols ->
     relabel_symbol (compose_static_renaming second first) s = s)
  ∧ (∀ id : code_id, id ∈ code_ids ->
       relabel_code_id (compose_static_renaming second first) id = id).
Proof.
  intros Hsymbols2 Hcode_ids2 Hsymbols1 Hcode_ids1.
  split; intros name Hin.
  - rewrite relabel_symbol_compose, (Hsymbols1 name Hin).
    exact (Hsymbols2 name Hin).
  - rewrite relabel_code_id_compose, (Hcode_ids1 name Hin).
    exact (Hcode_ids2 name Hin).
Qed.

(* The inverse of a renaming that fixes the members of two lists fixes
   them. *)
Lemma inverse_fixes_lists (r : static_renaming) (symbols : list symbol)
    (code_ids : list code_id) :
  (∀ s : symbol, s ∈ symbols -> relabel_symbol r s = s) ->
  (∀ id : code_id, id ∈ code_ids -> relabel_code_id r id = id) ->
  (∀ s : symbol, s ∈ symbols ->
     relabel_symbol (inverse_static_renaming r) s = s)
  ∧ (∀ id : code_id, id ∈ code_ids ->
       relabel_code_id (inverse_static_renaming r) id = id).
Proof.
  intros Hsymbols Hcode_ids. split; intros name Hin.
  - apply (proj1 (inverse_fixes r name)). exact (Hsymbols name Hin).
  - apply (proj2 (inverse_fixes r name)). exact (Hcode_ids name Hin).
Qed.

(* ======================================================================== *)
(* The action on values, heaps and worlds                                   *)
(* ======================================================================== *)

Lemma relabel_values_identity (vs : list value) :
  map (relabel_value identity_static_renaming) vs = vs.
Proof.
  apply map_fixed_by. intros v.
  apply relabel_value_fixed; intros name; reflexivity.
Qed.

Lemma relabel_heap_identity (hp : heap) :
  relabel_heap identity_static_renaming hp = hp.
Proof. apply relabel_heap_fixed; intros name; reflexivity. Qed.

Lemma relabel_values_compose (second first : static_renaming)
    (vs : list value) :
  map (relabel_value (compose_static_renaming second first)) vs
  = map (relabel_value second) (map (relabel_value first) vs).
Proof. apply map_compose_by. intros v. apply relabel_value_compose. Qed.

Lemma relabel_exit_world_identity (w : exit_world) :
  relabel_exit_world identity_static_renaming w = w.
Proof.
  destruct w as [k vs statics hp rd]. unfold relabel_exit_world.
  cbn [exit_cont exit_values exit_statics exit_heap exit_reads].
  rewrite relabel_values_identity, relabel_heap_identity,
    relabel_static_env_fixed by (intros name; reflexivity).
  reflexivity.
Qed.

Lemma relabel_exit_world_compose (second first : static_renaming)
    (w : exit_world) :
  relabel_exit_world (compose_static_renaming second first) w
  = relabel_exit_world second (relabel_exit_world first w).
Proof.
  destruct w as [k vs statics hp rd]. unfold relabel_exit_world.
  cbn [exit_cont exit_values exit_statics exit_heap exit_reads].
  rewrite relabel_values_compose, relabel_static_env_compose,
    relabel_heap_compose.
  reflexivity.
Qed.

Lemma relabel_permute_values (r : static_renaming) (p : permutation)
    (vs : list value) :
  map (relabel_value r) (map (permute_value p) vs)
  = map (permute_value p) (map (relabel_value r) vs).
Proof. apply map_commute_by. intros v. apply relabel_permute_value. Qed.

(* Where a lookup at a location moved by [p] in a second heap is the
   lookup at the location in a first heap, moved, the same holds of the
   two heaps renamed. *)
Lemma lookup_relabel_permute (r : static_renaming) (p : permutation)
    (hp hp' : heap) (l : location) :
  lookup (permute p l) hp' = option_map (permute_cell p) (lookup l hp) ->
  lookup (permute p l) (relabel_heap r hp')
  = option_map (permute_cell p) (lookup l (relabel_heap r hp)).
Proof.
  intros Hlookup. rewrite !lookup_relabel_heap, Hlookup.
  destruct (lookup l hp) as [c | ]; cbn [option_map];
    [ rewrite relabel_permute_cell | ]; reflexivity.
Qed.

(* ======================================================================== *)
(* The action moves no location                                             *)
(* ======================================================================== *)

Lemma flat_map_map_kept {A B : Type} (f : A -> list B) (g : A -> A)
    (l : list A) :
  Forall (fun a => f (g a) = f a) l -> flat_map f (map g l) = flat_map f l.
Proof.
  intros Hall. induction Hall as [ | a l Ha _ IH]; cbn [map flat_map];
    [ reflexivity | ].
  rewrite Ha, IH. reflexivity.
Qed.

Lemma locations_of_relabel_value (r : static_renaming) (v : value) :
  locations_of_value (relabel_value r v) = locations_of_value v.
Proof.
  induction v as [c | code slots IH | slot decls slots IH | s | tag fields IH
                 | elements IH | c | l
                 | callee args args_arity IHcallee IHargs]
    using value_induction; cbn [relabel_value locations_of_value].
  - reflexivity.
  - apply (flat_map_map_kept (fun slot => locations_of_value (snd slot))
             (fun slot => (fst slot, relabel_value r (snd slot)))).
    exact IH.
  - apply (flat_map_map_kept (fun slot => locations_of_value (snd slot))
             (fun slot => (fst slot, relabel_value r (snd slot)))).
    exact IH.
  - reflexivity.
  - apply (flat_map_map_kept locations_of_value (relabel_value r)).
    exact IH.
  - apply (flat_map_map_kept locations_of_value (relabel_value r)).
    exact IH.
  - reflexivity.
  - reflexivity.
  - rewrite IHcallee. f_equal.
    apply (flat_map_map_kept locations_of_value (relabel_value r)).
    exact IHargs.
Qed.

Lemma locations_of_relabel_values (r : static_renaming) (vs : list value) :
  locations_of_values (map (relabel_value r) vs) = locations_of_values vs.
Proof.
  unfold locations_of_values. apply flat_map_map_kept, Forall_forall.
  intros v _. apply locations_of_relabel_value.
Qed.

Lemma locations_of_relabel_cell (r : static_renaming) (c : cell) :
  locations_of_cell (relabel_cell r c) = locations_of_cell c.
Proof.
  destruct c; unfold locations_of_cell; cbn [relabel_cell values_of_cell];
    apply flat_map_map_kept, Forall_forall; intros v _;
    apply locations_of_relabel_value.
Qed.

(* A location that the values renamed reach in the heap renamed is
   reached by the values in the heap. *)
Lemma reaches_of_relabel (r : static_renaming) (hp : heap)
    (vs : list value) (l : location) :
  reaches (relabel_heap r hp) (map (relabel_value r) vs) l ->
  reaches hp vs l.
Proof.
  intros Hreaches.
  induction Hreaches as [l Hin | l l' c Hreaches IH Hlookup Hin].
  - apply Reaches_value. rewrite locations_of_relabel_values in Hin.
    exact Hin.
  - rewrite lookup_relabel_heap in Hlookup.
    destruct (lookup l hp) as [c0 | ] eqn:Hcell; cbn [option_map] in Hlookup;
      [ | discriminate Hlookup ].
    injection Hlookup as <-.
    apply (Reaches_cell _ _ l l' c0 IH Hcell).
    rewrite locations_of_relabel_cell in Hin. exact Hin.
Qed.

(* ======================================================================== *)
(* Two worlds                                                               *)
(* ======================================================================== *)

Theorem worlds_up_to_static_names_equivalence :
  worlds_up_to_static_names_equivalence_statement.
Proof.
  intros symbols code_ids. split; [ | split ].
  - intros w. exists identity_static_renaming.
    split; [ intros s _; reflexivity | split; [ intros id _; reflexivity | ] ].
    symmetry. apply relabel_exit_world_identity.
  - intros w w' (r & Hsymbols & Hcode_ids & ->).
    destruct (inverse_fixes_lists r symbols code_ids Hsymbols Hcode_ids)
      as [Hsymbols' Hcode_ids'].
    exists (inverse_static_renaming r).
    split; [ exact Hsymbols' | split; [ exact Hcode_ids' | ] ].
    symmetry. exact (proj1 (relabel_exit_world_inverse r w)).
  - intros w1 w2 w3 (r1 & Hsymbols1 & Hcode_ids1 & ->)
      (r2 & Hsymbols2 & Hcode_ids2 & ->).
    destruct (compose_fixes r2 r1 symbols code_ids Hsymbols2 Hcode_ids2
                Hsymbols1 Hcode_ids1)
      as [Hsymbols Hcode_ids].
    exists (compose_static_renaming r2 r1).
    split; [ exact Hsymbols | split; [ exact Hcode_ids | ] ].
    symmetry. apply relabel_exit_world_compose.
Qed.

Theorem worlds_up_to_static_names_fewer :
  worlds_up_to_static_names_fewer_statement.
Proof.
  intros symbols symbols' code_ids code_ids' w w' Hfewer_symbols
    Hfewer_code_ids (r & Hsymbols & Hcode_ids & Hw').
  exists r. split; [ | split; [ | exact Hw' ] ].
  - intros s Hin. apply Hsymbols, Hfewer_symbols, Hin.
  - intros id Hin. apply Hcode_ids, Hfewer_code_ids, Hin.
Qed.

Theorem worlds_up_to_static_names_observed :
  worlds_up_to_static_names_observed_statement.
Proof.
  intros slots symbols code_ids w w' (r & _ & _ & ->).
  exact (proj1 (worlds_observed_relabelled r slots w)).
Qed.

(* ======================================================================== *)
(* A comparison of exits                                                    *)
(* ======================================================================== *)

Theorem comparisons_kept_by_relabel : comparisons_kept_by_relabel_statement.
Proof.
  split; [ | split; [ | split ] ].
  - intros r vs hp vs' hp' [-> ->]. split; reflexivity.
  - intros r vs hp vs' hp' (p & -> & Hheap). exists p.
    split; [ apply relabel_permute_values | ].
    intros l. apply lookup_relabel_permute, Hheap.
  - intros ls r vs hp vs' hp' (p & Hfixes & -> & Hheap). exists p.
    split; [ exact Hfixes | split; [ apply relabel_permute_values | ] ].
    intros l. apply lookup_relabel_permute, Hheap.
  - intros r vs hp vs' hp' (p & -> & Hheap). exists p.
    split; [ apply relabel_permute_values | ].
    intros l Hreaches. apply lookup_relabel_permute, Hheap.
    exact (reaches_of_relabel r hp vs l Hreaches).
Qed.

Theorem exits_up_to_static_names_of_comparison :
  exits_up_to_static_names_of_comparison_statement.
Proof.
  intros symbols code_ids E vs hp vs' hp' Hcompared.
  exists identity_static_renaming.
  split; [ intros s _; reflexivity | split; [ intros id _; reflexivity | ] ].
  rewrite relabel_values_identity, relabel_heap_identity. exact Hcompared.
Qed.

Theorem exits_up_to_static_names_equal :
  exits_up_to_static_names_equal_statement.
Proof.
  intros symbols code_ids vs hp vs' hp'.
  split; intros (r & Hsymbols & Hcode_ids & Hvs & Hhp);
    exists r; (split; [ exact Hsymbols | split; [ exact Hcode_ids | ] ]);
    split; symmetry; assumption.
Qed.

Theorem exits_up_to_static_names_fewer :
  exits_up_to_static_names_fewer_statement.
Proof.
  intros symbols symbols' code_ids code_ids' E vs hp vs' hp' Hfewer_symbols
    Hfewer_code_ids (r & Hsymbols & Hcode_ids & Hcompared).
  exists r. split; [ | split; [ | exact Hcompared ] ].
  - intros s Hin. apply Hsymbols, Hfewer_symbols, Hin.
  - intros id Hin. apply Hcode_ids, Hfewer_code_ids, Hin.
Qed.

Theorem exits_up_to_static_names_properties :
  exits_up_to_static_names_properties_statement.
Proof.
  intros symbols code_ids E. split; [ | split ].
  - intros Hrefl vs hp.
    apply exits_up_to_static_names_of_comparison, Hrefl.
  - intros Hkept Hsym vs hp vs' hp' (r & Hsymbols & Hcode_ids & Hcompared).
    destruct (inverse_fixes_lists r symbols code_ids Hsymbols Hcode_ids)
      as [Hsymbols' Hcode_ids'].
    exists (inverse_static_renaming r).
    split; [ exact Hsymbols' | split; [ exact Hcode_ids' | ] ].
    apply Hsym.
    pose proof (Hkept (inverse_static_renaming r) _ _ _ _ Hcompared)
      as Hback.
    rewrite (proj1 (relabel_values_inverse r vs)),
      (proj1 (relabel_heap_inverse r hp)) in Hback.
    exact Hback.
  - intros Hkept Htrans vs1 hp1 vs2 hp2 vs3 hp3
      (r1 & Hsymbols1 & Hcode_ids1 & H12) (r2 & Hsymbols2 & Hcode_ids2 & H23).
    destruct (compose_fixes r2 r1 symbols code_ids Hsymbols2 Hcode_ids2
                Hsymbols1 Hcode_ids1)
      as [Hsymbols Hcode_ids].
    exists (compose_static_renaming r2 r1).
    split; [ exact Hsymbols | split; [ exact Hcode_ids | ] ].
    rewrite relabel_values_compose, relabel_heap_compose.
    exact (Htrans _ _ _ _ _ _ (Hkept r2 _ _ _ _ H12) H23).
Qed.

Theorem worlds_up_to_static_names_modulo :
  worlds_up_to_static_names_modulo_statement.
Proof.
  intros symbols code_ids E w w' Hrefl (r & Hsymbols & Hcode_ids & ->).
  split; [ reflexivity | ].
  exists r. split; [ exact Hsymbols | split; [ exact Hcode_ids | ] ].
  exact (Hrefl _ _).
Qed.

(* ======================================================================== *)
(* Two states                                                               *)
(* ======================================================================== *)

Theorem relabelled_state_equivalent_world :
  relabelled_state_equivalent_world_statement.
Proof.
  intros r symbols code_ids s Hsymbols Hcode_ids.
  split; [ | split; [ | split ] ].
  - exact (iff_sym (behaves_relabelled r s Goes_wrong)).
  - exact (iff_sym (behaves_relabelled r s Diverges)).
  - intros w Hw. exists (relabel_exit_world r w).
    split; [ exact (proj2 (exits_world_relabelled r s w) Hw) | ].
    exists r. split; [ exact Hsymbols | split; [ exact Hcode_ids | ] ].
    reflexivity.
  - intros w' Hw'. exists (relabel_exit_world (inverse_static_renaming r) w').
    split; [ exact (exits_world_of_relabelled r s w' Hw') | ].
    exists r. split; [ exact Hsymbols | split; [ exact Hcode_ids | ] ].
    symmetry. exact (proj2 (relabel_exit_world_inverse r w')).
Qed.

(* Where [E] is kept by renaming and [r] fixes the two lists, the
   comparison at [E] of a first world with a second gives the
   comparison of the first with the second renamed by [r]. *)
Lemma modulo_relabel_second (r : static_renaming) (symbols : list symbol)
    (code_ids : list code_id) (E : exit_comparison) (w w' : exit_world) :
  comparison_kept_by_relabel E ->
  (∀ s : symbol, s ∈ symbols -> relabel_symbol r s = s) ->
  (∀ id : code_id, id ∈ code_ids -> relabel_code_id r id = id) ->
  worlds_modulo (exits_up_to_static_names symbols code_ids E) w w' ->
  worlds_modulo (exits_up_to_static_names symbols code_ids E) w
    (relabel_exit_world r w').
Proof.
  intros Hkept Hsymbols Hcode_ids
    [Hcont (r0 & Hsymbols0 & Hcode_ids0 & Hcompared)].
  split; [ exact Hcont | ].
  destruct (compose_fixes r r0 symbols code_ids Hsymbols Hcode_ids
              Hsymbols0 Hcode_ids0)
    as [Hsymbols' Hcode_ids'].
  exists (compose_static_renaming r r0).
  split; [ exact Hsymbols' | split; [ exact Hcode_ids' | ] ].
  rewrite relabel_values_compose, relabel_heap_compose.
  exact (Hkept r _ _ _ _ Hcompared).
Qed.

(* Where [r] fixes the two lists, the comparison of a first world
   renamed by [r] with a second gives the comparison of the first with
   the second. Nothing is asked of [E]. *)
Lemma modulo_relabel_first (r : static_renaming) (symbols : list symbol)
    (code_ids : list code_id) (E : exit_comparison) (w w' : exit_world) :
  (∀ s : symbol, s ∈ symbols -> relabel_symbol r s = s) ->
  (∀ id : code_id, id ∈ code_ids -> relabel_code_id r id = id) ->
  worlds_modulo (exits_up_to_static_names symbols code_ids E)
    (relabel_exit_world r w) w' ->
  worlds_modulo (exits_up_to_static_names symbols code_ids E) w w'.
Proof.
  intros Hsymbols Hcode_ids
    [Hcont (r0 & Hsymbols0 & Hcode_ids0 & Hcompared)].
  split; [ exact Hcont | ].
  destruct (compose_fixes r0 r symbols code_ids Hsymbols0 Hcode_ids0
              Hsymbols Hcode_ids)
    as [Hsymbols' Hcode_ids'].
  exists (compose_static_renaming r0 r).
  split; [ exact Hsymbols' | split; [ exact Hcode_ids' | ] ].
  rewrite relabel_values_compose, relabel_heap_compose.
  exact Hcompared.
Qed.

(* One direction of [refines_modulo_relabel_target]: the target renamed
   refines the source where the target does. *)
Lemma refines_modulo_relabel_target_one (r : static_renaming)
    (symbols : list symbol) (code_ids : list code_id) (E : exit_comparison)
    (source target : state) :
  comparison_kept_by_relabel E ->
  (∀ s : symbol, s ∈ symbols -> relabel_symbol r s = s) ->
  (∀ id : code_id, id ∈ code_ids -> relabel_code_id r id = id) ->
  refines_modulo (exits_up_to_static_names symbols code_ids E) source
    target ->
  refines_modulo (exits_up_to_static_names symbols code_ids E) source
    (relabel_state r target).
Proof.
  intros Hkept Hsymbols Hcode_ids Hrefines. unfold refines_modulo in *.
  apply (refines_world_weaken
           (fun w w'' =>
              ∃ w' : exit_world,
                worlds_modulo (exits_up_to_static_names symbols code_ids E)
                  w w'
                ∧ w'' = relabel_exit_world r w')).
  - intros w w'' (w' & Hmodulo & ->).
    exact (modulo_relabel_second r symbols code_ids E w w' Hkept Hsymbols
             Hcode_ids Hmodulo).
  - exact (refines_world_trans _ _ _ _ _ Hrefines
             (relabelled_state_refines r target)).
Qed.

(* One direction of [refines_modulo_relabel_source]: the target refines
   the source where it refines the source renamed. *)
Lemma refines_modulo_relabel_source_one (r : static_renaming)
    (symbols : list symbol) (code_ids : list code_id) (E : exit_comparison)
    (source target : state) :
  (∀ s : symbol, s ∈ symbols -> relabel_symbol r s = s) ->
  (∀ id : code_id, id ∈ code_ids -> relabel_code_id r id = id) ->
  refines_modulo (exits_up_to_static_names symbols code_ids E)
    (relabel_state r source) target ->
  refines_modulo (exits_up_to_static_names symbols code_ids E) source
    target.
Proof.
  intros Hsymbols Hcode_ids Hrefines. unfold refines_modulo in *.
  apply (refines_world_weaken
           (fun w w'' =>
              ∃ w' : exit_world,
                w' = relabel_exit_world r w
                ∧ worlds_modulo (exits_up_to_static_names symbols code_ids E)
                    w' w'')).
  - intros w w'' (w' & -> & Hmodulo).
    exact (modulo_relabel_first r symbols code_ids E w w'' Hsymbols
             Hcode_ids Hmodulo).
  - exact (refines_world_trans _ _ _ _ _
             (relabelled_state_refines r source) Hrefines).
Qed.

Theorem refines_modulo_relabel_target : refines_modulo_relabel_target_statement.
Proof.
  intros r symbols code_ids E source target Hkept Hsymbols Hcode_ids.
  split; intros Hrefines.
  - destruct (inverse_fixes_lists r symbols code_ids Hsymbols Hcode_ids)
      as [Hsymbols' Hcode_ids'].
    pose proof (refines_modulo_relabel_target_one
                  (inverse_static_renaming r) symbols code_ids E source _
                  Hkept Hsymbols' Hcode_ids' Hrefines)
      as Hback.
    rewrite (proj1 (relabel_state_inverse r target)) in Hback.
    exact Hback.
  - exact (refines_modulo_relabel_target_one r symbols code_ids E source
             target Hkept Hsymbols Hcode_ids Hrefines).
Qed.

Theorem refines_modulo_relabel_source : refines_modulo_relabel_source_statement.
Proof.
  intros r symbols code_ids E source target Hsymbols Hcode_ids.
  split; intros Hrefines.
  - exact (refines_modulo_relabel_source_one r symbols code_ids E source
             target Hsymbols Hcode_ids Hrefines).
  - destruct (inverse_fixes_lists r symbols code_ids Hsymbols Hcode_ids)
      as [Hsymbols' Hcode_ids'].
    apply (refines_modulo_relabel_source_one (inverse_static_renaming r)
             symbols code_ids E); [ exact Hsymbols' | exact Hcode_ids' | ].
    rewrite (proj1 (relabel_state_inverse r source)). exact Hrefines.
Qed.

(* ======================================================================== *)
(* Two units run from their imports                                         *)
(* ======================================================================== *)

Theorem unit_refines_modulo_from_static_variant :
  unit_refines_modulo_from_static_variant_statement.
Proof.
  intros E imports symbols code_ids source variant target Himports
    (r & Hsymbols & Hcode_ids & Halpha) Hrefines.
  assert (Hfixed : ∀ s : symbol, s ∈ map fst imports -> relabel_symbol r s = s)
    by (intros s Hin; apply Hsymbols, Himports, Hin).
  pose proof (unit_refines_modulo_from_variant _ imports
                (relabel_expr r source) variant target Halpha Hrefines)
    as Hrelabelled.
  unfold unit_refines_modulo in *.
  rewrite (unit_state_relabel r imports source Hfixed) in Hrelabelled.
  exact (proj1 (refines_modulo_relabel_source r symbols code_ids E _ _
                  Hsymbols Hcode_ids)
           Hrelabelled).
Qed.

Theorem unit_refines_modulo_from_target_static_variant :
  unit_refines_modulo_from_target_static_variant_statement.
Proof.
  intros E imports symbols code_ids source target variant Hkept Himports
    (r & Hsymbols & Hcode_ids & Halpha) Hrefines.
  assert (Hfixed : ∀ s : symbol, s ∈ map fst imports -> relabel_symbol r s = s)
    by (intros s Hin; apply Hsymbols, Himports, Hin).
  pose proof (unit_refines_modulo_from_target_variant _ imports source
                (relabel_expr r target) variant Halpha Hrefines)
    as Hrelabelled.
  unfold unit_refines_modulo in *.
  rewrite (unit_state_relabel r imports target Hfixed) in Hrelabelled.
  exact (proj1 (refines_modulo_relabel_target r symbols code_ids E _ _ Hkept
                  Hsymbols Hcode_ids)
           Hrelabelled).
Qed.

Theorem static_variant_equivalent_modulo :
  static_variant_equivalent_modulo_statement.
Proof.
  intros E imports symbols code_ids e e' Hrefl Himports
    (r & Hsymbols & Hcode_ids & Halpha).
  assert (Hfixed : ∀ s : symbol, s ∈ map fst imports -> relabel_symbol r s = s)
    by (intros s Hin; apply Hsymbols, Himports, Hin).
  apply (equivalent_modulo_from_target_variant _ e e' (relabel_expr r e) []
           [] (imports_statics imports) empty_heap no_reads
           (Alpha_sym _ _ Halpha)).
  rewrite (unit_state_relabel r imports e Hfixed).
  destruct (relabelled_state_equivalent_world r symbols code_ids
              (State e [] [] (imports_statics imports) empty_heap no_reads)
              Hsymbols Hcode_ids)
    as (Hwrong & Hdiverges & Hforth & Hback).
  split; [ exact Hwrong | split; [ exact Hdiverges | split ] ].
  - intros w Hw. destruct (Hforth w Hw) as (w' & Hw' & Hrelated).
    exists w'. split; [ exact Hw' | ].
    exact (worlds_up_to_static_names_modulo symbols code_ids E w w' Hrefl
             Hrelated).
  - intros w' Hw'. destruct (Hback w' Hw') as (w & Hw & Hrelated).
    exists w. split; [ exact Hw | ].
    exact (worlds_up_to_static_names_modulo symbols code_ids E w w' Hrefl
             Hrelated).
Qed.
