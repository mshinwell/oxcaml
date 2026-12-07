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


(* Proofs of the statements of FlambdaUpToLocationsMachineSpec.v.
   Nothing here needs review. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlOption OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaContainerTypesSpec
  FlambdaContainerTypesProofs FlambdaPrimitive FlambdaValueSpec
  FlambdaSemanticsSpec FlambdaSemanticsLawsProofs FlambdaHeapSpec
  FlambdaHeapLawsProofs FlambdaNominalSpec FlambdaNominalProofs
  FlambdaNameAbstractionSpec FlambdaLocationsSpec FlambdaLocationsProofs
  FlambdaLocationsPrimitiveSpec FlambdaLocationsPrimitiveProofs
  FlambdaLocationsMachineSpec FlambdaLocationsMachineProofs
  FlambdaExitWorldSpec FlambdaExitWorldProofs FlambdaHeapExtendsSpec
  FlambdaHeapExtendsProofs FlambdaUpToLocationsSpec
  FlambdaUpToLocationsProofs FlambdaUpToLocationsMachineSpec.
From OxCamlFlambda2 Require Import FlambdaHeapLawsSpec.
Import ListNotations.

(* ======================================================================== *)
(* A step and a run of the two states                                       *)
(* ======================================================================== *)

(* What a step or a run of the two states comes to: both are
   undefined; or both step, to two states that are related again; or
   both exit by the same continuation, the values and the heap of the
   second being those of the first renamed, with cells more. *)
Definition results_extend (r r' : step_result) : Prop :=
  match r, r' with
  | Undefined, Undefined => True
  | Step t, Step t' =>
    state_locations_bound t ∧ state_extends_up_to_locations t t'
  | Exit k vs hp rd, Exit k' vs' hp' rd' =>
    k' = k
    ∧ locations_bound hp (locations_of_heap hp)
    ∧ locations_bound hp (locations_of_values vs)
    ∧ ∃ p : permutation,
        vs' = map (permute_value p) vs
        ∧ heap_extends (permute_heap p hp) hp'
  | _, _ => False
  end.

Lemma step_related (s s' : state) :
  state_locations_bound s ->
  state_extends_up_to_locations s s' ->
  results_extend (step s) (step s').
Proof.
  intros Hbound (p & Hext).
  destruct (step_permuted p s Hbound) as (p' & _ & Hstep).
  pose proof
    (step_extends (permute_state p s) s'
       (permute_state_locations_bound p s Hbound) Hext)
    as Hsteps.
  rewrite Hstep in Hsteps.
  pose proof (step_keeps_locations_bound s Hbound) as Hkeeps.
  destruct (step s) as [t | k vs hp rd | ]; simpl in Hsteps, Hkeeps |- *.
  - destruct (step s') as [t' | | ]; try contradiction.
    destruct Hsteps as (q & _ & Hext'). destruct Hkeeps as [Ht _].
    split; [ exact Ht | ].
    exists (compose_permutation q p').
    rewrite (act_compose _ _ state_laws). exact Hext'.
  - destruct (step s') as [ | k' vs' hp' rd' | ]; try contradiction.
    destruct Hsteps as (-> & -> & _ & Hhp & ->).
    destruct Hkeeps as (Hheap & Hvalues & _ & _).
    split; [ reflexivity | ]. split; [ exact Hheap | ].
    split; [ exact Hvalues | ].
    exists p'. split; [ reflexivity | ].
    rewrite Hhp. destruct Hext as (_ & _ & _ & _ & _ & Hheaps).
    exact Hheaps.
  - destruct (step s'); try contradiction. exact I.
Qed.

Lemma run_related (n : nat) :
  ∀ s s' : state,
    state_locations_bound s ->
    state_extends_up_to_locations s s' ->
    results_extend (run n s) (run n s').
Proof.
  induction n as [ | n IH]; intros s s' Hbound Hext.
  - simpl. split; assumption.
  - simpl. pose proof (step_related s s' Hbound Hext) as Hstep.
    destruct (step s) as [t | k vs hp rd | ],
      (step s') as [t' | k' vs' hp' rd' | ];
      try contradiction; try exact Hstep.
    destruct Hstep as [Ht Hext']. exact (IH t t' Ht Hext').
Qed.

(* ======================================================================== *)
(* Two exits                                                                *)
(* ======================================================================== *)

(* What the values reach in a heap that binds its locations and
   theirs is bound. *)
Lemma reaches_bound (hp : heap) (vs : list value) (l : location) :
  locations_bound hp (locations_of_heap hp) ->
  locations_bound hp (locations_of_values vs) ->
  reaches hp vs l ->
  is_bound l hp = true.
Proof.
  intros Hheap Hvs Hreach.
  induction Hreach as [l Hl | l l' c _ _ Hc Hl'].
  - exact (Hvs l Hl).
  - apply Hheap. apply in_flat_map. exists (l, c).
    split; [ exact (lookup_in _ _ _ Hc) | ]. simpl. right. exact Hl'.
Qed.

Lemma exits_extend (p : permutation) (vs : list value) (hp hp' : heap) :
  locations_bound hp (locations_of_heap hp) ->
  locations_bound hp (locations_of_values vs) ->
  heap_extends (permute_heap p hp) hp' ->
  exits_up_to_locations vs hp (map (permute_value p) vs) hp'.
Proof.
  intros Hheap Hvs Hext. exists p. split; [ reflexivity | ].
  intros l Hl. rewrite <- lookup_permute_heap. apply Hext.
  rewrite is_bound_permute_heap. exact (reaches_bound hp vs l Hheap Hvs Hl).
Qed.

(* ======================================================================== *)
(* The two states refine each other                                         *)
(* ======================================================================== *)

Theorem cells_more : cells_more_statement.
Proof.
  intros s s' Hbound Hext. split; split.
  - intros w (n & last & Hrun & Hstep & Hstatics).
    pose proof (run_related n s s' Hbound Hext) as Hrel.
    rewrite Hrun in Hrel.
    destruct (run n s') as [last' | | ] eqn:Hrun'; try contradiction.
    destruct Hrel as [Hlast Hext'].
    pose proof (step_related last last' Hlast Hext') as Hrel'.
    rewrite Hstep in Hrel'.
    destruct (step last') as [ | k' vs' hp' rd' | ] eqn:Hstep';
      try contradiction.
    destruct Hrel' as (-> & Hheap & Hvalues & p & -> & Hheaps).
    exists
      (Exit_world (exit_cont w) (map (permute_value p) (exit_values w))
         (state_statics last') hp' rd').
    split.
    + exists n, last'.
      split; [ exact Hrun' | split; [ exact Hstep' | reflexivity ] ].
    + split; [ reflexivity | ].
      exact (exits_extend p _ _ _ Hheap Hvalues Hheaps).
  - intros b Hnot Hb.
    destruct b as [k vs hp | | ]; [ | | contradiction Hnot; reflexivity ].
    + right. destruct Hb as (n & rd & Hrun').
      pose proof (run_related n s s' Hbound Hext) as Hrel.
      rewrite Hrun' in Hrel.
      destruct (run n s) as [ | k0 vs0 hp0 rd0 | ] eqn:Hrun;
        try contradiction.
      destruct
        (proj1 (exits_world_behaves s k0 vs0 hp0)
           (ex_intro _ n (ex_intro _ rd0 Hrun)))
        as (statics0 & rd1 & Hw).
      exists (Exit_world k0 vs0 statics0 hp0 rd1). exact Hw.
    + left. destruct Hb as (n & Hrun').
      pose proof (run_related n s s' Hbound Hext) as Hrel.
      rewrite Hrun' in Hrel.
      destruct (run n s) eqn:Hrun; try contradiction.
      exists n. exact Hrun.
  - intros w' (n & last' & Hrun' & Hstep' & Hstatics').
    pose proof (run_related n s s' Hbound Hext) as Hrel.
    rewrite Hrun' in Hrel.
    destruct (run n s) as [last | | ] eqn:Hrun; try contradiction.
    destruct Hrel as [Hlast Hext'].
    pose proof (step_related last last' Hlast Hext') as Hrel'.
    rewrite Hstep' in Hrel'.
    destruct (step last) as [ | k vs hp rd | ] eqn:Hstep; try contradiction.
    destruct Hrel' as (Hk & Hheap & Hvalues & p & Hvs & Hheaps).
    exists (Exit_world k vs (state_statics last) hp rd).
    split.
    + exists n, last.
      split; [ exact Hrun | split; [ exact Hstep | reflexivity ] ].
    + split; [ exact Hk | ]. simpl.
      apply exits_up_to_locations_sym. rewrite Hvs.
      exact (exits_extend p vs hp _ Hheap Hvalues Hheaps).
  - intros b Hnot Hb.
    destruct b as [k vs hp | | ]; [ | | contradiction Hnot; reflexivity ].
    + right. destruct Hb as (n & rd & Hrun).
      pose proof (run_related n s s' Hbound Hext) as Hrel.
      rewrite Hrun in Hrel.
      destruct (run n s') as [ | k0 vs0 hp0 rd0 | ] eqn:Hrun';
        try contradiction.
      destruct
        (proj1 (exits_world_behaves s' k0 vs0 hp0)
           (ex_intro _ n (ex_intro _ rd0 Hrun')))
        as (statics0 & rd1 & Hw).
      exists (Exit_world k0 vs0 statics0 hp0 rd1). exact Hw.
    + left. destruct Hb as (n & Hrun).
      pose proof (run_related n s s' Hbound Hext) as Hrel.
      rewrite Hrun in Hrel.
      destruct (run n s') eqn:Hrun'; try contradiction.
      exists n. exact Hrun'.
Qed.

Theorem permuted_refines_up_to_locations :
  permuted_refines_up_to_locations_statement.
Proof.
  intros p s Hbound. apply (cells_more s (permute_state p s) Hbound).
  exists p. repeat split.
Qed.

Theorem garbage_refines_up_to_locations :
  garbage_refines_up_to_locations_statement.
Proof.
  intros e vars conts statics hp hp' rd Hbound Hext.
  apply (cells_more _ _ Hbound). exists identity_permutation.
  rewrite (act_identity _ _ state_laws). repeat split. exact Hext.
Qed.

(* ======================================================================== *)
(* The first use                                                            *)
(* ======================================================================== *)

(* A defining expression that at most allocates leaves a heap that
   extends the heap that it was given. *)
Lemma at_most_generative_extends (statics : static_env) (hp hp' : heap)
    (rd rd' : read_record) (vars : env) (d : named) (v : value) :
  named_at_most_generative_effects d = true ->
  exec_named statics hp rd vars d = Some (v, hp', rd') ->
  heap_extends hp hp'.
Proof.
  intros Heffects Hexec.
  destruct d as [s | p args | | | | | ];
    try (rewrite exec_named_not_prim in Hexec by (intros ? ?; discriminate);
         destruct (eval_named _ _ _); [ | discriminate ];
         injection Hexec as _ <- _; apply heap_extends_refl).
  apply exec_named_prim_some in Hexec as (vs & _ & Hexec & _).
  simpl in Heffects. unfold at_most_generative_effects in Heffects.
  destruct (effects_of_prim p) as [ | mut | ] eqn:Hp; [ | | discriminate ].
  - rewrite (no_effects statics hp hp' p vs v Hp Hexec).
    apply heap_extends_refl.
  - destruct (only_generative_effects statics hp hp' p vs v mut Hp Hexec)
      as [[_ ->] | (_ & _ & c & ->)].
    + apply heap_extends_refl.
    + apply heap_extends_fresh;
        [ apply heap_extends_refl
          | apply FlambdaHeapLawsProofs.fresh_location ].
Qed.

Theorem unused_let_up_to_locations : unused_let_up_to_locations_statement.
Proof.
  intros x kind d body Heffects Hunused vars conts statics hp rd Hbound.
  destruct (exec_named statics hp rd vars d) as [[[v hp'] rd'] | ] eqn:Hd;
    [ destruct (kind_eqb (kind_of_value v) kind) eqn:Hkind | ].
  - pose proof (exec_named_keeps_reads statics hp hp' rd rd' vars d v Hd)
      as ->.
    pose proof
      (at_most_generative_extends statics hp hp' rd rd vars d v Heffects Hd)
      as Hext.
    apply
      (refines_up_to_locations_trans _
         (State body ((x, v) :: vars) conts statics hp' rd)).
    { apply refines_up_to_locations_of_refines, equivalent_refines,
        step_equivalent.
      rewrite step_let_exec, Hd, Hkind. reflexivity. }
    apply
      (refines_up_to_locations_trans _
         (State body vars conts statics hp' rd)).
    { apply refines_up_to_locations_of_refines, equivalent_refines,
        coincide_equivalent.
      - intros y Hy. simpl.
        destruct (Pos.eqb_spec y x) as [-> | _]; [ contradiction | ].
        reflexivity.
      - intros k _. apply (conts_agree_same identity_renaming).
        reflexivity. }
    exact
      (proj2
         (garbage_refines_up_to_locations body vars conts statics hp hp' rd
            Hbound Hext)).
  - apply refines_up_to_locations_of_refines, step_undefined_refines.
    rewrite step_let_exec, Hd, Hkind. reflexivity.
  - apply refines_up_to_locations_of_refines, step_undefined_refines.
    rewrite step_let_exec, Hd. reflexivity.
Qed.

(* ======================================================================== *)
(* The two controls                                                         *)
(* ======================================================================== *)

(* An allocation of a block with no field, bound to a variable that
   the body does not use. *)
Definition unused_allocation : named :=
  Prim (Heap (Make_block_with_identity Cell_mutable 0%Z)) [].

Definition allocated_cell : cell := Cell_block Cell_mutable 0%Z [].

(* The location that the allocation takes in the empty heap. *)
Definition first_location : location :=
  FlambdaHeapSpec.fresh_location empty_heap.

Definition exit_with (args : list simple) : expr :=
  Apply_cont (Apply_cont_expr 1%positive args None).

Theorem unused_allocation_not_refines :
  unused_allocation_not_refines_statement.
Proof.
  exists 1%positive, Value, unused_allocation, (exit_with []).
  split; [ reflexivity | ]. split.
  { intros Hfree. simpl in Hfree. inversion Hfree. }
  intros Hrefines.
  destruct (Hrefines [] [] empty_static_env empty_heap no_reads)
    as [Hexits _].
  assert (Hsource :
    behaves
      (State (Let 1%positive Value unused_allocation (exit_with [])) [] []
         empty_static_env empty_heap no_reads)
      (Exits 1%positive [] [(first_location, allocated_cell)])).
  { exists 2%nat, no_reads. vm_compute. reflexivity. }
  assert (Htarget :
    behaves (State (exit_with []) [] [] empty_static_env empty_heap no_reads)
      (Exits 1%positive [] empty_heap)).
  { exists 1%nat, no_reads. vm_compute. reflexivity. }
  pose proof (behaviour_unique _ _ _ (Hexits _ _ _ Hsource) Htarget) as Heq.
  discriminate Heq.
Qed.

Theorem unbound_location_observed : unbound_location_observed_statement.
Proof.
  exists 1%positive, Value, unused_allocation,
    (exit_with [Var 2%positive]),
    [(2%positive, Value_location first_location)], [], empty_static_env,
    empty_heap, no_reads.
  split; [ reflexivity | ]. split.
  { intros Hfree. simpl in Hfree.
    inversion Hfree as [? ? Hx | ? ? Hx]; [ discriminate Hx | inversion Hx ].
  }
  intros [Hexits _].
  destruct
    (Hexits
       (Exit_world 1%positive [Value_location first_location]
          empty_static_env [(first_location, allocated_cell)] no_reads))
    as (w' & Hw' & _ & p & _ & Hcells).
  { exists 1%nat,
      (State (exit_with [Var 2%positive])
         [(1%positive, Value_location first_location);
          (2%positive, Value_location first_location)]
         [] empty_static_env [(first_location, allocated_cell)] no_reads).
    split; [ vm_compute; reflexivity | ].
    split; vm_compute; reflexivity. }
  assert (Htarget :
    exits_world
      (State (exit_with [Var 2%positive])
         [(2%positive, Value_location first_location)] [] empty_static_env
         empty_heap no_reads)
      (Exit_world 1%positive [Value_location first_location]
         empty_static_env empty_heap no_reads)).
  { exists 0%nat,
      (State (exit_with [Var 2%positive])
         [(2%positive, Value_location first_location)] [] empty_static_env
         empty_heap no_reads).
    split; [ reflexivity | ]. split; vm_compute; reflexivity. }
  pose proof (exits_world_unique _ _ _ Hw' Htarget) as ->.
  specialize (Hcells first_location).
  simpl in Hcells.
  assert (Hreach :
    reaches [(first_location, allocated_cell)]
      [Value_location first_location] first_location).
  { apply Reaches_value. left. reflexivity. }
  specialize (Hcells Hreach). vm_compute in Hcells. discriminate Hcells.
Qed.
