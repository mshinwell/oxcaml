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


(* Proofs of the statements of FlambdaEquivarianceLocationsSpec.v.
   Nothing here needs review.

   A primitive run at a given location commutes with a permutation: the
   two allocations by computation, and every other primitive by
   FlambdaLocationsPrimitiveProofs.exec_prim_permuted_exactly. So does
   a [Let], and every other step does by
   FlambdaLocationsMachineProofs.step_not_let_permuted. The rest follows
   from that equation and from the laws of the actions
   (FlambdaLocationsProofs.action_laws): two locations that a state does
   not hold are exchanged by a swap that leaves the state as it is. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlOption OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaContainerTypesSpec
  FlambdaContainerTypesProofs FlambdaSemanticsSpec FlambdaHeapSpec
  FlambdaExitWorldSpec
  FlambdaNominalSpec FlambdaNominalProofs FlambdaNameAbstractionSpec
  FlambdaNameAbstractionProofs FlambdaFreshQuantifierSpec
  FlambdaFreshQuantifierProofs FlambdaLocationsSpec FlambdaLocationsProofs
  FlambdaLocationsPrimitiveSpec FlambdaLocationsPrimitiveProofs
  FlambdaLocationsMachineSpec FlambdaLocationsMachineProofs
  FlambdaExitWorldActionsSpec FlambdaHeapLawsSpec FlambdaSemanticsStepAtSpec
  FlambdaSemanticsStepAtProofs FlambdaEquivarianceLocationsSpec.
From OxCamlFlambda2 Require FlambdaHeapLawsProofs.
Import ListNotations.
Import Nominal.

(* ======================================================================== *)
(* The step at a location is equivariant                                    *)
(* ======================================================================== *)

Theorem exec_prim_at_permuted : exec_prim_at_permuted_statement.
Proof.
  intros p l statics h prim vs. unfold exec_prim_at.
  rewrite arguments_bound_permute.
  destruct (forallb (argument_bound statics h) vs); [ | reflexivity ].
  destruct prim as [u | b | vp | hp | rp];
    [ exact (exec_bound_prim_permuted_exactly p statics h (Unary u) vs
               eq_refl)
    | exact (exec_bound_prim_permuted_exactly p statics h (Binary b) vs
               eq_refl)
    | exact (exec_bound_prim_permuted_exactly p statics h (Variadic vp) vs
               eq_refl)
    |
    | exact (exec_bound_prim_permuted_exactly p statics h
               (Region_primitive rp) vs eq_refl) ].
  destruct hp as [mut tag | kind init field | kind | akind set_kind];
    [ | exact (exec_heap_write_permuted p statics h
                 (Block_set kind init field) vs eq_refl)
    | | exact (exec_heap_write_permuted p statics h
                 (Array_set akind set_kind) vs eq_refl) ].
  - (* A block that has an identity *)
    cbn [exec_bound_prim_at exec_heap_primitive_at].
    rewrite
      (forallb_map_moved _ (fun v => kind_eqb (kind_of_value v) Value))
      by (intros v; rewrite kind_of_permute_value; reflexivity).
    destruct (forallb _ vs); reflexivity.
  - (* A mutable array *)
    destruct vs as [ | v vs]; [ reflexivity | ].
    cbn [exec_bound_prim_at exec_heap_primitive_at map].
    change (permute_value p v :: map (permute_value p) vs)
      with (map (permute_value p) (v :: vs)).
    rewrite array_made_permute.
    destruct (array_made kind (v :: vs)); reflexivity.
Qed.

(* A step that is not a [Let] is the step of the machine, whatever the
   location. *)
Lemma step_at_not_let (l : location) (s : state) :
  is_let (state_expr s) = false -> step_at l s = step s.
Proof.
  intros Hnot. destruct s as [e vars conts statics hp rd].
  destruct e; [ discriminate Hnot | reflexivity .. ].
Qed.

(* A named expression run at a location commutes with a permutation. *)
Lemma exec_named_at_permuted (p : permutation) (l : location)
    (statics : static_env) (hp : heap) (rd : read_record) (vars : env)
    (d : named) :
  exec_named_at (permute p l) (permute_static_env p statics)
    (permute_heap p hp) (permute_reads p rd) (permute_env p vars) d
  = option_map
      (fun r : value * heap * read_record =>
         (permute_value p (fst (fst r)), permute_heap p (snd (fst r)),
          permute_reads p (snd r)))
      (exec_named_at l statics hp rd vars d).
Proof.
  destruct d as [s | prim args | code slots | fslot decls slots
    | slot closure | pfrom slot closure | move_from move_to closure].
  2: {
    cbn [exec_named_at]. rewrite eval_simples_permuted.
    destruct (eval_simples vars args) as [vs | ]; [ | reflexivity ].
    cbn [option_map]. rewrite exec_prim_at_permuted.
    destruct (exec_prim_at l statics hp prim vs) as [[v h'] | ];
      reflexivity. }
  all:
    cbn [exec_named_at exec_named]; rewrite eval_named_permuted;
    match goal with
    | |- context [eval_named ?statics0 ?vars0 ?d] =>
      destruct (eval_named statics0 vars0 d)
    end;
    reflexivity.
Qed.

Theorem step_at_permuted : step_at_permuted_statement.
Proof.
  intros p l s.
  destruct (is_let (state_expr s)) eqn:Hlet.
  2: {
    rewrite !step_at_not_let by exact Hlet.
    exact (step_not_let_permuted p s Hlet). }
  destruct s as [e vars conts statics hp rd].
  destruct e as [x kind d body | | | | | | | | ]; try discriminate Hlet.
  cbn [step_at permute_state state_expr state_vars state_conts
    state_statics state_heap state_reads].
  unfold rule_let_at. rewrite exec_named_at_permuted.
  destruct (exec_named_at l statics hp rd vars d) as [[[v hp'] rd'] | ];
    cbn [option_map fst snd]; [ | reflexivity ].
  rewrite kind_of_permute_value.
  destruct (kind_eqb (kind_of_value v) kind); reflexivity.
Qed.

Theorem step_at_equivariant : step_at_equivariant_statement.
Proof. intros p [l s]. exact (step_at_permuted p l s). Qed.

(* ======================================================================== *)
(* What a step comes to, a behaviour and a world hold locations             *)
(* ======================================================================== *)

Theorem result_locations_nominal : result_locations_nominal_statement.
Proof. exact (nominal_of_laws _ _ result_laws). Qed.

(* A behaviour: the values and the heap of an exit. *)
Lemma behaviour_laws : action_laws permute_behaviour locations_of_behaviour.
Proof.
  pose proof values_laws as Hvalues. pose proof heap_laws as Hheap.
  constructor.
  - intros [k vs hp | | ]; simpl; [ | reflexivity | reflexivity ].
    rewrite (act_identity _ _ Hvalues vs), (act_identity _ _ Hheap).
    reflexivity.
  - intros second first [k vs hp | | ]; simpl;
      [ | reflexivity | reflexivity ].
    rewrite (act_compose _ _ Hvalues second first vs),
      (act_compose _ _ Hheap).
    reflexivity.
  - intros p [k vs hp | | ]; simpl; [ | reflexivity | reflexivity ].
    rewrite map_app. unfold locations_of_values.
    rewrite (act_names _ _ Hvalues p vs), (act_names _ _ Hheap).
    reflexivity.
  - intros p p' [k vs hp | | ] Hagree; simpl;
      [ | reflexivity | reflexivity ].
    simpl in Hagree.
    rewrite (act_ext _ _ Hvalues p p' vs), (act_ext _ _ Hheap p p' hp);
      [ reflexivity | | ];
      intros name Hname; apply Hagree; rewrite in_app_iff; auto.
Qed.

Theorem behaviour_locations_nominal : behaviour_locations_nominal_statement.
Proof. exact (nominal_of_laws _ _ behaviour_laws). Qed.

(* A world: its values, its static environment, its heap and its read
   record. *)
Lemma exit_world_laws :
  action_laws permute_exit_world locations_of_exit_world.
Proof.
  pose proof values_laws as Hvalues. pose proof static_env_laws as Hstatics.
  pose proof heap_laws as Hheap. pose proof reads_laws as Hreads.
  constructor.
  - intros [k vs statics hp rd]. unfold permute_exit_world.
    cbn [exit_cont exit_values exit_statics exit_heap exit_reads].
    rewrite (act_identity _ _ Hvalues vs), (act_identity _ _ Hstatics),
      (act_identity _ _ Hheap), (act_identity _ _ Hreads).
    reflexivity.
  - intros second first [k vs statics hp rd]. unfold permute_exit_world.
    cbn [exit_cont exit_values exit_statics exit_heap exit_reads].
    rewrite (act_compose _ _ Hvalues second first vs),
      (act_compose _ _ Hstatics), (act_compose _ _ Hheap),
      (act_compose _ _ Hreads).
    reflexivity.
  - intros p [k vs statics hp rd].
    unfold locations_of_exit_world, permute_exit_world, locations_of_values.
    cbn [exit_cont exit_values exit_statics exit_heap exit_reads].
    rewrite !map_app, (act_names _ _ Hvalues p vs), (act_names _ _ Hstatics),
      (act_names _ _ Hheap), (act_names _ _ Hreads).
    reflexivity.
  - intros p p' [k vs statics hp rd] Hagree.
    unfold locations_of_exit_world in Hagree. unfold permute_exit_world.
    cbn [exit_cont exit_values exit_statics exit_heap exit_reads] in *.
    rewrite (act_ext _ _ Hvalues p p' vs),
      (act_ext _ _ Hstatics p p' statics), (act_ext _ _ Hheap p p' hp),
      (act_ext _ _ Hreads p p' rd);
      [ reflexivity | | | | ];
      intros name Hname; apply Hagree; rewrite !in_app_iff; auto.
Qed.

Theorem exit_world_locations_nominal :
  exit_world_locations_nominal_statement.
Proof. exact (nominal_of_laws _ _ exit_world_laws). Qed.

(* ======================================================================== *)
(* The choice of the location                                               *)
(* ======================================================================== *)

(* The swap of two locations that a list does not hold fixes the list. *)
Lemma swap_fixes (l l' : location) (names : list location) :
  among l names = false ->
  among l' names = false ->
  fixes [(l, l')] names.
Proof.
  intros Hl Hl' name Hname. cbn [permute].
  apply swap_other; intros ->; congruence.
Qed.

Theorem step_at_fresh_choice : step_at_fresh_choice_statement.
Proof.
  intros l l' s Hl Hl'.
  pose proof (step_at_permuted [(l, l')] l s) as Hmoved.
  rewrite (act_fixes _ _ _ _ state_laws (swap_fixes l l' _ Hl Hl'))
    in Hmoved.
  cbn [permute] in Hmoved. rewrite swap_first in Hmoved. exact Hmoved.
Qed.

Theorem fresh_location_is_fresh_name : fresh_location_is_fresh_name_statement.
Proof. intros h. reflexivity. Qed.

Theorem fresh_location_fresh_for_state :
  fresh_location_fresh_for_state_statement.
Proof.
  intros s Hbound.
  destruct (among (fresh_location (state_heap s)) (locations_of_state s))
    eqn:Hamong;
    [ | reflexivity ].
  exfalso. apply among_In in Hamong. specialize (Hbound _ Hamong).
  unfold is_bound in Hbound.
  rewrite FlambdaHeapLawsProofs.fresh_location in Hbound. discriminate.
Qed.

Theorem step_at_any_fresh : step_at_any_fresh_statement.
Proof.
  intros Q s HQ.
  assert (Hequivariant :
            equivariant (pair_names single_name state_locations)
              propositions (fun ls => Q (step_at (fst ls) (snd ls)))).
  { intros p [l s'].
    change (Q (step_at (permute p l) (permute_state p s'))
            <-> Q (step_at l s')).
    rewrite step_at_permuted. apply HQ. }
  assert (Hrespects :
            respects_equal (pair_names single_name state_locations)
              propositions (fun ls => Q (step_at (fst ls) (snd ls)))).
  { intros [l1 s1] [l2 s2] [Hsame_l Hsame_s].
    cbn in Hsame_l, Hsame_s. subst. apply iff_refl. }
  exact (some_any_nominal state state_locations
           (fun ls => Q (step_at (fst ls) (snd ls))) s
           state_locations_nominal Hequivariant Hrespects).
Qed.

Theorem step_any_fresh : step_any_fresh_statement.
Proof.
  intros Q s HQ Hbound.
  destruct (step_at_any_fresh Q s HQ) as [Hall Hsome].
  pose proof (fresh_location_fresh_for_state s Hbound) as Hfresh.
  rewrite step_at_fresh. split.
  - intros Hstep. apply Hsome.
    exists (fresh_location (state_heap s)). split; assumption.
  - intros Hfor. exact (proj1 Hall Hfor _ Hfresh).
Qed.

(* ======================================================================== *)
(* The step as a relation                                                   *)
(* ======================================================================== *)

(* The relation holds of a state and a result moved where it holds of
   the two. *)
Lemma steps_to_permuted (p : permutation) (s : state)
    (result : step_result) :
  steps_to s result ->
  steps_to (permute_state p s) (permute_result p result).
Proof.
  intros (l & Hfresh & Hstep). exists (permute p l). split.
  - rewrite (act_names _ _ state_laws), among_permuted. exact Hfresh.
  - rewrite step_at_permuted, Hstep. reflexivity.
Qed.

Theorem steps_to_equivariant : steps_to_equivariant_statement.
Proof.
  intros p [s result].
  change (steps_to (permute_state p s) (permute_result p result)
          <-> steps_to s result).
  split; [ | apply steps_to_permuted ].
  intros Hmoved.
  apply (steps_to_permuted (inverse_permutation p)) in Hmoved.
  rewrite (proj1 (act_inverse _ _ p s state_laws)),
    (proj1 (act_inverse _ _ p result result_laws)) in Hmoved.
  exact Hmoved.
Qed.

Theorem step_steps_to : step_steps_to_statement.
Proof.
  intros s Hbound. exists (fresh_location (state_heap s)). split.
  - exact (fresh_location_fresh_for_state s Hbound).
  - symmetry. apply step_at_fresh.
Qed.

Theorem steps_to_determinate : steps_to_determinate_statement.
Proof.
  intros s result result' (l & Hl & Hresult) (l' & Hl' & Hresult').
  exists [(l, l')]. split; [ exact (swap_fixes l l' _ Hl Hl') | ].
  rewrite <- Hresult', <- Hresult. exact (step_at_fresh_choice l l' s Hl Hl').
Qed.
