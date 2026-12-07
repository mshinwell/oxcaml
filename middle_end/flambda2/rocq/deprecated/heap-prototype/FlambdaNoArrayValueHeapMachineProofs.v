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

(* Proofs of the statements of FlambdaNoArrayValueHeapMachineSpec.v, moved
   here with their text unchanged from FlambdaNoArrayValueProofs.v. Nothing
   here needs review. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlOption OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaContainerTypesSpec
  FlambdaContainerTypesProofs FlambdaPrimitive FlambdaSemanticsSpec
  FlambdaSemanticsLawsProofs FlambdaNominalSpec FlambdaAlphaSpec
  FlambdaEquivarianceSpec FlambdaEquivarianceProofs FlambdaHeapSpec
  FlambdaHeapLawsProofs FlambdaHeapMachineSpec FlambdaHeapMachineProofs
  FlambdaHeapEquivarianceSpec FlambdaHeapEquivarianceProofs FlambdaLiftSpec
  FlambdaLiftProofs FlambdaWellFormedSpec FlambdaMyClosureSpec
  FlambdaEquivarianceTactic FlambdaNoArrayValueSpec.
From OxCamlFlambda2 Require Import FlambdaHeapLawsSpec.
From OxCamlFlambda2 Require Import FlambdaNoArrayValueProofs
  FlambdaNoArrayValueHeapMachineSpec.
Import ListNotations.

(* ======================================================================== *)
(* The machine with a heap                                                  *)
(* ======================================================================== *)

Definition heap_result_free_of_arrays (result : heap_step_result) : Prop :=
  match result with
  | Heap_step s' => heap_state_free_of_arrays s'
  | Heap_exit _ o => outcome_no_array_value o
  | Heap_undefined => True
  end.

(* A [Let] of a primitive is run by [exec_prim]; any other step is the
   step of the machine, with the heap carried along. *)
Lemma heap_step_result_free_of_arrays (s : heap_state) :
  heap_state_free_of_arrays s -> heap_result_free_of_arrays (heap_step s).
Proof.
  intros Hs. destruct (is_let_prim (hs_expr s)) eqn:Hprim.
  - destruct s as [e vars conts statics h]. simpl in Hprim.
    destruct e as [x kind d body | | | | | | | | ]; try discriminate.
    destruct d as [ | p args | | | | | ]; try discriminate.
    destruct Hs as (Hexpr & Hvars & Hconts & Hcode & Hstatics & Hheap).
    simpl in Hexpr, Hvars, Hconts, Hcode, Hstatics, Hheap.
    apply orb_false_iff in Hexpr as [Hp Hbody].
    unfold heap_step, heap_exec_named.
    destruct (eval_simples vars args) as [vs | ] eqn:Hargs; simpl;
      [ | exact I ].
    destruct (exec_prim statics h p vs) as [[v h'] | ] eqn:Hexec;
      [ | exact I ].
    destruct (kind_eqb (kind_of_value v) kind); [ | exact I ].
    destruct
      (exec_prim_no_array_value statics h h' p vs v Hp Hstatics Hheap
         (proj1 (forallb_forall _ _)
            (eval_simples_no_array_value vars Hvars args vs Hargs))
         Hexec)
      as [Hv Hh'].
    repeat split; simpl; try assumption.
    intros y w [[= <- <-] | Hin]; [ exact Hv | exact (Hvars y w Hin) ].
  - pose proof (heap_step_agrees s Hprim) as Hagrees.
    pose proof (step_result_free_of_arrays (forget_heap s) Hs) as Hresult.
    destruct Hs as (_ & _ & _ & _ & Hstatics & Hheap).
    destruct (heap_step s) as [s' | k o | ],
      (step (forget_heap s)) as [t | k' vs hp rd | ];
      try contradiction.
    + destruct Hagrees as [<- _]. exact Hresult.
    + destruct Hagrees as [_ ->]. destruct Hresult as [Hvs _].
      split; [ | split ].
      * apply forallb_forall. exact Hvs.
      * exact Hstatics.
      * exact Hheap.
    + exact I.
Qed.

Theorem heap_step_free_of_arrays : heap_step_free_of_arrays_statement.
Proof. exact heap_step_result_free_of_arrays. Qed.

Theorem heap_run_free_of_arrays : heap_run_free_of_arrays_statement.
Proof.
  intros n. induction n as [ | n IH]; intros s Hs; simpl; [ exact Hs | ].
  pose proof (heap_step_result_free_of_arrays s Hs) as Hresult.
  destruct (heap_step s) as [next | k o | ]; [ exact (IH next Hresult) | .. ];
    exact Hresult.
Qed.

(* ======================================================================== *)
(* Renaming                                                                 *)
(* ======================================================================== *)

Theorem heap_state_free_of_arrays_renamed :
  heap_state_free_of_arrays_renamed_statement.
Proof.
  intros r s. unfold heap_state_free_of_arrays.
  rewrite forget_heap_equivariant. apply state_free_of_arrays_renamed.
Qed.

(* By the proof of
   FlambdaHeapEquivarianceProofs.heap_expr_refines_equivariant, with
   the second condition on the state carried along. *)
Theorem heap_expr_refines_free_of_arrays_equivariant :
  heap_expr_refines_free_of_arrays_equivariant_statement.
Proof.
  intros r source target Hrefines vars conts statics h Hclosed Hfree.
  rewrite !heap_state_of_renamed_expr.
  rewrite heap_state_of_renamed_expr in Hclosed, Hfree.
  apply heap_refines_equivariant, Hrefines.
  - apply (state_closed_renamed (inverse_renaming r)) in Hclosed.
    destruct (rename_heap_state_inverse r
                (Heap_state source (rename_env (inverse_renaming r) vars)
                   (rename_cont_env (inverse_renaming r) conts)
                   (rename_static_env (inverse_renaming r) statics) h))
      as [Hleft _].
    rewrite Hleft in Hclosed. exact Hclosed.
  - exact (proj1 (heap_state_free_of_arrays_renamed r _) Hfree).
Qed.

(* The witness of FlambdaHeapMachineProofs.delete_write_wrong, a write
   into a block, and its proof, with the state shown free of arrays. *)
Theorem delete_write_wrong_free_of_arrays :
  delete_write_wrong_free_of_arrays_statement.
Proof.
  pose (kind := Block_access_values None None Any_value).
  pose (body :=
          Apply_cont (Apply_cont_expr 3%positive [Var 2%positive] None)).
  pose (one := Value_const (Tagged_immediate 1)).
  pose (five := Value_const (Tagged_immediate 5)).
  pose (h := [(1%positive, Cell_block Cell_mutable 0 [one])]).
  exists 1%positive, Value, (Heap (Block_set kind Assignment 0)),
    [Var 2%positive; Const (Tagged_immediate 5)], body.
  split; [ reflexivity | ].
  intros Hrefines.
  specialize
    (Hrefines [(2%positive, Value_location 1%positive)] [] empty_static_env h).
  destruct Hrefines as [Hexits _].
  { split; [ split | split ]; simpl.
    - intros l c v. unfold h.
      destruct l; simpl; try discriminate.
      intros [= <-]. simpl. intros [<- | [ ]].
      split; [ intros l [ ] | reflexivity ].
    - intros s a v. discriminate.
    - intros y v [[= <- <-] | [ ]]. intros l [<- | [ ]]. reflexivity.
    - intros k c [ ]. }
  { split; [ reflexivity | ]. simpl.
    split; [ | split; [ | split; [ | split ] ] ].
    - intros y v [[= <- <-] | [ ]]. reflexivity.
    - intros k c [ ].
    - intros id c [ ].
    - intros s a [ ].
    - intros l c [[= <- <-] | [ ]]. reflexivity. }
  destruct
    (Hexits 3%positive
       (Outcome [Value_location 1%positive] empty_static_env
          ((1%positive, Cell_block Cell_mutable 0 [five]) :: h)))
    as (o' & [fuel Htarget] & Hrelated).
  { exists 2%nat. reflexivity. }
  destruct fuel as [ | fuel]; [ discriminate | ].
  simpl in Htarget. injection Htarget as <-.
  destruct Hrelated as (r & Hvalid & Hvalues).
  simpl in Hvalid, Hvalues.
  inversion Hvalues as [ | v v' vs vs' Hfirst _]; subst.
  apply (value_related_location _ _ _ _ _ _ _ _ Hvalid) in Hfirst
    as (l' & [= <-] & Hl).
  destruct (proj1 (proj2 Hvalid) _ _ Hl)
    as (c & c' & [= <-] & [= <-] & Hcell).
  destruct Hcell as (_ & _ & Hfields).
  inversion Hfields as [ | field field' fields fields' Hfield _]; subst.
  apply (value_related_immediate _ _ _ _ _ _ _ _ Hvalid) in Hfield.
  discriminate.
Qed.

(* ======================================================================== *)
(* The relation of the machine with a heap                                  *)
(* ======================================================================== *)

Lemma Forall2_no_array_value (R : value -> value -> Prop)
    (l l' : list value) :
  Forall2 R l l' ->
  forallb no_array_value l = true ->
  forallb no_array_value l' = true ->
  Forall2
    (fun w w' => R w w' ∧ no_array_value w = true ∧ no_array_value w' = true)
    l l'.
Proof.
  induction 1 as [ | w w' l l' Hw _ IH]; simpl; [ constructor | ].
  intros Hl Hl'. apply andb_true_iff in Hl as [Hw1 Hl].
  apply andb_true_iff in Hl' as [Hw1' Hl'].
  constructor; [ auto | exact (IH Hl Hl') ].
Qed.

(* A rule is the same rule under a correspondence that relates the same
   locations. *)
Lemma value_step_same_locations (poison_refines : bool)
    (r r' : correspondence) (statics statics' : static_env)
    (R : value -> value -> Prop) (v v' : value) :
  (∀ l l' : location, corr_locations r l l' -> corr_locations r' l l') ->
  value_step poison_refines r statics statics' R v v' ->
  value_step poison_refines r' statics statics' R v v'.
Proof.
  intros Hlocations H.
  destruct H
    as [c | l l' Hl | v v' tag fields fields' Hb Hb' Hfields
       | v v' c c' Hn Hn' Hc | c | v v' bytes Hs Hs'
       | v v' fslot fdecls slots slots' Hc Hc' Hnames Hslots Hsiblings
       | gslot gdecls gslots Hgslot | s Hs Hs'
       | kind v' Hpoison Hkind
       | pcallee pcallee' pargs pargs' parity Hpcallee Hpargs
       | v v' elements elements' Ha Ha' Helements].
  - apply Step_const.
  - apply Step_location. exact (Hlocations l l' Hl).
  - exact (Step_block _ _ _ _ _ v v' tag fields fields' Hb Hb' Hfields).
  - exact (Step_boxed_number _ _ _ _ _ v v' c c' Hn Hn' Hc).
  - apply Step_same_boxed_number.
  - exact (Step_string _ _ _ _ _ v v' bytes Hs Hs').
  - exact
      (Step_closure _ _ _ _ _ v v' fslot fdecls slots slots' Hc Hc' Hnames
         Hslots Hsiblings).
  - exact (Step_same_closure_of_set _ _ _ _ _ gslot gdecls gslots Hgslot).
  - exact (Step_opaque_symbol _ _ _ _ _ s Hs Hs').
  - exact (Step_poison _ _ _ _ _ kind v' Hpoison Hkind).
  - exact
      (Step_partial_application _ _ _ _ _ pcallee pcallee' pargs pargs'
         parity Hpcallee Hpargs).
  - exact (Step_array _ _ _ _ _ v v' elements elements' Ha Ha' Helements).
Qed.

Section Relation.

Variable poison_refines : bool.
Variable r : correspondence.
Variables statics statics' : static_env.
Hypothesis Hstatics : statics_no_array_value statics.
Hypothesis Hstatics' : statics_no_array_value statics'.

Lemma value_step_no_array_value_here (R : value -> value -> Prop)
    (v v' : value) :
  no_array_value v = true ->
  no_array_value v' = true ->
  value_step poison_refines r statics statics' R v v' ->
  value_step poison_refines r statics statics'
    (fun w w' => R w w' ∧ no_array_value w = true ∧ no_array_value w' = true)
    v v'.
Proof.
  intros Hv Hv' H. revert Hv Hv'.
  destruct H
    as [c | l l' Hl | v v' tag fields fields' Hb Hb' Hfields
       | v v' c c' Hn Hn' Hc | c | v v' bytes Hs Hs'
       | v v' fslot fdecls slots slots' Hc Hc' Hnames Hslots Hsiblings
       | gslot gdecls gslots Hgslot | s Hs Hs'
       | kind v' Hpoison Hkind
       | pcallee pcallee' pargs pargs' parity Hpcallee Hpargs
       | v v' elements elements' Ha Ha' Helements];
    intros Hv Hv'.
  - apply Step_const.
  - apply Step_location. exact Hl.
  - apply (Step_block _ _ _ _ _ v v' tag fields fields' Hb Hb').
    exact
      (Forall2_no_array_value R fields fields' Hfields
         (block_of_no_array_value statics Hstatics v tag fields Hv Hb)
         (block_of_no_array_value statics' Hstatics' v' tag fields' Hv' Hb')).
  - exact (Step_boxed_number _ _ _ _ _ v v' c c' Hn Hn' Hc).
  - apply Step_same_boxed_number.
  - exact (Step_string _ _ _ _ _ v v' bytes Hs Hs').
  - pose proof
      (closure_in_set_no_array_value statics Hstatics v fslot fdecls slots
         Hv Hc)
      as Hfree.
    pose proof
      (closure_in_set_no_array_value statics' Hstatics' v' fslot fdecls
         slots' Hv' Hc')
      as Hfree'.
    unfold slots_no_array_value in Hfree, Hfree'.
    rewrite <- forallb_of_map in Hfree, Hfree'.
    apply (Step_closure _ _ _ _ _ v v' fslot fdecls slots slots' Hc Hc'
             Hnames);
      [ exact (Forall2_no_array_value R _ _ Hslots Hfree Hfree') | ].
    destruct Hsiblings as [Hbound | [Hsome Hnone]];
      [ left; exact Hbound | right; split; [ | exact Hnone ] ].
    intros move_to w Hw. destruct (Hsome move_to w Hw) as (w' & Hw' & HR).
    exists w'. split; [ exact Hw' | ]. split; [ exact HR | ]. split.
    + exact
        (project_function_slot_no_array_value statics fslot move_to v w Hv
           Hw).
    + exact
        (project_function_slot_no_array_value statics' fslot move_to v' w'
           Hv' Hw').
  - exact (Step_same_closure_of_set _ _ _ _ _ gslot gdecls gslots Hgslot).
  - exact (Step_opaque_symbol _ _ _ _ _ s Hs Hs').
  - exact (Step_poison _ _ _ _ _ kind v' Hpoison Hkind).
  - simpl in Hv, Hv'. apply andb_true_iff in Hv as [Hcallee Hargs].
    apply andb_true_iff in Hv' as [Hcallee' Hargs'].
    apply Step_partial_application; [ auto | ].
    exact (Forall2_no_array_value R pargs pargs' Hpargs Hargs Hargs').
  - apply (Step_array _ _ _ _ _ v v' elements elements' Ha Ha').
    exact
      (Forall2_no_array_value R elements elements' Helements
         (array_of_elements_no_array_value statics Hstatics v elements Hv Ha)
         (array_of_elements_no_array_value statics' Hstatics' v' elements'
            Hv' Ha')).
Qed.

Let restricted : correspondence := restrict_to_no_array_value r.

Lemma value_related_restrict (v v' : value) :
  value_related poison_refines r statics statics' v v' ->
  no_array_value v = true ->
  no_array_value v' = true ->
  value_related poison_refines restricted statics statics' v v'.
Proof.
  revert v v'.
  apply
    (value_related_induction poison_refines r statics statics'
       (fun v v' =>
          no_array_value v = true ->
          no_array_value v' = true ->
          value_related poison_refines restricted statics statics' v v')).
  - intros v v' Hcorr Hv Hv'. apply Related_corr. simpl. auto.
  - intros v v' Hstep Hv Hv'. apply Related_step.
    apply (value_step_same_locations poison_refines r restricted);
      [ intros l l' Hl; exact Hl | ].
    apply (value_step_no_array_value_here _ v v' Hv Hv') in Hstep.
    revert Hstep. apply value_step_mono.
    intros a a' [[_ IH] [Ha Ha']]. exact (IH Ha Ha').
Qed.

Lemma value_related_unrestrict (v v' : value) :
  value_related poison_refines restricted statics statics' v v' ->
  value_related poison_refines r statics statics' v v'.
Proof.
  revert v v'.
  apply
    (value_related_induction poison_refines restricted statics statics'
       (fun v v' => value_related poison_refines r statics statics' v v')).
  - intros v v' [Hcorr _]. apply Related_corr. exact Hcorr.
  - intros v v' Hstep. apply Related_step.
    apply (value_step_same_locations poison_refines restricted r);
      [ intros l l' Hl; exact Hl | ].
    revert Hstep. apply value_step_mono. intros a a' [_ IH]. exact IH.
Qed.

Lemma values_related_restrict (vs vs' : list value) :
  Forall2 (value_related poison_refines r statics statics') vs vs' ->
  forallb no_array_value vs = true ->
  forallb no_array_value vs' = true ->
  Forall2 (value_related poison_refines restricted statics statics') vs vs'.
Proof.
  intros Hrelated Hvs Hvs'.
  apply (Forall2_no_array_value _ _ _ Hrelated Hvs) in Hvs'.
  revert Hvs'. apply Forall2_mono.
  intros a a' (Ha & Hfree & Hfree').
  exact (value_related_restrict a a' Ha Hfree Hfree').
Qed.

Lemma correspondence_valid_restrict (h h' : heap) :
  heap_no_array_value h ->
  heap_no_array_value h' ->
  correspondence_valid poison_refines r statics statics' h h' ->
  correspondence_valid poison_refines restricted statics statics' h h'.
Proof.
  intros Hheap Hheap' (Hbijection & Hcells & Hvalues).
  split; [ exact Hbijection | split ].
  - intros l l' Hl.
    destruct (Hcells l l' Hl) as (c & c' & Hc & Hc' & Hrelated).
    exists c, c'. split; [ exact Hc | split; [ exact Hc' | ] ].
    pose proof (Hheap l c (lookup_in _ _ _ Hc)) as Hfree.
    pose proof (Hheap' l' c' (lookup_in _ _ _ Hc')) as Hfree'.
    unfold cell_no_array_value in Hfree, Hfree'.
    destruct c as [m t fs | k es], c' as [m' t' fs' | k' es'];
      simpl in Hrelated, Hfree, Hfree' |- *; try contradiction.
    + destruct Hrelated as (Hm & Ht & Hfs).
      split; [ exact Hm | split; [ exact Ht | ] ].
      exact (values_related_restrict fs fs' Hfs Hfree Hfree').
    + destruct Hrelated as (Hk & Hes). split; [ exact Hk | ].
      exact (values_related_restrict es es' Hes Hfree Hfree').
  - intros v v' (Hcorr & Hv & Hv').
    apply (value_step_same_locations poison_refines r restricted);
      [ intros l l' Hl; exact Hl | ].
    pose proof (Hvalues v v' Hcorr) as Hstep.
    apply (value_step_no_array_value_here _ v v' Hv Hv') in Hstep.
    revert Hstep. apply value_step_mono.
    intros a a' (Ha & Hfree & Hfree').
    exact (value_related_restrict a a' Ha Hfree Hfree').
Qed.

End Relation.

Theorem value_step_no_array_value : value_step_no_array_value_statement.
Proof.
  intros poison_refines r statics statics' R v v' Hstatics Hstatics'.
  exact
    (value_step_no_array_value_here poison_refines r statics statics'
       Hstatics Hstatics' R v v').
Qed.

Theorem value_related_restricted : value_related_restricted_statement.
Proof.
  intros poison_refines r statics statics' h h' Hstatics Hstatics' Hheap
    Hheap' Hvalid.
  split.
  - exact
      (correspondence_valid_restrict poison_refines r statics statics'
         Hstatics Hstatics' h h' Hheap Hheap' Hvalid).
  - intros v v' Hv Hv'. split.
    + intros Hrelated.
      exact
        (value_related_restrict poison_refines r statics statics' Hstatics
           Hstatics' v v' Hrelated Hv Hv').
    + exact (value_related_unrestrict poison_refines r statics statics' v v').
Qed.

Theorem outcome_related_no_array_value :
  outcome_related_no_array_value_statement.
Proof.
  intros poison_refines o o' (Hvs & Hstatics & Hheap)
    (Hvs' & Hstatics' & Hheap').
  split.
  - intros (r & Hvalid & Hvalues).
    exists (restrict_to_no_array_value r). split; [ | split ].
    + intros v v' (_ & Hv & Hv'). split; assumption.
    + exact
        (correspondence_valid_restrict poison_refines r _ _ Hstatics
           Hstatics' _ _ Hheap Hheap' Hvalid).
    + apply
        (values_related_restrict poison_refines r _ _ Hstatics Hstatics' _ _
           Hvalues);
        apply forallb_forall; assumption.
  - intros (r & _ & Hvalid & Hvalues). exists r. split; assumption.
Qed.
