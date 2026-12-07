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


(* Proofs of the statements of FlambdaStaticNamesObserversSpec.v.
   Nothing here needs review.

   An observer holds no symbol and no code id, so an induction on its
   body shows that every renaming fixes it. The machine commutes with a
   renaming (FlambdaStaticNamesMachineProofs.v), and a renaming keeps
   the constants, the locations and the keys of a heap, so a result and
   the result renamed are related both ways; the other direction is the
   first one for the inverse renaming. The equivalences then follow by
   the transitivity of the relation of the observers, between results,
   between worlds and between states. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaContainerTypesSpec
  FlambdaValueSpec FlambdaHeapSpec FlambdaSemanticsStateSpec
  FlambdaSemanticsSpec
  FlambdaImportsSpec FlambdaExitWorldSpec FlambdaExitWorldProofs
  FlambdaRunUnderSpec FlambdaWellFormedSpec FlambdaStaticsInScopeSpec
  FlambdaObserversSpec
  FlambdaObserversProofs FlambdaRefinesModuloSpec FlambdaObserversLawsSpec
  FlambdaObserversLawsProofs FlambdaNominalSpec FlambdaStaticNamesSpec
  FlambdaStaticNamesProofs FlambdaStaticNamesMachineSpec
  FlambdaStaticNamesMachineProofs FlambdaStaticNamesObserversSpec.
From OxCamlFlambda2 Require FlambdaUnitFromProofs.
Import ListNotations.

(* ======================================================================== *)
(* A term that names no static name                                         *)
(* ======================================================================== *)

Section No_static.

Variable r : static_renaming.

(* With no symbol in scope, a simple is no symbol. *)
Lemma simple_no_static_fixed (s : simple) :
  simple_statics_in_scope [] s = true -> relabel_simple r s = s.
Proof.
  destruct s as [x | sym | c]; cbn; intros Hscope;
    [ reflexivity | discriminate Hscope | reflexivity ].
Qed.

Lemma simples_no_static_fixed (args : list simple) :
  simples_statics_in_scope [] args = true ->
  map (relabel_simple r) args = args.
Proof.
  intros Hscope. apply map_fixed_Forall, Forall_forall. intros s Hin.
  unfold simples_statics_in_scope in Hscope.
  rewrite forallb_forall in Hscope.
  apply simple_no_static_fixed, Hscope, Hin.
Qed.

Lemma slot_simples_no_static_fixed (slots : list (value_slot * simple)) :
  value_slots_statics_in_scope [] slots = true ->
  relabel_slot_simples r slots = slots.
Proof.
  intros Hscope. apply map_snd_fixed_Forall, Forall_forall. intros x Hin.
  unfold value_slots_statics_in_scope in Hscope.
  rewrite forallb_forall in Hscope.
  apply simple_no_static_fixed, Hscope, Hin.
Qed.

(* With no code id in scope, a list of code ids that are all in scope is
   empty. *)
Lemma all_among_nothing (names : list positive) :
  all_among names [] = true -> names = [].
Proof.
  destruct names as [ | name names]; cbn; intros Hamong;
    [ reflexivity | discriminate Hamong ].
Qed.

Lemma named_no_static_fixed (d : named) :
  named_statics_in_scope [] [] d = true -> relabel_named r d = d.
Proof.
  destruct d
    as [s | p args | code slots | slot decls slots | slot closure
       | project_from slot closure | move_from move_to closure];
    cbn [named_statics_in_scope relabel_named]; intros Hscope.
  - rewrite (simple_no_static_fixed s Hscope). reflexivity.
  - rewrite (simples_no_static_fixed args Hscope). reflexivity.
  - apply andb_true_iff in Hscope as [Hcode _]. discriminate Hcode.
  - apply andb_true_iff in Hscope as [Hdecls Hslots].
    destruct decls as [ | decl decls];
      [ | apply all_among_nothing in Hdecls; discriminate Hdecls ].
    rewrite (slot_simples_no_static_fixed slots Hslots). reflexivity.
  - rewrite (simple_no_static_fixed closure Hscope). reflexivity.
  - rewrite (simple_no_static_fixed closure Hscope). reflexivity.
  - rewrite (simple_no_static_fixed closure Hscope). reflexivity.
Qed.

(* A call names no code: a direct call fails the test, and the list of
   code ids of a call of known arity is empty. *)
Lemma apply_no_static_fixed (ap : apply_expr) :
  apply_statics_in_scope [] [] ap = true -> relabel_apply r ap = ap.
Proof.
  destruct ap as [callee kind args k exn extra args_arity return_arity].
  unfold apply_statics_in_scope, exn_extra_simples, relabel_apply.
  cbn [ap_callee ap_call_kind ap_args ap_continuation ap_exn_continuation
         ap_exn_extra_args ap_args_arity ap_return_arity].
  intros Hscope.
  apply andb_true_iff in Hscope as [Hscope Hextra].
  apply andb_true_iff in Hscope as [Hscope Hargs].
  apply andb_true_iff in Hscope as [Hcallee Hkind].
  rewrite (simples_no_static_fixed args Hargs).
  assert (Hextra_fixed :
    map (fun arg => (relabel_simple r (fst arg), snd arg)) extra = extra).
  { clear Hcallee Hkind Hargs.
    induction extra as [ | [s kind'] extra IH]; [ reflexivity | ].
    unfold simples_statics_in_scope in Hextra.
    cbn [map forallb fst] in Hextra.
    apply andb_true_iff in Hextra as [Hs Hrest].
    cbn [map fst snd].
    rewrite (simple_no_static_fixed s Hs), (IH Hrest). reflexivity. }
  rewrite Hextra_fixed.
  destruct callee as [callee | ]; cbn [option_map];
    [ rewrite (simple_no_static_fixed callee Hcallee) | ];
    destruct kind as [code | | [code_ids | ]]; cbn in Hkind;
    cbn [relabel_call_kind option_map];
    try discriminate Hkind;
    try (apply all_among_nothing in Hkind; subst code_ids);
    reflexivity.
Qed.

Lemma apply_cont_no_static_fixed (ac : apply_cont) :
  apply_cont_statics_in_scope [] ac = true -> relabel_apply_cont r ac = ac.
Proof.
  destruct ac as [k args trap].
  unfold apply_cont_statics_in_scope, relabel_apply_cont.
  cbn [ac_continuation ac_args ac_trap_action]. intros Hscope.
  rewrite (simples_no_static_fixed args Hscope). reflexivity.
Qed.

(* A term with no [Let_static] in it, in which no symbol and no code id
   is in scope, is fixed by the renaming. A handler of a [Let_cont] has
   nothing more in scope, since the body binds nothing static. *)
Fixpoint expr_no_static_fixed (e : expr) {struct e} :
  binds_no_static e = true ->
  expr_statics_in_scope [] [] e = true ->
  relabel_expr r e = e.
Proof.
  destruct e
    as [ x kind d body | xs decls slots body | bindings body | k h body
       | handlers body | ap | ac | scrutinee arms | ];
    intros Hno Hscope; cbn [binds_no_static] in Hno;
    cbn [expr_statics_in_scope] in Hscope; cbn [relabel_expr].
  - apply andb_true_iff in Hscope as [Hd Hbody].
    rewrite (named_no_static_fixed d Hd),
      (expr_no_static_fixed body Hno Hbody).
    reflexivity.
  - apply andb_true_iff in Hscope as [Hscope Hbody].
    apply andb_true_iff in Hscope as [Hdecls Hslots].
    destruct decls as [ | decl decls];
      [ | apply all_among_nothing in Hdecls; discriminate Hdecls ].
    rewrite (slot_simples_no_static_fixed slots Hslots),
      (expr_no_static_fixed body Hno Hbody).
    reflexivity.
  - discriminate Hno.
  - destruct h as [params metadata handler].
    cbn [handler_binds_no_static] in Hno.
    apply andb_true_iff in Hno as [Hh Hb].
    cbn [handler_statics_in_scope] in Hscope.
    rewrite (FlambdaUnitFromProofs.no_static_handler_scope
               symbols_of_binding k body Hb),
      (FlambdaUnitFromProofs.no_static_handler_scope
         declared_code_ids_of_binding k body Hb)
      in Hscope.
    cbn [app] in Hscope.
    apply andb_true_iff in Hscope as [Sh Sb].
    cbn [relabel_handler].
    rewrite (expr_no_static_fixed handler Hh Sh),
      (expr_no_static_fixed body Hb Sb).
    reflexivity.
  - apply andb_true_iff in Hno as [Hhs Hb].
    rewrite (FlambdaUnitFromProofs.no_static_recursive_scope
               symbols_of_binding (map fst handlers) body Hb),
      (FlambdaUnitFromProofs.no_static_recursive_scope
         declared_code_ids_of_binding (map fst handlers) body Hb)
      in Hscope.
    cbn [app] in Hscope.
    apply andb_true_iff in Hscope as [Shs Sb].
    rewrite (expr_no_static_fixed body Hb Sb). f_equal.
    clear Sb Hb.
    induction handlers as [ | [k' [params metadata handler]] handlers IH];
      [ reflexivity | ].
    cbn [forallb] in Hhs, Shs.
    apply andb_true_iff in Hhs as [Hh Hrest].
    apply andb_true_iff in Shs as [Sh Srest].
    cbn [handler_binds_no_static] in Hh.
    cbn [handler_statics_in_scope] in Sh.
    cbn [map relabel_handler].
    rewrite (expr_no_static_fixed handler Hh Sh), (IH Hrest Srest).
    reflexivity.
  - rewrite (apply_no_static_fixed ap Hscope). reflexivity.
  - rewrite (apply_cont_no_static_fixed ac Hscope). reflexivity.
  - apply andb_true_iff in Hscope as [Hs Harms].
    rewrite (simple_no_static_fixed scrutinee Hs).
    rewrite (map_snd_fixed_Forall (relabel_apply_cont r) arms);
      [ reflexivity | ].
    apply Forall_forall. intros arm Hin.
    rewrite forallb_forall in Harms.
    apply apply_cont_no_static_fixed, Harms, Hin.
  - reflexivity.
Qed.

End No_static.

(* ======================================================================== *)
(* An observer is fixed                                                     *)
(* ======================================================================== *)

Theorem observer_relabelled : observer_relabelled_statement.
Proof.
  intros r slots c Hobserver.
  destruct c as [[params metadata body] vars conts recursive | k | | | ];
    cbn [observer] in Hobserver; [ | reflexivity | contradiction
                                   | contradiction | contradiction ].
  destruct vars, conts, recursive; cbn [observer] in Hobserver;
    try contradiction.
  destruct Hobserver as (Hno & Hscope & _).
  cbn [relabel_cont_value relabel_handler map].
  rewrite (expr_no_static_fixed r body Hno Hscope). reflexivity.
Qed.

Theorem observers_relabelled : observers_relabelled_statement.
Proof.
  intros r slots conts Hobservers. unfold observers in Hobservers.
  unfold relabel_cont_env.
  induction Hobservers as [ | [k c] conts Hc _ IH]; [ reflexivity | ].
  cbn [map fst snd] in *.
  rewrite (observer_relabelled r slots c Hc), IH. reflexivity.
Qed.

(* ======================================================================== *)
(* A result and the result renamed                                          *)
(* ======================================================================== *)

(* Where a value or the value renamed is a constant or a location, the
   two are the same. *)
Lemma relabel_value_scalar (r : static_renaming) (v : value) :
  scalar v ∨ scalar (relabel_value r v) -> v = relabel_value r v.
Proof.
  destruct v; cbn [relabel_value]; try (intros _; reflexivity);
    intros [[[c Hc] | [l Hl]] | [[c Hc] | [l Hl]]]; discriminate.
Qed.

Lemma same_scalars_relabel (r : static_renaming) (vs : list value) :
  same_scalars vs (map (relabel_value r) vs).
Proof.
  unfold same_scalars.
  induction vs as [ | v vs IH]; cbn [map]; constructor;
    [ apply relabel_value_scalar | exact IH ].
Qed.

Lemma keys_relabel_heap (r : static_renaming) (hp : heap) :
  map fst hp = map fst (relabel_heap r hp).
Proof. unfold relabel_heap, map_values. rewrite map_map. reflexivity. Qed.

(* One direction, for every renaming. *)
Lemma observed_refines_relabel (r : static_renaming)
    (result : step_result) :
  observed_refines result (relabel_step_result r result).
Proof.
  split.
  - intros k vs hp Hexit.
    exists (map (relabel_value r) vs), (relabel_heap r hp).
    split; [ | split ].
    + exact (step_result_behaves_relabel r result (Exits k vs hp) Hexit).
    + apply same_scalars_relabel.
    + apply keys_relabel_heap.
  - intros b Hb Hbehaves.
    rewrite <- (proj2 (relabel_behaviour_inverse r b)) in Hbehaves.
    apply (step_result_behaves_relabelled r result) in Hbehaves.
    destruct b as [k vs hp | | ]; cbn [relabel_behaviour] in Hbehaves.
    + right. eexists _, _, _. exact Hbehaves.
    + left. exact Hbehaves.
    + exfalso. apply Hb. reflexivity.
Qed.

Theorem observed_refines_relabelled : observed_refines_relabelled_statement.
Proof.
  intros r result. split; [ apply observed_refines_relabel | ].
  pose proof (observed_refines_relabel (inverse_static_renaming r)
                (relabel_step_result r result)) as Hrefines.
  rewrite relabel_step_result_inverse in Hrefines. exact Hrefines.
Qed.

(* So a renaming of the second result, or of the first, keeps the
   relation. *)
Lemma observed_refines_relabel_second (r : static_renaming)
    (result result' : step_result) :
  observed_refines result (relabel_step_result r result')
  <-> observed_refines result result'.
Proof.
  split; intros Hrefines; eapply observed_refines_trans;
    [ exact Hrefines | apply (proj2 (observed_refines_relabelled r result'))
    | exact Hrefines | apply (proj1 (observed_refines_relabelled r result')) ].
Qed.

Lemma observed_refines_relabel_first (r : static_renaming)
    (result result' : step_result) :
  observed_refines (relabel_step_result r result) result'
  <-> observed_refines result result'.
Proof.
  split; intros Hrefines; eapply observed_refines_trans;
    [ apply (proj1 (observed_refines_relabelled r result)) | exact Hrefines
    | apply (proj2 (observed_refines_relabelled r result)) | exact Hrefines ].
Qed.

(* ======================================================================== *)
(* Two worlds                                                               *)
(* ======================================================================== *)

(* An observer applied in a world renamed comes to its result in the
   world, renamed. *)
Lemma apply_observer_relabel (r : static_renaming) (slots : list value_slot)
    (c : cont_value) (w : exit_world) :
  observer slots c ->
  apply_cont_value c (exit_values (relabel_exit_world r w))
    (exit_statics (relabel_exit_world r w))
    (exit_heap (relabel_exit_world r w))
    (exit_reads (relabel_exit_world r w))
  = relabel_step_result r
      (apply_cont_value c (exit_values w) (exit_statics w) (exit_heap w)
         (exit_reads w)).
Proof.
  intros Hobserver. destruct w as [k vs statics hp rd].
  unfold relabel_exit_world.
  cbn [exit_values exit_statics exit_heap exit_reads].
  rewrite <- (apply_cont_value_relabelled r c vs statics hp rd).
  rewrite (observer_relabelled r slots c Hobserver). reflexivity.
Qed.

Theorem worlds_observed_relabelled : worlds_observed_relabelled_statement.
Proof.
  intros r slots w. unfold worlds_observed.
  split; (split; [ reflexivity | ]); intros c Hobserver;
    rewrite (apply_observer_relabel r slots c w Hobserver);
    [ apply (proj1 (observed_refines_relabelled r _))
    | apply (proj2 (observed_refines_relabelled r _)) ].
Qed.

Theorem worlds_observed_relabel_second :
  worlds_observed_relabel_second_statement.
Proof.
  intros r slots w w'. split; intros Hobserved.
  - exact (worlds_observed_transitive slots _ _ _ Hobserved
             (proj2 (worlds_observed_relabelled r slots w'))).
  - exact (worlds_observed_transitive slots _ _ _ Hobserved
             (proj1 (worlds_observed_relabelled r slots w'))).
Qed.

Theorem worlds_observed_relabel_first : worlds_observed_relabel_first_statement.
Proof.
  intros r slots w w'. split; intros Hobserved.
  - exact (worlds_observed_transitive slots _ _ _
             (proj1 (worlds_observed_relabelled r slots w)) Hobserved).
  - exact (worlds_observed_transitive slots _ _ _
             (proj2 (worlds_observed_relabelled r slots w)) Hobserved).
Qed.

(* ======================================================================== *)
(* Two states                                                               *)
(* ======================================================================== *)

(* A state renamed refines the state, and the state refines the state
   renamed, with the worlds related by [worlds_observed slots]. *)
Lemma refines_world_observed_relabelled (r : static_renaming)
    (slots : list value_slot) (s : state) :
  refines_world (worlds_observed slots) s (relabel_state r s).
Proof.
  apply (refines_world_weaken
           (fun w w' => w' = relabel_exit_world r w)).
  - intros w w' ->. apply (proj1 (worlds_observed_relabelled r slots w)).
  - apply relabelled_state_refines.
Qed.

Lemma relabelled_refines_world_observed (r : static_renaming)
    (slots : list value_slot) (s : state) :
  refines_world (worlds_observed slots) (relabel_state r s) s.
Proof.
  pose proof (refines_world_observed_relabelled (inverse_static_renaming r)
                slots (relabel_state r s)) as Hrefines.
  rewrite (proj1 (relabel_state_inverse r s)) in Hrefines.
  exact Hrefines.
Qed.

Theorem refines_world_observed_relabel_target :
  refines_world_observed_relabel_target_statement.
Proof.
  intros r slots source target. split; intros Hrefines.
  - exact (refines_world_observed_trans slots _ _ _ Hrefines
             (relabelled_refines_world_observed r slots target)).
  - exact (refines_world_observed_trans slots _ _ _ Hrefines
             (refines_world_observed_relabelled r slots target)).
Qed.

Theorem refines_world_observed_relabel_source :
  refines_world_observed_relabel_source_statement.
Proof.
  intros r slots source target. split; intros Hrefines.
  - exact (refines_world_observed_trans slots _ _ _
             (refines_world_observed_relabelled r slots source) Hrefines).
  - exact (refines_world_observed_trans slots _ _ _
             (relabelled_refines_world_observed r slots source) Hrefines).
Qed.

(* ======================================================================== *)
(* Two units under observers                                                *)
(* ======================================================================== *)

(* Where the renaming fixes the static environment and the heap, a unit
   renamed run from observers is the run of the unit, renamed. *)
Lemma step_under_observers_relabel (r : static_renaming)
    (slots : list value_slot) (statics : static_env) (hp : heap)
    (rd : read_record) (conts : cont_env) (e : expr) :
  relabel_static_env r statics = statics ->
  relabel_heap r hp = hp ->
  observers slots conts ->
  Step (State (relabel_expr r e) [] conts statics hp rd)
  = relabel_step_result r (Step (State e [] conts statics hp rd)).
Proof.
  intros Hstatics Hheap Hobservers.
  cbn [relabel_step_result]. unfold relabel_state.
  cbn [state_expr state_vars state_conts state_statics state_heap
         state_reads].
  rewrite Hstatics, Hheap, (observers_relabelled r slots conts Hobservers).
  reflexivity.
Qed.

Theorem under_observers_relabel_target :
  under_observers_relabel_target_statement.
Proof.
  intros r slots statics hp rd source target Hstatics Hheap.
  unfold refines_under_observers.
  split; intros Hrefines conts Hobservers;
    specialize (Hrefines conts Hobservers);
    rewrite (step_under_observers_relabel r slots statics hp rd conts target
               Hstatics Hheap Hobservers) in *;
    apply (observed_refines_relabel_second r); exact Hrefines.
Qed.

Theorem under_observers_relabel_source :
  under_observers_relabel_source_statement.
Proof.
  intros r slots statics hp rd source target Hstatics Hheap.
  unfold refines_under_observers.
  split; intros Hrefines conts Hobservers;
    specialize (Hrefines conts Hobservers);
    rewrite (step_under_observers_relabel r slots statics hp rd conts source
               Hstatics Hheap Hobservers) in *;
    apply (observed_refines_relabel_first r); exact Hrefines.
Qed.

(* ======================================================================== *)
(* Two units run from their imports                                         *)
(* ======================================================================== *)

(* A unit renamed, run from the imports, is the unit run from the
   imports, renamed: the renaming fixes the static environment of the
   imports, and the empty heap. *)
Lemma unit_state_relabel (r : static_renaming)
    (imports : list (symbol * import_class)) (e : expr) :
  (∀ s : symbol, s ∈ map fst imports -> relabel_symbol r s = s) ->
  State (relabel_expr r e) [] [] (imports_statics imports) empty_heap
    no_reads
  = relabel_state r
      (State e [] [] (imports_statics imports) empty_heap no_reads).
Proof.
  intros Himports. unfold relabel_state.
  cbn [state_expr state_vars state_conts state_statics state_heap
         state_reads].
  rewrite (relabel_imports_statics r imports Himports). reflexivity.
Qed.

Theorem unit_under_observers_relabel_target :
  unit_under_observers_relabel_target_statement.
Proof.
  intros r slots imports before after Himports.
  exact (under_observers_relabel_target r slots _ _ _ before after
           (relabel_imports_statics r imports Himports) eq_refl).
Qed.

Theorem unit_under_observers_relabel_source :
  unit_under_observers_relabel_source_statement.
Proof.
  intros r slots imports before after Himports.
  exact (under_observers_relabel_source r slots _ _ _ before after
           (relabel_imports_statics r imports Himports) eq_refl).
Qed.

Theorem unit_observed_relabel_target : unit_observed_relabel_target_statement.
Proof.
  intros r slots imports before after Himports.
  rewrite (unit_state_relabel r imports after Himports).
  apply refines_world_observed_relabel_target.
Qed.

Theorem unit_observed_relabel_source : unit_observed_relabel_source_statement.
Proof.
  intros r slots imports before after Himports.
  rewrite (unit_state_relabel r imports before Himports).
  apply refines_world_observed_relabel_source.
Qed.
