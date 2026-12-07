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


(* Proofs of the statements of FlambdaLetsExchangedSpec.v. Nothing here
   needs review.

   Each term runs its two [Let]s. A defining expression with at most
   generative effects does on the heap that the other left what it does
   on the heap of the start, up to the location of its new cell
   (FlambdaHeapExtendsSpec.exec_prim_extends_statement), so the two
   terms go wrong together, or both reach the body. There the two
   states have the same variables in another order, and the same heap,
   or, where both defining expressions allocate, heaps whose two new
   cells have exchanged their locations: the exchange of the two
   locations, then the same finite map in another order, relate them.
   The other three statements are by a context, by the two blocks of
   FlambdaRefinesModuloRenamingSpec.v, and by a run of the machine. *)

From Stdlib Require Import ZArith List Bool Lia.
From OxCamlStdlib Require Import OxCamlLogic OxCamlOption OxCamlList.
From OxCamlFlambda2 Require Import FlambdaHeapExtendsRunProofs.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaContainerTypesSpec
  FlambdaContainerTypesProofs FlambdaPrimitive FlambdaValueSpec
  FlambdaSemanticsSpec FlambdaSemanticsLawsProofs FlambdaHeapSpec
  FlambdaHeapLawsProofs FlambdaNominalSpec FlambdaCompareProofs
  FlambdaNominalProofs FlambdaNameAbstractionSpec FlambdaLocationsSpec
  FlambdaLocationsProofs FlambdaLocationsPrimitiveSpec
  FlambdaLocationsMachineSpec FlambdaLocationsMachineProofs
  FlambdaExitWorldSpec FlambdaExitWorldProofs FlambdaHeapExtendsSpec
  FlambdaHeapExtendsProofs FlambdaUpToLocationsMachineProofs
  FlambdaContextSpec FlambdaRefinesModuloRenamingSpec
  FlambdaRefinesModuloRenamingProofs FlambdaRefinesModuloSpec
  FlambdaRefinesModuloProofs FlambdaContextModuloSpec
  FlambdaContextModuloProofs.
From OxCamlFlambda2 Require Import FlambdaHeapLawsSpec.
From OxCamlFlambda2 Require Import FlambdaLetsExchangedSpec.
Import ListNotations.

(* ======================================================================== *)
(* One defining expression on two heaps                                     *)
(* ======================================================================== *)

(* A defining expression in which a variable is not free runs alike
   whatever that variable is bound to. *)
Lemma exec_named_unused_var (statics : static_env) (hp : heap)
    (rd : read_record) (vars : env) (z : variable) (w : value) (d : named) :
  ~ var_free_in_named z d ->
  exec_named statics hp rd ((z, w) :: vars) d
  = exec_named statics hp rd vars d.
Proof.
  intros Hunused.
  apply (exec_named_match [] ((z, w) :: vars) vars statics statics hp rd d d).
  - intros u u' Hu Hmatch. apply names_match_nil in Hmatch. subst u'.
    apply lookup_other. intros ->. exact (Hunused Hu).
  - apply statics_match_same.
  - apply named_eqb_refl, reflexive_map_nil.
Qed.

Lemma heap_cons_neq (l : location) (c : cell) (hp : heap) :
  (l, c) :: hp <> hp.
Proof. intros Heq. apply (f_equal (@length _)) in Heq. simpl in Heq. lia. Qed.

(* What a defining expression with at most generative effects does on
   a heap and on a heap that extends it: it has no value on either; or
   the same value on both, and each heap as it came; or it allocates,
   on each heap at its own fresh location, the same cell, which holds
   only locations that the first heap binds. The read record is as it
   came. *)
Definition generative_results (hp hp' : heap) (rd : read_record)
    (r r' : option (value * heap * read_record)) : Prop :=
  match r, r' with
  | None, None => True
  | Some (v, hp1, rd1), Some (v', hp1', rd1') =>
    rd1 = rd ∧ rd1' = rd
    ∧ ((v' = v ∧ hp1 = hp ∧ hp1' = hp')
       ∨ ∃ c : cell,
           v = Value_location (FlambdaHeapSpec.fresh_location hp)
           ∧ v' = Value_location (FlambdaHeapSpec.fresh_location hp')
           ∧ hp1 = (FlambdaHeapSpec.fresh_location hp, c) :: hp
           ∧ hp1' = (FlambdaHeapSpec.fresh_location hp', c) :: hp'
           ∧ locations_bound hp (locations_of_cell c))
  | _, _ => False
  end.

(* A defining expression with at most generative effects, run on a heap
   that binds the locations of the environment and on a heap that
   extends it, the second time with one variable more that it does not
   use, gives [generative_results]. *)
Lemma exec_named_generative (statics : static_env) (hp hp' : heap)
    (rd : read_record) (vars : env) (z : variable) (w : value) (d : named) :
  named_at_most_generative_effects d = true ->
  ~ var_free_in_named z d ->
  heap_extends hp hp' ->
  locations_bound hp (locations_of_env vars) ->
  generative_results hp hp' rd (exec_named statics hp rd vars d)
    (exec_named statics hp' rd ((z, w) :: vars) d).
Proof.
  intros Heffects Hunused Hext Hvars.
  rewrite (exec_named_unused_var statics hp' rd vars z w d Hunused).
  unfold generative_results.
  destruct d as [s | p args | | | | | ];
    try (rewrite !exec_named_not_prim by (intros ? ?; discriminate);
         destruct (eval_named _ _ _); cbv beta iota;
         [ split; [ reflexivity | split; [ reflexivity | left; repeat split ] ]
         | exact I ]).
  rewrite !exec_named_prim.
  destruct (eval_simples vars args) as [vs | ] eqn:Hargs; cbv beta iota;
    [ | exact I ].
  assert (Hbound : locations_bound hp (locations_of_values vs)).
  { intros l Hl. apply Hvars.
    exact (eval_simples_locations vars args vs l Hargs Hl). }
  pose proof (exec_prim_extends statics hp hp' p vs Hext Hbound) as Hprims.
  unfold prim_results_extend in Hprims.
  simpl in Heffects. unfold at_most_generative_effects in Heffects.
  destruct (exec_prim statics hp p vs) as [[v hp1] | ] eqn:Hexec;
    destruct (exec_prim statics hp' p vs) as [[v' hp1'] | ];
    cbv beta iota in Hprims |- *; try contradiction; [ | exact I ].
  split; [ reflexivity | split; [ reflexivity | ] ].
  destruct Hprims as [Hsame | [Halloc | (l & c & _ & Hl & Hhp1 & _)]];
    [ left; exact Hsame | right; exact Halloc | exfalso ].
  (* A write leaves a heap that no primitive with at most generative
     effects leaves. *)
  destruct (effects_of_prim p) as [ | mut | ] eqn:Hp;
    [ | | discriminate Heffects ].
  - apply (heap_cons_neq l c hp). rewrite <- Hhp1.
    exact (no_effects statics hp hp1 p vs v Hp Hexec).
  - destruct (only_generative_effects statics hp hp1 p vs v mut Hp Hexec)
      as [[_ Hsame] | (_ & _ & c' & Hfresh)].
    + apply (heap_cons_neq l c hp). rewrite <- Hhp1. exact Hsame.
    + rewrite Hhp1 in Hfresh. injection Hfresh as Hl' _.
      rewrite Hl' in Hl. unfold is_bound in Hl.
      rewrite FlambdaHeapLawsProofs.fresh_location in Hl. discriminate Hl.
Qed.

(* Whether a [Let] of this kind takes this result of its defining
   expression: a value of the kind. *)
Definition let_takes (kind : flambda_kind)
    (r : option (value * heap * read_record)) : bool :=
  match r with
  | Some (v, _, _) => kind_eqb (kind_of_value v) kind
  | None => false
  end.

Lemma generative_results_takes (hp hp' : heap) (rd : read_record)
    (kind : flambda_kind) (r r' : option (value * heap * read_record)) :
  generative_results hp hp' rd r r' -> let_takes kind r' = let_takes kind r.
Proof.
  intros Hres. unfold generative_results in Hres. unfold let_takes.
  destruct r as [[[v hp1] rd1] | ], r' as [[[v' hp1'] rd1'] | ];
    cbv beta iota in Hres |- *; try contradiction; [ | reflexivity ].
  destruct Hres as (_ & _ & [(-> & _ & _) | (c & -> & -> & _)]);
    reflexivity.
Qed.

(* ======================================================================== *)
(* Runs                                                                     *)
(* ======================================================================== *)

Lemma undefined_goes_wrong (s : state) :
  step s = Undefined -> behaves s Goes_wrong.
Proof. intros Hstep. exists 1%nat. cbn [run]. rewrite Hstep. reflexivity. Qed.

Lemma step_goes_wrong (s s' : state) :
  step s = Step s' -> behaves s' Goes_wrong -> behaves s Goes_wrong.
Proof.
  intros Hstep Hwrong. exact (proj2 (step_equivalent s s' Hstep _) Hwrong).
Qed.

(* Two states that go wrong are equivalent modulo a renaming. *)
Lemma wrong_equivalent_modulo_renaming (s s' : state) :
  behaves s Goes_wrong -> behaves s' Goes_wrong ->
  equivalent_modulo_renaming s s'.
Proof.
  intros Hs Hs'. apply equivalent_modulo_renaming_of_equivalent.
  intros b. split; intros Hb.
  - rewrite <- (behaviour_unique _ _ _ Hs Hb). exact Hs'.
  - rewrite <- (behaviour_unique _ _ _ Hs' Hb). exact Hs.
Qed.

Lemma steps_equivalent_modulo_renaming (s s1 s2 : state) :
  step s = Step s1 -> step s1 = Step s2 -> equivalent_modulo_renaming s s2.
Proof.
  intros Hstep Hstep1. apply equivalent_modulo_renaming_of_equivalent.
  intros b.
  exact (iff_trans (step_equivalent s s1 Hstep b)
           (step_equivalent s1 s2 Hstep1 b)).
Qed.

(* Two states that each take two steps are equivalent modulo a renaming
   where the two states that they reach are. *)
Lemma two_steps_each_equivalent (s s1 s2 t t1 t2 : state) :
  step s = Step s1 -> step s1 = Step s2 ->
  step t = Step t1 -> step t1 = Step t2 ->
  equivalent_modulo_renaming s2 t2 -> equivalent_modulo_renaming s t.
Proof.
  intros Hs Hs1 Ht Ht1 Hbodies.
  apply (equivalent_modulo_renaming_trans _ s2);
    [ exact (steps_equivalent_modulo_renaming s s1 s2 Hs Hs1) | ].
  apply (equivalent_modulo_renaming_trans _ t2); [ exact Hbodies | ].
  apply equivalent_modulo_renaming_sym.
  exact (steps_equivalent_modulo_renaming t t1 t2 Ht Ht1).
Qed.

(* Two [Let]s go wrong where the first does not take the result of its
   defining expression, or the second does not take the result of its
   defining expression run on the heap and the environment of the
   start. *)
Lemma lets_go_wrong (x : variable) (kind_x : flambda_kind)
    (defining_x : named) (y : variable) (kind_y : flambda_kind)
    (defining_y : named) (body : expr) (vars : env) (conts : cont_env)
    (statics : static_env) (hp : heap) (rd : read_record) :
  named_at_most_generative_effects defining_x = true ->
  named_at_most_generative_effects defining_y = true ->
  ~ var_free_in_named x defining_y ->
  locations_bound hp (locations_of_env vars) ->
  (let_takes kind_x (exec_named statics hp rd vars defining_x) = true ->
   let_takes kind_y (exec_named statics hp rd vars defining_y) = false) ->
  behaves
    (State (Let x kind_x defining_x (Let y kind_y defining_y body)) vars
       conts statics hp rd)
    Goes_wrong.
Proof.
  intros Heffects_x Heffects_y Hunused Hvars Hnot.
  destruct (exec_named statics hp rd vars defining_x)
    as [[[v1 hp1] rd1] | ] eqn:Hx;
    [ destruct (kind_eqb (kind_of_value v1) kind_x) eqn:Hkind | ];
    [ | apply undefined_goes_wrong; rewrite step_let_exec, Hx, Hkind;
        reflexivity
      | apply undefined_goes_wrong; rewrite step_let_exec, Hx;
        reflexivity ].
  specialize (Hnot Hkind).
  pose proof (exec_named_keeps_reads _ _ _ _ _ _ _ _ Hx) as ->.
  pose proof
    (at_most_generative_extends _ _ _ _ _ _ _ _ Heffects_x Hx) as Hext.
  pose proof
    (exec_named_generative statics hp hp1 rd vars x v1 defining_y
       Heffects_y Hunused Hext Hvars)
    as Hres.
  pose proof (generative_results_takes _ _ _ kind_y _ _ Hres) as Htakes.
  rewrite Hnot in Htakes.
  apply (step_goes_wrong _
           (State (Let y kind_y defining_y body) ((x, v1) :: vars) conts
              statics hp1 rd)).
  { rewrite step_let_exec, Hx, Hkind. reflexivity. }
  apply undefined_goes_wrong. rewrite step_let_exec.
  unfold let_takes in Htakes.
  destruct (exec_named statics hp1 rd ((x, v1) :: vars) defining_y)
    as [[[v2 hp2] rd2] | ]; [ | reflexivity ].
  cbv beta iota in Htakes |- *. rewrite Htakes. reflexivity.
Qed.

(* ======================================================================== *)
(* The two bodies                                                           *)
(* ======================================================================== *)

(* Two variables bound in the other order. *)
Lemma exchanged_vars_equivalent (e : expr) (x y : variable) (v1 v2 : value)
    (vars : env) (conts : cont_env) (statics : static_env) (hp : heap)
    (rd : read_record) :
  x <> y ->
  equivalent_modulo_renaming
    (State e ((y, v2) :: (x, v1) :: vars) conts statics hp rd)
    (State e ((x, v1) :: (y, v2) :: vars) conts statics hp rd).
Proof.
  intros Hxy.
  apply equivalent_modulo_renaming_of_equivalent, coincide_equivalent.
  - intros z _. rewrite !lookup_cons.
    destruct (Pos.eqb_spec z x) as [-> | _]; [ | reflexivity ].
    rewrite (proj2 (Pos.eqb_neq x y) Hxy). reflexivity.
  - intros k _. apply (conts_agree_same identity_renaming). reflexivity.
Qed.

(* The exchange of two locations that a heap does not bind fixes the
   locations that it binds. *)
Lemma swap_fixes (hp : heap) (l1 l2 : location) (names : list location) :
  lookup l1 hp = None ->
  lookup l2 hp = None ->
  locations_bound hp names ->
  fixes [(l1, l2)] names.
Proof.
  intros Hl1 Hl2 Hnames l Hl. apply among_In in Hl.
  pose proof (Hnames l Hl) as Hbound. unfold is_bound in Hbound.
  cbn [permute]. unfold swap.
  destruct (Pos.eqb_spec l l1) as [-> | _];
    [ rewrite Hl1 in Hbound; discriminate Hbound | ].
  destruct (Pos.eqb_spec l l2) as [-> | _];
    [ rewrite Hl2 in Hbound; discriminate Hbound | reflexivity ].
Qed.

(* Where both defining expressions allocate: two cells at the two fresh
   locations [l1] and [l2], in the one state in one order and in the
   other in the other, with the two variables bound in the other order
   too. The exchange of [l1] and [l2] moves the first state to one
   whose heap is the same finite map as that of the second. *)
Lemma allocations_exchanged_bodies (e e0 : expr) (x y : variable)
    (vars : env) (conts : cont_env) (statics : static_env) (hp : heap)
    (rd : read_record) (l1 l2 : location) (c1 c2 : cell) :
  x <> y ->
  state_locations_bound (State e0 vars conts statics hp rd) ->
  state_locations_bound
    (State e ((y, Value_location l2) :: (x, Value_location l1) :: vars)
       conts statics ((l2, c2) :: (l1, c1) :: hp) rd) ->
  lookup l1 hp = None ->
  lookup l2 ((l1, c1) :: hp) = None ->
  locations_bound hp (locations_of_cell c1) ->
  locations_bound hp (locations_of_cell c2) ->
  equivalent_modulo_renaming
    (State e ((y, Value_location l2) :: (x, Value_location l1) :: vars)
       conts statics ((l2, c2) :: (l1, c1) :: hp) rd)
    (State e ((x, Value_location l2) :: (y, Value_location l1) :: vars)
       conts statics ((l2, c1) :: (l1, c2) :: hp) rd).
Proof.
  intros Hxy Hstart Hbound Hl1 Hl2 Hc1 Hc2.
  assert (Hl12 : l2 <> l1).
  { intros ->. rewrite lookup_cons, Pos.eqb_refl in Hl2. discriminate Hl2. }
  assert (Hl2hp : lookup l2 hp = None).
  { rewrite lookup_other in Hl2 by exact Hl12. exact Hl2. }
  assert (Hp1 : permute [(l1, l2)] l1 = l2).
  { cbn [permute]. unfold swap. rewrite Pos.eqb_refl. reflexivity. }
  assert (Hp2 : permute [(l1, l2)] l2 = l1).
  { cbn [permute]. unfold swap.
    rewrite (proj2 (Pos.eqb_neq l2 l1) Hl12), Pos.eqb_refl. reflexivity. }
  destruct (state_locations_bound_parts _ Hstart)
    as (Hvars & Hconts & Hstatics & Hheap & Hreads).
  cbn [state_heap state_vars state_conts state_statics state_reads]
    in Hvars, Hconts, Hstatics, Hheap, Hreads.
  assert (Hmoved :
    permute_state [(l1, l2)]
      (State e ((y, Value_location l2) :: (x, Value_location l1) :: vars)
         conts statics ((l2, c2) :: (l1, c1) :: hp) rd)
    = State e ((y, Value_location l1) :: (x, Value_location l2) :: vars)
        conts statics ((l1, c2) :: (l2, c1) :: hp) rd).
  { unfold permute_state.
    cbn [state_expr state_vars state_conts state_statics state_heap
      state_reads].
    rewrite
      (act_fixes _ _ _ conts cont_env_laws
         (swap_fixes hp l1 l2 _ Hl1 Hl2hp Hconts)),
      (act_fixes _ _ _ statics static_env_laws
         (swap_fixes hp l1 l2 _ Hl1 Hl2hp Hstatics)),
      (act_fixes _ _ _ rd reads_laws
         (swap_fixes hp l1 l2 _ Hl1 Hl2hp Hreads)).
    change
      (permute_env [(l1, l2)]
         ((y, Value_location l2) :: (x, Value_location l1) :: vars))
      with
      ((y, Value_location (permute [(l1, l2)] l2))
       :: (x, Value_location (permute [(l1, l2)] l1))
       :: permute_env [(l1, l2)] vars).
    change (permute_heap [(l1, l2)] ((l2, c2) :: (l1, c1) :: hp))
      with
      ((permute [(l1, l2)] l2, permute_cell [(l1, l2)] c2)
       :: (permute [(l1, l2)] l1, permute_cell [(l1, l2)] c1)
       :: permute_heap [(l1, l2)] hp).
    rewrite Hp1, Hp2,
      (act_fixes _ _ _ vars env_laws (swap_fixes hp l1 l2 _ Hl1 Hl2hp Hvars)),
      (act_fixes _ _ _ c1 cell_laws (swap_fixes hp l1 l2 _ Hl1 Hl2hp Hc1)),
      (act_fixes _ _ _ c2 cell_laws (swap_fixes hp l1 l2 _ Hl1 Hl2hp Hc2)),
      (act_fixes _ _ _ hp heap_laws (swap_fixes hp l1 l2 _ Hl1 Hl2hp Hheap)).
    reflexivity. }
  pose proof (permuted_equivalent_modulo_renaming [(l1, l2)] _ Hbound)
    as Hpermuted.
  pose proof (permute_state_locations_bound [(l1, l2)] _ Hbound)
    as Hbound_moved.
  rewrite Hmoved in Hpermuted, Hbound_moved.
  apply (equivalent_modulo_renaming_trans _ _ _ Hpermuted).
  apply (equivalent_modulo_renaming_trans _
           (State e ((y, Value_location l1) :: (x, Value_location l2) :: vars)
              conts statics ((l2, c1) :: (l1, c2) :: hp) rd)).
  - apply (same_map_equivalent_modulo_renaming _ _ _ _ _ _ _ Hbound_moved).
    intros l. rewrite !lookup_cons.
    destruct (Pos.eqb_spec l l2) as [Heq2 | _],
      (Pos.eqb_spec l l1) as [Heq1 | _]; try reflexivity.
    exfalso. apply Hl12. congruence.
  - apply exchanged_vars_equivalent, Hxy.
Qed.

(* ======================================================================== *)
(* The rule                                                                 *)
(* ======================================================================== *)

Theorem lets_exchanged : lets_exchanged_statement.
Proof.
  intros x kind_x defining_x y kind_y defining_y body Hxy Heffects_x
    Heffects_y Hunused_x Hunused_y vars conts statics hp rd Hbound.
  pose proof (state_locations_bound_parts _ Hbound) as (Hvars & _).
  cbn [state_heap state_vars] in Hvars.
  destruct
    (let_takes kind_x (exec_named statics hp rd vars defining_x)
     && let_takes kind_y (exec_named statics hp rd vars defining_y))
    eqn:Htakes.
  2: {
    (* One of the two [Let]s does not take its value: both terms go
       wrong. *)
    apply wrong_equivalent_modulo_renaming.
    - apply lets_go_wrong; try assumption.
      intros Htakes_x. rewrite Htakes_x in Htakes. exact Htakes.
    - apply lets_go_wrong; try assumption.
      intros Htakes_y. rewrite Htakes_y, andb_true_r in Htakes.
      exact Htakes. }
  apply andb_true_iff in Htakes as [Htakes_x Htakes_y].
  destruct (exec_named statics hp rd vars defining_x)
    as [[[v1 hp1] rd1] | ] eqn:Hx; [ | discriminate Htakes_x ].
  destruct (exec_named statics hp rd vars defining_y)
    as [[[v2 hp2] rd2] | ] eqn:Hy; [ | discriminate Htakes_y ].
  pose proof (exec_named_keeps_reads _ _ _ _ _ _ _ _ Hx) as ->.
  pose proof (exec_named_keeps_reads _ _ _ _ _ _ _ _ Hy) as ->.
  pose proof
    (at_most_generative_extends _ _ _ _ _ _ _ _ Heffects_x Hx) as Hext_x.
  pose proof
    (at_most_generative_extends _ _ _ _ _ _ _ _ Heffects_y Hy) as Hext_y.
  pose proof
    (exec_named_generative statics hp hp1 rd vars x v1 defining_y
       Heffects_y Hunused_x Hext_x Hvars)
    as Hsource.
  pose proof
    (exec_named_generative statics hp hp2 rd vars y v2 defining_x
       Heffects_x Hunused_y Hext_y Hvars)
    as Htarget.
  rewrite Hy in Hsource. rewrite Hx in Htarget.
  pose proof
    (eq_trans (generative_results_takes _ _ _ kind_y _ _ Hsource) Htakes_y)
    as Hkind_y.
  pose proof
    (eq_trans (generative_results_takes _ _ _ kind_x _ _ Htarget) Htakes_x)
    as Hkind_x.
  destruct (exec_named statics hp1 rd ((x, v1) :: vars) defining_y)
    as [[[v2' hp12] rd12] | ] eqn:Hy'; [ | exact (False_ind _ Hsource) ].
  destruct (exec_named statics hp2 rd ((y, v2) :: vars) defining_x)
    as [[[v1' hp21] rd21] | ] eqn:Hx'; [ | exact (False_ind _ Htarget) ].
  cbn [generative_results] in Hsource, Htarget.
  cbn [let_takes] in Htakes_x, Htakes_y, Hkind_x, Hkind_y.
  destruct Hsource as (_ & -> & Hsource).
  destruct Htarget as (_ & -> & Htarget).
  assert (Hstep_s :
    step
      (State (Let x kind_x defining_x (Let y kind_y defining_y body)) vars
         conts statics hp rd)
    = Step
        (State (Let y kind_y defining_y body) ((x, v1) :: vars) conts
           statics hp1 rd)).
  { rewrite step_let_exec, Hx. cbv beta iota. rewrite Htakes_x.
    reflexivity. }
  assert (Hstep_s1 :
    step
      (State (Let y kind_y defining_y body) ((x, v1) :: vars) conts statics
         hp1 rd)
    = Step
        (State body ((y, v2') :: (x, v1) :: vars) conts statics hp12 rd)).
  { rewrite step_let_exec, Hy'. cbv beta iota. rewrite Hkind_y.
    reflexivity. }
  assert (Hstep_t :
    step
      (State (Let y kind_y defining_y (Let x kind_x defining_x body)) vars
         conts statics hp rd)
    = Step
        (State (Let x kind_x defining_x body) ((y, v2) :: vars) conts
           statics hp2 rd)).
  { rewrite step_let_exec, Hy. cbv beta iota. rewrite Htakes_y.
    reflexivity. }
  assert (Hstep_t1 :
    step
      (State (Let x kind_x defining_x body) ((y, v2) :: vars) conts statics
         hp2 rd)
    = Step
        (State body ((x, v1') :: (y, v2) :: vars) conts statics hp21 rd)).
  { rewrite step_let_exec, Hx'. cbv beta iota. rewrite Hkind_x.
    reflexivity. }
  (* The heap of the source at its body binds every location that the
     state holds. *)
  pose proof (step_keeps_locations_bound _ Hbound) as Hbound1.
  rewrite Hstep_s in Hbound1. cbn [result_locations_bound] in Hbound1.
  destruct Hbound1 as [Hbound1 _].
  pose proof (step_keeps_locations_bound _ Hbound1) as Hbound2.
  rewrite Hstep_s1 in Hbound2. cbn [result_locations_bound] in Hbound2.
  destruct Hbound2 as [Hbound2 _].
  apply (two_steps_each_equivalent _ _ _ _ _ _ Hstep_s Hstep_s1 Hstep_t
           Hstep_t1).
  destruct Hsource as [(-> & -> & ->) | (c2 & -> & -> & -> & -> & Hc2)];
    destruct Htarget as [(-> & -> & ->) | (c1 & -> & -> & -> & -> & Hc1)];
    [ apply exchanged_vars_equivalent, Hxy
    | apply exchanged_vars_equivalent, Hxy
    | apply exchanged_vars_equivalent, Hxy | ].
  (* Both allocate. The second fresh location depends only on the
     locations that the heap binds. *)
  rewrite
    (fresh_location_keys
       ((FlambdaHeapSpec.fresh_location hp, c2) :: hp)
       ((FlambdaHeapSpec.fresh_location hp, c1) :: hp) eq_refl).
  apply (allocations_exchanged_bodies _ _ _ _ _ _ _ _ _ _ _ _ _ Hxy Hbound
           Hbound2);
    [ apply FlambdaHeapLawsProofs.fresh_location
    | apply FlambdaHeapLawsProofs.fresh_location
    | exact Hc1
    | exact Hc2 ].
Qed.

Theorem lets_exchanged_in_context : lets_exchanged_in_context_statement.
Proof.
  intros c x kind_x defining_x y kind_y defining_y body Hxy Heffects_x
    Heffects_y Hunused_x Hunused_y.
  apply plug_equivalent_modulo_renaming.
  - intros _. reflexivity.
  - exact
      (lets_exchanged x kind_x defining_x y kind_y defining_y body Hxy
         Heffects_x Heffects_y Hunused_x Hunused_y).
Qed.

(* ======================================================================== *)
(* The two witnesses                                                        *)
(* ======================================================================== *)

Theorem lets_exchanged_not_refines : lets_exchanged_not_refines_statement.
Proof.
  exists 1%positive, Value, (empty_mutable_block 0), 2%positive, Value,
    (empty_mutable_block 1),
    (Apply_cont
       (Apply_cont_expr 1%positive [Var 1%positive; Var 2%positive] None)).
  split; [ discriminate | ]. split; [ reflexivity | ].
  split; [ reflexivity | ].
  split; [ intros Hfree; inversion Hfree | ].
  split; [ intros Hfree; inversion Hfree | ].
  intros Hrefines. apply (proj2 allocations_exchanged).
  exact (Hrefines [] [] empty_static_env empty_heap no_reads).
Qed.

(* The defining expression of variable 1: a mutable block of tag 0 whose
   one field is variable 2. *)
Definition block_of_variable_2 : named :=
  Prim (Heap (Make_block_with_identity Cell_mutable 0%Z)) [Var 2%positive].

(* The body: continuation 1 applied to variable 1. *)
Definition exit_with_variable_1 : expr :=
  Apply_cont (Apply_cont_expr 1%positive [Var 1%positive] None).

(* The environment of the start: variable 2 is bound to a constant. *)
Definition constant_variable_2 : env :=
  [(2%positive, Value_const (Tagged_immediate 0%Z))].

Theorem lets_exchanged_needs_unused : lets_exchanged_needs_unused_statement.
Proof.
  exists 1%positive, Value, block_of_variable_2, 2%positive, Value,
    (empty_mutable_block 0), exit_with_variable_1.
  split; [ discriminate | ]. split; [ reflexivity | ].
  split; [ reflexivity | ].
  split; [ intros Hfree; inversion Hfree | ].
  intros Hrefines.
  assert (Hbound :
    state_locations_bound
      (State
         (Let 1%positive Value block_of_variable_2
            (Let 2%positive Value (empty_mutable_block 0)
               exit_with_variable_1))
         constant_variable_2 [] empty_static_env empty_heap no_reads)).
  { apply no_location_bound. reflexivity. }
  destruct (Hrefines _ _ _ _ _ Hbound) as [Hexits _].
  (* The source exits with the block at location 2, which holds the
     constant. *)
  assert (Hsource :
    behaves
      (State
         (Let 1%positive Value block_of_variable_2
            (Let 2%positive Value (empty_mutable_block 0)
               exit_with_variable_1))
         constant_variable_2 [] empty_static_env empty_heap no_reads)
      (Exits 1%positive [Value_location 2%positive]
         [(3%positive, Cell_block Cell_mutable 0%Z []);
          (2%positive,
           Cell_block Cell_mutable 0%Z
             [Value_const (Tagged_immediate 0%Z)])])).
  { exists 3%nat, no_reads. vm_compute. reflexivity. }
  (* The target exits with the block at location 3, which holds the
     location of the other block. *)
  assert (Htarget :
    behaves
      (State
         (Let 2%positive Value (empty_mutable_block 0)
            (Let 1%positive Value block_of_variable_2
               exit_with_variable_1))
         constant_variable_2 [] empty_static_env empty_heap no_reads)
      (Exits 1%positive [Value_location 3%positive]
         [(3%positive,
           Cell_block Cell_mutable 0%Z [Value_location 2%positive]);
          (2%positive, Cell_block Cell_mutable 0%Z [])])).
  { exists 3%nat, no_reads. vm_compute. reflexivity. }
  apply exits_world_behaves in Hsource.
  destruct Hsource as (statics & rd & Hw).
  destruct (Hexits _ Hw) as (w' & Hw' & _ & p & Hvs & Hcells).
  destruct (exits_world_of_behaves _ _ _ _ _ Htarget Hw')
    as (_ & Hvalues & Hheap).
  rewrite Hvalues in Hvs. cbn [exit_values map permute_value] in Hvs.
  injection Hvs as Hp2.
  (* The permutation takes location 2 to location 3, and no permutation
     takes the constant to a location. *)
  specialize (Hcells 2%positive). rewrite Hheap, <- Hp2 in Hcells.
  vm_compute in Hcells. discriminate Hcells.
Qed.
