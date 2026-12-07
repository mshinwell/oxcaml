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


(* Proofs of the statements of FlambdaHeapExtendsRunSpec.v. Nothing
   here needs review.

   FlambdaHeapExtendsSpec.step_extends_statement says that a state on a
   heap with cells more takes the same step, up to a permutation, with
   a heap after that extends the first. Here the step is described
   exactly: the heap after binds nothing that the first does not bind,
   except the cells more as they were. The proof is that of
   FlambdaHeapExtendsProofs.step_extends with that fact added. A run is
   then followed with one invariant ([state_tracked]), which carries
   the permutation that is composed step after step. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlOption OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaContainerTypesSpec
  FlambdaContainerTypesProofs FlambdaValueSpec FlambdaPrimitive
  FlambdaPrimitiveSpec FlambdaSemanticsSpec FlambdaSemanticsLawsProofs
  FlambdaHeapSpec FlambdaHeapLawsProofs FlambdaNominalSpec
  FlambdaNameAbstractionSpec FlambdaLocationsSpec FlambdaLocationsProofs
  FlambdaLocationsPrimitiveSpec FlambdaLocationsPrimitiveProofs
  FlambdaLocationsMachineSpec FlambdaLocationsMachineProofs
  FlambdaHeapExtendsSpec FlambdaHeapExtendsProofs FlambdaExitWorldSpec
  FlambdaUpToLocationsProofs.
From OxCamlFlambda2 Require Import FlambdaHeapLawsSpec.
From OxCamlFlambda2 Require Import FlambdaRefinesModuloRenamingSpec.
From OxCamlFlambda2 Require Import FlambdaHeapExtendsRunSpec.
Import ListNotations.

(* ======================================================================== *)
(* One step, exactly                                                        *)
(* ======================================================================== *)

(* What a step has done to two heaps [h] and [h'], of which the second
   extends the first, where [h1] is the first heap after the step
   (moved) and [h1'] the second heap after it: [h1] binds every
   location that [h] binds; it binds only locations that [h] binds or
   that [h'] does not bind; and where [h1] binds nothing, [h1'] is as
   [h'] was. *)
Definition heap_step_exact (h h' h1 h1' : heap) : Prop :=
  (∀ l : location, is_bound l h = true -> is_bound l h1 = true)
  ∧ (∀ l : location,
       is_bound l h1 = true -> is_bound l h = true ∨ is_bound l h' = false)
  ∧ (∀ l : location, is_bound l h1 = false -> lookup l h1' = lookup l h').

Lemma heap_step_exact_same (h h' : heap) : heap_step_exact h h' h h'.
Proof.
  split; [ intros l Hl; exact Hl | ].
  split; [ intros l Hl; left; exact Hl | intros l _; reflexivity ].
Qed.

(* One entry in front of both, at a location that the first heap binds
   or that the second does not bind. *)
Lemma heap_step_exact_entry (h h' : heap) (l : location) (c : cell) :
  is_bound l h = true ∨ is_bound l h' = false ->
  heap_step_exact h h' ((l, c) :: h) ((l, c) :: h').
Proof.
  intros Hl. split; [ | split ].
  - intros l0 Hl0. unfold is_bound in Hl0 |- *. cbn [lookup].
    destruct (Pos.eqb l0 l); [ reflexivity | exact Hl0 ].
  - intros l0 Hl0. unfold is_bound in Hl0. cbn [lookup] in Hl0.
    destruct (Pos.eqb_spec l0 l) as [Heq | _];
      [ subst l0; exact Hl | left; exact Hl0 ].
  - intros l0 Hl0. unfold is_bound in Hl0. cbn [lookup] in Hl0 |- *.
    destruct (Pos.eqb l0 l); [ discriminate Hl0 | reflexivity ].
Qed.

(* The same state on the two heaps, with no location moved. *)
Lemma same_state_extends_exactly (e : expr) (vars : env) (conts : cont_env)
    (statics : static_env) (hp hp' : heap) (rd : read_record)
    (h h' : heap) :
  heap_extends hp hp' ->
  heap_step_exact h h' hp hp' ->
  ∃ p : permutation,
    (∀ l : location, is_bound l h = true -> permute p l = l)
    ∧ state_extends (permute_state p (State e vars conts statics hp rd))
        (State e vars conts statics hp' rd)
    ∧ heap_step_exact h h'
        (state_heap (permute_state p (State e vars conts statics hp rd)))
        hp'.
Proof.
  intros Hext Hexact. exists identity_permutation.
  split; [ intros l _; reflexivity | ].
  rewrite (act_identity _ _ state_laws). split; [ | exact Hexact ].
  repeat split. exact Hext.
Qed.

(* A state whose heap binds every location that it holds, and the same
   state on a heap that extends its heap, take the same step, as in
   FlambdaHeapExtendsSpec.step_extends_statement; where both step, the
   heaps after are described exactly by [heap_step_exact]. *)
Lemma step_extends_exactly (s s' : state) :
  state_locations_bound s ->
  state_extends s s' ->
  match step s, step s' with
  | Undefined, Undefined => True
  | Exit k vs hp rd, Exit k' vs' hp' rd' =>
    k' = k ∧ vs' = vs ∧ rd' = rd
    ∧ hp = state_heap s ∧ hp' = state_heap s'
  | Step t, Step t' =>
    ∃ p : permutation,
      (∀ l : location,
         is_bound l (state_heap s) = true -> permute p l = l)
      ∧ state_extends (permute_state p t) t'
      ∧ heap_step_exact (state_heap s) (state_heap s')
          (state_heap (permute_state p t)) (state_heap t')
  | _, _ => False
  end.
Proof.
  destruct s as [e vars conts statics hp rd],
    s' as [e' vars' conts' statics' hp' rd'].
  intros Hbound (He & Hvars' & Hconts' & Hstatics' & Hreads' & Hext).
  simpl in He, Hvars', Hconts', Hstatics', Hreads', Hext.
  subst e' vars' conts' statics' rd'.
  cbn [state_heap].
  destruct (is_let e) eqn:Hlet.
  2: {
    rewrite (step_not_let_with_heap e vars conts statics hp hp' rd Hlet).
    pose proof (step_not_let_with_heap e vars conts statics hp hp rd Hlet)
      as Hsame.
    revert Hsame.
    destruct (step (State e vars conts statics hp rd))
      as [t | k vs hp0 rd0 | ];
      simpl; intros Hsame.
    - injection Hsame as Ht. destruct t as [e1 vars1 conts1 statics1 hp1 rd1].
      unfold with_heap in Ht |- *. simpl in Ht |- *.
      injection Ht as Hhp1. subst hp1.
      apply same_state_extends_exactly;
        [ exact Hext | apply heap_step_exact_same ].
    - injection Hsame as Hhp0. repeat split. exact Hhp0.
    - exact I. }
  destruct e as [x kind d body | | | | | | | | ]; try discriminate Hlet.
  clear Hlet. rewrite !step_let_exec.
  apply state_locations_bound_parts in Hbound
    as (Hvars & Hconts & Hstatics & Hheap & Hreads).
  simpl in Hvars, Hconts, Hstatics, Hheap, Hreads.
  destruct d as [s | p args | | | | | ].
  all:
    try (rewrite !exec_named_not_prim by (intros ? ?; discriminate);
         destruct (eval_named statics vars _) as [v | ]; simpl;
         [ | exact I ];
         destruct (kind_eqb (kind_of_value v) kind); [ | exact I ];
         apply same_state_extends_exactly;
         [ exact Hext | apply heap_step_exact_same ]).
  rewrite !exec_named_prim.
  destruct (eval_simples vars args) as [vs | ] eqn:Hargs; simpl;
    [ | exact I ].
  assert (Hvs : locations_bound hp (locations_of_values vs)).
  { intros l Hl. apply Hvars.
    exact (eval_simples_locations vars args vs l Hargs Hl). }
  pose proof (exec_prim_extends statics hp hp' p vs Hext Hvs) as Hprim.
  destruct (exec_prim statics hp p vs) as [[v hp1] | ],
    (exec_prim statics hp' p vs) as [[v' hp1'] | ];
    simpl in Hprim |- *; try contradiction; [ | exact I ].
  destruct Hprim
    as [(-> & -> & ->)
       | [(c & -> & -> & -> & -> & Hc) | (l & c & -> & Hl & -> & ->)]].
  - destruct (kind_eqb (kind_of_value v) kind); [ | exact I ].
    apply same_state_extends_exactly;
      [ exact Hext | apply heap_step_exact_same ].
  - set (a := FlambdaHeapSpec.fresh_location hp).
    set (b := FlambdaHeapSpec.fresh_location hp').
    change (kind_of_value (Value_location b))
      with (kind_of_value (Value_location a)).
    destruct (kind_eqb (kind_of_value (Value_location a)) kind);
      [ | exact I ].
    assert (Hb : is_bound b hp' = false).
    { unfold is_bound, b. rewrite FlambdaHeapLawsProofs.fresh_location.
      reflexivity. }
    assert (Hfixes :
              ∀ l : location, is_bound l hp = true -> permute [(a, b)] l = l).
    { intros l Hl. simpl. unfold swap.
      destruct (Pos.eqb_spec l a) as [-> | _].
      - unfold is_bound, a in Hl.
        rewrite FlambdaHeapLawsProofs.fresh_location in Hl. discriminate.
      - destruct (Pos.eqb_spec l b) as [-> | _]; [ | reflexivity ].
        apply (is_bound_extends hp hp' _ Hext) in Hl.
        rewrite Hb in Hl. discriminate. }
    exists [(a, b)]. split; [ exact Hfixes | ].
    assert (Ha : permute [(a, b)] a = b).
    { simpl. unfold swap. rewrite Pos.eqb_refl. reflexivity. }
    unfold state_extends, permute_state.
    cbn [state_expr state_vars state_conts state_statics state_heap
         state_reads].
    change (permute_env [(a, b)] ((x, Value_location a) :: vars))
      with ((x, Value_location (permute [(a, b)] a))
            :: permute_env [(a, b)] vars).
    change (permute_heap [(a, b)] ((a, c) :: hp))
      with ((permute [(a, b)] a, permute_cell [(a, b)] c)
            :: permute_heap [(a, b)] hp).
    rewrite Ha.
    rewrite (act_fixes _ _ _ _ env_laws (fixes_bound _ hp _ Hfixes Hvars)),
      (act_fixes _ _ _ _ cont_env_laws (fixes_bound _ hp _ Hfixes Hconts)),
      (act_fixes _ _ _ _ static_env_laws
         (fixes_bound _ hp _ Hfixes Hstatics)),
      (act_fixes _ _ _ _ reads_laws (fixes_bound _ hp _ Hfixes Hreads)),
      (act_fixes _ _ _ _ heap_laws (fixes_bound _ hp _ Hfixes Hheap)),
      (act_fixes _ _ _ _ cell_laws (fixes_bound _ hp _ Hfixes Hc)).
    split; [ repeat split; apply heap_extends_entry, Hext | ].
    apply heap_step_exact_entry. right. exact Hb.
  - destruct (kind_eqb (kind_of_value v) kind); [ | exact I ].
    apply same_state_extends_exactly;
      [ apply heap_extends_entry, Hext | ].
    apply heap_step_exact_entry. left. exact Hl.
Qed.

(* ======================================================================== *)
(* The invariant of a run                                                   *)
(* ======================================================================== *)

(* The two states of the two runs: the heap of the first binds every
   location that it holds, the second is the first moved by [q] on
   another heap, and the two heaps are as above. *)
Definition state_tracked (start start' : heap) (q : permutation)
    (s s' : state) : Prop :=
  state_locations_bound s
  ∧ state_extends (permute_state q s) s'
  ∧ heap_with_cells_more start start' q (state_heap s) (state_heap s').

(* What a step or a run of the two states comes to: both are undefined;
   or both step, to two states that are tracked again; or both exit by
   the same continuation, with values, read record and heaps related
   by one permutation. *)
Definition results_tracked (start start' : heap) (r r' : step_result)
    : Prop :=
  match r, r' with
  | Undefined, Undefined => True
  | Step t, Step t' => ∃ q : permutation, state_tracked start start' q t t'
  | Exit k vs hp rd, Exit k' vs' hp' rd' =>
    k' = k
    ∧ ∃ q : permutation,
        vs' = map (permute_value q) vs
        ∧ rd' = permute_reads q rd
        ∧ heap_with_cells_more start start' q hp hp'
  | _, _ => False
  end.

(* The invariant goes through one step. The step of the first state,
   moved by [q], is the step of the first state moved by some [q'] that
   agrees with [q] on its heap; the second state takes the same step
   up to one more permutation, by [step_extends_exactly]. *)
Lemma step_tracked (start start' : heap) (q : permutation) (s s' : state) :
  state_tracked start start' q s s' ->
  results_tracked start start' (step s) (step s').
Proof.
  intros (Hbound & Hext & Hknown & _ & Hold & Hextra).
  destruct (step_permuted q s Hbound) as (q' & Hagree & Hstep).
  pose proof
    (step_extends_exactly (permute_state q s) s'
       (permute_state_locations_bound q s Hbound) Hext)
    as Hsteps.
  rewrite Hstep in Hsteps.
  change (state_heap (permute_state q s))
    with (permute_heap q (state_heap s)) in Hsteps.
  pose proof (step_keeps_locations_bound s Hbound) as Hkeeps.
  destruct (step s) as [t | k vs hp rd | ];
    cbn [permute_result] in Hsteps; cbn [result_locations_bound] in Hkeeps.
  - destruct (step s') as [t' | | ]; try contradiction.
    destruct Hsteps as (r & Hfix & Hext' & Hnew & Honly & Hrest).
    destruct Hkeeps as [Ht Hgrows].
    rewrite <- (act_compose _ _ state_laws) in Hext', Hnew, Honly, Hrest.
    set (q1 := compose_permutation r q') in Hext', Hnew, Honly, Hrest.
    change (state_heap (permute_state q1 t))
      with (permute_heap q1 (state_heap t)) in Hnew, Honly, Hrest.
    pose proof (proj2 (proj2 (proj2 (proj2 (proj2 Hext'))))) as Hheap1.
    exists q1. split; [ exact Ht | ]. split; [ exact Hext' | ].
    split; [ | split; [ exact Hheap1 | split ] ].
    + (* A location of the start is moved by neither permutation. *)
      intros l Hl. destruct (Hknown l Hl) as [Hq Hls].
      split; [ | exact (Hgrows l Hls) ].
      unfold q1. rewrite permute_compose, (Hagree l Hls), Hq. apply Hfix.
      rewrite <- Hq at 1. rewrite is_bound_permute_heap. exact Hls.
    + (* A location that the heap after does not bind was not bound
         before either. *)
      intros l Hl. rewrite (Hrest l Hl). apply Hold.
      destruct (is_bound l (permute_heap q (state_heap s))) eqn:Hb;
        [ | reflexivity ].
      rewrite (Hnew l Hb) in Hl. discriminate Hl.
    + (* A location of a cell more is bound by the second heap, so the
         first heap does not take it. *)
      intros l Hl Hl0. pose proof (Hextra l Hl Hl0) as Hb.
      destruct (is_bound l (permute_heap q1 (state_heap t))) eqn:Hb1;
        [ | reflexivity ].
      destruct (Honly l Hb1) as [Hb' | Hb'];
        [ rewrite Hb in Hb'; discriminate Hb' | ].
      unfold is_bound in Hb', Hl. rewrite (Hold l Hb) in Hb'.
      rewrite Hb' in Hl. discriminate Hl.
  - destruct (step s') as [ | k' vs' hp' rd' | ]; try contradiction.
    destruct Hsteps as (-> & -> & -> & Hhp & ->).
    destruct Hkeeps as (_ & _ & _ & Hgrows).
    split; [ reflexivity | ]. exists q'.
    split; [ reflexivity | ]. split; [ reflexivity | ].
    unfold heap_with_cells_more. rewrite Hhp. split; [ | split; [ | split ] ].
    + intros l Hl. destruct (Hknown l Hl) as [Hq Hls].
      split; [ rewrite (Hagree l Hls); exact Hq | exact (Hgrows l Hls) ].
    + exact (proj2 (proj2 (proj2 (proj2 (proj2 Hext))))).
    + exact Hold.
    + exact Hextra.
  - destruct (step s'); try contradiction. exact I.
Qed.

Lemma run_tracked (start start' : heap) (n : nat) :
  ∀ (q : permutation) (s s' : state),
    state_tracked start start' q s s' ->
    results_tracked start start' (run n s) (run n s').
Proof.
  induction n as [ | n IH]; intros q s s' Htracked.
  - exists q. exact Htracked.
  - cbn [run]. pose proof (step_tracked start start' q s s' Htracked) as Hstep.
    destruct (step s) as [t | k vs hp rd | ],
      (step s') as [t' | k' vs' hp' rd' | ];
      try contradiction; try exact Hstep.
    destruct Hstep as (q1 & Ht). exact (IH q1 t t' Ht).
Qed.

(* ======================================================================== *)
(* The two runs                                                             *)
(* ======================================================================== *)

Lemma exits_world_tracked (start start' : heap) (q : permutation)
    (s s' : state) (w : exit_world) :
  state_tracked start start' q s s' ->
  exits_world s w ->
  ∃ w' : exit_world,
    exits_world s' w' ∧ worlds_with_cells_more start start' w w'.
Proof.
  intros Htracked (n & last & Hrun & Hstep & _).
  pose proof (run_tracked start start' n q s s' Htracked) as Hrel.
  rewrite Hrun in Hrel.
  destruct (run n s') as [last' | | ] eqn:Hrun'; try contradiction.
  destruct Hrel as (q1 & Hlast).
  pose proof (step_tracked start start' q1 last last' Hlast) as Hrel'.
  rewrite Hstep in Hrel'.
  destruct (step last') as [ | k' vs' hp' rd' | ] eqn:Hstep';
    try contradiction.
  destruct Hrel' as (-> & q2 & -> & _ & Hheap).
  exists
    (Exit_world (exit_cont w) (map (permute_value q2) (exit_values w))
       (state_statics last') hp' rd').
  split.
  - exists n, last'.
    split; [ exact Hrun' | split; [ exact Hstep' | reflexivity ] ].
  - split; [ reflexivity | ]. exists q2. split; [ reflexivity | exact Hheap ].
Qed.

Lemma exits_world_tracked_back (start start' : heap) (q : permutation)
    (s s' : state) (w' : exit_world) :
  state_tracked start start' q s s' ->
  exits_world s' w' ->
  ∃ w : exit_world, exits_world s w ∧ worlds_with_cells_more start start' w w'.
Proof.
  intros Htracked (n & last' & Hrun' & Hstep' & _).
  pose proof (run_tracked start start' n q s s' Htracked) as Hrel.
  rewrite Hrun' in Hrel.
  destruct (run n s) as [last | | ] eqn:Hrun; try contradiction.
  destruct Hrel as (q1 & Hlast).
  pose proof (step_tracked start start' q1 last last' Hlast) as Hrel'.
  rewrite Hstep' in Hrel'.
  destruct (step last) as [ | k vs hp rd | ] eqn:Hstep; try contradiction.
  destruct Hrel' as (Hk & q2 & Hvs & _ & Hheap).
  exists (Exit_world k vs (state_statics last) hp rd). split.
  - exists n, last.
    split; [ exact Hrun | split; [ exact Hstep | reflexivity ] ].
  - split; [ exact Hk | ]. exists q2. split; [ exact Hvs | exact Hheap ].
Qed.

Lemma goes_wrong_tracked (start start' : heap) (q : permutation)
    (s s' : state) :
  state_tracked start start' q s s' ->
  behaves s Goes_wrong <-> behaves s' Goes_wrong.
Proof.
  intros Htracked.
  split; intros (n & Hrun); exists n;
    pose proof (run_tracked start start' n q s s' Htracked) as Hrel;
    rewrite Hrun in Hrel.
  - destruct (run n s'); try contradiction. reflexivity.
  - destruct (run n s); try contradiction. reflexivity.
Qed.

Lemma diverges_tracked (start start' : heap) (q : permutation)
    (s s' : state) :
  state_tracked start start' q s s' ->
  behaves s Diverges <-> behaves s' Diverges.
Proof.
  intros Htracked.
  split; intros Hdiverges n; destruct (Hdiverges n) as (t & Hrun);
    pose proof (run_tracked start start' n q s s' Htracked) as Hrel;
    rewrite Hrun in Hrel.
  - destruct (run n s') as [t' | | ]; try contradiction.
    exists t'. reflexivity.
  - destruct (run n s) as [t0 | | ]; try contradiction.
    exists t0. reflexivity.
Qed.

(* The invariant holds at the start, with the empty permutation. *)
Lemma start_tracked (s s' : state) :
  state_locations_bound s ->
  state_extends s s' ->
  state_tracked (state_heap s) (state_heap s') identity_permutation s s'.
Proof.
  intros Hbound Hext. split; [ exact Hbound | ].
  rewrite (act_identity _ _ state_laws). split; [ exact Hext | ].
  unfold heap_with_cells_more. rewrite (act_identity _ _ heap_laws).
  split; [ | split; [ | split ] ].
  - intros l Hl. split; [ reflexivity | exact Hl ].
  - exact (proj2 (proj2 (proj2 (proj2 (proj2 Hext))))).
  - intros l _. reflexivity.
  - intros l _ Hl. exact Hl.
Qed.

Theorem cells_more_exactly : cells_more_exactly_statement.
Proof.
  intros s s' Hbound Hext.
  pose proof (start_tracked s s' Hbound Hext) as Hstart.
  split; [ exact (goes_wrong_tracked _ _ _ _ _ Hstart) | ].
  split; [ exact (diverges_tracked _ _ _ _ _ Hstart) | ].
  split.
  - intros w. exact (exits_world_tracked _ _ _ _ _ w Hstart).
  - intros w'. exact (exits_world_tracked_back _ _ _ _ _ w' Hstart).
Qed.

(* ======================================================================== *)
(* With no cell more                                                        *)
(* ======================================================================== *)

(* Where the second heap of the start is the same map as the first,
   the heaps of two exits are tracked by [q] exactly when the second is
   the first moved by [q], as a map. *)
Lemma heap_tracked_same_map (start start' : heap) (q : permutation)
    (h h' : heap) :
  (∀ l : location, lookup l start' = lookup l start) ->
  heap_with_cells_more start start' q h h' ->
  ∀ l : location,
    lookup (permute q l) h' = option_map (permute_cell q) (lookup l h).
Proof.
  intros Hsame (Hknown & Hext & Hold & _) l.
  rewrite <- lookup_permute_heap.
  destruct (is_bound (permute q l) (permute_heap q h)) eqn:Hb.
  - exact (Hext _ Hb).
  - rewrite (Hold _ Hb), Hsame.
    destruct (lookup (permute q l) start) as [c | ] eqn:Hc.
    + (* A location of the start is bound by the heap moved. *)
      exfalso.
      assert (Hl : is_bound (permute q l) start = true).
      { unfold is_bound. rewrite Hc. reflexivity. }
      destruct (Hknown _ Hl) as [Hq Hbound].
      rewrite <- Hq in Hb. rewrite is_bound_permute_heap in Hb.
      rewrite Hbound in Hb. discriminate Hb.
    + unfold is_bound in Hb.
      destruct (lookup (permute q l) (permute_heap q h));
        [ discriminate Hb | reflexivity ].
Qed.

Theorem same_map_equivalent_modulo_renaming :
  same_map_equivalent_modulo_renaming_statement.
Proof.
  intros e vars conts statics hp hp' rd Hbound Hsame.
  assert (Hext :
    state_extends (State e vars conts statics hp rd)
      (State e vars conts statics hp' rd)).
  { repeat split. intros l _. apply Hsame. }
  destruct (cells_more_exactly _ _ Hbound Hext)
    as (Hwrong & Hdiverges & Hforward & Hbackward).
  assert (Hmodulo :
    ∀ w w' : exit_world,
      worlds_with_cells_more hp hp' w w' -> worlds_modulo_renaming w w').
  { intros w w' (Hcont & q & Hvalues & Htracked).
    split; [ symmetry; exact Hcont | ].
    exists q. split; [ exact Hvalues | ].
    exact (heap_tracked_same_map hp hp' q _ _ Hsame Htracked). }
  split; [ exact Hwrong | ]. split; [ exact Hdiverges | ]. split.
  - intros w Hw. destruct (Hforward w Hw) as (w' & Hw' & Htracked).
    exists w'. split; [ exact Hw' | exact (Hmodulo _ _ Htracked) ].
  - intros w' Hw'. destruct (Hbackward w' Hw') as (w & Hw & Htracked).
    exists w. split; [ exact Hw | exact (Hmodulo _ _ Htracked) ].
Qed.
