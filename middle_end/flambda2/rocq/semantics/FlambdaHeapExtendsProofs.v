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


(* CR mshinwell: a question about the head of this file. The lemmas
   [call_code_with_heap], [run_call_with_heap],
   [apply_cont_value_with_heap], [call_no_callee_with_heap] and
   [step_not_let_with_heap] and the definitions [with_heap] and
   [result_with_heap] are adapted, almost line for line, from
   [call_code_with_reads], [run_call_with_reads],
   [apply_cont_value_with_reads], [call_no_callee_with_reads] and
   [step_ignores_reads] of FlambdaSemanticsLawsProofs.v and from
   [with_reads] and [result_with_reads] of FlambdaSemanticsSpec.v, with
   the heap in the place of the read record. Those two files have the
   head of middle_end/flambda2/simplify/simplify_common.ml, for the
   parts of them that are written after files of the compiler: the
   load of a field of a tuple and the arity of a tupled call, which
   their heads name. What is adapted here is not of those parts: it
   is of the abstract machine, and follows no file of the compiler.
   By the rule as it stands this file keeps the head above, since it
   transcribes no file of the compiler. Is another notice owed for
   what is adapted from those two files? *)

(* Proofs of the statements of FlambdaHeapExtendsSpec.v. Nothing here
   needs review. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlOption OxCamlList.
From OxCamlFlambda2 Require Import FlambdaBindersSpec.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaCode
  FlambdaContainerTypesSpec
  FlambdaContainerTypesProofs FlambdaValueSpec FlambdaPrimitive
  FlambdaPrimitiveSpec FlambdaSemanticsSpec FlambdaSemanticsLawsProofs
  FlambdaHeapSpec FlambdaHeapLawsProofs FlambdaNominalSpec
  FlambdaNameAbstractionSpec FlambdaLocationsSpec FlambdaLocationsProofs
  FlambdaLocationsPrimitiveSpec FlambdaLocationsPrimitiveProofs
  FlambdaLocationsMachineSpec FlambdaLocationsMachineProofs
  FlambdaHeapExtendsSpec.
Import ListNotations.

(* ======================================================================== *)
(* A heap that extends another                                              *)
(* ======================================================================== *)

Lemma heap_extends_refl (hp : heap) : heap_extends hp hp.
Proof. intros l _. reflexivity. Qed.

Lemma is_bound_extends (hp hp' : heap) (l : location) :
  heap_extends hp hp' -> is_bound l hp = true -> is_bound l hp' = true.
Proof.
  intros Hext Hbound. unfold is_bound. rewrite (Hext l Hbound).
  exact Hbound.
Qed.

(* The same entry in front of both. *)
Lemma heap_extends_entry (hp hp' : heap) (l : location) (c : cell) :
  heap_extends hp hp' -> heap_extends ((l, c) :: hp) ((l, c) :: hp').
Proof.
  intros Hext l0 Hl0. unfold is_bound in Hl0. simpl in Hl0 |- *.
  destruct (Pos.eqb l0 l); [ reflexivity | ]. apply Hext. exact Hl0.
Qed.

(* An entry more, at a location that the first heap does not bind. *)
Lemma heap_extends_fresh (hp hp' : heap) (l : location) (c : cell) :
  heap_extends hp hp' -> lookup l hp = None ->
  heap_extends hp ((l, c) :: hp').
Proof.
  intros Hext Hfresh l0 Hl0. simpl.
  destruct (Pos.eqb_spec l0 l) as [-> | _]; [ | exact (Hext l0 Hl0) ].
  unfold is_bound in Hl0. rewrite Hfresh in Hl0. discriminate.
Qed.

Lemma top_locations_bound (hp : heap) (vs : list value) (l : location) :
  locations_bound hp (locations_of_values vs) ->
  Value_location l ∈ vs ->
  is_bound l hp = true.
Proof.
  intros Hvs Hl. apply Hvs. apply in_flat_map. exists (Value_location l).
  split; [ exact Hl | left; reflexivity ].
Qed.

Lemma arguments_bound_extends (statics : static_env) (hp hp' : heap)
    (vs : list value) :
  heap_extends hp hp' ->
  (∀ l : location, Value_location l ∈ vs -> is_bound l hp = true) ->
  forallb (argument_bound statics hp') vs
  = forallb (argument_bound statics hp) vs.
Proof.
  intros Hext Hvs. induction vs as [ | v vs IH]; [ reflexivity | ]. simpl.
  rewrite IH by (intros l Hl; apply Hvs; right; exact Hl). f_equal.
  destruct v; try reflexivity. simpl.
  rewrite (Hvs _ (or_introl eq_refl)).
  apply (is_bound_extends hp hp' _ Hext), Hvs. left. reflexivity.
Qed.

(* ======================================================================== *)
(* A primitive                                                              *)
(* ======================================================================== *)

Section Prim.

Variable statics : static_env.
Variables hp hp' : heap.
Hypothesis Hext : heap_extends hp hp'.

Lemma pure_results_extend (o : option value) :
  prim_results_extend hp hp' (let* v := o in Some (v, hp))
    (let* v := o in Some (v, hp')).
Proof.
  destruct o as [v | ]; simpl; [ left; repeat split | exact I ].
Qed.

Lemma exec_heap_primitive_extends (q : heap_primitive) (vs : list value) :
  locations_bound hp (locations_of_values vs) ->
  prim_results_extend hp hp' (exec_heap_primitive statics hp q vs)
    (exec_heap_primitive statics hp' q vs).
Proof.
  intros Hall.
  pose proof (fun l => top_locations_bound hp vs l Hall) as Hvs.
  destruct q as [mut tag | kind init field | kind | kind set_kind].
  - simpl.
    destruct (forallb (fun v => kind_eqb (kind_of_value v) Value) vs);
      [ | exact I ].
    right. left. eexists. repeat split. exact Hall.
  - destruct vs as [ | v [ | new [ | ? ?]]]; try exact I.
    destruct v; try exact I. simpl.
    rewrite (Hext l (Hvs l (or_introl eq_refl))).
    destruct (lookup l hp) as [[[ | ] tag fields | ] | ] eqn:Hl; try exact I.
    destruct (store_field kind field new tag fields) as [fields' | ];
      [ | exact I ].
    simpl. right. right. eexists. eexists. repeat split.
    unfold is_bound. rewrite Hl. reflexivity.
  - destruct vs as [ | v vs]; [ exact I | ]. simpl. unfold array_made.
    destruct (forallb (array_element_ok kind) (v :: vs)); [ | exact I ].
    simpl. right. left. eexists. repeat split. exact Hall.
  - destruct vs as [ | v [ | index [ | new [ | ? ?]]]]; try exact I.
    destruct v; try exact I. simpl.
    rewrite (Hext l (Hvs l (or_introl eq_refl))).
    destruct (lookup l hp) as [[ | kind' elements] | ] eqn:Hl; try exact I.
    destruct (array_stored set_kind kind' elements index new)
      as [elements' | ]; [ | exact I ].
    simpl. right. right. eexists. eexists. repeat split.
    unfold is_bound. rewrite Hl. reflexivity.
Qed.

Ltac pure_prim :=
  unfold exec_bound_prim; cbv beta iota; apply pure_results_extend.

Lemma exec_bound_prim_extends (p : prim) (vs : list value) :
  locations_bound hp (locations_of_values vs) ->
  prim_results_extend hp hp' (exec_bound_prim statics hp p vs)
    (exec_bound_prim statics hp' p vs).
Proof.
  intros Hall.
  pose proof (fun l => top_locations_bound hp vs l Hall) as Hvs.
  destruct p as [u | b | vp | q | rp].
  - destruct vs as [ | v [ | ? ?]]; try pure_prim; destruct v;
      try pure_prim.
    unfold exec_bound_prim; cbv beta iota.
    rewrite (Hext l (Hvs l (or_introl eq_refl))).
    destruct (lookup l hp) as [c | ]; [ | exact I ].
    apply pure_results_extend.
  - destruct vs as [ | v1 [ | v2 [ | ? ?]]].
    + destruct b; pure_prim.
    + destruct b; destruct v1; pure_prim.
    + destruct b;
        try (destruct v1; try pure_prim;
             unfold exec_bound_prim; cbv beta iota;
             rewrite (Hext l (Hvs l (or_introl eq_refl)));
             destruct (lookup l hp) as [c | ]; [ | exact I ];
             apply pure_results_extend).
      unfold exec_bound_prim; cbv beta iota.
      destruct (is_location v1 || is_location v2).
      * destruct v1; cbv beta iota;
          (destruct (eval_phys_equal_location statics _ v2); simpl;
           [ left; repeat split | exact I ]).
      * destruct v1; cbv beta iota; apply pure_results_extend.
    + destruct b; destruct v1; pure_prim.
  - pure_prim.
  - unfold exec_bound_prim; cbv beta iota.
    apply exec_heap_primitive_extends, Hall.
  - pure_prim.
Qed.

End Prim.

Theorem exec_prim_extends : exec_prim_extends_statement.
Proof.
  intros statics hp hp' p vs Hext Hall. unfold exec_prim.
  rewrite
    (arguments_bound_extends statics hp hp' vs Hext
       (fun l => top_locations_bound hp vs l Hall)).
  destruct (forallb (argument_bound statics hp) vs); [ | exact I ].
  apply exec_bound_prim_extends; assumption.
Qed.

(* ======================================================================== *)
(* A step that is not a [Let]                                               *)
(* ======================================================================== *)

(* A state, and what a step comes to, with another heap. *)
Definition with_heap (hp : heap) (s : state) : state :=
  State (state_expr s) (state_vars s) (state_conts s) (state_statics s) hp
    (state_reads s).

Definition result_with_heap (hp : heap) (result : step_result)
    : step_result :=
  match result with
  | Step s => Step (with_heap hp s)
  | Exit k vs _ rd => Exit k vs hp rd
  | Undefined => Undefined
  end.

Lemma call_code_with_heap (closure : value) (c : code) (vs : list value)
    (args_arity return_arity : arity) (return_to exn_to : cont_value)
    (statics : static_env) (hp1 hp2 : heap) (rd : read_record) :
  call_code closure c vs args_arity return_arity return_to exn_to statics
    hp2 rd
  = result_with_heap hp2
      (call_code closure c vs args_arity return_arity return_to exn_to
         statics hp1 rd).
Proof.
  unfold call_code.
  destruct (binds_statics (code_body c)); [ reflexivity | ].
  destruct (negb _); [ reflexivity | ].
  destruct (negb _); [ reflexivity | ].
  destruct (bind_params _ _ _); reflexivity.
Qed.

Lemma run_call_with_heap (return1 return2 : value -> step_result)
    (shape : option call_shape) (return_arity : arity)
    (return_to exn_to : cont_value) (statics : static_env)
    (hp1 hp2 : heap) (rd : read_record) :
  (∀ partial : value,
    return2 partial = result_with_heap hp2 (return1 partial)) ->
  run_call return2 shape return_arity return_to exn_to statics hp2 rd
  = result_with_heap hp2
      (run_call return1 shape return_arity return_to exn_to statics hp1 rd).
Proof.
  intros Hpartial.
  destruct shape
    as [[closure c vs args_arity
        | closure c vs remaining args_arity remaining_arity | partial] | ];
    simpl;
    [ apply call_code_with_heap | apply call_code_with_heap
    | apply Hpartial | reflexivity ].
Qed.

Lemma apply_cont_value_with_heap (c : cont_value) :
  ∀ (vs : list value) (statics : static_env) (hp1 hp2 : heap)
    (rd : read_record),
    apply_cont_value c vs statics hp2 rd
    = result_with_heap hp2 (apply_cont_value c vs statics hp1 rd).
Proof.
  induction c
    as [[params metadata handler] def_vars def_conts recursive | k
       | c IH extra
       | remaining remaining_arity return_arity return_to exn_to IHreturn _
       | kinds return_to IHreturn]
    using cont_value_over_ind;
    intros vs statics hp1 hp2 rd.
  - simpl.
    destruct (kinds_eqb (map kind_of_value vs) (hm_params_kinds metadata));
      [ | reflexivity ].
    destruct (values_of_subkinds _ vs (hm_params_subkinds metadata));
      [ | reflexivity ].
    destruct (bind_params params vs def_vars); reflexivity.
  - reflexivity.
  - simpl. apply IH.
  - rewrite !apply_cont_value_over_application.
    destruct vs as [ | v [ | v' vs]]; try reflexivity.
    unfold call_function. apply run_call_with_heap.
    intros partial. apply IHreturn.
  - simpl. destruct (kinds_eqb (map kind_of_value vs) kinds);
      [ apply IHreturn | reflexivity ].
Qed.

Lemma call_no_callee_with_heap (kind : call_kind) (vs : list value)
    (args_arity return_arity : arity) (return_to exn_to : cont_value)
    (statics : static_env) (hp1 hp2 : heap) (rd : read_record) :
  call_no_callee kind vs args_arity return_arity return_to exn_to statics
    hp2 rd
  = result_with_heap hp2
      (call_no_callee kind vs args_arity return_arity return_to exn_to
         statics hp1 rd).
Proof.
  rewrite !call_no_callee_eq. apply run_call_with_heap.
  intros partial. reflexivity.
Qed.

Lemma step_not_let_with_heap (e : expr) (vars : env) (conts : cont_env)
    (statics : static_env) (hp1 hp2 : heap) (rd : read_record) :
  is_let e = false ->
  step (State e vars conts statics hp2 rd)
  = result_with_heap hp2 (step (State e vars conts statics hp1 rd)).
Proof.
  intros Hnot.
  destruct e
    as [x kind d body | xs decls slots body | bindings body
       | k handler body | handlers body | ap | ac | scrutinee arms | ];
    [ discriminate Hnot | .. ]; autorewrite with step.
  - destruct decls as [ | decl decls]; [ reflexivity | ].
    destruct (eval_value_slots vars slots) as [vs | ]; [ | reflexivity ].
    destruct (bind_params xs _ vars); reflexivity.
  - destruct (eval_static_bindings vars bindings statics); reflexivity.
  - reflexivity.
  - destruct (handlers_bind_statics handlers); reflexivity.
  - destruct (ap_callee ap) as [callee_simple | ].
    + destruct (eval_simple vars callee_simple); [ | reflexivity ].
      destruct (eval_simples vars (ap_args ap)); [ | reflexivity ].
      destruct (eval_simples vars (exn_extra_simples ap));
        [ | reflexivity ].
      unfold call_function. apply run_call_with_heap.
      intros partial. apply apply_cont_value_with_heap.
    + destruct (eval_simples vars (ap_args ap)); [ | reflexivity ].
      destruct (eval_simples vars (exn_extra_simples ap));
        [ | reflexivity ].
      apply call_no_callee_with_heap.
  - destruct (eval_simples vars (ac_args ac)) as [vs | ]; [ | reflexivity ].
    unfold apply_continuation. apply apply_cont_value_with_heap.
  - destruct (eval_simple vars scrutinee) as [v | ]; [ | reflexivity ].
    destruct (naked_immediate_of_value v) as [i | ]; [ | reflexivity ].
    destruct (find_arm i arms) as [ac | ]; reflexivity.
  - reflexivity.
Qed.

(* ======================================================================== *)
(* A step                                                                   *)
(* ======================================================================== *)

(* The same state on the two heaps, with no location moved. *)
Lemma same_state_extends (e : expr) (vars : env) (conts : cont_env)
    (statics : static_env) (hp hp' : heap) (rd : read_record)
    (bound : heap) :
  heap_extends hp hp' ->
  ∃ p : permutation,
    (∀ l : location, is_bound l bound = true -> permute p l = l)
    ∧ state_extends (permute_state p (State e vars conts statics hp rd))
        (State e vars conts statics hp' rd).
Proof.
  intros Hext. exists identity_permutation.
  split; [ intros l _; reflexivity | ].
  rewrite (act_identity _ _ state_laws). repeat split. exact Hext.
Qed.

(* A permutation that moves no location that the heap binds moves none
   of a list of locations that the heap binds. *)
Lemma fixes_bound (p : permutation) (hp : heap) (names : list location) :
  (∀ l : location, is_bound l hp = true -> permute p l = l) ->
  locations_bound hp names ->
  fixes p names.
Proof.
  intros Hfixes Hbound name Hname. apply Hfixes, Hbound, among_In, Hname.
Qed.

Theorem step_extends : step_extends_statement.
Proof.
  intros [e vars conts statics hp rd] [e' vars' conts' statics' hp' rd']
    Hbound (He & Hvars' & Hconts' & Hstatics' & Hreads' & Hext).
  simpl in He, Hvars', Hconts', Hstatics', Hreads', Hext.
  subst e' vars' conts' statics' rd'.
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
      apply same_state_extends, Hext.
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
         apply same_state_extends, Hext).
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
    apply same_state_extends, Hext.
  - set (a := FlambdaHeapSpec.fresh_location hp).
    set (b := FlambdaHeapSpec.fresh_location hp').
    change (kind_of_value (Value_location b))
      with (kind_of_value (Value_location a)).
    destruct (kind_eqb (kind_of_value (Value_location a)) kind);
      [ | exact I ].
    assert (Hfixes :
              ∀ l : location, is_bound l hp = true -> permute [(a, b)] l = l).
    { intros l Hl. simpl. unfold swap.
      destruct (Pos.eqb_spec l a) as [-> | _].
      - unfold is_bound, a in Hl.
        rewrite FlambdaHeapLawsProofs.fresh_location in Hl. discriminate.
      - destruct (Pos.eqb_spec l b) as [-> | _]; [ | reflexivity ].
        apply (is_bound_extends hp hp' _ Hext) in Hl.
        unfold is_bound, b in Hl.
        rewrite FlambdaHeapLawsProofs.fresh_location in Hl. discriminate. }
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
    repeat split. apply heap_extends_entry, Hext.
  - destruct (kind_eqb (kind_of_value v) kind); [ | exact I ].
    apply same_state_extends, heap_extends_entry, Hext.
Qed.
