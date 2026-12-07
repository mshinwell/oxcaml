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

(* CR mshinwell: this file applies and follows three lemmas of the
   model's FlambdaSemanticsLawsProofs.v: [step_let_exec], [step_apply_cont]
   and [step_switch]. The lemmas [let_alone], [switch_alone],
   [apply_cont_alone] and [drops_exits] apply them; the statements of
   [let_alone] and [switch_alone] read as those of [step_let_exec] and
   [step_switch]; and statement and tactic lines of those lemmas, and
   of the proofs here that go by the same cases, are lines of that
   file. It applies sixteen more lemmas of that file by name, none of
   which it follows: [behaviour_unique], [eval_simples_app],
   [exec_named_keeps_reads], [exec_named_not_prim],
   [exec_named_same_heap], [find_arm_in], [kinds_eqb_eq],
   [resolve_head], [resolve_other], [resolve_rec_closures],
   [run_add], [run_behaves], [run_succ], [step_exit_heap],
   [step_let_cont_recursive] and [step_undefined_wrong].
   That file has
   the head of the compiler's licence (LGPL-2.1 with the special
   exception on linking, the file LICENSE at the root of this
   repository): its head says that parts of it are written after
   parts of two files of the compiler, and lists them (lemmas of the
   load of a field of a tuple, and the statement of [detuple_cases]).
   None of the nineteen lemmas is among those parts, and the three
   that are followed are the same text as when that file had an MIT head.
   The head above is the MIT head of this folder. Which notice should
   this file carry? *)

(* The proofs of the statements of FlambdaModelExitsSpec.v. This file
   names the model only; it moves to the model's folder later.
   Nothing here needs review.

   How a state ends is read off its run ([ends_run], [ends_step]). A
   term run from a continuation environment ends as the term run alone
   does and then, where that exits, as what the environment binds the
   continuation of the exit to, applied to the world that the term
   left ([under_ends], from FlambdaRunUnderProofs.v). A [Let_cont] run
   alone is its body run from the closure of its handler
   ([let_cont_alone]). A [Let] run alone is its body run with the
   variable bound ([let_alone]). A term ends in the same way from
   variables that agree on its free variables ([agree_ends], through
   the relation of FlambdaUnusedParamsProofs.v, of which the worlds of
   two exits are read off here: [drops_exits]). The three ways in which
   the environment follows a [Let] are made of three steps on a start
   ([starts_defined], [starts_typed], [starts_aliased]): the proofs of
   FlambdaTypingEnvRefinementProofs.v with the valuation kept. A
   [Switch] run alone is the arm that it finds, run alone
   ([switch_alone]); the two parts of [rebuilt_under] at one start
   ([rebuilt_here]) hold of a term that ends as another does there.
   A state that a state in range runs to is in range
   (FlambdaRangeProofs.v), so the world that a start in range leaves
   is in range ([exits_in_range]), and the starts of the parts of a
   term are in range where the start of the term is.
   A handler that has lost parameters starts where the handler with
   all of them does, from variables that agree on what it uses
   ([handler_start_masked], from FlambdaUnusedParamsProofs.v). A
   name under a relation of a type is a free variable of the type
   ([tag_names_free], by the induction on types of
   FlambdaTypeGrammarProofs.v), so a variable that is defined is under
   no relation of an environment that is well formed. A recursive
   [Let_cont] run alone is its body and then its handlers, each run
   alone from the exit before it ([group_ends],
   [let_cont_recursive_alone], from FlambdaRunUnderProofs.v again and
   by an induction on the number of steps of a run). A [Let_cont]
   whose handler is rebuilt to [Invalid], and the shortcut with the
   closed answers, are the rule of a handler put where its
   application is ([let_cont_through_rebuilt]) under weaker answers
   ([rebuilt_answers_weaker]), by what the judgement of the handler
   gives at an exit of the body ([handler_judged]). The rule of a
   continuation that stays, under the answers that permit every
   ending where its handler does not accept the values of an exit
   ([let_cont_kept_rebuilt]), is proved as the rule of a handler
   that loses parameters is, with those exits set apart: whether the
   handler accepts is the test of the machine ([accepts_dec]), and
   where it does not the [Let_cont] goes wrong. The property with a
   list of outer places kept is kept by the lemmas of [within], once
   for each place of the list. *)

From Stdlib Require Import ZArith List Bool Lia Setoid.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec FlambdaContainerTypesProofs FlambdaValueSpec FlambdaPrimitiveLawsProofs
  FlambdaHeapSpec FlambdaSemanticsSpec FlambdaSemanticsLawsProofs
  FlambdaRoundsProofs FlambdaExitWorldSpec FlambdaExitWorldProofs
  FlambdaBindersSpec FlambdaRunUnderSpec FlambdaRunUnderProofs
  FlambdaImportsSpec FlambdaNominalSpec FlambdaUnusedParamsSpec
  FlambdaUnusedParamsProofs FlambdaWellFormedSpec FlambdaRangeSpec
  FlambdaRangeProofs FlambdaForwardSpec.
From OxCamlFlambda2 Require Import FlambdaPrimitiveLawsSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeGrammarProofs FlambdaTypeAliasKindsProofs FlambdaTypeMeaningSpec
  FlambdaTypeMeaningProofs FlambdaBindingTime FlambdaTypingEnv
  FlambdaTypingEnvSpec FlambdaTypingEnvProofs FlambdaTypingEnvInvariantSpec
  FlambdaTypingEnvInvariantProofs FlambdaTypingEnvOperationsSpec
  FlambdaTypingEnvOperationsProofs FlambdaTypingEnvKindedSpec
  FlambdaTypingEnvRefinementSpec FlambdaTypingEnvRefinementProofs
  FlambdaSimplifyPassSpec FlambdaSimplifyPrimitivesSpec
  FlambdaSimplifyPrimitivesProofs FlambdaMeetSpec.
From OxCamlFlambda2 Require FlambdaInlineSpec FlambdaInlineProofs
  FlambdaNominalProofs.
From SimplifyAgainstModel Require Import FlambdaModelParamsDroppedSpec
  FlambdaModelTagsSpec FlambdaModelExitsSpec.
Import ListNotations.

(* ======================================================================== *)
(* How a state ends                                                         *)
(* ======================================================================== *)

Lemma world_eta (w : exit_world) :
  Exit_world (exit_cont w) (exit_values w) (exit_statics w) (exit_heap w)
    (exit_reads w)
  = w.
Proof. destruct w. reflexivity. Qed.

(* A state ends in one way at most. *)
Lemma ends_unique (s : state) (o o' : ending) :
  ends s o -> ends s o' -> o = o'.
Proof.
  destruct o as [w | ], o' as [w' | ]; cbn [ends]; intros H H'.
  - f_equal. exact (exits_world_unique s w w' H H').
  - pose proof (behaviour_unique s _ _ (exits_world_exits s w H) H') as Heq.
    discriminate Heq.
  - pose proof (behaviour_unique s _ _ (exits_world_exits s w' H') H) as Heq.
    discriminate Heq.
  - reflexivity.
Qed.

(* A state ends as a state that it runs to. *)
Lemma ends_run (n : nat) (s t : state) (o : ending) :
  run n s = Step t -> ends s o <-> ends t o.
Proof.
  intros Hrun. destruct o as [w | ]; simpl.
  - split.
    + intros (m & last & Hm & Hstep & Hst).
      destruct (Nat.le_gt_cases n m) as [Hle | Hgt].
      * exists (m - n), last.
        split; [ exact (run_step_prefix n m s t last Hle Hrun Hm) | ].
        split; assumption.
      * exfalso. assert (Hle : m <= n) by lia.
        pose proof (run_step_prefix m n s last t Hle Hm Hrun) as H.
        destruct (n - m) as [ | d] eqn:Hd; [ lia | ].
        rewrite run_succ, Hstep in H. discriminate H.
    + intros (m & last & Hm & Hstep & Hst). exists (n + m), last.
      rewrite run_add, Hrun. split; [ exact Hm | split; assumption ].
  - pose proof (run_behaves n s Goes_wrong) as H. rewrite Hrun in H.
    exact H.
Qed.

(* How what a step comes to ends: [statics] is the static environment
   of the state that took the step, which an exit leaves. *)
Definition result_ends (statics : static_env) (r : step_result) (o : ending)
    : Prop :=
  match r with
  | Step s => ends s o
  | Exit k vs hp rd => o = Leaves (Exit_world k vs statics hp rd)
  | Undefined => o = Fails
  end.

Lemma ends_step (s : state) (o : ending) :
  ends s o <-> result_ends (state_statics s) (step s) o.
Proof.
  destruct (step s) as [s' | k vs hp rd | ] eqn:Hstep; simpl.
  - apply (ends_run 1). simpl. rewrite Hstep. reflexivity.
  - assert (Hw : ends s (Leaves (Exit_world k vs (state_statics s) hp rd))).
    { exists 0, s.
      split; [ reflexivity | split; [ exact Hstep | reflexivity ] ]. }
    split; [ intros Ho; exact (ends_unique s _ _ Ho Hw) | intros ->; exact Hw ].
  - assert (Hw : ends s Fails) by exact (step_undefined_wrong s Hstep).
    split; [ intros Ho; exact (ends_unique s _ _ Ho Hw) | intros ->; exact Hw ].
Qed.

(* ======================================================================== *)
(* A term run from a continuation environment                               *)
(* ======================================================================== *)

(* Where the term run alone exits, the run from [base] ends as what
   [base] binds the continuation of the exit to, applied to the world
   of the exit. *)
Lemma under_ends (base : cont_env) (e : expr) (vars : env)
    (statics : static_env) (hp : heap) (rd : read_record) (w : exit_world)
    (o : ending) :
  code_closed e = true ->
  static_code_closed statics ->
  exits_world (alone e vars statics hp rd) w ->
  ends (State e vars base statics hp rd) o
  <-> result_ends (exit_statics w)
        (apply_cont_value (resolve (exit_cont w) base) (exit_values w)
           (exit_statics w) (exit_heap w) (exit_reads w))
        o.
Proof.
  intros Hcode Hstatics (n & last & Hrun & Hstep & Hst).
  destruct
    (exit_under base e vars statics hp rd n last _ _ _ _ Hcode Hstatics Hrun
       Hstep)
    as (last' & Hrun' & Hsame & Hstep').
  destruct Hsame as (_ & _ & Hst' & _).
  rewrite (ends_run n _ last' o Hrun'), (ends_step last' o), Hstep', <- Hst',
    Hst.
  reflexivity.
Qed.

(* Where the term run alone goes wrong, so does the run from [base]. *)
Lemma under_wrong_alone (base : cont_env) (e : expr) (vars : env)
    (statics : static_env) (hp : heap) (rd : read_record) :
  code_closed e = true ->
  static_code_closed statics ->
  behaves (alone e vars statics hp rd) Goes_wrong ->
  behaves (State e vars base statics hp rd) Goes_wrong.
Proof.
  intros Hcode Hstatics.
  exact
    (proj1 (proj2 (behaves_under base e vars statics hp rd Hcode Hstatics))).
Qed.

(* Where the run from [base] ends, the term run alone has ended. *)
Lemma under_ended (base : cont_env) (e : expr) (vars : env)
    (statics : static_env) (hp : heap) (rd : read_record) (o : ending) :
  code_closed e = true ->
  static_code_closed statics ->
  ends (State e vars base statics hp rd) o ->
  behaves (alone e vars statics hp rd) Goes_wrong
  ∨ ∃ w : exit_world, exits_world (alone e vars statics hp rd) w.
Proof.
  intros Hcode Hstatics Ho.
  assert (Hn :
    ∃ n : nat,
      match run n (State e vars base statics hp rd) with
      | Step _ => False
      | Exit _ _ _ _ | Undefined => True
      end).
  { destruct o as [w | ]; simpl in Ho.
    - destruct Ho as (n & last & Hrun & Hstep & _). exists (n + 1).
      rewrite (last_run_exit n _ last _ _ _ _ Hrun Hstep). exact I.
    - destruct Ho as [n Hrun]. exists n. rewrite Hrun. exact I. }
  destruct Hn as [n Hn]. unfold alone.
  destruct (run n (State e vars [] statics hp rd)) as [s | k vs hp' rd' | ]
    eqn:Hrun.
  - destruct (run_under base e vars statics hp rd n s Hcode Hstatics Hrun)
      as (s' & Hrun' & _).
    rewrite Hrun' in Hn. contradiction.
  - right. destruct (run_exit_last n _ k vs hp' rd' Hrun)
      as (m & last & Hm & Hlast).
    exists (Exit_world k vs (state_statics last) hp' rd'), m, last. simpl.
    auto.
  - left. exists n. exact Hrun.
Qed.

(* The static code stays closed along the run of a term whose code is
   closed. *)
Lemma exits_statics_closed (e : expr) (vars : env) (statics : static_env)
    (hp : heap) (rd : read_record) (w : exit_world) :
  code_closed e = true ->
  static_code_closed statics ->
  exits_world (alone e vars statics hp rd) w ->
  static_code_closed (exit_statics w).
Proof.
  intros Hcode Hstatics (n & last & Hrun & _ & Hst).
  destruct
    (run_under_steps [] n _ _ last
       (initial_under [] e vars statics hp rd Hcode Hstatics) Hrun)
    as (last' & _ & Hunder).
  destruct Hunder as (_ & _ & _ & Hclosed). rewrite <- Hst. exact Hclosed.
Qed.

(* ======================================================================== *)
(* Starts in range                                                          *)
(* ======================================================================== *)

Theorem start_in_range_parts : start_in_range_parts_statement.
Proof. intros e vars statics hp. split; intros H; exact H. Qed.

Theorem named_run_in_range_parts : named_run_in_range_parts_statement.
Proof. intros vars statics hp v hp'. split; intros H; exact H. Qed.

Theorem start_in_range_alone : start_in_range_alone_statement.
Proof.
  intros e vars statics hp rd. split.
  - intros (He & Hvars & Hstatics & Hheap).
    split; [ exact He | ]. split; [ exact Hvars | ].
    split; [ intros k c [] | ]. split; [ exact Hstatics | exact Hheap ].
  - intros (He & Hvars & _ & Hstatics & Hheap).
    exact (conj He (conj Hvars (conj Hstatics Hheap))).
Qed.

(* A state that a state in range runs to is in range. *)
Lemma run_state_in_range (n : nat) (s t : state) :
  state_in_range s -> run n s = Step t -> state_in_range t.
Proof.
  intros Hs Hrun. pose proof (run_result_in_range n s Hs) as Hresult.
  rewrite Hrun in Hresult. exact Hresult.
Qed.

(* The world that a state in range leaves is in range: an exit leaves
   the heap of the state that exits. *)
Lemma exits_in_range (s : state) (w : exit_world) :
  state_in_range s ->
  exits_world s w ->
  forallb value_in_range (exit_values w) = true
  ∧ statics_in_range (exit_statics w)
  ∧ heap_in_range (exit_heap w).
Proof.
  intros Hs (n & last & Hrun & Hstep & Hst).
  pose proof (run_state_in_range n s last Hs Hrun) as Hlast.
  pose proof (step_result_in_range last Hlast) as Hresult.
  rewrite Hstep in Hresult.
  destruct Hlast as (_ & _ & _ & Hstatics & Hheap).
  split; [ exact Hresult | ]. split.
  - rewrite <- Hst. exact Hstatics.
  - rewrite (step_exit_heap last _ _ _ _ Hstep). exact Hheap.
Qed.

(* A unit whose numbers are in range starts in range: what its imports
   bind the symbols to is in range, and it starts with no cell. *)
Lemma unit_start_in_range (imports : list (symbol * import_class))
    (source : expr) :
  numbers_in_range source = true ->
  start_in_range source [] (imports_statics imports) empty_heap.
Proof.
  intros Hnumbers. split; [ exact Hnumbers | ].
  split; [ intros x v [] | ]. split; [ | intros l c [] ].
  split; [ intros id c [] | ].
  intros s allocated Hin. simpl in Hin. apply in_map_iff in Hin.
  destruct Hin as [[s0 c] [Heq _]]. injection Heq as _ <-. reflexivity.
Qed.

(* The defining expression of a [Let] that starts in range has run in
   range. *)
Lemma let_run_in_range (x : variable) (kind : flambda_kind) (d : named)
    (body : expr) (vars : env) (statics : static_env) (hp hp' : heap)
    (rd rd' : read_record) (v : value) :
  start_in_range (Let x kind d body) vars statics hp ->
  exec_named statics hp rd vars d = Some (v, hp', rd') ->
  named_run_in_range vars statics hp v hp'.
Proof.
  intros (He & Hvars & Hstatics & Hheap) Hd. simpl in He.
  apply andb_true_iff in He. destruct He as [Hnamed _].
  destruct
    (exec_named_in_range statics Hstatics vars Hvars hp hp' rd rd' d v Hnamed
       Hheap Hd)
    as [Hv Hheap'].
  exact (conj Hvars (conj Hstatics (conj Hheap (conj Hv Hheap')))).
Qed.

(* So its body starts in range. *)
Lemma let_body_in_range (x : variable) (kind : flambda_kind) (d : named)
    (body : expr) (vars : env) (statics : static_env) (hp hp' : heap)
    (rd rd' : read_record) (v : value) :
  start_in_range (Let x kind d body) vars statics hp ->
  exec_named statics hp rd vars d = Some (v, hp', rd') ->
  start_in_range body ((x, v) :: vars) statics hp'.
Proof.
  intros Hrange Hd.
  destruct
    (let_run_in_range x kind d body vars statics hp hp' rd rd' v Hrange Hd)
    as (Hvars & Hstatics & _ & Hv & Hheap').
  destruct Hrange as (He & _). simpl in He.
  apply andb_true_iff in He. destruct He as [_ Hbody].
  split; [ exact Hbody | ].
  split; [ | split; [ exact Hstatics | exact Hheap' ] ].
  intros y w [[= <- <-] | Hin]; [ exact Hv | exact (Hvars y w Hin) ].
Qed.

(* The body of a [Let_cont] starts in range where the [Let_cont]
   does, ... *)
Lemma let_cont_body_in_range (k : continuation) (params : list variable)
    (metadata : handler_metadata) (handler body : expr) (vars : env)
    (statics : static_env) (hp : heap) :
  start_in_range
    (Let_cont_non_recursive k (Handler params metadata handler) body) vars
    statics hp ->
  start_in_range body vars statics hp.
Proof.
  intros (He & Hrest). simpl in He. apply andb_true_iff in He.
  destruct He as [_ Hbody]. exact (conj Hbody Hrest).
Qed.

(* ... and its handler starts in range on the values of an exit of the
   body. *)
Lemma let_cont_handler_in_range (k : continuation) (params : list variable)
    (metadata : handler_metadata) (handler body : expr) (vars : env)
    (statics : static_env) (hp : heap) (rd : read_record) (w : exit_world)
    (hv : env) :
  start_in_range
    (Let_cont_non_recursive k (Handler params metadata handler) body) vars
    statics hp ->
  exits_world (alone body vars statics hp rd) w ->
  bind_params params (exit_values w) vars = Some hv ->
  start_in_range handler hv (exit_statics w) (exit_heap w).
Proof.
  intros Hrange Hw Hbind.
  pose proof
    (let_cont_body_in_range k params metadata handler body vars statics hp
       Hrange)
    as Hbody.
  destruct
    (exits_in_range _ w
       (proj1 (start_in_range_alone body vars statics hp rd) Hbody) Hw)
    as (Hvalues & Hstatics & Hheap).
  destruct Hrange as (He & Hvars & _). simpl in He.
  apply andb_true_iff in He. destruct He as [Hhandler _].
  split; [ exact Hhandler | ].
  split; [ | split; [ exact Hstatics | exact Hheap ] ].
  exact (bind_params_in_range params (exit_values w) vars hv Hvalues Hvars
           Hbind).
Qed.

(* The arm that a [Switch] finds starts in range where the [Switch]
   does. *)
Lemma switch_arm_in_range (scrutinee : simple) (arms : list (Z * apply_cont))
    (vars : env) (statics : static_env) (hp : heap) (d : Z)
    (ac : apply_cont) :
  start_in_range (Switch scrutinee arms) vars statics hp ->
  find_arm d arms = Some ac ->
  start_in_range (Apply_cont ac) vars statics hp.
Proof.
  intros (He & Hrest) Hfind. simpl in He. apply andb_true_iff in He.
  destruct He as [_ Harms].
  pose proof
    (proj1 (forallb_forall _ _) Harms (d, ac) (find_arm_in d arms ac Hfind))
    as Harm.
  apply andb_true_iff in Harm. destruct Harm as [_ Hac].
  exact (conj Hac Hrest).
Qed.

(* What a mask keeps of a list that has a property has it. *)
Lemma forallb_keep {A : Type} (f : A -> bool) (mask : list bool) :
  ∀ l : list A, forallb f l = true -> forallb f (keep mask l) = true.
Proof.
  induction mask as [ | b mask IH]; intros [ | a l] H;
    [ reflexivity | reflexivity | destruct b; reflexivity | ].
  simpl in H. apply andb_true_iff in H. destruct H as [Ha Hl].
  destruct b; simpl; [ rewrite Ha; exact (IH l Hl) | exact (IH l Hl) ].
Qed.

(* An [Apply_cont] with the arguments that a mask keeps starts in
   range where the [Apply_cont] does. *)
Lemma apply_cont_kept_in_range (ac : apply_cont) (mask : option (list bool))
    (vars : env) (statics : static_env) (hp : heap) :
  start_in_range (Apply_cont ac) vars statics hp ->
  start_in_range
    (Apply_cont
       (Apply_cont_expr (ac_continuation ac) (keep_all_or mask (ac_args ac))
          (ac_trap_action ac)))
    vars statics hp.
Proof.
  intros (He & Hrest). split; [ | exact Hrest ].
  change (forallb simple_in_range (ac_args ac) = true) in He.
  change (forallb simple_in_range (keep_all_or mask (ac_args ac)) = true).
  destruct mask as [mask | ];
    [ exact (forallb_keep simple_in_range mask _ He) | exact He ].
Qed.

Theorem block_tag_in_range : block_tag_in_range_statement.
Proof.
  intros vars statics n w tag fields Hvars Hstatics Hw Hblock.
  assert (Hrange : value_in_range w = true).
  { destruct n as [x | sym].
    - rewrite value_of_name_var in Hw.
      exact (Hvars x w (lookup_in _ _ _ Hw)).
    - injection Hw as <-. reflexivity. }
  destruct (block_of_in_range statics w tag fields) as [Htag _];
    [ | exact Hrange | exact Hblock | ].
  - intros sym allocated _.
    exact (lookup_symbol_in_range statics Hstatics sym allocated).
  - unfold tag_in_range in Htag. apply andb_true_iff in Htag.
    destruct Htag as [Hlow Hhigh]. apply Z.leb_le in Hlow.
    apply Z.ltb_lt in Hhigh. unfold is_tag. lia.
Qed.

(* ======================================================================== *)
(* Where a run starts                                                       *)
(* ======================================================================== *)

Theorem starts_always : starts_always_statement.
Proof.
  intros tenv statics vars. split.
  - intros (valuation & Hbound & Hsat & Hagrees & _).
    split; [ exact Hbound | ]. exists valuation. split; assumption.
  - intros (Hbound & valuation & Hsat & Hagrees). exists valuation.
    split; [ exact Hbound | ]. split; [ exact Hsat | ].
    split; [ exact Hagrees | exact I ].
Qed.

(* A start is a state that satisfies the environment strictly. *)
Theorem starts_satisfies : starts_satisfies_statement.
Proof.
  intros good tenv statics vars valuation (Hbound & Hsat & Hagrees & _).
  split; [ exact Hbound | ].
  exists valuation. split; assumption.
Qed.

Theorem exits_shown_included : exits_shown_included_statement.
Proof.
  intros good tenv e k metadata uses uses' Hincluded Hshown vars statics hp rd
    w valuation Hstart Hstatics Hrange Hw Hk Hkinds Hsubkinds.
  destruct
    (Hshown vars statics hp rd w valuation Hstart Hstatics Hrange Hw Hk
       Hkinds Hsubkinds)
    as (use & vars_use & valuation' & Hin & Huse & Hargs).
  exists use, vars_use, valuation'.
  split; [ exact (Hincluded use Hin) | split; assumption ].
Qed.

(* ======================================================================== *)
(* The two parts of [rebuilt_under] at one start                            *)
(* ======================================================================== *)

Definition rebuilt_here (after : answers) (e e' : expr) (vars : env)
    (statics : static_env) (hp : heap) (rd : read_record) : Prop :=
  (∀ w : exit_world,
    exits_world (alone e vars statics hp rd) w ->
    (∃ o : ending, after vars w o) ->
    ~ after vars w Fails ->
    ∃ o : ending, ends (alone e' vars statics hp rd) o)
  ∧ (∀ o : ending,
      ends (alone e' vars statics hp rd) o ->
      behaves (alone e vars statics hp rd) Goes_wrong
      ∨ ∃ w : exit_world,
          exits_world (alone e vars statics hp rd) w ∧ after vars w o).

(* Where the answers give an exit of the term one answer, an exit with
   a world, the rebuilt term exits with that world. *)
Lemma rebuilt_here_exits (after : answers) (e e' : expr) (vars : env)
    (statics : static_env) (hp : heap) (rd : read_record)
    (w w' : exit_world) :
  rebuilt_here after e e' vars statics hp rd ->
  exits_world (alone e vars statics hp rd) w ->
  after vars w (Leaves w') ->
  (∀ o : ending, after vars w o -> o = Leaves w') ->
  exits_world (alone e' vars statics hp rd) w'.
Proof.
  intros [Hprogress Hends] Hw Hafter Hunique.
  destruct (Hprogress w Hw) as [o Ho].
  { exists (Leaves w'). exact Hafter. }
  { intros Hfails. pose proof (Hunique Fails Hfails) as Heq.
    discriminate Heq. }
  destruct (Hends o Ho) as [Hwrong | (w2 & Hw2 & Hafter2)].
  - exfalso.
    pose proof (ends_unique _ (Leaves w) Fails Hw Hwrong) as Heq.
    discriminate Heq.
  - rewrite (exits_world_unique _ _ _ Hw2 Hw) in Hafter2.
    rewrite (Hunique o Hafter2) in Ho. exact Ho.
Qed.

(* They hold where the rebuilt term exits with every world that the
   answers give an exit of the term, and ends only as they say. *)
Lemma rebuilt_here_strong (after : answers) (e e' : expr) (vars : env)
    (statics : static_env) (hp : heap) (rd : read_record) :
  (∀ w w' : exit_world,
    exits_world (alone e vars statics hp rd) w ->
    after vars w (Leaves w') ->
    exits_world (alone e' vars statics hp rd) w') ->
  (∀ o : ending,
    ends (alone e' vars statics hp rd) o ->
    behaves (alone e vars statics hp rd) Goes_wrong
    ∨ ∃ w : exit_world,
        exits_world (alone e vars statics hp rd) w ∧ after vars w o) ->
  rebuilt_here after e e' vars statics hp rd.
Proof.
  intros Hexits Hends. split; [ | exact Hends ].
  intros w Hw [o Ho] Hnot. destruct o as [w' | ]; [ | contradiction (Hnot Ho) ].
  exists (Leaves w'). exact (Hexits w w' Hw Ho).
Qed.

(* Where the term goes wrong, they hold of any term. *)
Lemma wrong_rebuilt_here (after : answers) (e e' : expr) (vars : env)
    (statics : static_env) (hp : heap) (rd : read_record) :
  behaves (alone e vars statics hp rd) Goes_wrong ->
  rebuilt_here after e e' vars statics hp rd.
Proof.
  intros Hwrong. split.
  - intros w Hw _ _. exfalso.
    pose proof (ends_unique _ (Leaves w) Fails Hw Hwrong) as Heq.
    discriminate Heq.
  - intros o _. left. exact Hwrong.
Qed.

(* They hold of a source that ends as another does there, ... *)
Lemma rebuilt_here_source (after : answers) (e0 e e' : expr) (vars : env)
    (statics : static_env) (hp : heap) (rd : read_record) :
  (∀ o : ending,
    ends (alone e0 vars statics hp rd) o
    <-> ends (alone e vars statics hp rd) o) ->
  rebuilt_here after e e' vars statics hp rd ->
  rebuilt_here after e0 e' vars statics hp rd.
Proof.
  intros Hsame [Hprogress Hends]. split.
  - intros w Hw Hsome Hnot. apply (Hsame (Leaves w)) in Hw.
    exact (Hprogress w Hw Hsome Hnot).
  - intros o Ho. destruct (Hends o Ho) as [Hwrong | (w & Hw & Hafter)].
    + left. exact (proj2 (Hsame Fails) Hwrong).
    + right. exists w.
      split; [ exact (proj2 (Hsame (Leaves w)) Hw) | exact Hafter ].
Qed.

(* ... and of a rebuilt term that ends as another does there. *)
Lemma rebuilt_here_target (after : answers) (e e0' e' : expr) (vars : env)
    (statics : static_env) (hp : heap) (rd : read_record) :
  (∀ o : ending,
    ends (alone e0' vars statics hp rd) o
    <-> ends (alone e' vars statics hp rd) o) ->
  rebuilt_here after e e' vars statics hp rd ->
  rebuilt_here after e e0' vars statics hp rd.
Proof.
  intros Hsame [Hprogress Hends]. split.
  - intros w Hw Hsome Hnot.
    destruct (Hprogress w Hw Hsome Hnot) as [o Ho]. exists o.
    apply (Hsame o). exact Ho.
  - intros o Ho. apply (Hsame o) in Ho. exact (Hends o Ho).
Qed.

(* The judgement is the same of answers that say the same. *)
Lemma rebuilt_answers_iff (good : Typing_env.t -> static_env -> env -> Prop)
    (tenv : Typing_env.t) (after after' : answers) (e e' : expr) :
  (∀ (vars : env) (w : exit_world) (o : ending),
    after vars w o <-> after' vars w o) ->
  rebuilt_under good tenv after e e' ->
  rebuilt_under good tenv after' e e'.
Proof.
  intros Hiff Hrebuilt vars statics hp rd valuation Hstart Hstatics Hrange.
  destruct (Hrebuilt vars statics hp rd valuation Hstart Hstatics Hrange)
    as [Hprogress Hends].
  split.
  - intros w Hw [o Ho] Hnot. apply (Hprogress w Hw).
    + exists o. apply (Hiff vars w o). exact Ho.
    + intros Hfails. apply Hnot. apply (Hiff vars w Fails). exact Hfails.
  - intros o Ho.
    destruct (Hends o Ho) as [Hwrong | (w & Hw & Hafter)];
      [ left; exact Hwrong | right ].
    exists w. split; [ exact Hw | apply (Hiff vars w o); exact Hafter ].
Qed.

(* ======================================================================== *)
(* At [answers_same]: a refinement                                          *)
(* ======================================================================== *)

Theorem expr_refines_from_always : expr_refines_from_always_statement.
Proof.
  intros tenv source target. split.
  - intros Hrefines vars conts statics hp rd Hsat Hstatics Hrange.
    destruct (proj2 (starts_always tenv statics vars) Hsat)
      as [valuation Hstart].
    exact (Hrefines vars conts statics hp rd valuation Hstart Hstatics
             Hrange).
  - intros Hrefines vars conts statics hp rd valuation Hstart Hstatics
      Hrange.
    apply Hrefines; [ | exact Hstatics | exact Hrange ].
    exact (starts_satisfies _ _ _ _ _ Hstart).
Qed.

Theorem rebuilt_same_refines : rebuilt_same_refines_statement.
Proof.
  intros good tenv e e' Hcode Hcode' Hrebuilt vars conts statics hp rd
    valuation Hstart Hstatics Hrange.
  pose proof (Hrebuilt vars statics hp rd valuation Hstart Hstatics Hrange)
    as Hhere.
  (* Where [e] alone exits, [e'] alone exits with the same world. *)
  assert (Hexits :
    ∀ w : exit_world,
      exits_world (alone e vars statics hp rd) w ->
      exits_world (alone e' vars statics hp rd) w).
  { intros w Hw.
    apply (rebuilt_here_exits answers_same e e' vars statics hp rd w w Hhere
             Hw eq_refl).
    intros o Ho. exact Ho. }
  destruct Hhere as [_ Hends].
  (* Where [e] alone exits, the two runs from [conts] end alike. *)
  assert (Hboth :
    ∀ w : exit_world,
      exits_world (alone e vars statics hp rd) w ->
      ∀ o : ending,
        ends (State e vars conts statics hp rd) o
        <-> ends (State e' vars conts statics hp rd) o).
  { intros w Hw o. pose proof (Hexits w Hw) as Hw'.
    rewrite (under_ends conts e vars statics hp rd w o Hcode Hstatics Hw),
      (under_ends conts e' vars statics hp rd w o Hcode' Hstatics Hw').
    reflexivity. }
  (* Where the run of [e'] ends, that of [e] ends so or goes wrong. *)
  assert (Hback :
    ∀ o : ending,
      ends (State e' vars conts statics hp rd) o ->
      ends (State e vars conts statics hp rd) o
      ∨ behaves (State e vars conts statics hp rd) Goes_wrong).
  { intros o Ho.
    destruct (under_ended conts e' vars statics hp rd o Hcode' Hstatics Ho)
      as [Hwrong' | [w' Hw']].
    - destruct (Hends Fails Hwrong') as [Hwrong | (w & _ & Hafter)];
        [ | discriminate Hafter ].
      right.
      exact (under_wrong_alone conts e vars statics hp rd Hcode Hstatics
               Hwrong).
    - destruct (Hends (Leaves w') Hw') as [Hwrong | (w & Hw & _)].
      + right.
        exact (under_wrong_alone conts e vars statics hp rd Hcode Hstatics
                 Hwrong).
      + left. apply (Hboth w Hw). exact Ho. }
  split.
  - intros k vs hp1 Hb. apply exits_world_behaves in Hb.
    destruct Hb as (st & rd1 & Hw).
    destruct
      (under_ended conts e vars statics hp rd (Leaves _) Hcode Hstatics Hw)
      as [Hwrong | [w0 Hw0]].
    + exfalso.
      pose proof
        (under_wrong_alone conts e vars statics hp rd Hcode Hstatics Hwrong)
        as HU.
      pose proof (ends_unique _ (Leaves _) Fails Hw HU) as Heq.
      discriminate Heq.
    + apply (Hboth w0 Hw0 (Leaves _)) in Hw.
      exact (exits_world_exits _ _ Hw).
  - intros b Hnot Hb.
    destruct b as [k vs hp1 | | ]; [ | | contradiction Hnot; reflexivity ].
    + apply exits_world_behaves in Hb. destruct Hb as (st & rd1 & Hw).
      destruct (Hback (Leaves _) Hw) as [Ho | Hwrong];
        [ left; exact (exits_world_exits _ _ Ho) | right; exact Hwrong ].
    + destruct (Hback Fails Hb) as [Ho | Hwrong];
        [ left; exact Ho | right; exact Hwrong ].
Qed.

Theorem refines_from_unit : refines_from_unit_statement.
Proof.
  intros good imports source target valuation Hstart Hnumbers Hrefines.
  apply (Hrefines [] [] _ _ _ valuation Hstart).
  - unfold static_code_closed. simpl. constructor.
  - exact (unit_start_in_range imports source Hnumbers).
Qed.

Theorem refines_from_always_unit : refines_from_always_unit_statement.
Proof.
  intros imports source target Hnumbers Hrefines.
  destruct
    (proj2 (starts_always Typing_env.create (imports_statics imports) [])
       (create_satisfied _ _))
    as [valuation Hstart].
  exact (refines_from_unit good_always imports source target valuation Hstart
           Hnumbers Hrefines).
Qed.

(* ======================================================================== *)
(* An [Apply_cont]                                                          *)
(* ======================================================================== *)

(* An [Apply_cont] run alone leaves at once, or goes wrong. *)
Lemma apply_cont_alone (ac : apply_cont) (vars : env) (statics : static_env)
    (hp : heap) (rd : read_record) (o : ending) :
  ends (alone (Apply_cont ac) vars statics hp rd) o
  <-> match eval_simples vars (ac_args ac) with
      | Some vs => o = Leaves (Exit_world (ac_continuation ac) vs statics hp rd)
      | None => o = Fails
      end.
Proof.
  rewrite ends_step. unfold alone. rewrite step_apply_cont.
  destruct (eval_simples vars (ac_args ac)) as [vs | ]; reflexivity.
Qed.

Theorem apply_cont_exits_shown : apply_cont_exits_shown_statement.
Proof.
  intros good tenv ac metadata vars statics hp rd w valuation Hstart Hstatics
    Hrange Hw Hk _ _.
  apply (proj1 (apply_cont_alone ac vars statics hp rd (Leaves w))) in Hw.
  destruct (eval_simples vars (ac_args ac)) as [vs | ] eqn:Hargs;
    [ | discriminate Hw ].
  injection Hw as ->. exists (tenv, ac_args ac), vars, valuation.
  split; [ left; reflexivity | ]. split; [ exact Hstart | ].
  split; [ exact Hargs | exact (proj1 (proj2 Hrange)) ].
Qed.

Theorem apply_cont_exits_shown_other : apply_cont_exits_shown_other_statement.
Proof.
  intros good tenv ac k metadata Hne vars statics hp rd w valuation Hstart
    Hstatics _ Hw Hk _ _.
  apply (proj1 (apply_cont_alone ac vars statics hp rd (Leaves w))) in Hw.
  destruct (eval_simples vars (ac_args ac)) as [vs | ];
    [ | discriminate Hw ].
  injection Hw as ->. simpl in Hk. congruence.
Qed.

Theorem apply_cont_exits_admit : apply_cont_exits_admit_statement.
Proof.
  intros good tenv ac params metadata target Hadmits vars statics hp rd w hv
    valuation Hstart Hstatics _ Hw Hk Hkinds _ Hbind.
  apply (proj1 (apply_cont_alone ac vars statics hp rd (Leaves w))) in Hw.
  destruct (eval_simples vars (ac_args ac)) as [vs | ] eqn:Hargs;
    [ | discriminate Hw ].
  injection Hw as ->. simpl in Hkinds, Hbind |- *.
  apply (proj2 (starts_always target statics hv)).
  exact (Hadmits statics vars vs hv (starts_satisfies _ _ _ _ _ Hstart) Hargs
           Hkinds Hbind).
Qed.

Theorem apply_cont_rebuilt : apply_cont_rebuilt_statement.
Proof.
  intros good tenv after ac e' Hdoes vars statics hp rd valuation Hstart
    Hstatics _.
  pose proof (apply_cont_alone ac vars statics hp rd) as Halone.
  destruct (eval_simples vars (ac_args ac)) as [vs | ] eqn:Hargs;
    [ | apply wrong_rebuilt_here; exact (proj2 (Halone Fails) eq_refl) ].
  destruct (Hdoes vars statics hp rd valuation vs Hstart Hstatics Hargs)
    as [Hexits Hends].
  assert (Hw :
    exits_world (alone (Apply_cont ac) vars statics hp rd)
      (Exit_world (ac_continuation ac) vs statics hp rd))
    by exact (proj2 (Halone (Leaves _)) eq_refl).
  apply rebuilt_here_strong.
  - intros w w' Hw0 Hafter.
    rewrite (exits_world_unique _ _ _ Hw0 Hw) in Hafter.
    exact (Hexits w' Hafter).
  - intros o Ho. right. eexists. split; [ exact Hw | exact (Hends o Ho) ].
Qed.

Theorem apply_cont_rebuilt_same : apply_cont_rebuilt_same_statement.
Proof.
  intros good tenv after ac Hsame. apply apply_cont_rebuilt.
  intros vars statics hp rd valuation vs Hstart Hstatics Hargs.
  pose proof (apply_cont_alone ac vars statics hp rd) as Halone.
  rewrite Hargs in Halone.
  set (w := Exit_world (ac_continuation ac) vs statics hp rd) in *.
  assert (Hk : exit_cont w = ac_continuation ac) by reflexivity.
  split.
  - intros w' Hafter. apply (Hsame vars w (Leaves w') Hk) in Hafter.
    exact (proj2 (Halone (Leaves w')) Hafter).
  - intros o Ho. apply (Hsame vars w o Hk).
    exact (proj1 (Halone o) Ho).
Qed.

(* ======================================================================== *)
(* A non-recursive [Let_cont]                                               *)
(* ======================================================================== *)

Lemma handler_start_some (params : list variable)
    (metadata : handler_metadata) (vars : env) (w : exit_world)
    (handler_vars : env) :
  handler_start params metadata vars w = Some handler_vars ->
  map kind_of_value (exit_values w) = hm_params_kinds metadata
  ∧ values_of_subkinds (exit_statics w) (exit_values w)
      (hm_params_subkinds metadata)
    = true
  ∧ bind_params params (exit_values w) vars = Some handler_vars.
Proof.
  unfold handler_start.
  destruct
    (kinds_eqb (map kind_of_value (exit_values w)) (hm_params_kinds metadata))
    eqn:Hkinds; [ | discriminate ].
  destruct
    (values_of_subkinds (exit_statics w) (exit_values w)
       (hm_params_subkinds metadata))
    eqn:Hsubkinds; [ | discriminate ].
  simpl. intros Hbind.
  split; [ exact (proj1 (kinds_eqb_eq _ _) Hkinds) | ].
  split; [ reflexivity | exact Hbind ].
Qed.

(* How the closure of a handler, defined under no continuation, ends
   where it is applied to the world of an exit. *)
Lemma closure_ends (params : list variable) (metadata : handler_metadata)
    (handler : expr) (vars : env) (w : exit_world) (o : ending) :
  result_ends (exit_statics w)
    (apply_cont_value (Closure (Handler params metadata handler) vars [] [])
       (exit_values w) (exit_statics w) (exit_heap w) (exit_reads w))
    o
  <-> match handler_start params metadata vars w with
      | Some handler_vars =>
        ends
          (alone handler handler_vars (exit_statics w) (exit_heap w)
             (exit_reads w))
          o
      | None => o = Fails
      end.
Proof.
  unfold handler_start. simpl.
  destruct
    (kinds_eqb (map kind_of_value (exit_values w)) (hm_params_kinds metadata));
    [ | reflexivity ].
  destruct
    (values_of_subkinds (exit_statics w) (exit_values w)
       (hm_params_subkinds metadata));
    [ | reflexivity ].
  simpl.
  destruct (bind_params params (exit_values w) vars); reflexivity.
Qed.

(* A [Let_cont] run alone: it goes wrong where its body does; it ends
   only where its body has ended; and where its body exits, it ends as
   the handler does from there if the exit is by its continuation, and
   leaves as the body does otherwise. *)
Lemma let_cont_alone (k : continuation) (params : list variable)
    (metadata : handler_metadata) (handler body : expr) (vars : env)
    (statics : static_env) (hp : heap) (rd : read_record) :
  code_closed body = true ->
  static_code_closed statics ->
  let whole :=
    alone (Let_cont_non_recursive k (Handler params metadata handler) body)
      vars statics hp rd
  in
  let body_alone := alone body vars statics hp rd in
  (behaves body_alone Goes_wrong -> behaves whole Goes_wrong)
  ∧ (∀ o : ending,
      ends whole o ->
      behaves body_alone Goes_wrong
      ∨ ∃ w : exit_world, exits_world body_alone w)
  ∧ (∀ w : exit_world,
      exits_world body_alone w ->
      exit_cont w = k ->
      ∀ o : ending,
        ends whole o
        <-> match handler_start params metadata vars w with
            | Some handler_vars =>
              ends
                (alone handler handler_vars (exit_statics w) (exit_heap w)
                   (exit_reads w))
                o
            | None => o = Fails
            end)
  ∧ (∀ w : exit_world,
      exits_world body_alone w ->
      exit_cont w <> k ->
      ∀ o : ending, ends whole o <-> o = Leaves w).
Proof.
  intros Hcode Hstatics whole body_alone.
  set (base := [(k, Closure (Handler params metadata handler) vars [] [])]).
  assert (Hstep :
    ∀ o : ending,
      ends whole o <-> ends (State body vars base statics hp rd) o).
  { intros o. apply (ends_run 1). reflexivity. }
  split; [ | split; [ | split ] ].
  - intros Hwrong. apply (Hstep Fails).
    exact (under_wrong_alone base body vars statics hp rd Hcode Hstatics
             Hwrong).
  - intros o Ho. apply (Hstep o) in Ho.
    exact (under_ended base body vars statics hp rd o Hcode Hstatics Ho).
  - intros w Hw Hk o.
    rewrite (Hstep o),
      (under_ends base body vars statics hp rd w o Hcode Hstatics Hw), Hk.
    unfold base. rewrite resolve_head. apply closure_ends.
  - intros w Hw Hne o.
    rewrite (Hstep o),
      (under_ends base body vars statics hp rd w o Hcode Hstatics Hw).
    unfold base. rewrite (resolve_other _ _ _ _ Hne).
    unfold resolve. simpl. rewrite world_eta. reflexivity.
Qed.

Theorem answers_same_avoid : answers_same_avoid_statement.
Proof. intros k vars w w' Hne [= <-] Hk. contradiction (Hne Hk). Qed.

Theorem answers_same_stable : answers_same_stable_statement.
Proof. intros params vars handler_vars vs _ w o. reflexivity. Qed.

Theorem answers_same_at_avoid : answers_same_at_avoid_statement.
Proof.
  intros k k0 after Havoid vars w w' Hne Hafter Hk o.
  unfold answers_same_at in Hafter |- *.
  destruct (Pos.eqb (exit_cont w) k0).
  - injection Hafter as <-. contradiction (Hne Hk).
  - exact (Havoid vars w w' Hne Hafter Hk o).
Qed.

Theorem answers_same_at_stable : answers_same_at_stable_statement.
Proof.
  intros params k after Hstable vars handler_vars vs Hbind w o.
  unfold answers_same_at.
  destruct (Pos.eqb (exit_cont w) k);
    [ reflexivity | exact (Hstable vars handler_vars vs Hbind w o) ].
Qed.

Theorem let_cont_exits_shown : let_cont_exits_shown_statement.
Proof.
  intros good tenv target k k0 params metadata metadata0 handler body
    uses_body uses_handler Hcode Hadmit Hbody Hhandler vars statics hp rd w0
    valuation Hstart Hstatics Hrange HP Hk0 Hkinds0 Hsubkinds0.
  pose proof
    (let_cont_body_in_range k params metadata handler body vars statics hp
       Hrange)
    as Hrange_body.
  destruct
    (let_cont_alone k params metadata handler body vars statics hp rd Hcode
       Hstatics)
    as (Pwrong & Pended & Pk & Pother).
  destruct (Pended (Leaves w0) HP) as [Hwrong | [w Hw]].
  { exfalso.
    pose proof (ends_unique _ (Leaves w0) Fails HP (Pwrong Hwrong)) as Heq.
    discriminate Heq. }
  destruct (Pos.eq_dec (exit_cont w) k) as [Hk | Hnek].
  - (* The body left by [k], and the handler by [k0]. *)
    apply (Pk w Hw Hk (Leaves w0)) in HP.
    destruct (handler_start params metadata vars w) as [hv | ] eqn:Hstart_h;
      [ | discriminate HP ].
    destruct (handler_start_some params metadata vars w hv Hstart_h)
      as (Hkinds & Hsubkinds & Hbind).
    destruct
      (Hadmit vars statics hp rd w hv valuation Hstart Hstatics Hrange_body
         Hw Hk Hkinds Hsubkinds Hbind)
      as [valuation' Hstart'].
    destruct
      (Hhandler hv (exit_statics w) (exit_heap w) (exit_reads w) w0 valuation'
         Hstart'
         (exits_statics_closed body vars statics hp rd w Hcode Hstatics Hw)
         (let_cont_handler_in_range k params metadata handler body vars
            statics hp rd w hv Hrange Hw Hbind)
         HP Hk0 Hkinds0 Hsubkinds0)
      as (use & vars_use & valuation'' & Hin & Huse & Hargs).
    exists use, vars_use, valuation''.
    split; [ apply in_or_app; right; exact Hin | split; assumption ].
  - (* The body left by [k0]. *)
    apply (Pother w Hw Hnek (Leaves w0)) in HP. injection HP as ->.
    destruct
      (Hbody vars statics hp rd w valuation Hstart Hstatics Hrange_body Hw
         Hk0 Hkinds0 Hsubkinds0)
      as (use & vars_use & valuation' & Hin & Huse & Hargs).
    exists use, vars_use, valuation'.
    split; [ apply in_or_app; left; exact Hin | split; assumption ].
Qed.

(* ======================================================================== *)
(* A term that goes wrong                                                   *)
(* ======================================================================== *)

Theorem wrong_rebuilt : wrong_rebuilt_statement.
Proof.
  intros good tenv after e e' Hwrong vars statics hp rd valuation Hstart
    Hstatics Hrange.
  apply wrong_rebuilt_here.
  exact (Hwrong vars statics hp rd valuation Hstart Hstatics Hrange).
Qed.

Theorem wrong_exits_shown : wrong_exits_shown_statement.
Proof.
  intros good tenv e k metadata Hwrong vars statics hp rd w valuation Hstart
    Hstatics Hrange Hw _ _ _.
  exfalso.
  pose proof
    (ends_unique _ (Leaves w) Fails Hw
       (Hwrong vars statics hp rd valuation Hstart Hstatics Hrange))
    as Heq.
  discriminate Heq.
Qed.

(* [Invalid] run alone goes wrong. *)
Lemma invalid_alone (vars : env) (statics : static_env) (hp : heap)
    (rd : read_record) (o : ending) :
  ends (alone Invalid vars statics hp rd) o <-> o = Fails.
Proof. rewrite ends_step. reflexivity. Qed.

Theorem invalid_wrong : invalid_wrong_statement.
Proof.
  intros good tenv vars statics hp rd valuation _ _ _.
  exact (proj2 (invalid_alone vars statics hp rd Fails) eq_refl).
Qed.

(* ======================================================================== *)
(* A term run from variables that agree on its free variables               *)
(* ======================================================================== *)

(* The relation of FlambdaUnusedParamsProofs.v between two states: the
   second run leaves the world that the first leaves. (That file reads
   off the exits without their static environments; the two states of
   the relation have the same.) *)
Lemma drops_exits (n : nat) :
  ∀ (s s' last : state) (w : exit_world),
    state_drops s s' ->
    run n s = Step last ->
    step last
    = Exit (exit_cont w) (exit_values w) (exit_heap w) (exit_reads w) ->
    state_statics last = exit_statics w ->
    exits_world s' w.
Proof.
  induction n as [ | n IH]; intros s s' last w Hrel Hrun Hstep Hst.
  - simpl in Hrun. injection Hrun as <-.
    assert (Hsame : state_statics s' = state_statics s)
      by (destruct Hrel; reflexivity).
    destruct (drops_step s s' Hrel)
      as [Hsim
         | (known & x & kind & d & body & e' & vars & vars' & conts & conts'
            & statics & hp & rd & Hs & Hs' & Hheap & Hbody & Hunused & Hvars
            & Hconts)].
    + rewrite Hstep in Hsim.
      destruct (step s') as [t' | k' vs' hp' rd' | ] eqn:Hstep';
        simpl in Hsim; try contradiction.
      destruct Hsim as (<- & <- & <- & <-). exists 0, s'.
      split; [ reflexivity | ]. split; [ exact Hstep' | ].
      rewrite Hsame. exact Hst.
    + subst s. rewrite step_let_exec in Hstep.
      destruct (exec_named statics hp rd vars d) as [[[v hp'] rd'] | ];
        [ | discriminate Hstep ].
      destruct (kind_eqb (kind_of_value v) kind); discriminate Hstep.
  - rewrite run_succ in Hrun.
    destruct (step s) as [t | k0 vs0 hp0 rd0 | ] eqn:Hstep_s;
      [ | discriminate Hrun | discriminate Hrun ].
    destruct (drops_step s s' Hrel)
      as [Hsim
         | (known & x & kind & d & body & e' & vars & vars' & conts & conts'
            & statics & hp & rd & Hs & Hs' & Hheap & Hbody & Hunused & Hvars
            & Hconts)].
    + rewrite Hstep_s in Hsim.
      destruct (step s') as [t' | k' vs' hp' rd' | ] eqn:Hstep';
        simpl in Hsim; try contradiction.
      apply (ends_step s' (Leaves w)). rewrite Hstep'.
      exact (IH t t' last w Hsim Hrun Hstep Hst).
    + subst s s'. rewrite step_let_exec in Hstep_s.
      destruct (exec_named statics hp rd vars d) as [[[v hp'] rd'] | ] eqn:Hd;
        [ | discriminate Hstep_s ].
      pose proof (exec_named_keeps_reads statics hp hp' rd rd' vars d v Hd)
        as ->.
      pose proof (exec_named_same_heap statics hp hp' rd rd vars d v Hheap Hd)
        as ->.
      destruct (kind_eqb (kind_of_value v) kind); [ | discriminate Hstep_s ].
      injection Hstep_s as <-.
      refine (IH _ _ last w _ Hrun Hstep Hst).
      apply (State_drops known); [ exact Hbody | | exact Hconts ].
      intros y Hy. simpl.
      destruct (Pos.eqb_spec y x) as [-> | Hne];
        [ contradiction (Hunused Hy) | apply Hvars, Hy ].
Qed.

(* Two states related both ways end alike. *)
Lemma drops_ends (s s' : state) (o : ending) :
  state_drops s s' -> state_drops s' s -> ends s o <-> ends s' o.
Proof.
  intros Hrel Hrel'. destruct o as [w | ]; simpl.
  - split; intros (n & last & Hrun & Hstep & Hst).
    + exact (drops_exits n s s' last w Hrel Hrun Hstep Hst).
    + exact (drops_exits n s' s last w Hrel' Hrun Hstep Hst).
  - destruct (rounds_refines state_drops drops_round s s' Hrel) as [_ H].
    destruct (rounds_refines state_drops drops_round s' s Hrel') as [_ H'].
    assert (Hterm : Goes_wrong <> Diverges) by discriminate.
    split; intros Hwrong.
    + destruct (H' Goes_wrong Hterm Hwrong) as [Hw | Hw]; exact Hw.
    + destruct (H Goes_wrong Hterm Hwrong) as [Hw | Hw]; exact Hw.
Qed.

(* A term run alone ends in the same way from two environments that
   agree on its free variables. *)
Lemma agree_ends (e : expr) (vars vars' : env) (statics : static_env)
    (hp : heap) (rd : read_record) (o : ending) :
  (∀ y : variable, var_free_in_expr y e -> lookup y vars = lookup y vars') ->
  ends (alone e vars statics hp rd) o <-> ends (alone e vars' statics hp rd) o.
Proof.
  intros Hagree.
  assert (Hrefl : drops [] e e) by (apply drops_refl; reflexivity).
  apply drops_ends; apply (State_drops []);
    try exact Hrefl; try (intros k; apply Same_drops).
  - exact Hagree.
  - intros y Hy. symmetry. exact (Hagree y Hy).
Qed.

(* ======================================================================== *)
(* A [Let]                                                                  *)
(* ======================================================================== *)

(* A [Let] run alone: its body with the variable bound, where the
   defining expression has a value of the kind. *)
Lemma let_alone (x : variable) (kind : flambda_kind) (d : named)
    (body : expr) (vars : env) (statics : static_env) (hp : heap)
    (rd : read_record) (o : ending) :
  ends (alone (Let x kind d body) vars statics hp rd) o
  <-> match exec_named statics hp rd vars d with
      | Some (v, hp', rd') =>
        if kind_eqb (kind_of_value v) kind
        then ends (alone body ((x, v) :: vars) statics hp' rd') o
        else o = Fails
      | None => o = Fails
      end.
Proof.
  rewrite ends_step. unfold alone. rewrite step_let_exec.
  destruct (exec_named statics hp rd vars d) as [[[v hp'] rd'] | ];
    [ | reflexivity ].
  destruct (kind_eqb (kind_of_value v) kind); reflexivity.
Qed.

Theorem named_as_same : named_as_same_statement.
Proof.
  intros good tenv kind d statics hp hp' rd rd' vars valuation v _ _ Hd _.
  exact Hd.
Qed.

Theorem named_as_canonical : named_as_canonical_statement.
Proof.
  intros good tenv kind s canonical Hcanonical statics hp hp' rd rd' vars
    valuation v Hstart _ Hd _.
  rewrite exec_named_not_prim in Hd |- * by (intros ? ?; discriminate).
  simpl in Hd |- *.
  rewrite
    (canonical_in_terms_sound tenv statics vars s canonical
       (starts_satisfies _ _ _ _ _ Hstart) Hcanonical).
  exact Hd.
Qed.

(* The [Let] is rebuilt to any term that ends, where the defining
   expression has run, as the rebuilt body does with the variable
   bound. *)
Lemma let_rebuilt_as (good good' : Typing_env.t -> static_env -> env -> Prop)
    (tenv tenv' : Typing_env.t) (after : answers) (x : variable)
    (kind : flambda_kind) (d : named) (body body' e' : expr) :
  let_starts good good' tenv x kind d tenv' ->
  answers_stable [x] after ->
  rebuilt_under good' tenv' after body body' ->
  (∀ (statics : static_env) (hp hp' : heap) (rd rd' : read_record)
     (vars valuation : env) (v : value),
    starts good tenv statics vars valuation ->
    named_run_in_range vars statics hp v hp' ->
    exec_named statics hp rd vars d = Some (v, hp', rd') ->
    kind_of_value v = kind ->
    ∀ o : ending,
      ends (alone e' vars statics hp rd) o
      <-> ends (alone body' ((x, v) :: vars) statics hp' rd') o) ->
  rebuilt_under good tenv after (Let x kind d body) e'.
Proof.
  intros Hstarts Hstable Hbody Hsame vars statics hp rd valuation Hstart
    Hstatics Hrange.
  pose proof (let_alone x kind d body vars statics hp rd) as Halone.
  destruct (exec_named statics hp rd vars d) as [[[v hp'] rd'] | ] eqn:Hd.
  2: { apply wrong_rebuilt_here. exact (proj2 (Halone Fails) eq_refl). }
  destruct (kind_eqb (kind_of_value v) kind) eqn:Hkind.
  2: { apply wrong_rebuilt_here. exact (proj2 (Halone Fails) eq_refl). }
  apply (proj1 (kind_eqb_eq _ _)) in Hkind.
  pose proof
    (let_run_in_range x kind d body vars statics hp hp' rd rd' v Hrange Hd)
    as Hrun.
  destruct
    (Hstarts statics hp hp' rd rd' vars valuation v Hstart Hrun Hd Hkind)
    as [valuation' Hstart'].
  destruct
    (Hbody ((x, v) :: vars) statics hp' rd' valuation' Hstart' Hstatics
       (let_body_in_range x kind d body vars statics hp hp' rd rd' v Hrange
          Hd))
    as [Hprogress Hends].
  pose proof
    (Hsame statics hp hp' rd rd' vars valuation v Hstart Hrun Hd Hkind)
    as Hs.
  assert (Hbind : bind_params [x] [v] vars = Some ((x, v) :: vars))
    by reflexivity.
  split.
  - intros w Hw [o Ho] Hnot. apply (Halone (Leaves w)) in Hw.
    destruct (Hprogress w Hw) as [o' Ho'].
    { exists o. apply (Hstable vars _ _ Hbind). exact Ho. }
    { intros Hfails. apply Hnot. apply (Hstable vars _ _ Hbind).
      exact Hfails. }
    exists o'. apply (Hs o'). exact Ho'.
  - intros o Ho. apply (Hs o) in Ho.
    destruct (Hends o Ho) as [Hwrong | (w & Hw & Hafter)].
    + left. apply (Halone Fails). exact Hwrong.
    + right. exists w. split; [ apply (Halone (Leaves w)); exact Hw | ].
      apply (Hstable vars _ _ Hbind). exact Hafter.
Qed.

Theorem let_rebuilt : let_rebuilt_statement.
Proof.
  intros good good' tenv tenv' after x kind d d' body body' Hnamed Hstarts
    Hstable Hbody.
  apply (let_rebuilt_as good good' tenv tenv' after x kind d body body');
    [ exact Hstarts | exact Hstable | exact Hbody | ].
  intros statics hp hp' rd rd' vars valuation v Hstart Hrange Hd Hkind o.
  rewrite (let_alone x kind d' body' vars statics hp rd o),
    (Hnamed statics hp hp' rd rd' vars valuation v Hstart Hrange Hd Hkind),
    (proj2 (kind_eqb_eq _ _) Hkind).
  reflexivity.
Qed.

Theorem let_rebuilt_unused : let_rebuilt_unused_statement.
Proof.
  intros good good' tenv tenv' after x kind d d' body body' Hnamed Hheap
    Hunused Hstarts Hstable Hbody.
  apply (let_rebuilt_as good good' tenv tenv' after x kind d body body');
    [ exact Hstarts | exact Hstable | exact Hbody | ].
  intros statics hp hp' rd rd' vars valuation v Hstart Hrange Hd Hkind o.
  pose proof
    (Hnamed statics hp hp' rd rd' vars valuation v Hstart Hrange Hd Hkind)
    as Hd'.
  pose proof (exec_named_keeps_reads statics hp hp' rd rd' vars d' v Hd')
    as ->.
  pose proof (exec_named_same_heap statics hp hp' rd rd vars d' v Hheap Hd')
    as ->.
  apply agree_ends. intros y Hy. symmetry. apply lookup_other.
  intros ->. exact (Hunused Hy).
Qed.

Theorem let_exits_shown : let_exits_shown_statement.
Proof.
  intros good tenv tenv' x kind d body k metadata uses Hstarts Hbody vars
    statics hp rd w valuation Hstart Hstatics Hrange Hw Hk Hkinds Hsubkinds.
  apply (proj1 (let_alone x kind d body vars statics hp rd (Leaves w))) in Hw.
  destruct (exec_named statics hp rd vars d) as [[[v hp'] rd'] | ] eqn:Hd;
    [ | discriminate Hw ].
  destruct (kind_eqb (kind_of_value v) kind) eqn:Hkind; [ | discriminate Hw ].
  apply (proj1 (kind_eqb_eq _ _)) in Hkind.
  destruct
    (Hstarts statics hp hp' rd rd' vars valuation v Hstart
       (let_run_in_range x kind d body vars statics hp hp' rd rd' v Hrange
          Hd)
       Hd Hkind)
    as [valuation' Hstart'].
  exact (Hbody ((x, v) :: vars) statics hp' rd' w valuation' Hstart' Hstatics
           (let_body_in_range x kind d body vars statics hp hp' rd rd' v
              Hrange Hd)
           Hw Hk Hkinds Hsubkinds).
Qed.

Theorem let_wrong : let_wrong_statement.
Proof.
  intros good tenv x kind d body Hnever vars statics hp rd valuation Hstart _
    Hrange.
  apply (proj2 (let_alone x kind d body vars statics hp rd Fails)).
  destruct (exec_named statics hp rd vars d) as [[[v hp'] rd'] | ] eqn:Hd;
    [ | reflexivity ].
  destruct (kind_eqb (kind_of_value v) kind) eqn:Hkind; [ | reflexivity ].
  exfalso.
  exact (Hnever statics hp hp' rd rd' vars valuation v Hstart
           (let_run_in_range x kind d body vars statics hp hp' rd rd' v
              Hrange Hd)
           Hd (proj1 (kind_eqb_eq _ _) Hkind)).
Qed.

(* ======================================================================== *)
(* The three ways in which the environment follows a [Let]                  *)
(* ======================================================================== *)

Theorem good_always_follows : good_always_follows_statement.
Proof.
  intros good tenv x kind d tenv' statics hp hp' rd rd' vars valuation v _ _
    _ _.
  exact I.
Qed.

Theorem within_follows : within_follows_statement.
Proof.
  intros good good' outer vars_outer tenv x kind d tenv' Hwf Hfresh Hfollows
    statics hp hp' rd rd' vars valuation v Hstart Hrange Hd Hkind.
  destruct Hstart as (Hbound & Hsat & Hagrees0 & Hg & Hsatisfied & Hagrees).
  split.
  { apply (Hfollows statics hp hp' rd rd' vars valuation v);
      [ | exact Hrange | exact Hd | exact Hkind ].
    split; [ exact Hbound | ]. split; [ exact Hsat | ].
    split; [ exact Hagrees0 | exact Hg ]. }
  split.
  - apply (satisfied_but_coincide _ statics valuation ((x, v) :: valuation)
             outer);
      [ | exact Hsatisfied ].
    intros y Hy. symmetry. apply lookup_other. intros ->.
    exact (well_formed_not_mentioned outer x Hwf Hfresh Hy).
  - intros y Hy.
    exact (eq_trans
             (lookup_other y x v valuation
                (not_bound_not_in_scope outer x y Hfresh Hy))
             (Hagrees y Hy)).
Qed.

(* A variable is defined, and the machine binds it to a value of the
   kind: the valuation with the variable bound to that value. *)
Theorem starts_defined : starts_defined_statement.
Proof.
  intros good good' tenv statics vars valuation x kind v Hwf Hfresh Hkind
    (Hbound & Hsatisfied & Hagrees & _) Hgood.
  split; [ | split; [ | split; [ | exact Hgood ] ] ].
  - intros y Hy.
    apply (add_variable_definition_in_scope tenv x kind y Hwf) in Hy.
    destruct Hy as [-> | [Hne Hy]].
    + exists v. apply lookup_head.
    + destruct (Hbound y Hy) as [w Hw]. exists w.
      exact (eq_trans (lookup_other y x v vars Hne) Hw).
  - apply add_variable_definition_satisfied_bind;
      [ exact Hsatisfied | | exact Hkind ].
    exact (well_formed_not_mentioned tenv x Hwf Hfresh).
  - intros y Hy.
    apply (add_variable_definition_in_scope tenv x kind y Hwf) in Hy.
    destruct Hy as [-> | [Hne Hy]].
    + exact (eq_trans (lookup_head x v valuation)
               (eq_sym (lookup_head x v vars))).
    + exact (eq_trans (lookup_other y x v valuation Hne)
               (eq_trans (Hagrees y Hy)
                  (eq_sym (lookup_other y x v vars Hne)))).
Qed.

(* A variable in scope is given a type that the value that the machine
   has for it has: the same valuation. *)
Lemma starts_typed (good good' : Typing_env.t -> static_env -> env -> Prop)
    (tenv : Typing_env.t) (statics : static_env) (vars valuation : env)
    (x : variable) (ty : flambda_type) :
  in_scope_in_terms tenv x ->
  (∀ y : variable, y ∈ free_variables ty -> in_scope_in_terms tenv y) ->
  (∀ v : value, lookup x vars = Some v -> type_satisfied statics vars v ty) ->
  starts good tenv statics vars valuation ->
  good' (Typing_env.replace_equation tenv (Name_var x) ty) statics valuation
  ->
  starts good' (Typing_env.replace_equation tenv (Name_var x) ty) statics
    vars valuation.
Proof.
  intros Hx Hfree Htype (Hbound & Hsatisfied & Hagrees & _) Hgood.
  split; [ | split; [ | split; [ | exact Hgood ] ] ].
  - intros y Hy. apply Hbound. apply (replace_equation_in_scope tenv x ty y).
    exact Hy.
  - apply replace_equation_satisfied; [ exact Hsatisfied | ].
    intros v Hv. right. rewrite value_of_name_var in Hv.
    rewrite (Hagrees x Hx) in Hv.
    apply (type_satisfied_coincide statics vars valuation v ty);
      [ | exact (Htype v Hv) ].
    intros y Hin. symmetry. exact (Hagrees y (Hfree y Hin)).
  - intros y Hy. apply Hagrees.
    apply (replace_equation_in_scope tenv x ty y). exact Hy.
Qed.

(* Two [Simple]s that have the same value in the machine are made
   equal: the same valuation. *)
Lemma starts_aliased (good good' : Typing_env.t -> static_env -> env -> Prop)
    (tenv : Typing_env.t) (statics : static_env) (vars valuation : env)
    (c1 c2 : simple) (result : Typing_env.add_alias_result) :
  (∀ x : variable, c1 = Var x ∨ c2 = Var x -> in_scope_in_terms tenv x) ->
  Typing_env.add_alias tenv c1 c2 = Some (Ok result) ->
  eval_simple vars c1 = eval_simple vars c2 ->
  starts good tenv statics vars valuation ->
  good' (Typing_env.add_alias_result_t result) statics valuation ->
  starts good' (Typing_env.add_alias_result_t result) statics vars valuation.
Proof.
  intros Hscope Hadd Heval (Hbound & Hsatisfied & Hagrees & _) Hgood.
  split; [ | split; [ | split; [ | exact Hgood ] ] ].
  - intros y Hy. apply Hbound.
    apply (add_alias_in_scope tenv c1 c2 result y Hadd). exact Hy.
  - apply (add_alias_satisfied (fun _ => False) statics valuation tenv c1 c2
             result Hsatisfied Hadd).
    rewrite (agrees_eval_simple tenv valuation vars c1 Hagrees),
      (agrees_eval_simple tenv valuation vars c2 Hagrees);
      [ exact Heval | | ];
      intros x ->; apply Hscope; [ right | left ]; reflexivity.
  - intros y Hy. apply Hagrees.
    apply (add_alias_in_scope tenv c1 c2 result y Hadd). exact Hy.
Qed.

Theorem let_starts_declared : let_starts_declared_statement.
Proof.
  intros good good' tenv x kind d Hwf Hfresh Hgood statics hp hp' rd rd' vars
    valuation v Hstart Hrange Hd Hkind.
  exists ((x, v) :: valuation).
  apply (starts_defined good good' tenv statics vars valuation x kind v Hwf
           Hfresh Hkind Hstart).
  exact (Hgood statics hp hp' rd rd' vars valuation v Hstart Hrange Hd Hkind).
Qed.

Theorem let_starts_typed : let_starts_typed_statement.
Proof.
  intros good good' tenv x kind d ty Hwf Hfresh Hfree Htype Hgood statics hp
    hp' rd rd' vars valuation v Hstart Hrange Hd Hkind.
  pose proof
    (Htype statics hp hp' rd rd' vars valuation v Hstart Hrange Hd Hkind)
    as Hty.
  exists ((x, v) :: valuation).
  apply (starts_typed good_always good' _ statics ((x, v) :: vars)
           ((x, v) :: valuation) x ty).
  - apply (add_variable_definition_in_scope tenv x _ x Hwf). left.
    reflexivity.
  - intros y Hin. apply (add_variable_definition_in_scope tenv x _ y Hwf).
    right. split; [ | exact (Hfree y Hin) ].
    exact (not_bound_not_in_scope tenv x y Hfresh (Hfree y Hin)).
  - intros v' Hlookup.
    pose proof (eq_trans (eq_sym Hlookup) (lookup_head x v vars)) as Heq.
    injection Heq as ->.
    apply (type_satisfied_coincide statics vars ((x, v) :: vars) v ty);
      [ | exact Hty ].
    intros y Hin. symmetry. apply lookup_other.
    exact (not_bound_not_in_scope tenv x y Hfresh (Hfree y Hin)).
  - apply (starts_defined good good_always tenv statics vars valuation x _ v
             Hwf Hfresh);
      [ | exact Hstart | exact I ].
    exact (type_satisfied_kind statics vars v ty Hty).
  - exact (Hgood statics hp hp' rd rd' vars valuation v Hstart Hrange Hd Hkind).
Qed.

Theorem let_starts_simple : let_starts_simple_statement.
Proof.
  intros good good' tenv x declared s kind result Hwf Hfresh Hscope Hkind
    Hadd Hgood statics hp hp' rd rd' vars valuation v Hstart Hrange Hd
    Hdeclared.
  pose proof
    (Hgood statics hp hp' rd rd' vars valuation v Hstart Hrange Hd Hdeclared)
    as Hgood'.
  rewrite exec_named_not_prim in Hd by (intros ? ?; discriminate).
  simpl in Hd.
  destruct (eval_simple vars s) as [v0 | ] eqn:Hv; [ | discriminate Hd ].
  injection Hd as -> _ _.
  assert (Hother : eval_simple ((x, v) :: vars) s = eval_simple vars s).
  { destruct s as [y | sym | c]; [ | reflexivity.. ]. simpl.
    apply lookup_other.
    exact (not_bound_not_in_scope tenv x y Hfresh (Hscope y eq_refl)). }
  exists ((x, v) :: valuation).
  apply (starts_aliased good_always good'
           (Typing_env.add_variable_definition tenv x kind Name_mode.normal)
           statics ((x, v) :: vars) ((x, v) :: valuation) (Var x) s result).
  - intros y [[= <-] | ->];
      apply (add_variable_definition_in_scope tenv x kind _ Hwf);
      [ left; reflexivity | right ].
    split; [ | exact (Hscope y eq_refl) ].
    exact (not_bound_not_in_scope tenv x y Hfresh (Hscope y eq_refl)).
  - exact Hadd.
  - rewrite Hother, Hv. simpl. apply lookup_head.
  - apply (starts_defined good good_always tenv statics vars valuation x kind
             v Hwf Hfresh);
      [ | exact Hstart | exact I ].
    apply (simple_of_kind_value tenv statics vars s kind v);
      [ | exact Hscope | exact Hkind | exact Hv ].
    apply env_satisfies_strictly_env_satisfies.
    exact (starts_satisfies _ _ _ _ _ Hstart).
  - exact Hgood'.
Qed.

(* ======================================================================== *)
(* A [Switch]                                                               *)
(* ======================================================================== *)

Lemma naked_immediate_value (v : value) (i : Z) :
  naked_immediate_of_value v = Some i -> v = Value_const (Naked_immediate i).
Proof.
  destruct v as [c | | | | | | | | ]; try discriminate.
  destruct c; try discriminate. intros [= ->]. reflexivity.
Qed.

(* A [Switch] run alone: the arm that it finds for the value of its
   scrutinee, run alone. *)
Lemma switch_alone (scrutinee : simple) (arms : list (Z * apply_cont))
    (vars : env) (statics : static_env) (hp : heap) (rd : read_record)
    (o : ending) :
  ends (alone (Switch scrutinee arms) vars statics hp rd) o
  <-> match eval_simple vars scrutinee with
      | Some v =>
        match naked_immediate_of_value v with
        | Some i =>
          match find_arm i arms with
          | Some ac => ends (alone (Apply_cont ac) vars statics hp rd) o
          | None => o = Fails
          end
        | None => o = Fails
        end
      | None => o = Fails
      end.
Proof.
  rewrite ends_step. unfold alone. rewrite step_switch.
  destruct (eval_simple vars scrutinee) as [v | ]; [ | reflexivity ].
  destruct (naked_immediate_of_value v) as [i | ]; [ | reflexivity ].
  destruct (find_arm i arms) as [ac | ]; reflexivity.
Qed.

(* Where the scrutinee has the value [d], the [Switch] ends as what it
   is at [d]; as its arm, where it finds one. *)
Lemma switch_arm_expr (scrutinee : simple) (arms : list (Z * apply_cont))
    (vars : env) (statics : static_env) (hp : heap) (rd : read_record)
    (d : Z) (o : ending) :
  eval_simple vars scrutinee = Some (Value_const (Naked_immediate d)) ->
  ends (alone (Switch scrutinee arms) vars statics hp rd) o
  <-> ends (alone (arm_expr d arms) vars statics hp rd) o.
Proof.
  intros Hv. rewrite switch_alone, Hv. simpl. unfold arm_expr.
  destruct (find_arm d arms) as [ac | ]; [ reflexivity | ].
  symmetry. apply invalid_alone.
Qed.

Lemma switch_arm (scrutinee : simple) (arms : list (Z * apply_cont))
    (vars : env) (statics : static_env) (hp : heap) (rd : read_record)
    (d : Z) (ac : apply_cont) (o : ending) :
  eval_simple vars scrutinee = Some (Value_const (Naked_immediate d)) ->
  find_arm d arms = Some ac ->
  ends (alone (Switch scrutinee arms) vars statics hp rd) o
  <-> ends (alone (Apply_cont ac) vars statics hp rd) o.
Proof.
  intros Hv Hfind.
  rewrite (switch_arm_expr scrutinee arms vars statics hp rd d o Hv).
  unfold arm_expr. rewrite Hfind. reflexivity.
Qed.

(* A [Switch] run alone goes wrong, or its scrutinee has a value for
   which it finds an arm. *)
Lemma switch_cases (scrutinee : simple) (arms : list (Z * apply_cont))
    (vars : env) (statics : static_env) (hp : heap) (rd : read_record) :
  behaves (alone (Switch scrutinee arms) vars statics hp rd) Goes_wrong
  ∨ ∃ (d : Z) (ac : apply_cont),
      eval_simple vars scrutinee = Some (Value_const (Naked_immediate d))
      ∧ find_arm d arms = Some ac.
Proof.
  pose proof (switch_alone scrutinee arms vars statics hp rd Fails) as Halone.
  destruct (eval_simple vars scrutinee) as [v | ] eqn:Hv;
    [ | left; exact (proj2 Halone eq_refl) ].
  destruct (naked_immediate_of_value v) as [d | ] eqn:Hd;
    [ | left; exact (proj2 Halone eq_refl) ].
  destruct (find_arm d arms) as [ac | ] eqn:Hfind;
    [ | left; exact (proj2 Halone eq_refl) ].
  right. exists d, ac. rewrite (naked_immediate_value v d Hd). auto.
Qed.

Theorem simple_as_same : simple_as_same_statement.
Proof. intros good tenv s statics vars valuation _. reflexivity. Qed.

Theorem simple_as_canonical : simple_as_canonical_statement.
Proof.
  intros good tenv s canonical Hcanonical statics vars valuation Hstart.
  exact (canonical_in_terms_sound tenv statics vars s canonical
           (starts_satisfies _ _ _ _ _ Hstart) Hcanonical).
Qed.

Theorem arm_starts_as : arm_starts_as_statement.
Proof.
  intros good good' tenv s s' d tenv' Hsame Harm statics vars valuation Hstart
    Hv.
  apply (Harm statics vars valuation Hstart).
  exact (eq_trans (Hsame statics vars valuation Hstart) Hv).
Qed.

Theorem arm_not_taken_as : arm_not_taken_as_statement.
Proof.
  intros good tenv s s' d Hsame Hnot statics vars valuation Hstart Hv.
  apply (Hnot statics vars valuation Hstart).
  exact (eq_trans (Hsame statics vars valuation Hstart) Hv).
Qed.

Theorem switch_exits_shown : switch_exits_shown_statement.
Proof.
  intros good tenv scrutinee arms k metadata uses Harms vars statics hp rd w
    valuation Hstart Hstatics Hrange Hw Hk Hkinds Hsubkinds.
  destruct (switch_cases scrutinee arms vars statics hp rd)
    as [Hwrong | (d & ac & Hv & Hfind)].
  { exfalso.
    pose proof (ends_unique _ (Leaves w) Fails Hw Hwrong) as Heq.
    discriminate Heq. }
  apply
    (proj1 (switch_arm scrutinee arms vars statics hp rd d ac (Leaves w) Hv
              Hfind))
    in Hw.
  destruct (Harms d ac Hfind)
    as [Hnot | (tenv' & uses' & Harm & Hshown & Hincluded)].
  { exfalso. exact (Hnot statics vars valuation Hstart Hv). }
  destruct (Harm statics vars valuation Hstart Hv) as [valuation' Hstart'].
  destruct
    (Hshown vars statics hp rd w valuation' Hstart' Hstatics
       (switch_arm_in_range scrutinee arms vars statics hp d ac Hrange
              Hfind)
       Hw Hk Hkinds Hsubkinds)
    as (use & vars_use & valuation'' & Hin & Huse & Hargs).
  exists use, vars_use, valuation''.
  split; [ exact (Hincluded use Hin) | split; assumption ].
Qed.

Theorem switch_rebuilt : switch_rebuilt_statement.
Proof.
  intros good tenv after scrutinee scrutinee' arms arms' Hscrutinee Harms vars
    statics hp rd valuation Hstart Hstatics Hrange.
  destruct (switch_cases scrutinee arms vars statics hp rd)
    as [Hwrong | (d & ac & Hv & Hfind)];
    [ apply wrong_rebuilt_here; exact Hwrong | ].
  destruct (Harms d ac Hfind) as [Hnot | (good' & tenv' & Harm & Hrebuilt)].
  { exfalso. exact (Hnot statics vars valuation Hstart Hv). }
  destruct (Harm statics vars valuation Hstart Hv) as [valuation' Hstart'].
  pose proof (eq_trans (Hscrutinee statics vars valuation Hstart) Hv) as Hv'.
  apply (rebuilt_here_source after _ (Apply_cont ac)).
  { intros o.
    exact (switch_arm scrutinee arms vars statics hp rd d ac o Hv Hfind). }
  apply (rebuilt_here_target after _ _ (arm_expr d arms')).
  { intros o.
    exact (switch_arm_expr scrutinee' arms' vars statics hp rd d o Hv'). }
  exact (Hrebuilt vars statics hp rd valuation' Hstart' Hstatics
           (switch_arm_in_range scrutinee arms vars statics hp d ac Hrange
              Hfind)).
Qed.

Theorem switch_wrong : switch_wrong_statement.
Proof.
  intros good tenv scrutinee arms Harms vars statics hp rd valuation Hstart _
    _.
  destruct (switch_cases scrutinee arms vars statics hp rd)
    as [Hwrong | (d & ac & Hv & Hfind)];
    [ exact Hwrong | ].
  exfalso. exact (Harms d ac Hfind statics vars valuation Hstart Hv).
Qed.

Theorem switch_rebuilt_one : switch_rebuilt_one_statement.
Proof.
  intros good tenv after scrutinee arms e' Harms vars statics hp rd valuation
    Hstart Hstatics Hrange.
  destruct (switch_cases scrutinee arms vars statics hp rd)
    as [Hwrong | (d & ac & Hv & Hfind)];
    [ apply wrong_rebuilt_here; exact Hwrong | ].
  destruct (Harms d ac Hfind) as [Hnot | (good' & tenv' & Harm & Hrebuilt)].
  { exfalso. exact (Hnot statics vars valuation Hstart Hv). }
  destruct (Harm statics vars valuation Hstart Hv) as [valuation' Hstart'].
  apply (rebuilt_here_source after _ (Apply_cont ac)).
  - intros o.
    exact (switch_arm scrutinee arms vars statics hp rd d ac o Hv Hfind).
  - exact (Hrebuilt vars statics hp rd valuation' Hstart' Hstatics
             (switch_arm_in_range scrutinee arms vars statics hp d ac Hrange
              Hfind)).
Qed.

Theorem switch_known_rebuilt : switch_known_rebuilt_statement.
Proof.
  intros good tenv after scrutinee i arms ac e' Hknown Hfind Hrebuilt vars
    statics hp rd valuation Hstart Hstatics Hrange.
  pose proof (eq_sym (Hknown statics vars valuation Hstart)) as Hv.
  apply (rebuilt_here_source after _ (Apply_cont ac)).
  - intros o.
    exact (switch_arm scrutinee arms vars statics hp rd i ac o Hv Hfind).
  - exact (Hrebuilt vars statics hp rd valuation Hstart Hstatics
             (switch_arm_in_range scrutinee arms vars statics hp i ac Hrange
              Hfind)).
Qed.

Theorem switch_known_exits_shown : switch_known_exits_shown_statement.
Proof.
  intros good tenv scrutinee i arms ac k metadata uses Hknown Hfind Hshown
    vars statics hp rd w valuation Hstart Hstatics Hrange Hw Hk Hkinds
    Hsubkinds.
  pose proof (eq_sym (Hknown statics vars valuation Hstart)) as Hv.
  apply
    (proj1 (switch_arm scrutinee arms vars statics hp rd i ac (Leaves w) Hv
              Hfind))
    in Hw.
  exact (Hshown vars statics hp rd w valuation Hstart Hstatics
           (switch_arm_in_range scrutinee arms vars statics hp i ac Hrange
              Hfind)
           Hw Hk Hkinds Hsubkinds).
Qed.

Theorem arm_not_taken_known : arm_not_taken_known_statement.
Proof.
  intros good tenv scrutinee i d Hknown Hne statics vars valuation Hstart Hv.
  pose proof (eq_trans (Hknown statics vars valuation Hstart) Hv) as Heq.
  injection Heq as Heq. exact (Hne (eq_sym Heq)).
Qed.

Theorem arm_starts_same : arm_starts_same_statement.
Proof.
  intros good tenv scrutinee d statics vars valuation Hstart _.
  exists valuation. exact Hstart.
Qed.

Theorem arm_starts_alias : arm_starts_alias_statement.
Proof.
  intros good good' tenv scrutinee s d result Hsame Hscope Hadd Hgood statics
    vars valuation Hstart Hv.
  exists valuation.
  apply (starts_aliased good good' tenv statics vars valuation s
           (Const (Naked_immediate d)) result);
    [ | exact Hadd | | exact Hstart | ].
  - intros x [Hx | Hx]; [ exact (Hscope x Hx) | discriminate Hx ].
  - exact (eq_trans (Hsame statics vars valuation Hstart) Hv).
  - apply Hgood. exact (proj2 (proj2 (proj2 Hstart))).
Qed.

(* ======================================================================== *)
(* A non-recursive [Let_cont] whose handler loses parameters                *)
(* ======================================================================== *)

Theorem answers_dropping_none : answers_dropping_none_statement.
Proof.
  intros k after vars w o. unfold answers_dropping, world_kept. simpl.
  rewrite world_eta. destruct (Pos.eqb (exit_cont w) k); reflexivity.
Qed.

Theorem answers_dropping_avoid : answers_dropping_avoid_statement.
Proof.
  intros k k0 mask after Havoid vars w w' Hne Hafter Hk o.
  unfold answers_dropping in Hafter |- *.
  destruct (Pos.eqb (exit_cont w) k0).
  - exact (Havoid vars (world_kept mask w) w' Hne Hafter Hk o).
  - exact (Havoid vars w w' Hne Hafter Hk o).
Qed.

Theorem answers_dropping_stable : answers_dropping_stable_statement.
Proof.
  intros params k mask after Hstable vars handler_vars vs Hbind w o.
  unfold answers_dropping.
  destruct (Pos.eqb (exit_cont w) k);
    exact (Hstable vars handler_vars vs Hbind _ o).
Qed.

Theorem apply_cont_dropping_rebuilt : apply_cont_dropping_rebuilt_statement.
Proof.
  intros good tenv after ac mask e' Hrebuilt vars statics hp rd valuation
    Hstart Hstatics Hrange.
  pose proof (apply_cont_alone ac vars statics hp rd) as Halone.
  destruct (eval_simples vars (ac_args ac)) as [vs | ] eqn:Hargs;
    [ | apply wrong_rebuilt_here; exact (proj2 (Halone Fails) eq_refl) ].
  set (w := Exit_world (ac_continuation ac) vs statics hp rd) in *.
  (* The application with the arguments kept leaves with the values
     kept. *)
  pose proof
    (apply_cont_alone
       (Apply_cont_expr (ac_continuation ac) (keep_all_or mask (ac_args ac))
          (ac_trap_action ac))
       vars statics hp rd)
    as Hkept.
  cbn [ac_args ac_continuation] in Hkept.
  rewrite (eval_simples_masked mask (ac_args ac) vars vars vs Hargs)
    in Hkept by reflexivity.
  change (Exit_world (ac_continuation ac) (keep_all_or mask vs) statics hp rd)
    with (world_kept mask w) in Hkept.
  assert (Hw : exits_world (alone (Apply_cont ac) vars statics hp rd) w)
    by exact (proj2 (Halone (Leaves w)) eq_refl).
  assert (Hat :
    ∀ o : ending,
      answers_dropping (ac_continuation ac) mask after vars w o
      <-> after vars (world_kept mask w) o).
  { intros o. unfold answers_dropping. cbn [w exit_cont].
    rewrite Pos.eqb_refl. reflexivity. }
  destruct
    (Hrebuilt vars statics hp rd valuation Hstart Hstatics
       (apply_cont_kept_in_range ac mask vars statics hp Hrange))
    as [Hprogress Hends].
  split.
  - intros w0 Hw0 [o Ho] Hnot.
    rewrite (exits_world_unique _ _ _ Hw0 Hw) in Ho, Hnot.
    apply (Hprogress (world_kept mask w)
             (proj2 (Hkept (Leaves _)) eq_refl)).
    + exists o. exact (proj1 (Hat o) Ho).
    + intros Hfails. apply Hnot. exact (proj2 (Hat Fails) Hfails).
  - intros o Ho. right. exists w. split; [ exact Hw | ].
    apply (Hat o).
    destruct (Hends o Ho) as [Hwrong | (w2 & Hw2 & Hafter)].
    + exfalso.
      pose proof (proj1 (Hkept Fails) Hwrong) as Heq. discriminate Heq.
    + pose proof (proj1 (Hkept (Leaves w2)) Hw2) as Heq.
      injection Heq as ->. exact Hafter.
Qed.

(* Where [after] leaves the exits by [k] as they are. *)
Lemma dropping_same_at (k : continuation) (mask : option (list bool))
    (after : answers) (vars : env) (w : exit_world) (o : ending) :
  answers_dropping k mask (answers_same_at k after) vars w o
  <-> if Pos.eqb (exit_cont w) k
      then o = Leaves (world_kept mask w)
      else after vars w o.
Proof.
  unfold answers_dropping, answers_same_at. cbn [world_kept exit_cont].
  destruct (Pos.eqb (exit_cont w) k); reflexivity.
Qed.

(* Where the handler with all its parameters starts, the handler that
   a fitting mask leaves starts on the values kept, from variables
   that agree with the first on what the rebuilt handler uses. *)
Lemma handler_start_masked (mask : option (list bool))
    (params : list variable) (metadata metadata' : handler_metadata)
    (handler' : expr) (vars : env) (w : exit_world) (hv : env) :
  mask_fits mask params handler' ->
  metadata_kept mask metadata metadata' ->
  handler_start params metadata vars w = Some hv ->
  ∃ hv' : env,
    handler_start (keep_all_or mask params) metadata' vars
      (world_kept mask w)
    = Some hv'
    ∧ ∀ x : variable,
        var_free_in_expr x handler' -> lookup x hv = lookup x hv'.
Proof.
  intros Hfits [Hkept_kinds Hkept_subkinds] Hstart.
  destruct (handler_start_some params metadata vars w hv Hstart)
    as (Hkinds & Hsubkinds & Hbind).
  destruct
    (bind_params_masked mask params metadata' handler' (exit_values w) vars
       vars hv Hfits Hbind (fun _ _ => eq_refl))
    as (hv' & Hbind' & Hagree).
  exists hv'. split; [ | exact Hagree ].
  unfold handler_start, world_kept.
  cbn [exit_values exit_statics].
  rewrite
    (kinds_masked mask (exit_values w) (hm_params_kinds metadata)
       (hm_params_kinds metadata') Hkept_kinds
       (proj2 (kinds_eqb_eq _ _) Hkinds)),
    (subkinds_masked mask (exit_statics w) (exit_values w)
       (hm_params_subkinds metadata) (hm_params_subkinds metadata')
       Hkept_subkinds Hsubkinds).
  exact Hbind'.
Qed.

Theorem let_cont_dropping_rebuilt : let_cont_dropping_rebuilt_statement.
Proof.
  intros good good' tenv target after k params metadata metadata' mask handler
    handler' body body' Hcode Hcode' Havoid Hstable Hfits Hkept Hadmit Hbody
    Hhandler vars statics hp rd valuation Hstart Hstatics Hrange.
  pose proof
    (let_cont_body_in_range k params metadata handler body vars statics hp
       Hrange)
    as Hrange_body.
  destruct (Hbody vars statics hp rd valuation Hstart Hstatics Hrange_body)
    as [Hbody_progress Hbody_ends].
  destruct
    (let_cont_alone k params metadata handler body vars statics hp rd Hcode
       Hstatics)
    as (Pwrong & Pended & Pk & Pother).
  destruct
    (let_cont_alone k (keep_all_or mask params) metadata' handler' body' vars
       statics hp rd Hcode' Hstatics)
    as (Pwrong' & Pended' & Pk' & Pother').
  (* What the answers of the body say of an exit by [k], and of an
     exit by another continuation. *)
  assert (Hat_k :
    ∀ (w : exit_world) (o : ending),
      exit_cont w = k ->
      answers_dropping k mask (answers_same_at k after) vars w o
      <-> o = Leaves (world_kept mask w)).
  { intros w o Hk.
    pose proof (dropping_same_at k mask after vars w o) as H.
    rewrite Hk, Pos.eqb_refl in H. exact H. }
  assert (Hat_other :
    ∀ (w : exit_world) (o : ending),
      exit_cont w <> k ->
      answers_dropping k mask (answers_same_at k after) vars w o
      <-> after vars w o).
  { intros w o Hne.
    pose proof (dropping_same_at k mask after vars w o) as H.
    rewrite (proj2 (Pos.eqb_neq _ _) Hne) in H. exact H. }
  (* Where the body leaves by [k], the rebuilt body leaves by [k] with
     the values kept. *)
  assert (Hkept_exit :
    ∀ w : exit_world,
      exits_world (alone body vars statics hp rd) w ->
      exit_cont w = k ->
      exits_world (alone body' vars statics hp rd) (world_kept mask w)).
  { intros w Hw Hk.
    apply
      (rebuilt_here_exits (answers_dropping k mask (answers_same_at k after))
         body body' vars statics hp rd w (world_kept mask w)
         (conj Hbody_progress Hbody_ends) Hw).
    - exact (proj2 (Hat_k w _ Hk) eq_refl).
    - intros o Ho. exact (proj1 (Hat_k w o Hk) Ho). }
  (* The two handlers, from an exit of the body by [k]: the second
     starts on the values kept, from variables that agree with those
     of the first on what it uses. *)
  assert (Hh :
    ∀ (w : exit_world) (hv : env),
      exits_world (alone body vars statics hp rd) w ->
      exit_cont w = k ->
      handler_start params metadata vars w = Some hv ->
      ∃ hv' : env,
        handler_start (keep_all_or mask params) metadata' vars
          (world_kept mask w)
        = Some hv'
        ∧ (∀ w0 : exit_world,
            exits_world
              (alone handler hv (exit_statics w) (exit_heap w) (exit_reads w))
              w0
            ->
            (∃ o : ending, after vars w0 o) ->
            ~ after vars w0 Fails ->
            ∃ o : ending,
              ends
                (alone handler' hv' (exit_statics w) (exit_heap w)
                   (exit_reads w))
                o)
        ∧ (∀ o : ending,
            ends
              (alone handler' hv' (exit_statics w) (exit_heap w)
                 (exit_reads w))
              o ->
            behaves
              (alone handler hv (exit_statics w) (exit_heap w) (exit_reads w))
              Goes_wrong
            ∨ ∃ w0 : exit_world,
                exits_world
                  (alone handler hv (exit_statics w) (exit_heap w)
                     (exit_reads w))
                  w0
                ∧ after vars w0 o)).
  { intros w hv Hw Hk Hhs.
    destruct (handler_start_some params metadata vars w hv Hhs)
      as (Hkinds & Hsubkinds & Hbind).
    destruct
      (handler_start_masked mask params metadata metadata' handler' vars w hv
         Hfits Hkept Hhs)
      as (hv' & Hhs' & Hagree).
    exists hv'. split; [ exact Hhs' | ].
    destruct
      (Hadmit vars statics hp rd w hv valuation Hstart Hstatics Hrange_body
         Hw Hk Hkinds Hsubkinds Hbind)
      as [valuation' Hstart'].
    destruct
      (Hhandler hv (exit_statics w) (exit_heap w) (exit_reads w) valuation'
         Hstart'
         (exits_statics_closed body vars statics hp rd w Hcode Hstatics Hw)
         (let_cont_handler_in_range k params metadata handler body vars
            statics hp rd w hv Hrange Hw Hbind))
      as [Hprogress Hends].
    pose proof
      (fun o : ending =>
         agree_ends handler' hv hv' (exit_statics w) (exit_heap w)
           (exit_reads w) o Hagree)
      as Hsame.
    split.
    - intros w0 Hw0 [o Ho] Hnot.
      destruct (Hprogress w0 Hw0) as [o' Ho'].
      { exists o. apply (Hstable vars hv _ Hbind). exact Ho. }
      { intros Hfails. apply Hnot. apply (Hstable vars hv _ Hbind).
        exact Hfails. }
      exists o'. apply (Hsame o'). exact Ho'.
    - intros o Ho. apply (Hsame o) in Ho.
      destruct (Hends o Ho) as [Hwrong | (w0 & Hw0 & Hafter)];
        [ left; exact Hwrong | right ].
      exists w0. split; [ exact Hw0 | ].
      apply (Hstable vars hv _ Hbind). exact Hafter. }
  split.
  - (* Where the [Let_cont] exits and the answers do not let the
       rebuilt one fail, the rebuilt one ends. *)
    intros w0 HP [o0 Ho0] Hnot0.
    destruct (Pended (Leaves w0) HP) as [Hwrong | [w Hw]].
    { exfalso.
      pose proof (ends_unique _ (Leaves w0) Fails HP (Pwrong Hwrong)) as Heq.
      discriminate Heq. }
    destruct (Pos.eq_dec (exit_cont w) k) as [Hk | Hne].
    + apply (Pk w Hw Hk (Leaves w0)) in HP.
      destruct (handler_start params metadata vars w) as [hv | ] eqn:Hhs;
        [ | discriminate HP ].
      destruct (Hh w hv Hw Hk Hhs) as (hv' & Hhs' & Hprogress & _).
      destruct (Hprogress w0 HP) as [o Ho];
        [ exists o0; exact Ho0 | exact Hnot0 | ].
      exists o.
      apply (Pk' (world_kept mask w) (Hkept_exit w Hw Hk) Hk o).
      rewrite Hhs'. exact Ho.
    + apply (Pother w Hw Hne (Leaves w0)) in HP. injection HP as ->.
      destruct (Hbody_progress w Hw) as [o1 Ho1].
      { exists o0. apply (Hat_other w o0 Hne). exact Ho0. }
      { intros Hfails. apply Hnot0. apply (Hat_other w Fails Hne).
        exact Hfails. }
      destruct (Hbody_ends o1 Ho1) as [Hwrong | (w2 & Hw2 & Hafter)].
      { exfalso.
        pose proof (ends_unique _ (Leaves w) Fails Hw Hwrong) as Heq.
        discriminate Heq. }
      rewrite (exits_world_unique _ _ _ Hw2 Hw) in Hafter.
      apply (Hat_other w o1 Hne) in Hafter.
      destruct o1 as [w1 | ]; [ | contradiction (Hnot0 Hafter) ].
      destruct (Pos.eq_dec (exit_cont w1) k) as [Hk1 | Hne1].
      * exfalso. apply Hnot0. exact (Havoid vars w w1 Hne Hafter Hk1 Fails).
      * exists (Leaves w1). apply (Pother' w1 Ho1 Hne1 (Leaves w1)).
        reflexivity.
  - (* Where the rebuilt [Let_cont] ends. *)
    intros o HP'.
    destruct (Pended' o HP') as [Hwrong' | [w1 Hw1]].
    + assert (Ho : o = Fails)
        by exact (ends_unique _ o Fails HP' (Pwrong' Hwrong')).
      subst o.
      destruct (Hbody_ends Fails Hwrong') as [Hwrong | (w & Hw & Hafter)];
        [ left; exact (Pwrong Hwrong) | ].
      destruct (Pos.eq_dec (exit_cont w) k) as [Hk | Hne].
      * apply (Hat_k w Fails Hk) in Hafter. discriminate Hafter.
      * apply (Hat_other w Fails Hne) in Hafter. right. exists w.
        split; [ | exact Hafter ].
        apply (Pother w Hw Hne (Leaves w)). reflexivity.
    + destruct (Hbody_ends (Leaves w1) Hw1)
        as [Hwrong | (w & Hw & Hafter)];
        [ left; exact (Pwrong Hwrong) | ].
      destruct (Pos.eq_dec (exit_cont w) k) as [Hk | Hne].
      * apply (Hat_k w (Leaves w1) Hk) in Hafter. injection Hafter as ->.
        apply (Pk' (world_kept mask w) Hw1 Hk o) in HP'.
        pose proof (Pk w Hw Hk) as HP.
        destruct (handler_start params metadata vars w) as [hv | ] eqn:Hhs.
        -- destruct (Hh w hv Hw Hk Hhs) as (hv' & Hhs' & _ & Hen).
           rewrite Hhs' in HP'.
           destruct (Hen o HP') as [Hwrong | (w0 & Hw0 & Hafter)].
           ++ left. exact (proj2 (HP Fails) Hwrong).
           ++ right. exists w0.
              split; [ exact (proj2 (HP (Leaves w0)) Hw0) | exact Hafter ].
        -- left. exact (proj2 (HP Fails) eq_refl).
      * apply (Hat_other w (Leaves w1) Hne) in Hafter.
        destruct (Pos.eq_dec (exit_cont w1) k) as [Hk1 | Hne1].
        -- right. exists w.
           split; [ apply (Pother w Hw Hne (Leaves w)); reflexivity | ].
           exact (Havoid vars w w1 Hne Hafter Hk1 o).
        -- apply (Pother' w1 Hw1 Hne1 o) in HP'. subst o.
           right. exists w. split; [ | exact Hafter ].
           apply (Pother w Hw Hne (Leaves w)). reflexivity.
Qed.

(* With no mask: the handler keeps its parameters. *)
Theorem let_cont_rebuilt : let_cont_rebuilt_statement.
Proof.
  intros good good' tenv target after k params metadata handler handler' body
    body' Hcode Hcode' Havoid Hstable Hadmit Hbody Hhandler.
  apply
    (let_cont_dropping_rebuilt good good' tenv target after k params metadata
       metadata None handler handler' body body' Hcode Hcode' Havoid Hstable
       I (conj eq_refl eq_refl) Hadmit);
    [ | exact Hhandler ].
  apply (rebuilt_answers_iff good tenv (answers_same_at k after));
    [ | exact Hbody ].
  intros vars w o. symmetry. apply answers_dropping_none.
Qed.

(* ======================================================================== *)
(* A tag is the tag of no immediate                                         *)
(* ======================================================================== *)

(* The names under a [Get_tag] relation among some relations. *)
Local Abbreviation tags_of :=
  (flat_map
     (fun relation : Relation.t * name =>
        match fst relation with
        | Relation.Get_tag => [snd relation]
        | Relation.Is_null | Relation.Is_int => []
        end)).

(* The variables of some names are among some variables. *)
Local Abbreviation tag_covered :=
  (covered (fun n : name => free_variables_of_name n)).

Lemma tag_names_of_block_case_covered (case : row_like_block_case) :
  P_block_case
    (fun t => tag_covered (tag_names t) (free_variables t))
    (fun extension =>
       tag_covered (names_of_env_extension tags_of extension)
         (free_variables_of_env_extension extension))
    case ->
  tag_covered
    (names_of_block_case (names_in tags_of) (names_of_env_extension tags_of)
       case)
    (free_variables_of_block_case free_variables
       free_variables_of_env_extension case).
Proof.
  intros [Htypes Hextension]. apply covered_app; [ | exact Hextension ].
  apply covered_flat_map. exact Htypes.
Qed.

(* The variables of the names under a relation of a type are free in
   the type: the recursion of [names_in] is that of
   [free_variables]. *)
Lemma tags_covered_all :
  (∀ t : flambda_type, tag_covered (tag_names t) (free_variables t))
  ∧ (∀ head : head_of_kind_value,
      tag_covered (names_of_head_of_kind_value tags_of head)
        (free_variables_of_head_of_kind_value head))
  ∧ (∀ head : head_of_kind_value_non_null,
      tag_covered (names_of_head_of_kind_value_non_null tags_of head)
        (free_variables_of_head_of_kind_value_non_null head))
  ∧ (∀ blocks : row_like_for_blocks,
      tag_covered (names_of_row_like_for_blocks tags_of blocks)
        (free_variables_of_row_like_for_blocks blocks))
  ∧ (∀ closures : row_like_for_closures,
      tag_covered (names_of_row_like_for_closures tags_of closures)
        (free_variables_of_row_like_for_closures closures))
  ∧ (∀ entry : closures_entry,
      tag_covered (names_of_closures_entry tags_of entry)
        (free_variables_of_closures_entry entry))
  ∧ (∀ extension : env_extension,
      tag_covered (names_of_env_extension tags_of extension)
        (free_variables_of_env_extension extension)).
Proof.
  apply types_induction.
  - (* Type_value *)
    intros ty Hhead. destruct ty as [ | [head | s] | ]; simpl;
      [ apply covered_nil | exact Hhead | apply covered_nil
      | apply covered_nil ].
  - (* Type_naked_immediate *)
    intros ty. destruct ty as [ | [head | s] | ]; simpl;
      [ apply covered_nil | | apply covered_nil | apply covered_nil ].
    apply covered_flat_map. intros [relation n] _. simpl.
    destruct relation; try apply covered_nil.
    intros a x [<- | []] Hx. exact Hx.
  - intros k ty. apply covered_nil.
  - intros ty. apply covered_nil.
  - intros ty. apply covered_nil.
  - (* Head_of_kind_value *)
    intros non_null is_null Hnon_null.
    destruct non_null as [ | head | ]; simpl;
      [ apply covered_nil | | apply covered_nil ].
    intros a x Hin Hx. apply in_or_app. left.
    exact (Hnon_null a x Hin Hx).
  - (* Variant *)
    intros is_int immediates get_tag blocks extensions is_unique Himmediates
      Hblocks Hextensions.
    simpl. apply covered_right. apply covered_app.
    { destruct immediates as [ty | ];
        [ exact Himmediates | apply covered_nil ]. }
    apply covered_right. apply covered_app.
    { destruct blocks as [row | ]; [ exact Hblocks | apply covered_nil ]. }
    destruct extensions as [ | when_immediate when_block];
      [ apply covered_nil | ].
    exact (covered_app _ _ _ _ _ (proj1 Hextensions) (proj2 Hextensions)).
  - (* Mutable_block *)
    intros alloc_mode. apply covered_nil.
  - (* Boxed_number *)
    intros k contents alloc_mode Hcontents. exact Hcontents.
  - (* Closures *)
    intros by_function_slot alloc_mode Hclosures. exact Hclosures.
  - (* String *)
    intros strs. apply covered_nil.
  - (* Row_like_for_blocks *)
    intros known_tags other_tags alloc_mode Hknown Hother. simpl.
    apply covered_app.
    + apply covered_flat_map. intros [tag [case | ]] Hin; simpl;
        [ | apply covered_nil ].
      exact (tag_names_of_block_case_covered case (Hknown tag case Hin)).
    + destruct other_tags as [case | ]; [ | apply covered_nil ].
      exact (tag_names_of_block_case_covered case Hother).
  - (* Row_like_for_closures *)
    intros known_closures Hknown. simpl. apply covered_flat_map.
    intros [slot case] Hin. destruct (Hknown slot case Hin)
      as [Hentry Hextension].
    exact (covered_app _ _ _ _ _ Hentry Hextension).
  - (* Closures_entry *)
    intros function_types closure_types value_slot_types Hclosures Hslots.
    simpl. apply covered_app; apply covered_flat_map; intros [slot ty] Hin;
      [ exact (Hclosures slot ty Hin) | exact (Hslots slot ty Hin) ].
  - (* Env_extension *)
    intros equations Htypes. simpl. apply covered_flat_map.
    intros [n ty] Hin. simpl. apply covered_right. exact (Htypes n ty Hin).
Qed.

Lemma tag_names_free (t : flambda_type) (x : variable) :
  Name_var x ∈ tag_names t -> x ∈ free_variables t.
Proof.
  intros Hin.
  exact (proj1 tags_covered_all t (Name_var x) x Hin (or_introl eq_refl)).
Qed.

Lemma tag_names_unknown (kind : flambda_kind) : tag_names (unknown kind) = [].
Proof. destruct kind as [ | nk | | ]; [ | destruct nk | | ]; reflexivity. Qed.

(* A binding of a variable changes the value of no other name. *)
Lemma value_of_name_other (valuation : env) (x : variable) (v : value)
    (n : name) :
  n <> Name_var x ->
  value_of_name ((x, v) :: valuation) n = value_of_name valuation n.
Proof.
  intros Hne. destruct n as [y | sym]; [ | reflexivity ].
  rewrite !value_of_name_var. apply lookup_other. intros ->.
  exact (Hne eq_refl).
Qed.

Theorem tags_blocks : tags_blocks_statement.
Proof.
  intros statics valuation tenv n m mode v (_ & Htypes & _) Htags Hlookup
    Hvalue.
  destruct (Htypes n _ mode v Hlookup Hvalue) as [[[] _] | Hty].
  apply get_tag_for_block_satisfied in Hty.
  destruct Hty as (i & w & -> & Hw & [Himmediate | [[fields Hblock] Htag]]).
  - exfalso.
    exact (Htags n _ mode Hlookup m w (or_introl eq_refl) Hw Himmediate).
  - exists i, w, fields. auto.
Qed.

Theorem tags_create : tags_create_statement.
Proof. intros valuation n ty mode Hlookup. discriminate Hlookup. Qed.

Theorem refines_from_tags_unit : refines_from_tags_unit_statement.
Proof.
  intros imports source target Hnumbers Hrefines.
  destruct
    (proj2 (starts_always Typing_env.create (imports_statics imports) [])
       (create_satisfied _ _))
    as [valuation (Hbound & Hsat & Hagrees & Hg)].
  apply
    (refines_from_unit (with_tags good_always) imports source target
       valuation);
    [ | exact Hnumbers | exact Hrefines ].
  split; [ exact Hbound | ]. split; [ exact Hsat | ].
  split; [ exact Hagrees | ]. split; [ exact Hg | apply tags_create ].
Qed.

Theorem tags_defined : tags_defined_statement.
Proof.
  intros valuation tenv x kind mode v Hwf Hfresh Htags n ty btm Hlookup y w
    Hin Hvalue.
  rewrite add_variable_definition_lookup in Hlookup.
  destruct (keyed_eqb_spec name_eqb name_eqb_eq n (Name_var x))
    as [Heq | Hne].
  - injection Hlookup as <- _. rewrite tag_names_unknown in Hin.
    contradiction Hin.
  - assert (Hy : y <> Name_var x).
    { intros ->. apply (well_formed_not_mentioned tenv x Hwf Hfresh).
      right. left. exists n, ty, btm.
      split; [ exact Hlookup | exact (tag_names_free ty x Hin) ]. }
    rewrite (value_of_name_other valuation x v y Hy) in Hvalue.
    exact (Htags n ty btm Hlookup y w Hin Hvalue).
Qed.

Theorem tags_params : tags_params_statement.
Proof.
  intros valuation valuation' tenv params. revert tenv valuation.
  induction params as [ | [x kind] params IH];
    intros tenv valuation vs Hinvariant Hdistinct Hfresh Hbind Htags.
  - destruct vs; [ | discriminate Hbind ]. injection Hbind as <-.
    exact Htags.
  - destruct vs as [ | v vs]; [ discriminate Hbind | ]. simpl in Hbind.
    change (negb (among x (map fst params)) && distinct (map fst params)
            = true) in Hdistinct.
    apply andb_true_iff in Hdistinct. destruct Hdistinct as [Hx Hdistinct].
    apply negb_true_iff in Hx.
    assert (Hfresh_x : Typing_env.mem None tenv (Name_var x) = false).
    { apply Hfresh. left. reflexivity. }
    apply (IH (Typing_env.add_variable_definition tenv x kind
                 Name_mode.normal) ((x, v) :: valuation) vs).
    + apply add_variable_definition_invariant; assumption.
    + exact Hdistinct.
    + intros y Hin. rewrite mem_add_variable_definition.
      * apply Hfresh. right. exact Hin.
      * intros ->. apply among_In in Hin. congruence.
    + exact Hbind.
    + apply tags_defined;
        [ exact (proj1 Hinvariant) | exact Hfresh_x | exact Htags ].
Qed.

Theorem tags_typed : tags_typed_statement.
Proof.
  intros valuation tenv n ty Htags Hty m ty1 btm Hlookup.
  destruct (replace_equation_lookup_cases tenv n ty m ty1 btm Hlookup)
    as [[_ ->] | Hold];
    [ exact Hty | exact (Htags m ty1 btm Hold) ].
Qed.

Theorem tags_aliased : tags_aliased_statement.
Proof.
  intros valuation tenv c1 c2 result Hadd Htags n ty btm Hlookup.
  pose proof (add_alias_frame tenv c1 c2 result Hadd) as Hframe.
  cbv zeta in Hframe.
  destruct Hframe as [_ [_ [_ [_ [Hnames _]]]]].
  rewrite Hnames in Hlookup. exact (Htags n ty btm Hlookup).
Qed.

Theorem get_tag_no_immediate : get_tag_no_immediate_statement.
Proof.
  intros good tenv statics hp hp' rd rd' vars valuation s v w
    (_ & _ & Hagrees & _) Hscope Hd Hw [i ->].
  rewrite (agrees_eval_simple tenv valuation vars s Hagrees Hscope) in Hw.
  unfold exec_named in Hd. simpl in Hd. rewrite Hw in Hd.
  cbn in Hd. discriminate Hd.
Qed.

Theorem tags_follow_declared : tags_follow_declared_statement.
Proof.
  intros good good' tenv x kind d Hwf Hfresh Hfollows statics hp hp' rd rd'
    vars valuation v Hstart Hrange Hd Hkind.
  destruct Hstart as (Hbound & Hsat & Hagrees & Hg & Htags). split.
  - exact (Hfollows statics hp hp' rd rd' vars valuation v
             (conj Hbound (conj Hsat (conj Hagrees Hg))) Hrange Hd Hkind).
  - apply tags_defined; assumption.
Qed.

Theorem tags_follow_typed : tags_follow_typed_statement.
Proof.
  intros good good' tenv x kind d ty Hwf Hfresh Hty Hfollows statics hp hp' rd
    rd' vars valuation v Hstart Hrange Hd Hkind.
  pose proof (Hty statics hp hp' rd rd' vars valuation v Hstart Hrange Hd Hkind)
    as Htype.
  destruct Hstart as (Hbound & Hsat & Hagrees & Hg & Htags). split.
  - exact (Hfollows statics hp hp' rd rd' vars valuation v
             (conj Hbound (conj Hsat (conj Hagrees Hg))) Hrange Hd Hkind).
  - apply tags_typed; [ apply tags_defined; assumption | exact Htype ].
Qed.

Theorem tags_follow_simple : tags_follow_simple_statement.
Proof.
  intros good good' tenv x declared s kind result Hwf Hfresh Hadd Hfollows
    statics hp hp' rd rd' vars valuation v Hstart Hrange Hd Hkind.
  destruct Hstart as (Hbound & Hsat & Hagrees & Hg & Htags). split.
  - exact (Hfollows statics hp hp' rd rd' vars valuation v
             (conj Hbound (conj Hsat (conj Hagrees Hg))) Hrange Hd Hkind).
  - apply (tags_aliased _ _ (Var x) s result Hadd).
    apply tags_defined; assumption.
Qed.

Theorem tags_follow_get_tag : tags_follow_get_tag_statement.
Proof.
  intros good good' tenv x kind n Hwf Hfresh Hscope.
  apply tags_follow_typed; [ exact Hwf | exact Hfresh | ].
  intros statics hp hp' rd rd' vars valuation v Hstart Hrange Hd Hkind m w Hin
    Hvalue.
  destruct Hin as [<- | []]. cbn [snd] in Hvalue.
  destruct n as [y | sym].
  - pose proof (Hscope y eq_refl) as Hy.
    rewrite value_of_name_var in Hvalue.
    pose proof
      (eq_trans
         (eq_sym
            (lookup_other y x v valuation
               (not_bound_not_in_scope tenv x y Hfresh Hy)))
         Hvalue)
      as Hvalue'.
    apply
      (get_tag_no_immediate (with_tags good) tenv statics hp hp' rd rd' vars
         valuation (Var y) v w Hstart);
      [ intros z [= <-]; exact Hy | exact Hd | exact Hvalue' ].
  - injection Hvalue as <-. intros [i Heq]. discriminate Heq.
Qed.

Theorem let_starts_get_tag : let_starts_get_tag_statement.
Proof.
  intros good good' tenv x kind n Hwf Hfresh Hscope Hno_location Hfollows.
  apply let_starts_typed; [ exact Hwf | exact Hfresh | | | ].
  - intros y Hin. destruct n as [z | sym]; simpl in Hin;
      [ | contradiction Hin ].
    destruct Hin as [<- | []]. exact (Hscope z eq_refl).
  - intros statics hp hp' rd rd' vars valuation v Hstart Hrange Hd Hkind.
    destruct
      (unary_prim_exec statics hp hp' rd rd' vars Get_tag (simple_of_name n)
         v Hd)
      as (w & Hw & _ & _ & [[_ Hprim] | (l & c & Hl & _ & _)]).
    + apply (get_tag_relation_type statics vars n w v Hw Hprim).
      intros tag fields Hblock. destruct Hrange as (Hvars & Hstatics & _).
      exact (block_tag_in_range vars statics n w tag fields Hvars Hstatics Hw
               Hblock).
    + exfalso. exact (Hno_location statics vars valuation w l Hstart Hw Hl).
  - apply tags_follow_get_tag; assumption.
Qed.

(* ======================================================================== *)
(* A start read, and a start under an environment that is not named         *)
(* ======================================================================== *)

Theorem starts_parts : starts_parts_statement.
Proof.
  intros good tenv statics vars valuation. split; intros H; exact H.
Qed.

Theorem within_parts : within_parts_statement.
Proof.
  intros good outer vars_outer tenv statics valuation.
  split; intros H; exact H.
Qed.

Theorem with_tags_parts : with_tags_parts_statement.
Proof.
  intros good tenv statics valuation. split; intros H; exact H.
Qed.

Theorem starts_value : starts_value_statement.
Proof.
  intros good tenv statics vars valuation x (Hbound & _ & Hagrees & _) Hx.
  destruct (Hbound x Hx) as [v Hv]. exists v.
  split; [ exact Hv | exact (eq_trans (Hagrees x Hx) Hv) ].
Qed.

Theorem starts_weaker : starts_weaker_statement.
Proof.
  intros good good' tenv statics vars valuation Hweaker
    (Hbound & Hsat & Hagrees & Hgood).
  exact (conj Hbound (conj Hsat (conj Hagrees (Hweaker Hgood)))).
Qed.

(* A variable that may occur in terms is known. *)
Lemma in_scope_known (tenv : Typing_env.t) (x : variable) :
  in_scope_in_terms tenv x -> Typing_env.mem None tenv (Name_var x) = true.
Proof.
  unfold in_scope_in_terms, Typing_env.mem.
  destruct
    (Keyed.lookup name_eqb (Name_var x) (Typing_env.names_to_types tenv))
    as [[ty binding_time_and_mode] | ]; [ reflexivity | discriminate ].
Qed.

Theorem terms_kept_in_scope : terms_kept_in_scope_statement.
Proof.
  intros tenv tenv' Hsame x. pose proof (Hsame (Var x)) as H.
  change
    (Typing_env.mem (Some Name_mode.normal) tenv' (Name_var x)
     = Typing_env.mem (Some Name_mode.normal) tenv (Name_var x))
    in H.
  unfold in_scope_in_terms.
  split; intros K; [ exact (eq_trans (eq_sym H) K) | exact (eq_trans H K) ].
Qed.

Theorem starts_extended : starts_extended_statement.
Proof.
  intros good good' tenv tenv' statics vars valuation valuation' Hscope Hext
    Hsat Hgood (Hbound & _ & Hagrees & _).
  split; [ | split; [ exact Hsat | split; [ | exact Hgood ] ] ].
  - intros x Hx. exact (Hbound x (Hscope x Hx)).
  - intros x Hx. pose proof (Hscope x Hx) as Hx0.
    exact (eq_trans (Hext x (in_scope_known tenv x Hx0)) (Hagrees x Hx0)).
Qed.

Theorem arm_starts_extended : arm_starts_extended_statement.
Proof.
  intros good good' tenv scrutinee d tenv' Hscope Hmeans statics vars
    valuation Hstart Hvalue.
  destruct (Hmeans statics vars valuation Hstart Hvalue)
    as (valuation' & Hext & Hsat & Hgood).
  exists valuation'.
  exact (starts_extended good good' tenv tenv' statics vars valuation
           valuation' Hscope Hext Hsat Hgood Hstart).
Qed.

Theorem let_starts_agreeing : let_starts_agreeing_statement.
Proof.
  intros good good' tenv x kind d tenv' Hscope Hmeans statics hp hp' rd rd'
    vars valuation v Hstart Hrange Hd Hkind.
  destruct
    (Hmeans statics hp hp' rd rd' vars valuation v Hstart Hrange Hd Hkind)
    as (valuation' & Hkeeps & Hx & Hsat & Hgood).
  destruct Hstart as (Hbound & _ & Hagrees & _).
  exists valuation'.
  split; [ | split; [ exact Hsat | split; [ | exact Hgood ] ] ].
  - intros y Hy. destruct (Pos.eq_dec y x) as [-> | Hne].
    + exists v. apply lookup_head.
    + destruct (Hscope y Hy) as [Heq | Hy0]; [ contradiction (Hne Heq) | ].
      destruct (Hbound y Hy0) as [w Hw]. exists w.
      exact (eq_trans (lookup_other y x v vars Hne) Hw).
  - intros y Hy. destruct (Pos.eq_dec y x) as [-> | Hne].
    + exact (eq_trans Hx (eq_sym (lookup_head x v vars))).
    + destruct (Hscope y Hy) as [Heq | Hy0]; [ contradiction (Hne Heq) | ].
      exact (eq_trans (Hkeeps y Hy0 Hne)
               (eq_trans (Hagrees y Hy0)
                  (eq_sym (lookup_other y x v vars Hne)))).
Qed.

(* A variable that is defined is known. *)
Lemma defined_known (tenv : Typing_env.t) (x : variable) (kind : flambda_kind)
    (mode : Name_mode.t) :
  Typing_env.mem None (Typing_env.add_variable_definition tenv x kind mode)
    (Name_var x)
  = true.
Proof.
  rewrite mem_var_is_bound. unfold Keyed.is_bound.
  rewrite add_variable_definition_lookup.
  destruct (keyed_eqb_spec name_eqb name_eqb_eq (Name_var x) (Name_var x))
    as [_ | Hne]; [ reflexivity | contradiction (Hne eq_refl) ].
Qed.

Theorem let_starts_extended : let_starts_extended_statement.
Proof.
  intros good good' tenv x kind kind' d tenv' Hwf Hterms Hmeans.
  apply let_starts_agreeing.
  - intros y Hy.
    apply (proj1 (terms_kept_in_scope _ _ Hterms y)) in Hy.
    apply (add_variable_definition_in_scope tenv x kind' y Hwf) in Hy.
    destruct Hy as [Heq | [_ Hy]]; [ left; exact Heq | right; exact Hy ].
  - intros statics hp hp' rd rd' vars valuation v Hstart Hrange Hd Hkind.
    destruct
      (Hmeans statics hp hp' rd rd' vars valuation v Hstart Hrange Hd Hkind)
      as (valuation' & Hext & Hsat & Hgood).
    exists valuation'.
    split; [ | split; [ | split; [ exact Hsat | exact Hgood ] ] ].
    + intros y Hy Hne.
      refine (eq_trans (Hext y _) (lookup_other y x v valuation Hne)).
      exact (eq_trans
               (mem_add_variable_definition tenv x kind' Name_mode.normal y
                  Hne)
               (in_scope_known tenv y Hy)).
    + exact (eq_trans
               (Hext x (defined_known tenv x kind' Name_mode.normal))
               (lookup_head x v valuation)).
Qed.

Theorem let_starts_named_as : let_starts_named_as_statement.
Proof.
  intros good good' tenv x kind d d' tenv' Hnamed Hstarts statics hp hp' rd
    rd' vars valuation v Hstart Hrange Hd Hkind.
  exact (Hstarts statics hp hp' rd rd' vars valuation v Hstart Hrange
           (Hnamed statics hp hp' rd rd' vars valuation v Hstart Hrange Hd
              Hkind)
           Hkind).
Qed.

Theorem good_follows_named_as : good_follows_named_as_statement.
Proof.
  intros good good' tenv x kind d d' tenv' Hnamed Hfollows statics hp hp' rd
    rd' vars valuation v Hstart Hrange Hd Hkind.
  exact (Hfollows statics hp hp' rd rd' vars valuation v Hstart Hrange
           (Hnamed statics hp hp' rd rd' vars valuation v Hstart Hrange Hd
              Hkind)
           Hkind).
Qed.

Theorem within_defined : within_defined_statement.
Proof.
  intros good good' outer vars_outer tenv tenv' statics valuation x v Hwf
    Hfresh (_ & Hsatisfied & Hagrees) Hgood.
  split; [ exact Hgood | split ].
  - apply (satisfied_but_coincide _ statics valuation ((x, v) :: valuation)
             outer);
      [ | exact Hsatisfied ].
    intros y Hy. symmetry. apply lookup_other. intros ->.
    exact (well_formed_not_mentioned outer x Hwf Hfresh Hy).
  - intros y Hy.
    exact (eq_trans
             (lookup_other y x v valuation
                (not_bound_not_in_scope outer x y Hfresh Hy))
             (Hagrees y Hy)).
Qed.

Theorem within_extended : within_extended_statement.
Proof.
  intros good good' outer vars_outer tenv tenv' statics valuation valuation'
    Hwf Hknows Hext (_ & Hsatisfied & Hagrees) Hgood.
  split; [ exact Hgood | split ].
  - apply (satisfied_but_coincide _ statics valuation valuation' outer);
      [ | exact Hsatisfied ].
    intros y Hy. symmetry. apply Hext. apply Hknows.
    destruct (Typing_env.mem None outer (Name_var y)) eqn:Hmem;
      [ reflexivity | ].
    exfalso. exact (well_formed_not_mentioned outer y Hwf Hmem Hy).
  - intros y Hy.
    exact (eq_trans (Hext y (Hknows y (in_scope_known outer y Hy)))
             (Hagrees y Hy)).
Qed.

(* ======================================================================== *)
(* A handler that has become one application: its uses go where it goes     *)
(* ======================================================================== *)

(* A variable that is not a parameter has, once the parameters are
   bound, the value that it had. *)
Lemma bind_params_lookup_other (params : list variable) :
  ∀ (vs : list value) (vars hv : env) (x : variable),
    bind_params params vs vars = Some hv ->
    ~ x ∈ params ->
    lookup x hv = lookup x vars.
Proof.
  induction params as [ | p params IH]; intros [ | v vs] vars hv x Hbind Hnot;
    try discriminate Hbind.
  - injection Hbind as <-. reflexivity.
  - simpl in Hbind.
    assert (Hne : x <> p) by (intros ->; apply Hnot; left; reflexivity).
    refine (eq_trans (IH vs _ hv x Hbind _) (lookup_other x p v vars Hne)).
    intros Hin. apply Hnot. right. exact Hin.
Qed.

(* A variable that is not among the parameters is bound by no pair of
   the parameters with anything. *)
Lemma lookup_combine_none {A : Type} (params : list variable) :
  ∀ (l : list A) (x : variable),
    among x params = false -> lookup x (combine params l) = None.
Proof.
  induction params as [ | p params IH]; intros [ | a l] x Hx;
    try reflexivity.
  rewrite among_cons in Hx. apply orb_false_iff in Hx.
  destruct Hx as [Hne Hx]. apply Pos.eqb_neq in Hne.
  exact (eq_trans (lookup_other x p a (combine params l) Hne) (IH l x Hx)).
Qed.

(* Distinct parameters bound one after the other: the pairs of the
   parameters with the values, before the variables. *)
Lemma bind_params_lookup (params : list variable) :
  ∀ (vs : list value) (vars hv : env) (x : variable),
    distinct params = true ->
    bind_params params vs vars = Some hv ->
    lookup x hv = lookup x (combine params vs ++ vars).
Proof.
  induction params as [ | p params IH];
    intros [ | v vs] vars hv x Hdistinct Hbind; try discriminate Hbind.
  - injection Hbind as <-. reflexivity.
  - simpl in Hbind.
    change (negb (among p params) && distinct params = true) in Hdistinct.
    apply andb_true_iff in Hdistinct. destruct Hdistinct as [Hp Hdistinct].
    apply negb_true_iff in Hp.
    refine (eq_trans (IH vs _ hv x Hdistinct Hbind) _).
    refine (eq_trans (lookup_app x (combine params vs) ((p, v) :: vars)) _).
    destruct (Pos.eq_dec x p) as [-> | Hne].
    + refine
        (eq_trans _ (eq_sym (lookup_head p v (combine params vs ++ vars)))).
      pose proof (lookup_combine_none params vs p Hp) as Hnone.
      destruct (lookup p (combine params vs)) as [a | ] eqn:Hl;
        [ congruence | exact (lookup_head p v vars) ].
    + refine
        (eq_trans _
           (eq_sym (lookup_other x p v (combine params vs ++ vars) Hne))).
      refine (eq_trans _ (eq_sym (lookup_app x (combine params vs) vars))).
      destruct (lookup x (combine params vs));
        [ reflexivity | exact (lookup_other x p v vars Hne) ].
Qed.

(* [Simple]s have the same values under variables that agree on their
   variables. *)
Lemma eval_simples_coincide (vars vars' : env) (args : list simple) :
  (∀ x : variable, Var x ∈ args -> lookup x vars = lookup x vars') ->
  eval_simples vars args = eval_simples vars' args.
Proof.
  induction args as [ | s args IH]; intros Hagree; [ reflexivity | ].
  simpl.
  assert (Hs : eval_simple vars s = eval_simple vars' s).
  { destruct s as [x | sym | c]; [ | reflexivity.. ].
    simpl. apply Hagree. left. reflexivity. }
  rewrite Hs, IH; [ reflexivity | ].
  intros x Hin. apply Hagree. right. exact Hin.
Qed.

(* Where arguments have values, what the pairs of the parameters with
   the arguments bind a variable to has the value that the pairs of
   the parameters with those values bind it to. *)
Lemma lookup_combine_eval (params : list variable) :
  ∀ (args : list simple) (vs : list value) (vars : env) (x : variable),
    eval_simples vars args = Some vs ->
    (∀ arg : simple,
      lookup x (combine params args) = Some arg ->
      lookup x (combine params vs) = eval_simple vars arg
      ∧ eval_simple vars arg <> None)
    ∧ (lookup x (combine params args) = None ->
       lookup x (combine params vs) = None).
Proof.
  induction params as [ | p params IH]; intros args vs vars x Hargs.
  { split; [ intros arg Hl; discriminate Hl | intros _; reflexivity ]. }
  destruct args as [ | a args].
  { simpl in Hargs. injection Hargs as <-.
    split; [ intros arg Hl; discriminate Hl | intros _; reflexivity ]. }
  simpl in Hargs.
  destruct (eval_simple vars a) as [v | ] eqn:Ha; [ | discriminate Hargs ].
  destruct (eval_simples vars args) as [vs0 | ] eqn:Hrest;
    [ | discriminate Hargs ].
  injection Hargs as <-.
  destruct (Pos.eq_dec x p) as [-> | Hne].
  - split.
    + intros arg Hl.
      pose proof (eq_trans (eq_sym (lookup_head p a (combine params args))) Hl)
        as Heq.
      injection Heq as <-.
      split;
        [ exact (eq_trans (lookup_head p v (combine params vs0)) (eq_sym Ha))
        | rewrite Ha; discriminate ].
    + intros Hl.
      pose proof (eq_trans (eq_sym (lookup_head p a (combine params args))) Hl)
        as Heq.
      discriminate Heq.
  - destruct (IH args vs0 vars x Hrest) as [IH_some IH_none]. split.
    + intros arg Hl.
      destruct
        (IH_some arg
           (eq_trans (eq_sym (lookup_other x p a (combine params args) Hne))
              Hl))
        as [Heq Hsome].
      split; [ | exact Hsome ].
      exact (eq_trans (lookup_other x p v (combine params vs0) Hne) Heq).
    + intros Hl.
      exact (eq_trans (lookup_other x p v (combine params vs0) Hne)
               (IH_none
                  (eq_trans
                     (eq_sym (lookup_other x p a (combine params args) Hne))
                     Hl))).
Qed.

(* A [Simple] with arguments put for the parameters has the value
   that it has with the parameters bound to the values of the
   arguments. *)
Lemma subst_simple_eval (params : list variable) (args : list simple)
    (vs : list value) (vars : env) (s : simple) :
  eval_simples vars args = Some vs ->
  eval_simple vars (subst_simple params args s)
  = eval_simple (combine params vs ++ vars) s.
Proof.
  intros Hargs. destruct s as [x | sym | c]; [ | reflexivity.. ].
  destruct (lookup_combine_eval params args vs vars x Hargs)
    as [Hsome Hnone].
  simpl.
  refine (eq_trans _ (eq_sym (lookup_app x (combine params vs) vars))).
  destruct (lookup x (combine params args)) as [arg | ].
  - destruct (Hsome arg eq_refl) as [Heq Hvalue]. rewrite Heq.
    destruct (eval_simple vars arg) as [v | ];
      [ reflexivity | contradiction (Hvalue eq_refl) ].
  - rewrite (Hnone eq_refl). reflexivity.
Qed.

Lemma subst_simples_eval (params : list variable) (args : list simple)
    (vs : list value) (vars : env) (targets : list simple) :
  eval_simples vars args = Some vs ->
  eval_simples vars (map (subst_simple params args) targets)
  = eval_simples (combine params vs ++ vars) targets.
Proof.
  intros Hargs. induction targets as [ | s targets IH]; [ reflexivity | ].
  simpl. rewrite (subst_simple_eval params args vs vars s Hargs), IH.
  reflexivity.
Qed.

(* [Simple]s that have the values of others, one by one. *)
Lemma simples_as_eval (good : Typing_env.t -> static_env -> env -> Prop)
    (tenv : Typing_env.t) (args args' : list simple) (statics : static_env)
    (vars valuation : env) :
  Forall2 (simple_as good tenv) args args' ->
  starts good tenv statics vars valuation ->
  eval_simples vars args' = eval_simples vars args.
Proof.
  intros Hargs Hstart.
  induction Hargs as [ | s s' args args' Hs _ IH]; [ reflexivity | ].
  simpl. rewrite (Hs statics vars valuation Hstart), IH. reflexivity.
Qed.

Theorem answers_forwarded_avoid : answers_forwarded_avoid_statement.
Proof.
  intros k k0 params target after Havoid Hne vars w w' Hw Hafter Hk o.
  unfold answers_forwarded in Hafter |- *.
  destruct (Pos.eqb (exit_cont w) k0);
    [ | exact (Havoid vars w w' Hw Hafter Hk o) ].
  destruct
    (eval_simples (combine params (exit_values w) ++ vars) (ac_args target))
    as [vs | ]; [ | discriminate Hafter ].
  injection Hafter as ->. contradiction (Hne Hk).
Qed.

Theorem answers_forwarded_stable : answers_forwarded_stable_statement.
Proof.
  intros bound k params target after Hstable Hfree vars handler_vars vs Hbind
    w o.
  unfold answers_forwarded.
  destruct (Pos.eqb (exit_cont w) k);
    [ | exact (Hstable vars handler_vars vs Hbind w o) ].
  rewrite
    (eval_simples_coincide (combine params (exit_values w) ++ handler_vars)
       (combine params (exit_values w) ++ vars) (ac_args target));
    [ reflexivity | ].
  intros x Hin.
  refine
    (eq_trans (lookup_app x _ handler_vars)
       (eq_trans _ (eq_sym (lookup_app x _ vars)))).
  destruct (lookup x (combine params (exit_values w))); [ reflexivity | ].
  apply (bind_params_lookup_other bound vs vars handler_vars x Hbind).
  intros Hx. exact (Hfree x Hx Hin).
Qed.

Theorem apply_cont_forwarded_rebuilt : apply_cont_forwarded_rebuilt_statement.
Proof.
  intros good tenv after k params target args args' action action' Hargs vars
    statics hp rd valuation Hstart Hstatics _.
  pose proof (apply_cont_alone (Apply_cont_expr k args action) vars statics hp
                rd)
    as Halone.
  pose proof
    (apply_cont_alone (forwarded_keeping action' params args' target) vars
       statics hp rd)
    as Hforwarded.
  cbn [ac_args ac_continuation forwarded_keeping] in Halone, Hforwarded.
  destruct (eval_simples vars args) as [vs | ] eqn:Hvs;
    [ | apply wrong_rebuilt_here; exact (proj2 (Halone Fails) eq_refl) ].
  pose proof
    (simples_as_eval good tenv args args' statics vars valuation Hargs Hstart)
    as Hvs'.
  rewrite Hvs in Hvs'.
  rewrite (subst_simples_eval params args' vs vars (ac_args target) Hvs')
    in Hforwarded.
  set (w := Exit_world k vs statics hp rd) in *.
  assert (Hw :
    exits_world
      (alone (Apply_cont (Apply_cont_expr k args action)) vars statics hp rd)
      w)
    by exact (proj2 (Halone (Leaves w)) eq_refl).
  assert (Hat :
    ∀ o : ending,
      answers_forwarded k params target after vars w o
      <-> ends
            (alone (Apply_cont (forwarded_keeping action' params args' target))
               vars statics hp rd)
            o).
  { intros o. unfold answers_forwarded. cbn [w exit_cont].
    rewrite Pos.eqb_refl. symmetry. exact (Hforwarded o). }
  apply rebuilt_here_strong.
  - intros w0 w' Hw0 Hafter.
    rewrite (exits_world_unique _ _ _ Hw0 Hw) in Hafter.
    exact (proj1 (Hat (Leaves w')) Hafter).
  - intros o Ho. right. exists w.
    split; [ exact Hw | exact (proj2 (Hat o) Ho) ].
Qed.

Theorem let_cont_forwarded_rebuilt : let_cont_forwarded_rebuilt_statement.
Proof.
  intros good good' tenv target_env after k params metadata handler target
    body body' Hcode Hdistinct Hstable Hadmit Hbody Hhandler vars statics hp
    rd valuation Hstart Hstatics Hrange.
  pose proof
    (let_cont_body_in_range k params metadata handler body vars statics hp
       Hrange)
    as Hrange_body.
  destruct (Hbody vars statics hp rd valuation Hstart Hstatics Hrange_body)
    as [Hbody_progress Hbody_ends].
  destruct
    (let_cont_alone k params metadata handler body vars statics hp rd Hcode
       Hstatics)
    as (Pwrong & Pended & Pk & Pother).
  (* What the answers of the body say of an exit by another
     continuation. *)
  assert (Hat_other :
    ∀ (w : exit_world) (o : ending),
      exit_cont w <> k ->
      answers_forwarded k params target after vars w o <-> after vars w o).
  { intros w o Hne. unfold answers_forwarded.
    rewrite (proj2 (Pos.eqb_neq _ _) Hne). reflexivity. }
  (* Where the body leaves by [k] and the handler starts: the answers
     of the body there are how the application ends from the start of
     the handler, and the application is a rebuilding of the handler
     from there. *)
  assert (Hh :
    ∀ (w : exit_world) (hv : env),
      exits_world (alone body vars statics hp rd) w ->
      exit_cont w = k ->
      handler_start params metadata vars w = Some hv ->
      (∀ o : ending,
        answers_forwarded k params target after vars w o
        <-> ends
              (alone (Apply_cont target) hv (exit_statics w) (exit_heap w)
                 (exit_reads w))
              o)
      ∧ (∀ w0 : exit_world,
          exits_world
            (alone handler hv (exit_statics w) (exit_heap w) (exit_reads w))
            w0
          ->
          (∃ o : ending, after vars w0 o) ->
          ~ after vars w0 Fails ->
          ∃ o : ending,
            ends
              (alone (Apply_cont target) hv (exit_statics w) (exit_heap w)
                 (exit_reads w))
              o)
      ∧ (∀ o : ending,
          ends
            (alone (Apply_cont target) hv (exit_statics w) (exit_heap w)
               (exit_reads w))
            o ->
          behaves
            (alone handler hv (exit_statics w) (exit_heap w) (exit_reads w))
            Goes_wrong
          ∨ ∃ w0 : exit_world,
              exits_world
                (alone handler hv (exit_statics w) (exit_heap w)
                   (exit_reads w))
                w0
              ∧ after vars w0 o)).
  { intros w hv Hw Hk Hhs.
    destruct (handler_start_some params metadata vars w hv Hhs)
      as (Hkinds & Hsubkinds & Hbind).
    split.
    - intros o. unfold answers_forwarded. rewrite Hk, Pos.eqb_refl.
      rewrite
        (apply_cont_alone target hv (exit_statics w) (exit_heap w)
           (exit_reads w) o).
      rewrite
        (eval_simples_coincide hv (combine params (exit_values w) ++ vars)
           (ac_args target));
        [ reflexivity | ].
      intros x _.
      exact (bind_params_lookup params (exit_values w) vars hv x Hdistinct
               Hbind).
    - destruct
        (Hadmit vars statics hp rd w hv valuation Hstart Hstatics Hrange_body
           Hw Hk Hkinds Hsubkinds Hbind)
        as [valuation' Hstart'].
      destruct
        (Hhandler hv (exit_statics w) (exit_heap w) (exit_reads w) valuation'
           Hstart'
           (exits_statics_closed body vars statics hp rd w Hcode Hstatics Hw)
           (let_cont_handler_in_range k params metadata handler body vars
              statics hp rd w hv Hrange Hw Hbind))
        as [Hprogress Hends].
      split.
      + intros w0 Hw0 [o Ho] Hnot. apply (Hprogress w0 Hw0).
        * exists o. apply (Hstable vars hv _ Hbind). exact Ho.
        * intros Hfails. apply Hnot. apply (Hstable vars hv _ Hbind).
          exact Hfails.
      + intros o Ho.
        destruct (Hends o Ho) as [Hwrong | (w0 & Hw0 & Hafter)];
          [ left; exact Hwrong | right ].
        exists w0. split; [ exact Hw0 | ].
        apply (Hstable vars hv _ Hbind). exact Hafter. }
  split.
  - (* Where the [Let_cont] exits and the answers do not let the
       rebuilt body fail, the rebuilt body ends. *)
    intros w0 HP [o0 Ho0] Hnot0.
    destruct (Pended (Leaves w0) HP) as [Hwrong | [w Hw]].
    { exfalso.
      pose proof (ends_unique _ (Leaves w0) Fails HP (Pwrong Hwrong)) as Heq.
      discriminate Heq. }
    destruct (Pos.eq_dec (exit_cont w) k) as [Hk | Hne].
    + apply (Pk w Hw Hk (Leaves w0)) in HP.
      destruct (handler_start params metadata vars w) as [hv | ] eqn:Hhs;
        [ | discriminate HP ].
      destruct (Hh w hv Hw Hk Hhs) as (Hat & Hprogress & Hends).
      destruct (Hprogress w0 HP) as [o1 Ho1];
        [ exists o0; exact Ho0 | exact Hnot0 | ].
      apply (Hbody_progress w Hw).
      * exists o1. apply (Hat o1). exact Ho1.
      * intros Hfails. apply (Hat Fails) in Hfails.
        destruct (Hends Fails Hfails) as [Hwrong | (w1 & Hw1 & Hafter)].
        -- pose proof (ends_unique _ (Leaves w0) Fails HP Hwrong) as Heq.
           discriminate Heq.
        -- rewrite (exits_world_unique _ _ _ Hw1 HP) in Hafter.
           exact (Hnot0 Hafter).
    + apply (Pother w Hw Hne (Leaves w0)) in HP. injection HP as ->.
      apply (Hbody_progress w Hw).
      * exists o0. apply (Hat_other w o0 Hne). exact Ho0.
      * intros Hfails. apply Hnot0. apply (Hat_other w Fails Hne).
        exact Hfails.
  - (* Where the rebuilt body ends. *)
    intros o Ho.
    destruct (Hbody_ends o Ho) as [Hwrong | (w & Hw & Hafter)];
      [ left; exact (Pwrong Hwrong) | ].
    destruct (Pos.eq_dec (exit_cont w) k) as [Hk | Hne].
    + pose proof (Pk w Hw Hk) as HP.
      destruct (handler_start params metadata vars w) as [hv | ] eqn:Hhs.
      * destruct (Hh w hv Hw Hk Hhs) as (Hat & _ & Hends).
        apply (Hat o) in Hafter.
        destruct (Hends o Hafter) as [Hwrong | (w0 & Hw0 & Hafter0)].
        -- left. exact (proj2 (HP Fails) Hwrong).
        -- right. exists w0.
           split; [ exact (proj2 (HP (Leaves w0)) Hw0) | exact Hafter0 ].
      * left. exact (proj2 (HP Fails) eq_refl).
    + right. exists w.
      split; [ apply (Pother w Hw Hne (Leaves w)); reflexivity | ].
      apply (Hat_other w o Hne). exact Hafter.
Qed.

Theorem rebuilt_target_as : rebuilt_target_as_statement.
Proof.
  intros good tenv after e e0' e' Hsame Hrebuilt vars statics hp rd valuation
    Hstart Hstatics Hrange.
  apply (rebuilt_here_target after e e' e0').
  - exact (Hsame vars statics hp rd valuation Hstart Hstatics Hrange).
  - exact (Hrebuilt vars statics hp rd valuation Hstart Hstatics Hrange).
Qed.

(* ======================================================================== *)
(* The range of a valuation                                                 *)
(* ======================================================================== *)

Theorem known_in_range_parts : known_in_range_parts_statement.
Proof. intros tenv statics valuation. reflexivity. Qed.

Theorem with_range_parts : with_range_parts_statement.
Proof. intros good tenv statics valuation. reflexivity. Qed.

(* An environment that knows no more variables, and the same
   valuation. *)
Lemma known_in_range_fewer (tenv tenv' : Typing_env.t) (statics : static_env)
    (valuation : env) :
  (∀ y : variable,
    Typing_env.mem None tenv' (Name_var y) = true ->
    Typing_env.mem None tenv (Name_var y) = true) ->
  known_in_range tenv statics valuation ->
  known_in_range tenv' statics valuation.
Proof.
  intros Hknows [Hstatics Hknown]. split; [ exact Hstatics | ].
  intros y Hy. exact (Hknown y (Hknows y Hy)).
Qed.

(* An environment that knows one more variable at most, bound to a
   value in range. *)
Lemma known_in_range_bound (tenv tenv' : Typing_env.t) (statics : static_env)
    (valuation : env) (x : variable) (v : value) :
  (∀ y : variable,
    Typing_env.mem None tenv' (Name_var y) = true ->
    y = x ∨ Typing_env.mem None tenv (Name_var y) = true) ->
  value_in_range v = true ->
  known_in_range tenv statics valuation ->
  known_in_range tenv' statics ((x, v) :: valuation).
Proof.
  intros Hknows Hv [Hstatics Hknown]. split; [ exact Hstatics | ].
  intros y Hy. destruct (Pos.eq_dec y x) as [-> | Hne].
  - exists v. split; [ apply lookup_head | exact Hv ].
  - destruct (Hknows y Hy) as [Heq | Hold]; [ contradiction (Hne Heq) | ].
    destruct (Hknown y Hold) as [w [Hw Hrange]]. exists w.
    split; [ | exact Hrange ].
    exact (eq_trans (lookup_other y x v valuation Hne) Hw).
Qed.

(* What an environment knows after a variable is defined, a name is
   given a type, and two [Simple]s are made equal. *)
Lemma defined_knows (tenv : Typing_env.t) (x : variable) (kind : flambda_kind)
    (mode : Name_mode.t) (y : variable) :
  Typing_env.mem None (Typing_env.add_variable_definition tenv x kind mode)
    (Name_var y)
  = true ->
  y = x ∨ Typing_env.mem None tenv (Name_var y) = true.
Proof.
  intros Hy. destruct (Pos.eq_dec y x) as [Heq | Hne];
    [ left; exact Heq | right ].
  rewrite (mem_add_variable_definition tenv x kind mode y Hne) in Hy.
  exact Hy.
Qed.

Lemma typed_knows (tenv : Typing_env.t) (n : name) (ty : flambda_type)
    (y : variable) :
  Typing_env.mem None (Typing_env.replace_equation tenv n ty) (Name_var y)
  = true ->
  Typing_env.mem None tenv (Name_var y) = true.
Proof.
  intros Hy. apply mem_var_lookup in Hy. destruct Hy as [ty1 [btm Hlookup]].
  apply mem_var_lookup.
  destruct
    (replace_equation_lookup_cases tenv n ty (Name_var y) ty1 btm Hlookup)
    as [[<- _] | Hold]; [ | exists ty1, btm; exact Hold ].
  rewrite replace_equation_names_to_types in Hlookup. revert Hlookup.
  destruct
    (Keyed.lookup name_eqb (Name_var y) (Typing_env.names_to_types tenv))
    as [[ty0 btm0] | ] eqn:Hold.
  - intros _. exists ty0, btm0. reflexivity.
  - intros Hlookup. rewrite Hold in Hlookup. discriminate Hlookup.
Qed.

Lemma aliased_knows (tenv : Typing_env.t) (c1 c2 : simple)
    (result : Typing_env.add_alias_result) (y : variable) :
  Typing_env.add_alias tenv c1 c2 = Some (Ok result) ->
  Typing_env.mem None (Typing_env.add_alias_result_t result) (Name_var y)
  = true ->
  Typing_env.mem None tenv (Name_var y) = true.
Proof.
  intros Hadd Hy. pose proof (add_alias_frame tenv c1 c2 result Hadd) as Hframe.
  cbv zeta in Hframe.
  destruct Hframe as [_ [_ [_ [_ [Hnames _]]]]].
  apply mem_var_lookup in Hy. apply mem_var_lookup.
  rewrite Hnames in Hy. exact Hy.
Qed.

Theorem range_create : range_create_statement.
Proof.
  intros statics valuation Hstatics. split; [ exact Hstatics | ].
  intros x Hx. apply mem_var_lookup in Hx.
  destruct Hx as [ty [btm Hlookup]]. discriminate Hlookup.
Qed.

Theorem refines_from_range_unit : refines_from_range_unit_statement.
Proof.
  intros good imports source target valuation Hstart Hnumbers Hrefines.
  apply
    (refines_from_unit (with_range good) imports source target valuation);
    [ | exact Hnumbers | exact Hrefines ].
  destruct Hstart as (Hbound & Hsat & Hagrees & Hg).
  split; [ exact Hbound | ]. split; [ exact Hsat | ].
  split; [ exact Hagrees | ]. split; [ exact Hg | ].
  apply range_create.
  exact (proj1 (proj2 (proj2 (unit_start_in_range imports source Hnumbers)))).
Qed.

Theorem refines_from_range_tags_unit : refines_from_range_tags_unit_statement.
Proof.
  intros imports source target Hnumbers Hrefines.
  destruct
    (proj2 (starts_always Typing_env.create (imports_statics imports) [])
       (create_satisfied _ _))
    as [valuation (Hbound & Hsat & Hagrees & Hg)].
  apply
    (refines_from_range_unit (with_tags good_always) imports source target
       valuation);
    [ | exact Hnumbers | exact Hrefines ].
  split; [ exact Hbound | ]. split; [ exact Hsat | ].
  split; [ exact Hagrees | ]. split; [ exact Hg | apply tags_create ].
Qed.

Theorem range_defined : range_defined_statement.
Proof.
  intros tenv statics valuation x kind mode v Hv Hknown.
  apply (known_in_range_bound tenv); [ | exact Hv | exact Hknown ].
  intros y Hy. exact (defined_knows tenv x kind mode y Hy).
Qed.

Theorem range_params : range_params_statement.
Proof.
  intros tenv statics valuation valuation' params. revert tenv valuation.
  induction params as [ | [x kind] params IH];
    intros tenv valuation vs Hbind Hvs Hknown.
  - destruct vs; [ | discriminate Hbind ]. injection Hbind as <-.
    exact Hknown.
  - destruct vs as [ | v vs]; [ discriminate Hbind | ]. simpl in Hbind.
    simpl in Hvs. apply andb_true_iff in Hvs. destruct Hvs as [Hv Hvs].
    apply (IH (Typing_env.add_variable_definition tenv x kind
                 Name_mode.normal) ((x, v) :: valuation) vs).
    + exact Hbind.
    + exact Hvs.
    + apply range_defined; assumption.
Qed.

Theorem range_typed : range_typed_statement.
Proof.
  intros tenv statics valuation n ty. apply known_in_range_fewer.
  intros y Hy. exact (typed_knows tenv n ty y Hy).
Qed.

Theorem range_aliased : range_aliased_statement.
Proof.
  intros tenv statics valuation c1 c2 result Hadd.
  apply known_in_range_fewer.
  intros y Hy. exact (aliased_knows tenv c1 c2 result y Hadd Hy).
Qed.

Theorem range_extended : range_extended_statement.
Proof.
  intros tenv tenv' statics valuation valuation' Hknows Hextended
    [Hstatics Hknown].
  split; [ exact Hstatics | ]. intros x Hx.
  destruct (Hknown x (Hknows x Hx)) as [v [Hv Hrange]]. exists v.
  split; [ | exact Hrange ].
  exact (eq_trans (Hextended x (Hknows x Hx)) Hv).
Qed.

Theorem range_follows : range_follows_statement.
Proof.
  intros good good' tenv x kind d tenv' Hknows Hfollows statics hp hp' rd rd'
    vars valuation v Hstart Hrange Hd Hkind.
  destruct Hstart as (Hbound & Hsat & Hagrees & Hg & Hknown). split.
  - exact (Hfollows statics hp hp' rd rd' vars valuation v
             (conj Hbound (conj Hsat (conj Hagrees Hg))) Hrange Hd Hkind).
  - apply (known_in_range_bound tenv tenv');
      [ exact Hknows | | exact Hknown ].
    exact (proj1 (proj2 (proj2 (proj2 Hrange)))).
Qed.

Theorem range_follow_declared : range_follow_declared_statement.
Proof.
  intros good good' tenv x kind kind' d. apply range_follows.
  intros y Hy. exact (defined_knows tenv x kind' Name_mode.normal y Hy).
Qed.

Theorem range_follow_typed : range_follow_typed_statement.
Proof.
  intros good good' tenv x kind d ty. apply range_follows.
  intros y Hy. apply typed_knows in Hy.
  exact (defined_knows tenv x (FlambdaTypeGrammar.kind ty) Name_mode.normal y
           Hy).
Qed.

Theorem range_follow_simple : range_follow_simple_statement.
Proof.
  intros good good' tenv x declared s kind result Hadd. apply range_follows.
  intros y Hy.
  apply (aliased_knows _ (Var x) s result y Hadd) in Hy.
  exact (defined_knows tenv x kind Name_mode.normal y Hy).
Qed.

Theorem exit_in_range : exit_in_range_statement.
Proof.
  intros e vars statics hp rd w Hrange Hw.
  exact (exits_in_range _ w
           (proj1 (start_in_range_alone e vars statics hp rd) Hrange) Hw).
Qed.

(* ======================================================================== *)
(* A handler put where its one application is                               *)
(* ======================================================================== *)

Theorem rebuilt_answers_at_exits : rebuilt_answers_at_exits_statement.
Proof.
  intros good tenv after after' e e' Hsame Hrebuilt vars statics hp rd
    valuation Hstart Hstatics Hrange.
  destruct (Hrebuilt vars statics hp rd valuation Hstart Hstatics Hrange)
    as [Hprogress Hends].
  assert (Hat :
    ∀ (w : exit_world) (o : ending),
      exits_world (alone e vars statics hp rd) w ->
      after' vars w o <-> after vars w o).
  { intros w o Hw.
    exact (Hsame vars statics hp rd valuation w Hstart Hstatics Hrange Hw
             o). }
  split.
  - intros w Hw [o Ho] Hnot. apply (Hprogress w Hw).
    + exists o. exact (proj1 (Hat w o Hw) Ho).
    + intros Hfails. apply Hnot. exact (proj2 (Hat w Fails Hw) Hfails).
  - intros o Ho.
    destruct (Hends o Ho) as [Hwrong | (w & Hw & Hafter)];
      [ left; exact Hwrong | right ].
    exists w. split; [ exact Hw | exact (proj2 (Hat w o Hw) Hafter) ].
Qed.

Theorem handler_start_parts : handler_start_parts_statement.
Proof.
  intros params metadata vars w handler_vars. split.
  - exact (handler_start_some params metadata vars w handler_vars).
  - intros (Hkinds & Hsubkinds & Hbind). unfold handler_start.
    rewrite (proj2 (kinds_eqb_eq _ _) Hkinds), Hsubkinds. exact Hbind.
Qed.

(* A [Let_cont] of a continuation that is not free in the term, with
   a handler that goes wrong, goes wrong where the term leaves by
   that continuation; and it behaves as the term. *)
Theorem leaves_by_free : leaves_by_free_statement.
Proof.
  intros e vars statics hp rd w k Hcode Hstatics Hfree Hw Hk.
  destruct
    (let_cont_alone k [] (make_handler_metadata []) Invalid e vars statics hp
       rd Hcode Hstatics)
    as (_ & _ & Hat & _).
  assert (Hwrong :
    ends
      (alone
         (Let_cont_non_recursive k
            (Handler [] (make_handler_metadata []) Invalid) e)
         vars statics hp rd)
      Fails).
  { apply (proj2 (Hat w Hw Hk Fails)).
    destruct (handler_start [] (make_handler_metadata []) vars w) as [hv | ];
      [ | reflexivity ].
    exact (proj2 (invalid_alone hv _ _ _ Fails) eq_refl). }
  pose proof
    (proj1
       (FlambdaNominalProofs.unused_let_cont k
          (Handler [] (make_handler_metadata []) Invalid) e Hfree vars []
          statics hp rd Goes_wrong)
       Hwrong)
    as Hwrong'.
  pose proof (ends_unique _ (Leaves w) Fails Hw Hwrong') as Heq.
  discriminate Heq.
Qed.

(* A handler starts from two environments that agree on what it uses
   but its parameters, or from neither; and the two starts agree on
   what it uses. *)
Lemma handler_start_agree (params : list variable)
    (metadata : handler_metadata) (handler : expr) (vars vars' : env)
    (w : exit_world) (b : env) :
  (∀ x : variable,
    var_free_in_handler x (Handler params metadata handler) ->
    lookup x vars = lookup x vars') ->
  handler_start params metadata vars w = Some b ->
  ∃ b' : env,
    handler_start params metadata vars' w = Some b'
    ∧ ∀ x : variable, var_free_in_expr x handler -> lookup x b = lookup x b'.
Proof.
  intros Hagree Hstart.
  destruct (handler_start_some params metadata vars w b Hstart)
    as (Hkinds & Hsubkinds & Hbind).
  destruct
    (bind_params_masked None params metadata handler (exit_values w) vars
       vars' b I Hbind Hagree)
    as [b' [Hbind' Hsame]].
  exists b'. split; [ | exact Hsame ].
  apply (proj2 (handler_start_parts params metadata vars' w b')).
  split; [ exact Hkinds | ]. split; [ exact Hsubkinds | exact Hbind' ].
Qed.

Theorem answers_through_avoid : answers_through_avoid_statement.
Proof.
  intros k k0 params metadata handler after Havoid Hcode Hfree vars w w' Hw
    Hafter Hk o.
  unfold answers_through in Hafter |- *.
  destruct (Pos.eqb (exit_cont w) k0);
    [ | exact (Havoid vars w w' Hw Hafter Hk o) ].
  intros Hn Hc. specialize (Hafter Hn Hc).
  destruct (handler_start params metadata vars w) as [hv | ]; [ | exact I ].
  destruct Hafter as [Hwrong | (w1 & Hw1 & Hafter1)];
    [ left; exact Hwrong | right ].
  exists w1. split; [ exact Hw1 | ].
  apply (Havoid vars w1 w'); [ | exact Hafter1 | exact Hk ].
  exact (leaves_by_free handler hv (exit_statics w) (exit_heap w)
           (exit_reads w) w1 k Hcode Hc Hfree Hw1).
Qed.

Theorem answers_through_stable : answers_through_stable_statement.
Proof.
  intros bound k params metadata handler after Hstable Hfree vars handler_vars
    vs Hbind w o.
  unfold answers_through.
  destruct (Pos.eqb (exit_cont w) k);
    [ | exact (Hstable vars handler_vars vs Hbind w o) ].
  assert (Hagree :
    ∀ x : variable,
      var_free_in_handler x (Handler params metadata handler) ->
      lookup x vars = lookup x handler_vars).
  { intros x Hx. symmetry.
    apply (bind_params_lookup_other bound vs vars handler_vars x Hbind).
    intros Hin. exact (Hfree x Hin Hx). }
  destruct (handler_start params metadata vars w) as [b | ] eqn:Hb.
  - destruct
      (handler_start_agree params metadata handler vars handler_vars w b
         Hagree Hb)
      as [b' [Hb' Hsame0]].
    rewrite Hb'.
    assert (Hsame :
      ∀ o' : ending,
        ends
          (alone handler b (exit_statics w) (exit_heap w) (exit_reads w))
          o'
        <-> ends
              (alone handler b' (exit_statics w) (exit_heap w)
                 (exit_reads w))
              o').
    { intros o'. exact (agree_ends handler b b' _ _ _ o' Hsame0). }
    split; intros H Hn Hc.
    + destruct (H Hn Hc) as [Hwrong | (w' & Hw' & Hafter)].
      * left. exact (proj2 (Hsame Fails) Hwrong).
      * right. exists w'.
        split; [ exact (proj2 (Hsame (Leaves w')) Hw') | ].
        exact (proj1 (Hstable vars handler_vars vs Hbind w' o) Hafter).
    + destruct (H Hn Hc) as [Hwrong | (w' & Hw' & Hafter)].
      * left. exact (proj1 (Hsame Fails) Hwrong).
      * right. exists w'.
        split; [ exact (proj1 (Hsame (Leaves w')) Hw') | ].
        exact (proj2 (Hstable vars handler_vars vs Hbind w' o) Hafter).
  - destruct (handler_start params metadata handler_vars w) as [b' | ] eqn:Hb';
      [ | reflexivity ].
    destruct
      (handler_start_agree params metadata handler handler_vars vars w b'
         (fun x Hx => eq_sym (Hagree x Hx)) Hb')
      as [b [Hb2 _]].
    rewrite Hb in Hb2. discriminate Hb2.
Qed.

Theorem apply_cont_through_rebuilt : apply_cont_through_rebuilt_statement.
Proof.
  intros good good' tenv target_env after k params metadata handler handler'
    args action e' Hadmits Hstable Hhandler Hsame vars statics hp rd valuation
    Hstart Hstatics Hrange.
  pose proof (apply_cont_alone (Apply_cont_expr k args action) vars statics hp
                rd)
    as Halone.
  cbn [ac_args ac_continuation] in Halone.
  destruct (eval_simples vars args) as [vs | ] eqn:Hvs;
    [ | apply wrong_rebuilt_here; exact (proj2 (Halone Fails) eq_refl) ].
  set (w := Exit_world k vs statics hp rd) in *.
  assert (Hw :
    exits_world
      (alone (Apply_cont (Apply_cont_expr k args action)) vars statics hp rd)
      w)
    by exact (proj2 (Halone (Leaves w)) eq_refl).
  destruct
    (exits_in_range _ w
       (proj1 (start_in_range_alone _ vars statics hp rd) Hrange) Hw)
    as (Hvalues & _ & _).
  destruct Hrange as (_ & Hvars & Hstatics_range & Hheap).
  (* What the answers say of the exit. *)
  assert (Hans :
    ∀ o : ending,
      answers_through k params metadata handler after vars w o
      <-> (numbers_in_range handler = true ->
           match handler_start params metadata vars w with
           | Some hv =>
             behaves (alone handler hv statics hp rd) Goes_wrong
             ∨ ∃ w' : exit_world,
                 exits_world (alone handler hv statics hp rd) w'
                 ∧ after vars w' o
           | None => True
           end)).
  { intros o. unfold answers_through. cbn [w exit_cont].
    rewrite Pos.eqb_refl. split.
    - intros H Hn. exact (H Hn Hstatics).
    - intros H Hn _. exact (H Hn). }
  (* Where the handler starts: the rebuilt handler is a rebuilding of
     it from there, and the rebuilt term ends as the rebuilt handler
     does from there. *)
  assert (Hh :
    ∀ hv : env,
      numbers_in_range handler = true ->
      handler_start params metadata vars w = Some hv ->
      bind_params params vs vars = Some hv
      ∧ rebuilt_here after handler handler' hv statics hp rd
      ∧ ∀ o : ending,
          ends (alone e' vars statics hp rd) o
          <-> ends (alone handler' hv statics hp rd) o).
  { intros hv Hnumbers Hhs.
    destruct (handler_start_some params metadata vars w hv Hhs)
      as (Hkinds & Hsubkinds & Hbind).
    destruct
      (Hadmits statics vars valuation vs hv Hstart Hvs Hkinds Hsubkinds
         Hvalues Hbind)
      as [valuation' Hstart'].
    split; [ exact Hbind | ]. split.
    - unfold rebuilt_here.
      apply (Hhandler hv statics hp rd valuation' Hstart' Hstatics).
      split; [ exact Hnumbers | ].
      split; [ | split; [ exact Hstatics_range | exact Hheap ] ].
      exact (bind_params_in_range params vs vars hv Hvalues Hvars Hbind).
    - exact (Hsame vars statics hp rd valuation vs hv Hstart Hvs Hkinds
               Hbind). }
  split.
  - intros w0 Hw0 [o0 Ho0] Hnot0.
    rewrite (exits_world_unique _ _ _ Hw0 Hw) in Ho0, Hnot0.
    destruct (numbers_in_range handler) eqn:Hnumbers.
    2: { exfalso. apply Hnot0. apply (Hans Fails). intros Hn.
         discriminate Hn. }
    pose proof (proj1 (Hans o0) Ho0 eq_refl) as Hsome.
    assert (Hnot :
      ~ match handler_start params metadata vars w with
        | Some hv =>
          behaves (alone handler hv statics hp rd) Goes_wrong
          ∨ ∃ w' : exit_world,
              exits_world (alone handler hv statics hp rd) w'
              ∧ after vars w' Fails
        | None => True
        end).
    { intros H. apply Hnot0. apply (Hans Fails). intros _. exact H. }
    destruct (handler_start params metadata vars w) as [hv | ] eqn:Hhs;
      [ | contradiction (Hnot I) ].
    destruct (Hh hv eq_refl eq_refl) as (Hbind & [Hprogress _] & Hends').
    destruct Hsome as [Hwrong | (w1 & Hw1 & Hafter1)];
      [ contradiction (Hnot (or_introl Hwrong)) | ].
    destruct (Hprogress w1 Hw1) as [o1 Ho1].
    + exists o0. apply (Hstable vars hv vs Hbind). exact Hafter1.
    + intros Hfails. apply Hnot. right. exists w1.
      split; [ exact Hw1 | ].
      apply (Hstable vars hv vs Hbind). exact Hfails.
    + exists o1. apply (Hends' o1). exact Ho1.
  - intros o Ho. right. exists w. split; [ exact Hw | ].
    apply (Hans o). intros Hnumbers.
    destruct (handler_start params metadata vars w) as [hv | ] eqn:Hhs;
      [ | exact I ].
    destruct (Hh hv Hnumbers eq_refl) as (Hbind & [_ Hends] & Hends').
    apply (Hends' o) in Ho.
    destruct (Hends o Ho) as [Hwrong | (w1 & Hw1 & Hafter1)];
      [ left; exact Hwrong | right ].
    exists w1. split; [ exact Hw1 | ].
    apply (Hstable vars hv vs Hbind). exact Hafter1.
Qed.

Theorem apply_cont_inlined_rebuilt : apply_cont_inlined_rebuilt_statement.
Proof.
  intros good good' tenv target_env after k params metadata handler handler'
    args args' action mask Hadmits Hstable Hhandler Hargs Hfits Hfresh.
  apply
    (apply_cont_through_rebuilt good good' tenv target_env after k params
       metadata handler handler' args action);
    [ exact Hadmits | exact Hstable | exact Hhandler | ].
  intros vars statics hp rd valuation vs hv Hstart Hvs Hkinds Hbind o.
  pose proof
    (simples_as_eval good tenv args args' statics vars valuation Hargs Hstart)
    as Hvs'.
  rewrite Hvs in Hvs'.
  pose proof
    (eval_simples_masked mask args' vars vars vs Hvs' (fun _ _ => eq_refl))
    as Hkept.
  destruct
    (bind_params_masked mask params metadata handler' vs vars vars hv Hfits
       Hbind (fun _ _ => eq_refl))
    as [hv' [Hbind' Hagree]].
  destruct
    (FlambdaInlineProofs.let_params_run (keep_all_or mask params)
       (keep_all_or mask (hm_params_kinds metadata)) (keep_all_or mask args')
       (keep_all_or mask vs) vars hv' handler' [] statics hp rd Hkept)
    as [n Hrun].
  - rewrite <- Hkinds.
    destruct mask as [mask | ];
      [ exact (map_keep kind_of_value mask vs) | reflexivity ].
  - intros param Hin Hfree. apply (Hfresh param).
    + destruct mask as [mask | ];
        [ exact (keep_in mask params param Hin) | exact Hin ].
    + exact (var_free_in_simples_keep param mask args' Hfree).
  - exact Hbind'.
  - exact (iff_trans (ends_run n _ _ o Hrun)
             (iff_sym (agree_ends handler' hv hv' statics hp rd o Hagree))).
Qed.

(* Distinct parameters of which a mask keeps some: those kept are
   distinct. *)
Lemma distinct_keep (mask : list bool) :
  ∀ params : list variable,
    distinct params = true -> distinct (keep mask params) = true.
Proof.
  induction mask as [ | b mask IH]; intros [ | p params] Hdistinct;
    try reflexivity; [ destruct b; reflexivity | ].
  change (negb (among p params) && distinct params = true) in Hdistinct.
  apply andb_true_iff in Hdistinct. destruct Hdistinct as [Hp Hdistinct].
  apply negb_true_iff in Hp.
  destruct b; simpl; [ | exact (IH params Hdistinct) ].
  change
    (negb (among p (keep mask params)) && distinct (keep mask params) = true).
  rewrite (IH params Hdistinct), andb_true_r. apply negb_true_iff.
  destruct (among p (keep mask params)) eqn:Hin; [ | reflexivity ].
  apply among_In in Hin. apply (keep_in mask params p) in Hin.
  apply among_In in Hin. congruence.
Qed.

(* The parameters that a mask keeps, bound to their values before the
   variables, give a variable the value that all the parameters give
   it, if the parameters dropped that are this variable are their own
   arguments. *)
Lemma masked_lookup (mask : list bool) :
  ∀ (params : list variable) (args : list simple) (vs : list value)
    (vars : env) (x : variable),
    length mask = length params ->
    distinct params = true ->
    eval_simples vars args = Some vs ->
    (∀ a : simple, (x, a) ∈ dropped mask (combine params args) -> a = Var x)
    ->
    lookup x (combine (keep mask params) (keep mask vs) ++ vars)
    = lookup x (combine params vs ++ vars).
Proof.
  induction mask as [ | b mask IH]; intros params args vs vars x Hlength
    Hdistinct Hargs Hown.
  { destruct params; [ reflexivity | discriminate Hlength ]. }
  destruct params as [ | p params]; [ discriminate Hlength | ].
  injection Hlength as Hlength.
  change (negb (among p params) && distinct params = true) in Hdistinct.
  apply andb_true_iff in Hdistinct. destruct Hdistinct as [Hp Hdistinct].
  apply negb_true_iff in Hp.
  destruct args as [ | a args].
  { simpl in Hargs. injection Hargs as <-.
    destruct b; simpl; [ reflexivity | ].
    destruct (keep mask params); reflexivity. }
  simpl in Hargs.
  destruct (eval_simple vars a) as [v | ] eqn:Ha; [ | discriminate Hargs ].
  destruct (eval_simples vars args) as [vs0 | ] eqn:Hrest;
    [ | discriminate Hargs ].
  injection Hargs as <-.
  pose proof (IH params args vs0 vars x Hlength Hdistinct Hrest) as IH'.
  destruct b; simpl.
  - refine
      (eq_trans (lookup_cons x p v _)
         (eq_trans _ (eq_sym (lookup_cons x p v _)))).
    destruct (Pos.eqb x p); [ reflexivity | ].
    apply IH'. intros a0 Hin. apply Hown. exact Hin.
  - refine (eq_trans (IH' _) (eq_sym (eq_trans (lookup_cons x p v _) _))).
    + intros a0 Hin. apply Hown. right. exact Hin.
    + destruct (Pos.eqb_spec x p) as [-> | Hne]; [ | reflexivity ].
      assert (Ha' : a = Var p) by (apply Hown; left; reflexivity).
      subst a.
      refine (eq_sym (eq_trans (lookup_app p (combine params vs0) vars) _)).
      rewrite (lookup_combine_none params vs0 p Hp). exact Ha.
Qed.

Theorem apply_cont_inlined_id_rebuilt : apply_cont_inlined_id_rebuilt_statement.
Proof.
  intros good good' tenv target_env after k params metadata handler handler'
    args args' action mask Hadmits Hstable Hhandler Hargs Hdistinct Hlength
    Hdropped Hfresh.
  apply
    (apply_cont_through_rebuilt good good' tenv target_env after k params
       metadata handler handler' args action);
    [ exact Hadmits | exact Hstable | exact Hhandler | ].
  intros vars statics hp rd valuation vs hv Hstart Hvs Hkinds Hbind o.
  pose proof
    (simples_as_eval good tenv args args' statics vars valuation Hargs Hstart)
    as Hvs'.
  rewrite Hvs in Hvs'.
  pose proof
    (eval_simples_masked (Some mask) args' vars vars vs Hvs'
       (fun _ _ => eq_refl))
    as Hkept.
  destruct
    (bind_params_masked (Some mask) params metadata Invalid vs vars vars hv
       (conj Hlength (fun _ _ Hfree => Hfree)) Hbind (fun _ _ => eq_refl))
    as [hv' [Hbind' _]].
  destruct
    (FlambdaInlineProofs.let_params_run (keep mask params)
       (keep mask (hm_params_kinds metadata)) (keep mask args')
       (keep mask vs) vars hv' handler' [] statics hp rd Hkept)
    as [n Hrun].
  - rewrite <- Hkinds. exact (map_keep kind_of_value mask vs).
  - exact Hfresh.
  - exact Hbind'.
  - refine
      (iff_trans (ends_run n _ _ o Hrun)
         (iff_sym (agree_ends handler' hv hv' statics hp rd o _))).
    intros x Hx.
    refine
      (eq_trans (bind_params_lookup params vs vars hv x Hdistinct Hbind)
         (eq_trans (eq_sym _)
            (eq_sym
               (bind_params_lookup (keep mask params) (keep mask vs) vars hv'
                  x (distinct_keep mask params Hdistinct) Hbind')))).
    apply (masked_lookup mask params args' vs vars x Hlength Hdistinct Hvs').
    intros a Hin.
    destruct (Hdropped x a Hin) as [Heq | Hnot];
      [ exact Heq | contradiction (Hnot Hx) ].
Qed.

Theorem let_cont_through_rebuilt : let_cont_through_rebuilt_statement.
Proof.
  intros good tenv after k params metadata handler body body' Hcode Hbody vars
    statics hp rd valuation Hstart Hstatics Hrange.
  pose proof
    (let_cont_body_in_range k params metadata handler body vars statics hp
       Hrange)
    as Hrange_body.
  destruct (Hbody vars statics hp rd valuation Hstart Hstatics Hrange_body)
    as [Hbody_progress Hbody_ends].
  destruct
    (let_cont_alone k params metadata handler body vars statics hp rd Hcode
       Hstatics)
    as (Pwrong & Pended & Pk & Pother).
  assert (Hnumbers : numbers_in_range handler = true).
  { destruct Hrange as (He & _). simpl in He. apply andb_true_iff in He.
    exact (proj1 He). }
  assert (Hat_other :
    ∀ (w : exit_world) (o : ending),
      exit_cont w <> k ->
      answers_through k params metadata handler after vars w o
      <-> after vars w o).
  { intros w o Hne. unfold answers_through.
    rewrite (proj2 (Pos.eqb_neq _ _) Hne). reflexivity. }
  assert (Hat :
    ∀ (w : exit_world) (o : ending),
      exits_world (alone body vars statics hp rd) w ->
      exit_cont w = k ->
      answers_through k params metadata handler after vars w o
      <-> match handler_start params metadata vars w with
          | Some hv =>
            behaves
              (alone handler hv (exit_statics w) (exit_heap w)
                 (exit_reads w))
              Goes_wrong
            ∨ ∃ w' : exit_world,
                exits_world
                  (alone handler hv (exit_statics w) (exit_heap w)
                     (exit_reads w))
                  w'
                ∧ after vars w' o
          | None => True
          end).
  { intros w o Hw Hk. unfold answers_through. rewrite Hk, Pos.eqb_refl.
    split.
    - intros H.
      exact (H Hnumbers
               (exits_statics_closed body vars statics hp rd w Hcode Hstatics
                  Hw)).
    - intros H _ _. exact H. }
  split.
  - intros w0 HP [o0 Ho0] Hnot0.
    destruct (Pended (Leaves w0) HP) as [Hwrong | [w Hw]].
    { exfalso.
      pose proof (ends_unique _ (Leaves w0) Fails HP (Pwrong Hwrong)) as Heq.
      discriminate Heq. }
    destruct (Pos.eq_dec (exit_cont w) k) as [Hk | Hne].
    + apply (Pk w Hw Hk (Leaves w0)) in HP.
      pose proof (fun o => Hat w o Hw Hk) as Hat_w.
      destruct (handler_start params metadata vars w) as [hv | ] eqn:Hhs;
        [ | discriminate HP ].
      apply (Hbody_progress w Hw).
      * exists o0. apply (Hat_w o0). right. exists w0.
        split; [ exact HP | exact Ho0 ].
      * intros Hfails. apply (Hat_w Fails) in Hfails.
        destruct Hfails as [Hwrong | (w1 & Hw1 & Hafter)].
        -- pose proof (ends_unique _ (Leaves w0) Fails HP Hwrong) as Heq.
           discriminate Heq.
        -- rewrite (exits_world_unique _ _ _ Hw1 HP) in Hafter.
           exact (Hnot0 Hafter).
    + apply (Pother w Hw Hne (Leaves w0)) in HP. injection HP as ->.
      apply (Hbody_progress w Hw).
      * exists o0. apply (Hat_other w o0 Hne). exact Ho0.
      * intros Hfails. apply Hnot0. apply (Hat_other w Fails Hne).
        exact Hfails.
  - intros o Ho.
    destruct (Hbody_ends o Ho) as [Hwrong | (w & Hw & Hafter)];
      [ left; exact (Pwrong Hwrong) | ].
    destruct (Pos.eq_dec (exit_cont w) k) as [Hk | Hne].
    + pose proof (Pk w Hw Hk) as HP.
      apply (Hat w o Hw Hk) in Hafter.
      destruct (handler_start params metadata vars w) as [hv | ] eqn:Hhs.
      * destruct Hafter as [Hwrong | (w0 & Hw0 & Hafter0)].
        -- left. exact (proj2 (HP Fails) Hwrong).
        -- right. exists w0.
           split; [ exact (proj2 (HP (Leaves w0)) Hw0) | exact Hafter0 ].
      * left. exact (proj2 (HP Fails) eq_refl).
    + right. exists w.
      split; [ apply (Pother w Hw Hne (Leaves w)); reflexivity | ].
      apply (Hat_other w o Hne). exact Hafter.
Qed.

Theorem let_cont_through_exits_shown : let_cont_through_exits_shown_statement.
Proof.
  intros good tenv tenv_use target_env k k0 params metadata metadata0 handler
    body args uses_body uses_handler Hcode Hfree Huse Hadmits Hshown_body
    Hshown_handler vars statics hp rd w0 valuation Hstart Hstatics Hrange Hw0
    Hk0 Hkinds0 Hsubkinds0.
  pose proof
    (let_cont_body_in_range k params metadata handler body vars statics hp
       Hrange)
    as Hrange_body.
  destruct
    (let_cont_alone k params metadata handler body vars statics hp rd Hcode
       Hstatics)
    as (Pwrong & Pended & Pk & Pother).
  destruct (Pended (Leaves w0) Hw0) as [Hwrong | [w Hw]].
  { exfalso.
    pose proof (ends_unique _ (Leaves w0) Fails Hw0 (Pwrong Hwrong)) as Heq.
    discriminate Heq. }
  destruct (Pos.eq_dec (exit_cont w) k) as [Hk | Hne].
  - apply (Pk w Hw Hk (Leaves w0)) in Hw0.
    destruct (handler_start params metadata vars w) as [hv | ] eqn:Hhs;
      [ | discriminate Hw0 ].
    destruct (handler_start_some params metadata vars w hv Hhs)
      as (Hkinds & Hsubkinds & Hbind).
    assert (Hnumbers : numbers_in_range handler = true).
    { destruct Hrange as (He & _). simpl in He. apply andb_true_iff in He.
      exact (proj1 He). }
    (* The use of [k]. *)
    destruct Hstart as (Hbound & Hsat & Hagrees & Hgood).
    destruct
      (Huse vars vars statics hp rd w valuation
         (conj Hbound
            (conj Hsat (conj Hagrees (conj Hgood (conj Hsat Hagrees)))))
         Hstatics Hrange_body Hw Hk Hkinds Hsubkinds)
      as (use & vars_use & valuation_use & Hin & Hstart_use & Hargs
          & Hvars_use).
    destruct Hin as [<- | []]. cbn [fst snd] in Hstart_use, Hargs.
    destruct Hstart_use
      as (Hbound_use & Hsat_use & Hagrees_use & Hgood_use & _
          & Hagrees_outer).
    (* The handler starts from the variables of the use as from those
       of the [Let_cont]. *)
    destruct
      (bind_params_masked None params metadata handler (exit_values w) vars
         vars_use hv I Hbind)
      as [hv_use [Hbind_use Hsame]].
    { intros x Hx. destruct (Hfree x Hx) as [Hscope Hscope_use].
      exact (eq_trans (eq_sym (Hagrees_outer x Hscope))
               (Hagrees_use x Hscope_use)). }
    cbn [keep_all_or] in Hbind_use.
    destruct
      (exits_in_range _ w
         (proj1 (start_in_range_alone body vars statics hp rd) Hrange_body)
         Hw)
      as (Hvalues & Hstatics_w & Hheap_w).
    destruct
      (Hadmits (exit_statics w) vars_use valuation_use (exit_values w) hv_use
         (conj Hbound_use (conj Hsat_use (conj Hagrees_use Hgood_use))) Hargs
         Hkinds Hsubkinds Hvalues Hbind_use)
      as [valuation_h Hstart_h].
    destruct
      (Hshown_handler hv_use (exit_statics w) (exit_heap w) (exit_reads w) w0
         valuation_h Hstart_h
         (exits_statics_closed body vars statics hp rd w Hcode Hstatics Hw))
      as (use & vars_use0 & valuation0 & Hin & Hrest).
    + split; [ exact Hnumbers | ].
      split; [ | split; [ exact Hstatics_w | exact Hheap_w ] ].
      exact (bind_params_in_range params (exit_values w) vars_use hv_use
               Hvalues Hvars_use Hbind_use).
    + exact (proj1
               (agree_ends handler hv hv_use (exit_statics w) (exit_heap w)
                  (exit_reads w) (Leaves w0) Hsame)
               Hw0).
    + exact Hk0.
    + exact Hkinds0.
    + exact Hsubkinds0.
    + exists use, vars_use0, valuation0.
      split; [ apply in_or_app; right; exact Hin | exact Hrest ].
  - apply (Pother w Hw Hne (Leaves w0)) in Hw0. injection Hw0 as ->.
    destruct
      (Hshown_body vars statics hp rd w valuation Hstart Hstatics Hrange_body
         Hw Hk0 Hkinds0 Hsubkinds0)
      as (use & vars_use & valuation' & Hin & Hrest).
    exists use, vars_use, valuation'.
    split; [ apply in_or_app; left; exact Hin | exact Hrest ].
Qed.

(* ======================================================================== *)
(* A recursive [Let_cont]                                                   *)
(* ======================================================================== *)

(* How the group ends is read off the runs of its body and of its
   handlers alone ([group_ends], [let_cont_recursive_alone]). A state
   that ends, ends after a number of steps ([ends_at]); a term run
   from the closures of the group that leaves, run alone, by a
   continuation of the group is, one step later, the handler run from
   those closures, which ends in fewer steps ([under_group_ended]).
   The two rules are then inductions on [group_ends], with what is
   known of an exit from which the group goes on ([entered]). *)

Theorem answers_same_among_avoid : answers_same_among_avoid_statement.
Proof.
  intros k ks after Havoid vars w w' Hne Hafter Hk o.
  unfold answers_same_among in Hafter |- *.
  destruct (among (exit_cont w) ks).
  - injection Hafter as <-. contradiction (Hne Hk).
  - exact (Havoid vars w w' Hne Hafter Hk o).
Qed.

Theorem answers_same_among_stable : answers_same_among_stable_statement.
Proof.
  intros params ks after Hstable vars handler_vars vs Hbind w o.
  unfold answers_same_among.
  destruct (among (exit_cont w) ks); [ reflexivity | ].
  exact (Hstable vars handler_vars vs Hbind w o).
Qed.

Theorem exits_admit_outside_here : exits_admit_outside_here_statement.
Proof.
  intros good tenv e k params metadata target Hadmit def_vars bound_values vars
    statics hp rd w hv valuation Hbound Hstart Hstatics Hrange Hw Hk Hkinds
    Hsubkinds Hbind.
  destruct bound_values as [ | v bound_values]; simpl in Hbound;
    [ | discriminate Hbound ].
  injection Hbound as <-.
  exact (Hadmit def_vars def_vars statics hp rd w hv valuation Hstart Hstatics
           Hrange Hw Hk Hkinds Hsubkinds Hbind).
Qed.

Theorem exits_admit_outside_none : exits_admit_outside_none_statement.
Proof.
  intros good tenv bound e k params metadata Hshown def_vars bound_values vars
    statics hp rd w hv valuation _ Hstart Hstatics Hrange Hw Hk Hkinds
    Hsubkinds _.
  destruct
    (Hshown def_vars vars statics hp rd w valuation Hstart Hstatics Hrange Hw
       Hk Hkinds Hsubkinds)
    as (use & _ & _ & [] & _).
Qed.

(* A name that the bindings bind is among their names. *)
Lemma lookup_some_among {A : Type} (k : positive) (a : A)
    (bindings : list (positive * A)) :
  lookup k bindings = Some a -> among k (map fst bindings) = true.
Proof.
  intros Hlookup. rewrite <- is_bound_among. unfold is_bound.
  rewrite Hlookup. reflexivity.
Qed.

(* The answers at an exit by a continuation of the group, and at
   another exit. *)
Lemma same_among_in (handlers : list (continuation * continuation_handler))
    (after : answers) (vars : env) (w : exit_world) (o : ending)
    (h : continuation_handler) :
  lookup (exit_cont w) handlers = Some h ->
  answers_same_among (map fst handlers) after vars w o <-> o = Leaves w.
Proof.
  intros Hlookup. unfold answers_same_among.
  assert (Hin : among (exit_cont w) (map fst handlers) = true)
    by exact (lookup_some_among _ _ _ Hlookup).
  rewrite Hin. reflexivity.
Qed.

Lemma same_among_out (handlers : list (continuation * continuation_handler))
    (after : answers) (vars : env) (w : exit_world) (o : ending) :
  lookup (exit_cont w) handlers = None ->
  answers_same_among (map fst handlers) after vars w o <-> after vars w o.
Proof.
  intros Hlookup. unfold answers_same_among.
  assert (Hout : among (exit_cont w) (map fst handlers) = false)
    by exact (lookup_none_among _ _ Hlookup).
  rewrite Hout. reflexivity.
Qed.

(* How a state ends, and after how many steps: the state that it
   reaches then has an exit or nothing for its step. *)
Definition last_ends (statics : static_env) (r : step_result) (o : ending)
    : Prop :=
  match r with
  | Step _ => False
  | Exit k vs hp rd => o = Leaves (Exit_world k vs statics hp rd)
  | Undefined => o = Fails
  end.

Definition ends_at (n : nat) (s : state) (o : ending) : Prop :=
  ∃ last : state,
    run n s = Step last ∧ last_ends (state_statics last) (step last) o.

Lemma run_undefined_last (n : nat) :
  ∀ s : state,
    run n s = Undefined ->
    ∃ (m : nat) (last : state), run m s = Step last ∧ step last = Undefined.
Proof.
  induction n as [ | n IH]; intros s Hrun;
    [ simpl in Hrun; discriminate Hrun | ].
  rewrite run_succ in Hrun.
  destruct (step s) as [s' | k vs hp rd | ] eqn:Hstep.
  - destruct (IH s' Hrun) as (m & last & Hm & Hlast).
    exists (S m), last. rewrite run_succ, Hstep. split; assumption.
  - discriminate Hrun.
  - exists 0, s. split; [ reflexivity | exact Hstep ].
Qed.

Lemma ends_ends_at (s : state) (o : ending) :
  ends s o <-> ∃ n : nat, ends_at n s o.
Proof.
  split.
  - destruct o as [w | ]; simpl.
    + intros (n & last & Hrun & Hstep & Hst). exists n, last.
      split; [ exact Hrun | ]. rewrite Hstep. unfold last_ends.
      rewrite Hst, world_eta. reflexivity.
    + intros [n Hrun].
      destruct (run_undefined_last n s Hrun) as (m & last & Hm & Hlast).
      exists m, last. split; [ exact Hm | ]. rewrite Hlast. reflexivity.
  - intros (n & last & Hrun & Hlast).
    apply (proj2 (ends_run n s last o Hrun)).
    apply (proj2 (ends_step last o)). revert Hlast.
    destruct (step last) as [s' | k vs hp rd | ]; simpl;
      [ intros [] | intros H; exact H | intros H; exact H ].
Qed.

(* A state that ends after [total] steps and runs to a state has not
   ended before, and that state ends after the steps that remain. *)
Lemma ends_at_run (n total : nat) (s t : state) (o : ending) :
  run n s = Step t ->
  ends_at total s o ->
  n <= total ∧ ends_at (total - n) t o.
Proof.
  intros Hrun (last & Htotal & Hlast).
  destruct (Nat.le_gt_cases n total) as [Hle | Hgt].
  - split; [ exact Hle | ]. exists last.
    split; [ exact (run_step_prefix n total s t last Hle Hrun Htotal) | ].
    exact Hlast.
  - exfalso. assert (Hle : total <= n) by lia.
    pose proof (run_step_prefix total n s last t Hle Htotal Hrun) as H.
    destruct (n - total) as [ | d] eqn:Hd; [ lia | ].
    rewrite run_succ in H. revert Hlast H.
    destruct (step last) as [s' | k vs hp rd | ]; simpl;
      [ intros [] | intros _ H; discriminate H | intros _ H; discriminate H ].
Qed.

(* A term run from the closures of a group of handlers defined under
   [def_vars] and no continuation. *)
Definition under_group
    (handlers : list (continuation * continuation_handler)) (def_vars : env)
    (e : expr) (vars : env) (statics : static_env) (hp : heap)
    (rd : read_record) : state :=
  State e vars (rec_closures handlers def_vars [] ++ []) statics hp rd.

(* What the closures of the group make of an exit. *)
Lemma group_apply (handlers : list (continuation * continuation_handler))
    (def_vars : env) (w : exit_world) :
  apply_cont_value
    (resolve (exit_cont w) (rec_closures handlers def_vars [] ++ []))
    (exit_values w) (exit_statics w) (exit_heap w) (exit_reads w)
  = match lookup (exit_cont w) handlers with
    | Some (Handler params metadata handler) =>
      match handler_start params metadata def_vars w with
      | Some hv =>
        Step
          (under_group handlers def_vars handler hv (exit_statics w)
             (exit_heap w) (exit_reads w))
      | None => Undefined
      end
    | None => Exit (exit_cont w) (exit_values w) (exit_heap w) (exit_reads w)
    end.
Proof.
  rewrite resolve_rec_closures.
  destruct (lookup (exit_cont w) handlers) as [[params metadata handler] | ];
    [ | reflexivity ].
  unfold handler_start, under_group. simpl.
  destruct
    (kinds_eqb (map kind_of_value (exit_values w)) (hm_params_kinds metadata));
    [ | reflexivity ].
  destruct
    (values_of_subkinds (exit_statics w) (exit_values w)
       (hm_params_subkinds metadata));
    [ | reflexivity ].
  simpl.
  destruct (bind_params params (exit_values w) def_vars); reflexivity.
Qed.

(* Where the term run alone exits, the run from the closures of the
   group ends as the handler of the continuation of the exit does,
   run from those closures; it leaves there if the continuation is
   not of the group. *)
Lemma under_group_ends
    (handlers : list (continuation * continuation_handler)) (def_vars : env)
    (e : expr) (vars : env) (statics : static_env) (hp : heap)
    (rd : read_record) (w : exit_world) (o : ending) :
  code_closed e = true ->
  static_code_closed statics ->
  exits_world (alone e vars statics hp rd) w ->
  ends (under_group handlers def_vars e vars statics hp rd) o
  <-> match lookup (exit_cont w) handlers with
      | Some (Handler params metadata handler) =>
        match handler_start params metadata def_vars w with
        | Some hv =>
          ends
            (under_group handlers def_vars handler hv (exit_statics w)
               (exit_heap w) (exit_reads w))
            o
        | None => o = Fails
        end
      | None => o = Leaves w
      end.
Proof.
  intros Hcode Hstatics Hw. unfold under_group at 1.
  rewrite (under_ends _ e vars statics hp rd w o Hcode Hstatics Hw),
    group_apply.
  destruct (lookup (exit_cont w) handlers) as [[params metadata handler] | ].
  - destruct (handler_start params metadata def_vars w); reflexivity.
  - simpl. rewrite world_eta. reflexivity.
Qed.

(* How a group ends after an exit of its body or of one of its
   handlers. The exit is that of the group where its continuation is
   not of the group. Otherwise the handler of that continuation runs
   alone from the world of the exit: the group goes wrong where the
   handler does not start or goes wrong, and where the handler exits
   the group ends after that exit in the same way. *)
Inductive group_ends (handlers : list (continuation * continuation_handler))
    (def_vars : env) : exit_world -> ending -> Prop :=
  | Group_leaves (w : exit_world) :
    lookup (exit_cont w) handlers = None ->
    group_ends handlers def_vars w (Leaves w)
  | Group_no_start (w : exit_world) (params : list variable)
      (metadata : handler_metadata) (handler : expr) :
    lookup (exit_cont w) handlers = Some (Handler params metadata handler) ->
    handler_start params metadata def_vars w = None ->
    group_ends handlers def_vars w Fails
  | Group_wrong (w : exit_world) (params : list variable)
      (metadata : handler_metadata) (handler : expr) (hv : env) :
    lookup (exit_cont w) handlers = Some (Handler params metadata handler) ->
    handler_start params metadata def_vars w = Some hv ->
    behaves (alone handler hv (exit_statics w) (exit_heap w) (exit_reads w))
      Goes_wrong ->
    group_ends handlers def_vars w Fails
  | Group_step (w w' : exit_world) (params : list variable)
      (metadata : handler_metadata) (handler : expr) (hv : env) (o : ending) :
    lookup (exit_cont w) handlers = Some (Handler params metadata handler) ->
    handler_start params metadata def_vars w = Some hv ->
    exits_world
      (alone handler hv (exit_statics w) (exit_heap w) (exit_reads w)) w' ->
    group_ends handlers def_vars w' o ->
    group_ends handlers def_vars w o.

(* An exit by a continuation that is not of the group is the exit of
   the group. *)
Lemma group_leaves_inv (handlers : list (continuation * continuation_handler))
    (def_vars : env) (w : exit_world) (o : ending) :
  group_ends handlers def_vars w o ->
  lookup (exit_cont w) handlers = None ->
  o = Leaves w.
Proof.
  intros Hgroup Hlookup.
  destruct Hgroup
    as [w Hl | w params metadata handler Hl _
        | w params metadata handler hv Hl _ _
        | w w' params metadata handler hv o Hl _ _ _];
    [ reflexivity | | | ]; rewrite Hl in Hlookup; discriminate Hlookup.
Qed.

(* A term run from the closures of the group ends as the group does
   after the exit of the term run alone. *)
Lemma group_ends_under (handlers : list (continuation * continuation_handler))
    (def_vars : env) (w : exit_world) (o : ending) :
  group_ends handlers def_vars w o ->
  ∀ (e : expr) (vars : env) (statics : static_env) (hp : heap)
    (rd : read_record),
    forallb (fun '(_, h) => handler_code_closed h) handlers = true ->
    code_closed e = true ->
    static_code_closed statics ->
    exits_world (alone e vars statics hp rd) w ->
    ends (under_group handlers def_vars e vars statics hp rd) o.
Proof.
  intros Hgroup.
  induction Hgroup
    as [w Hlookup | w params metadata handler Hlookup Hstart
        | w params metadata handler hv Hlookup Hstart Hwrong
        | w w' params metadata handler hv o Hlookup Hstart Hw' Hgroup IH];
    intros e vars statics hp rd Hhandlers Hcode Hstatics Hw;
    apply
      (proj2
         (under_group_ends handlers def_vars e vars statics hp rd w _ Hcode
            Hstatics Hw));
    rewrite Hlookup.
  - reflexivity.
  - rewrite Hstart. reflexivity.
  - rewrite Hstart.
    exact
      (under_wrong_alone _ handler hv _ _ _
         (lookup_forallb handler_code_closed _ _ handlers Hhandlers Hlookup)
         (exits_statics_closed e vars statics hp rd w Hcode Hstatics Hw)
         Hwrong).
  - rewrite Hstart.
    exact
      (IH handler hv _ _ _ Hhandlers
         (lookup_forallb handler_code_closed _ _ handlers Hhandlers Hlookup)
         (exits_statics_closed e vars statics hp rd w Hcode Hstatics Hw) Hw').
Qed.

(* Where a term run from the closures of the group ends, the term run
   alone went wrong, or it exited and the group ended after that
   exit. By induction on the number of steps: the handler that the
   exit starts ends in fewer. *)
Lemma under_group_ended
    (handlers : list (continuation * continuation_handler)) (def_vars : env) :
  forallb (fun '(_, h) => handler_code_closed h) handlers = true ->
  ∀ (bound n : nat) (e : expr) (vars : env) (statics : static_env)
    (hp : heap) (rd : read_record) (o : ending),
    n < bound ->
    code_closed e = true ->
    static_code_closed statics ->
    ends_at n (under_group handlers def_vars e vars statics hp rd) o ->
    (behaves (alone e vars statics hp rd) Goes_wrong ∧ o = Fails)
    ∨ ∃ w : exit_world,
        exits_world (alone e vars statics hp rd) w
        ∧ group_ends handlers def_vars w o.
Proof.
  intros Hhandlers bound.
  induction bound as [ | bound IH];
    intros n e vars statics hp rd o Hn Hcode Hstatics Hat; [ lia | ].
  assert (Ho : ends (under_group handlers def_vars e vars statics hp rd) o)
    by (apply (proj2 (ends_ends_at _ o)); exists n; exact Hat).
  destruct (under_ended _ e vars statics hp rd o Hcode Hstatics Ho)
    as [Hwrong | [w Hw]].
  - left. split; [ exact Hwrong | ].
    exact
      (ends_unique _ o Fails Ho
         (under_wrong_alone _ e vars statics hp rd Hcode Hstatics Hwrong)).
  - right. exists w. split; [ exact Hw | ].
    pose proof
      (proj1
         (under_group_ends handlers def_vars e vars statics hp rd w o Hcode
            Hstatics Hw)
         Ho)
      as Hafter.
    revert Hafter.
    destruct (lookup (exit_cont w) handlers)
      as [[params metadata handler] | ] eqn:Hlookup;
      [ | intros ->; exact (Group_leaves handlers def_vars w Hlookup) ].
    destruct (handler_start params metadata def_vars w) as [hv | ] eqn:Hstart;
      [ intros _
      | intros ->;
        exact
          (Group_no_start handlers def_vars w params metadata handler Hlookup
             Hstart) ].
    (* The handler run from the closures ends in fewer steps. *)
    pose proof Hw as (m & last & Hrun & Hstep & Hst).
    destruct
      (exit_under (rec_closures handlers def_vars [] ++ []) e vars statics hp
         rd m last _ _ _ _ Hcode Hstatics Hrun Hstep)
      as (last' & Hrun' & _ & Hstep').
    rewrite Hst, group_apply, Hlookup, Hstart in Hstep'.
    assert (Hnext :
      run (m + 1) (under_group handlers def_vars e vars statics hp rd)
      = Step
          (under_group handlers def_vars handler hv (exit_statics w)
             (exit_heap w) (exit_reads w))).
    { rewrite run_add. unfold under_group at 1. rewrite Hrun'. simpl.
      rewrite Hstep'. reflexivity. }
    destruct (ends_at_run (m + 1) n _ _ o Hnext Hat) as [Hle Hat'].
    assert (Hless : n - (m + 1) < bound) by lia.
    destruct
      (IH (n - (m + 1)) handler hv (exit_statics w) (exit_heap w)
         (exit_reads w) o Hless
         (lookup_forallb handler_code_closed _ _ handlers Hhandlers Hlookup)
         (exits_statics_closed e vars statics hp rd w Hcode Hstatics Hw) Hat')
      as [[Hwrong ->] | (w' & Hw' & Hgroup)].
    + exact
        (Group_wrong handlers def_vars w params metadata handler hv Hlookup
           Hstart Hwrong).
    + exact
        (Group_step handlers def_vars w w' params metadata handler hv o
           Hlookup Hstart Hw' Hgroup).
Qed.

(* A group of which a handler binds something static goes wrong. *)
Lemma let_cont_recursive_statics_wrong
    (handlers : list (continuation * continuation_handler)) (body : expr)
    (vars : env) (statics : static_env) (hp : heap) (rd : read_record) :
  handlers_bind_statics handlers = true ->
  behaves (alone (Let_cont_recursive handlers body) vars statics hp rd)
    Goes_wrong.
Proof.
  intros Hbind. apply step_undefined_wrong. unfold alone.
  rewrite step_let_cont_recursive, Hbind. reflexivity.
Qed.

(* A recursive [Let_cont] run alone: it ends as its body goes wrong,
   or as the group ends after the exit of its body. *)
Lemma let_cont_recursive_alone
    (handlers : list (continuation * continuation_handler)) (body : expr)
    (vars : env) (statics : static_env) (hp : heap) (rd : read_record) :
  code_closed (Let_cont_recursive handlers body) = true ->
  static_code_closed statics ->
  handlers_bind_statics handlers = false ->
  ∀ o : ending,
    ends (alone (Let_cont_recursive handlers body) vars statics hp rd) o
    <-> (behaves (alone body vars statics hp rd) Goes_wrong ∧ o = Fails)
        ∨ ∃ w : exit_world,
            exits_world (alone body vars statics hp rd) w
            ∧ group_ends handlers vars w o.
Proof.
  intros Hcode Hstatics Hbind o. simpl in Hcode.
  apply andb_true_iff in Hcode. destruct Hcode as [Hhandlers Hbody].
  assert (Hstep :
    ends (alone (Let_cont_recursive handlers body) vars statics hp rd) o
    <-> ends (under_group handlers vars body vars statics hp rd) o).
  { apply (ends_run 1). unfold alone.
    rewrite run_succ, step_let_cont_recursive, Hbind. reflexivity. }
  rewrite Hstep. split.
  - intros Ho. destruct (proj1 (ends_ends_at _ o) Ho) as [n Hat].
    exact
      (under_group_ended handlers vars Hhandlers (S n) n body vars statics hp
         rd o (Nat.lt_succ_diag_r n) Hbody Hstatics Hat).
  - intros [[Hwrong ->] | (w & Hw & Hgroup)].
    + exact (under_wrong_alone _ body vars statics hp rd Hbody Hstatics Hwrong).
    + exact
        (group_ends_under handlers vars w o Hgroup body vars statics hp rd
           Hhandlers Hbody Hstatics Hw).
Qed.

(* An exit of the body or of a handler from which the group goes on
   as the rules suppose: its world is in range and its static code is
   closed, and a handler of the group that starts on it starts under
   its environment, with a valuation that keeps what the place of the
   [Let_cont] knew. *)
Definition entered (good : Typing_env.t -> static_env -> env -> Prop)
    (tenv : Typing_env.t) (target : continuation -> option Typing_env.t)
    (handlers : list (continuation * continuation_handler)) (def_vars : env)
    (w : exit_world) : Prop :=
  static_code_closed (exit_statics w)
  ∧ forallb value_in_range (exit_values w) = true
  ∧ statics_in_range (exit_statics w)
  ∧ heap_in_range (exit_heap w)
  ∧ ∀ (params : list variable) (metadata : handler_metadata) (handler : expr)
      (hv : env),
      lookup (exit_cont w) handlers = Some (Handler params metadata handler) ->
      handler_start params metadata def_vars w = Some hv ->
      ∃ (target_env : Typing_env.t) (valuation : env),
        target (exit_cont w) = Some target_env
        ∧ starts (within good tenv def_vars) target_env (exit_statics w) hv
            valuation.

(* An exit of the body is one. *)
Lemma entered_body (good : Typing_env.t -> static_env -> env -> Prop)
    (tenv : Typing_env.t) (target : continuation -> option Typing_env.t)
    (handlers : list (continuation * continuation_handler)) (body : expr)
    (vars : env) (statics : static_env) (hp : heap) (rd : read_record)
    (valuation : env) (w : exit_world) :
  entries_admit good tenv target handlers body ->
  code_closed body = true ->
  starts good tenv statics vars valuation ->
  static_code_closed statics ->
  start_in_range body vars statics hp ->
  exits_world (alone body vars statics hp rd) w ->
  entered good tenv target handlers vars w.
Proof.
  intros Hentries Hcode Hstart Hstatics Hrange Hw.
  destruct
    (exits_in_range _ w
       (proj1 (start_in_range_alone body vars statics hp rd) Hrange) Hw)
    as (Hvalues & Hstatics_w & Hheap_w).
  split; [ exact (exits_statics_closed body vars statics hp rd w Hcode
                    Hstatics Hw) | ].
  split; [ exact Hvalues | ]. split; [ exact Hstatics_w | ].
  split; [ exact Hheap_w | ].
  intros params metadata handler hv Hlookup Hhs.
  destruct (handler_start_some params metadata vars w hv Hhs)
    as (Hkinds & Hsubkinds & Hbind).
  destruct (Hentries (exit_cont w) params metadata handler Hlookup)
    as [Hbody _].
  destruct Hstart as (Hbound & Hsat & Hagrees & Hgood).
  pose proof
    (Hbody vars [] vars statics hp rd w hv valuation eq_refl
       (conj Hbound
          (conj Hsat (conj Hagrees (conj Hgood (conj Hsat Hagrees)))))
       Hstatics Hrange Hw eq_refl Hkinds Hsubkinds Hbind)
    as Hadmit.
  revert Hadmit.
  destruct (target (exit_cont w)) as [target_env | ]; [ | intros [] ].
  intros [valuation' Hstart']. exists target_env, valuation'.
  split; [ reflexivity | exact Hstart' ].
Qed.

(* The handler that starts on such an exit starts as the judgements
   of the handlers ask. *)
Lemma entered_start (good : Typing_env.t -> static_env -> env -> Prop)
    (tenv : Typing_env.t) (target : continuation -> option Typing_env.t)
    (handlers : list (continuation * continuation_handler)) (def_vars : env)
    (w : exit_world) (params : list variable) (metadata : handler_metadata)
    (handler : expr) (hv : env) :
  forallb (fun '(_, h) => handler_numbers_in_range h) handlers = true ->
  env_in_range def_vars ->
  entered good tenv target handlers def_vars w ->
  lookup (exit_cont w) handlers = Some (Handler params metadata handler) ->
  handler_start params metadata def_vars w = Some hv ->
  ∃ (target_env : Typing_env.t) (valuation : env),
    target (exit_cont w) = Some target_env
    ∧ starts (within good tenv def_vars) target_env (exit_statics w) hv
        valuation
    ∧ static_code_closed (exit_statics w)
    ∧ start_in_range handler hv (exit_statics w) (exit_heap w).
Proof.
  intros Hnumbers Hvars
    (Hstatics & Hvalues & Hstatics_range & Hheap & Hstarts) Hlookup Hstart.
  destruct (Hstarts params metadata handler hv Hlookup Hstart)
    as (target_env & valuation & Htarget & Hstart_h).
  exists target_env, valuation. split; [ exact Htarget | ].
  split; [ exact Hstart_h | ]. split; [ exact Hstatics | ].
  destruct (handler_start_some params metadata def_vars w hv Hstart)
    as (_ & _ & Hbind).
  split;
    [ exact (lookup_forallb handler_numbers_in_range _ _ handlers Hnumbers
               Hlookup) | ].
  split;
    [ exact (bind_params_in_range params (exit_values w) def_vars hv Hvalues
               Hvars Hbind) | ].
  split; [ exact Hstatics_range | exact Hheap ].
Qed.

(* An exit of that handler is one again. *)
Lemma entered_next (good : Typing_env.t -> static_env -> env -> Prop)
    (tenv : Typing_env.t) (target : continuation -> option Typing_env.t)
    (handlers : list (continuation * continuation_handler)) (body : expr)
    (def_vars : env) (w : exit_world) (params : list variable)
    (metadata : handler_metadata) (handler : expr) (hv : env)
    (w' : exit_world) :
  entries_admit good tenv target handlers body ->
  forallb (fun '(_, h) => handler_code_closed h) handlers = true ->
  forallb (fun '(_, h) => handler_numbers_in_range h) handlers = true ->
  env_in_range def_vars ->
  entered good tenv target handlers def_vars w ->
  lookup (exit_cont w) handlers = Some (Handler params metadata handler) ->
  handler_start params metadata def_vars w = Some hv ->
  exits_world (alone handler hv (exit_statics w) (exit_heap w) (exit_reads w))
    w' ->
  entered good tenv target handlers def_vars w'.
Proof.
  intros Hentries Hclosed Hnumbers Hvars Hentered Hlookup Hstart Hw'.
  destruct
    (entered_start good tenv target handlers def_vars w params metadata
       handler hv Hnumbers Hvars Hentered Hlookup Hstart)
    as (target_env & valuation & Htarget & Hstart_h & Hstatics & Hrange).
  destruct
    (exits_in_range _ w'
       (proj1 (start_in_range_alone handler hv _ _ (exit_reads w)) Hrange)
       Hw')
    as (Hvalues' & Hstatics_range' & Hheap').
  pose proof (lookup_forallb handler_code_closed _ _ handlers Hclosed Hlookup)
    as Hcode.
  split; [ exact (exits_statics_closed handler hv _ _ _ w' Hcode Hstatics
                    Hw') | ].
  split; [ exact Hvalues' | ]. split; [ exact Hstatics_range' | ].
  split; [ exact Hheap' | ].
  intros params' metadata' handler' hv' Hlookup' Hstart'.
  destruct (handler_start_some params' metadata' def_vars w' hv' Hstart')
    as (Hkinds & Hsubkinds & Hbind').
  destruct (handler_start_some params metadata def_vars w hv Hstart)
    as (_ & _ & Hbind).
  destruct (Hentries (exit_cont w') params' metadata' handler' Hlookup')
    as [_ Hfrom].
  pose proof
    (Hfrom (exit_cont w) params metadata handler target_env Hlookup Htarget
       def_vars (exit_values w) hv (exit_statics w) (exit_heap w)
       (exit_reads w) w' hv' valuation Hbind Hstart_h Hstatics Hrange Hw'
       eq_refl Hkinds Hsubkinds Hbind')
    as Hadmit.
  revert Hadmit.
  destruct (target (exit_cont w')) as [target_env' | ]; [ | intros [] ].
  intros [valuation' Hstart_h']. exists target_env', valuation'.
  split; [ reflexivity | exact Hstart_h' ].
Qed.

(* Where the answers answer an exit that is not of the group by an
   exit that the rebuilt group catches, they give it every answer:
   they avoid the continuations that the rebuilt group binds. *)
Lemma group_caught_all (after : answers)
    (handlers handlers' : list (continuation * continuation_handler))
    (def_vars : env) (w w' : exit_world) (h' : continuation_handler) :
  (∀ k : continuation, lookup k handlers = None -> lookup k handlers' = None)
  ->
  (∀ k : continuation, lookup k handlers' <> None -> answers_avoid k after) ->
  lookup (exit_cont w) handlers = None ->
  after def_vars w (Leaves w') ->
  lookup (exit_cont w') handlers' = Some h' ->
  ∀ o : ending, after def_vars w o.
Proof.
  intros Hnone Havoid Hlookup Hafter Hlookup' o.
  assert (Hbound : lookup (exit_cont w') handlers' <> None)
    by (rewrite Hlookup'; discriminate).
  apply (Havoid (exit_cont w') Hbound def_vars w w');
    [ | exact Hafter | reflexivity ].
  intros Heq. rewrite Heq in Hlookup.
  rewrite (Hnone _ Hlookup) in Hlookup'. discriminate Hlookup'.
Qed.

(* So they permit however the rebuilt group ends after that exit, ... *)
Lemma group_outside_answers (after : answers)
    (handlers handlers' : list (continuation * continuation_handler))
    (def_vars : env) (w w' : exit_world) (o : ending) :
  (∀ k : continuation, lookup k handlers = None -> lookup k handlers' = None)
  ->
  (∀ k : continuation, lookup k handlers' <> None -> answers_avoid k after) ->
  lookup (exit_cont w) handlers = None ->
  after def_vars w (Leaves w') ->
  group_ends handlers' def_vars w' o ->
  after def_vars w o.
Proof.
  intros Hnone Havoid Hlookup Hafter Hgroup.
  pose proof
    (group_caught_all after handlers handlers' def_vars w w') as Hall.
  destruct Hgroup
    as [w' Hl | w' params metadata handler Hl _
        | w' params metadata handler hv Hl _ _
        | w' w'' params metadata handler hv o Hl _ _ _].
  - exact Hafter.
  - exact (Hall _ Hnone Havoid Hlookup Hafter Hl Fails).
  - exact (Hall _ Hnone Havoid Hlookup Hafter Hl Fails).
  - exact (Hall _ Hnone Havoid Hlookup Hafter Hl o).
Qed.

(* ... and where they do not let the rebuilt term fail there, the
   rebuilt group leaves by that exit. *)
Lemma group_outside_leaves (after : answers)
    (handlers handlers' : list (continuation * continuation_handler))
    (def_vars : env) (w w' : exit_world) :
  (∀ k : continuation, lookup k handlers = None -> lookup k handlers' = None)
  ->
  (∀ k : continuation, lookup k handlers' <> None -> answers_avoid k after) ->
  lookup (exit_cont w) handlers = None ->
  after def_vars w (Leaves w') ->
  ~ after def_vars w Fails ->
  group_ends handlers' def_vars w' (Leaves w').
Proof.
  intros Hnone Havoid Hlookup Hafter Hnot. apply Group_leaves.
  destruct (lookup (exit_cont w') handlers') as [h' | ] eqn:Hlookup';
    [ exfalso | reflexivity ].
  apply Hnot.
  exact
    (group_caught_all after handlers handlers' def_vars w w' h' Hnone Havoid
       Hlookup Hafter Hlookup' Fails).
Qed.

(* THE WAY UP, after an exit by a continuation of the group from
   which both groups go on: where the rebuilt group ends, the group
   goes wrong, or it leaves and the answers permit how the rebuilt
   group ended. *)
Lemma group_rebuilt_ends (good : Typing_env.t -> static_env -> env -> Prop)
    (tenv : Typing_env.t) (target : continuation -> option Typing_env.t)
    (after : answers)
    (handlers handlers' : list (continuation * continuation_handler))
    (body : expr) (def_vars : env) :
  forallb (fun '(_, h) => handler_code_closed h) handlers = true ->
  forallb (fun '(_, h) => handler_numbers_in_range h) handlers = true ->
  env_in_range def_vars ->
  (∀ k : continuation, lookup k handlers = None -> lookup k handlers' = None)
  ->
  (∀ k : continuation, lookup k handlers' <> None -> answers_avoid k after) ->
  (∀ (k : continuation) (params : list variable) (metadata : handler_metadata)
     (handler : expr),
    lookup k handlers = Some (Handler params metadata handler) ->
    target k <> None ->
    answers_stable params after) ->
  entries_admit good tenv target handlers body ->
  handlers_rebuilt good target (answers_same_among (map fst handlers) after)
    handlers handlers' ->
  ∀ (w : exit_world) (o' : ending),
    group_ends handlers' def_vars w o' ->
    ∀ (params : list variable) (metadata : handler_metadata) (handler : expr),
      lookup (exit_cont w) handlers = Some (Handler params metadata handler) ->
      entered good tenv target handlers def_vars w ->
      group_ends handlers def_vars w Fails
      ∨ ∃ wf : exit_world,
          group_ends handlers def_vars w (Leaves wf) ∧ after def_vars wf o'.
Proof.
  intros Hclosed Hnumbers Hvars Hnone Havoid Hstables Hentries Hrebuilt w o'
    Hgroup'.
  induction Hgroup'
    as [w Hlookup' | w params' metadata' handler' Hlookup' Hstart'
        | w params' metadata' handler' hv' Hlookup' Hstart' Hwrong'
        | w w1' params' metadata' handler' hv' o' Hlookup' Hstart' Hw1'
            Hgroup1' IH];
    intros params metadata handler Hlookup Hentered;
    (destruct (handler_start params metadata def_vars w) as [hv | ] eqn:Hstart;
     [ | left;
         exact
           (Group_no_start handlers def_vars w params metadata handler Hlookup
              Hstart) ]);
    destruct
      (entered_start good tenv target handlers def_vars w params metadata
         handler hv Hnumbers Hvars Hentered Hlookup Hstart)
      as (target_env & valuation & Htarget & Hstart_h & Hstatics_w
          & Hrange_h);
    destruct
      (Hrebuilt (exit_cont w) params metadata handler target_env Hlookup
         Htarget)
      as (handler0 & Hlookup0 & Hhandler);
    rewrite Hlookup0 in Hlookup'.
  - discriminate Hlookup'.
  - injection Hlookup' as <- <- <-. rewrite Hstart in Hstart'.
    discriminate Hstart'.
  - injection Hlookup' as <- <- <-. rewrite Hstart in Hstart'.
    injection Hstart' as <-.
    destruct
      (Hhandler hv (exit_statics w) (exit_heap w) (exit_reads w) valuation
         (starts_weaker _ good _ _ _ _ (fun H => proj1 H) Hstart_h) Hstatics_w
         Hrange_h)
      as [_ Hends].
    destruct (handler_start_some params metadata def_vars w hv Hstart)
      as (_ & _ & Hbind).
    assert (Hhas : target (exit_cont w) <> None)
      by (rewrite Htarget; discriminate).
    pose proof (Hstables _ _ _ _ Hlookup Hhas) as Hstable.
    destruct (Hends Fails Hwrong') as [Hwrong | (w1 & Hw1 & HA)].
    + left.
      exact
        (Group_wrong handlers def_vars w params metadata handler hv Hlookup
           Hstart Hwrong).
    + destruct (lookup (exit_cont w1) handlers) as [h1 | ] eqn:Hlookup1.
      * pose proof (proj1 (same_among_in handlers after hv w1 Fails h1
                             Hlookup1) HA) as Heq.
        discriminate Heq.
      * pose proof (proj1 (same_among_out handlers after hv w1 Fails
                             Hlookup1) HA) as HA'.
        right. exists w1. split.
        -- exact
             (Group_step handlers def_vars w w1 params metadata handler hv
                (Leaves w1) Hlookup Hstart Hw1
                (Group_leaves handlers def_vars w1 Hlookup1)).
        -- exact (proj1 (Hstable def_vars hv (exit_values w) Hbind w1 Fails)
                    HA').
  - injection Hlookup' as <- <- <-. rewrite Hstart in Hstart'.
    injection Hstart' as <-.
    destruct
      (Hhandler hv (exit_statics w) (exit_heap w) (exit_reads w) valuation
         (starts_weaker _ good _ _ _ _ (fun H => proj1 H) Hstart_h) Hstatics_w
         Hrange_h)
      as [_ Hends].
    destruct (handler_start_some params metadata def_vars w hv Hstart)
      as (_ & _ & Hbind).
    assert (Hhas : target (exit_cont w) <> None)
      by (rewrite Htarget; discriminate).
    pose proof (Hstables _ _ _ _ Hlookup Hhas) as Hstable.
    destruct (Hends (Leaves w1') Hw1') as [Hwrong | (w1 & Hw1 & HA)].
    + left.
      exact
        (Group_wrong handlers def_vars w params metadata handler hv Hlookup
           Hstart Hwrong).
    + pose proof
        (entered_next good tenv target handlers body def_vars w params
           metadata handler hv w1 Hentries Hclosed Hnumbers Hvars Hentered
           Hlookup Hstart Hw1)
        as Hentered1.
      destruct (lookup (exit_cont w1) handlers)
        as [[params1 metadata1 handler1] | ] eqn:Hlookup1.
      * pose proof (proj1 (same_among_in handlers after hv w1 (Leaves w1') _
                             Hlookup1) HA) as Heq.
        injection Heq as ->.
        destruct (IH params1 metadata1 handler1 Hlookup1 Hentered1)
          as [Hfails | (wf & Hgroup & Hafter)].
        -- left.
           exact
             (Group_step handlers def_vars w w1 params metadata handler hv
                Fails Hlookup Hstart Hw1 Hfails).
        -- right. exists wf. split; [ | exact Hafter ].
           exact
             (Group_step handlers def_vars w w1 params metadata handler hv
                (Leaves wf) Hlookup Hstart Hw1 Hgroup).
      * pose proof (proj1 (same_among_out handlers after hv w1 (Leaves w1')
                             Hlookup1) HA) as HA'.
        pose proof (proj1 (Hstable def_vars hv (exit_values w) Hbind w1
                             (Leaves w1')) HA') as HA''.
        right. exists w1. split.
        -- exact
             (Group_step handlers def_vars w w1 params metadata handler hv
                (Leaves w1) Hlookup Hstart Hw1
                (Group_leaves handlers def_vars w1 Hlookup1)).
        -- exact
             (group_outside_answers after handlers handlers' def_vars w1 w1'
                o' Hnone Havoid Hlookup1 HA'' Hgroup1').
Qed.

(* THE WAY UP, the other part: where the group leaves, by an exit
   that the answers answer and do not let the rebuilt term fail at,
   the rebuilt group ends. *)
Lemma group_rebuilt_progress
    (good : Typing_env.t -> static_env -> env -> Prop) (tenv : Typing_env.t)
    (target : continuation -> option Typing_env.t) (after : answers)
    (handlers handlers' : list (continuation * continuation_handler))
    (body : expr) (def_vars : env) :
  forallb (fun '(_, h) => handler_code_closed h) handlers = true ->
  forallb (fun '(_, h) => handler_numbers_in_range h) handlers = true ->
  env_in_range def_vars ->
  (∀ k : continuation, lookup k handlers = None -> lookup k handlers' = None)
  ->
  (∀ k : continuation, lookup k handlers' <> None -> answers_avoid k after) ->
  (∀ (k : continuation) (params : list variable) (metadata : handler_metadata)
     (handler : expr),
    lookup k handlers = Some (Handler params metadata handler) ->
    target k <> None ->
    answers_stable params after) ->
  entries_admit good tenv target handlers body ->
  handlers_rebuilt good target (answers_same_among (map fst handlers) after)
    handlers handlers' ->
  ∀ (w : exit_world) (o : ending),
    group_ends handlers def_vars w o ->
    ∀ wf : exit_world,
      o = Leaves wf ->
      entered good tenv target handlers def_vars w ->
      (∃ o0 : ending, after def_vars wf o0) ->
      ~ after def_vars wf Fails ->
      ∃ o' : ending, group_ends handlers' def_vars w o'.
Proof.
  intros Hclosed Hnumbers Hvars Hnone Havoid Hstables Hentries Hrebuilt w o
    Hgroup.
  induction Hgroup
    as [w Hlookup | w params metadata handler Hlookup Hstart
        | w params metadata handler hv Hlookup Hstart Hwrong
        | w w1 params metadata handler hv o Hlookup Hstart Hw1 Hgroup1 IH];
    intros wf Heq Hentered Hsome Hnot.
  - exists (Leaves w).
    exact (Group_leaves handlers' def_vars w (Hnone _ Hlookup)).
  - discriminate Heq.
  - discriminate Heq.
  - subst o.
    destruct
      (entered_start good tenv target handlers def_vars w params metadata
         handler hv Hnumbers Hvars Hentered Hlookup Hstart)
      as (target_env & valuation & Htarget & Hstart_h & Hstatics_w
          & Hrange_h).
    destruct
      (Hrebuilt (exit_cont w) params metadata handler target_env Hlookup
         Htarget)
      as (handler' & Hlookup' & Hhandler).
    destruct
      (Hhandler hv (exit_statics w) (exit_heap w) (exit_reads w) valuation
         (starts_weaker _ good _ _ _ _ (fun H => proj1 H) Hstart_h) Hstatics_w
         Hrange_h)
      as [Hprogress Hends].
    destruct (handler_start_some params metadata def_vars w hv Hstart)
      as (_ & _ & Hbind).
    assert (Hhas : target (exit_cont w) <> None)
      by (rewrite Htarget; discriminate).
    pose proof (Hstables _ _ _ _ Hlookup Hhas) as Hstable.
    pose proof
      (entered_next good tenv target handlers body def_vars w params metadata
         handler hv w1 Hentries Hclosed Hnumbers Hvars Hentered Hlookup Hstart
         Hw1)
      as Hentered1.
    destruct (lookup (exit_cont w1) handlers)
      as [[params1 metadata1 handler1] | ] eqn:Hlookup1.
    + (* The handler leaves by a continuation of the group. *)
      destruct (Hprogress w1 Hw1) as [oh Hoh].
      { exists (Leaves w1).
        exact (proj2 (same_among_in handlers after hv w1 (Leaves w1) _
                        Hlookup1) eq_refl). }
      { intros HF.
        pose proof (proj1 (same_among_in handlers after hv w1 Fails _
                             Hlookup1) HF) as H.
        discriminate H. }
      destruct (Hends oh Hoh) as [Hwrong | (w2 & Hw2 & HA)].
      { exfalso.
        pose proof (ends_unique _ (Leaves w1) Fails Hw1 Hwrong) as H.
        discriminate H. }
      rewrite (exits_world_unique _ _ _ Hw2 Hw1) in HA.
      pose proof (proj1 (same_among_in handlers after hv w1 oh _ Hlookup1) HA)
        as ->.
      destruct (IH wf eq_refl Hentered1 Hsome Hnot) as [o' Hgroup'].
      exists o'.
      exact
        (Group_step handlers' def_vars w w1 params metadata handler' hv o'
           Hlookup' Hstart Hoh Hgroup').
    + (* The handler leaves the group: that exit is the one of the
         group. *)
      pose proof
        (group_leaves_inv handlers def_vars w1 (Leaves wf) Hgroup1 Hlookup1)
        as Heq.
      injection Heq as ->.
      destruct (Hprogress w1 Hw1) as [oh Hoh].
      { destruct Hsome as [o0 Ho0]. exists o0.
        apply (proj2 (same_among_out handlers after hv w1 o0 Hlookup1)).
        exact (proj2 (Hstable def_vars hv (exit_values w) Hbind w1 o0) Ho0). }
      { intros HF. apply Hnot.
        exact
          (proj1 (Hstable def_vars hv (exit_values w) Hbind w1 Fails)
             (proj1 (same_among_out handlers after hv w1 Fails Hlookup1) HF)).
      }
      destruct (Hends oh Hoh) as [Hwrong | (w2 & Hw2 & HA)].
      { exfalso.
        pose proof (ends_unique _ (Leaves w1) Fails Hw1 Hwrong) as H.
        discriminate H. }
      rewrite (exits_world_unique _ _ _ Hw2 Hw1) in HA.
      pose proof
        (proj1 (Hstable def_vars hv (exit_values w) Hbind w1 oh)
           (proj1 (same_among_out handlers after hv w1 oh Hlookup1) HA))
        as HA'.
      destruct oh as [w1' | ]; [ | contradiction (Hnot HA') ].
      exists (Leaves w1').
      exact
        (Group_step handlers' def_vars w w1' params metadata handler' hv
           (Leaves w1') Hlookup' Hstart Hoh
           (group_outside_leaves after handlers handlers' def_vars w1 w1'
              Hnone Havoid Hlookup1 HA' Hnot)).
Qed.

Theorem handlers_rebuilt_in_order : handlers_rebuilt_in_order_statement.
Proof.
  intros good target after handlers handlers' Hall.
  induction Hall
    as [ | [k [params metadata handler]] [k' [params' metadata' handler']]
           handlers handlers' Hpair Hall [IHrebuilt IHnone]].
  - split;
      [ intros k params metadata handler target_env Hlookup;
        discriminate Hlookup
      | intros k _; reflexivity ].
  - destruct Hpair as (-> & -> & -> & Hpair). split.
    + intros k0 params0 metadata0 handler0 target_env Hlookup Htarget.
      revert Hlookup. simpl. destruct (Pos.eqb k0 k) eqn:Hk.
      * apply Pos.eqb_eq in Hk. subst k0. intros [= <- <- <-].
        exists handler'. split; [ reflexivity | ].
        exact (Hpair target_env Htarget).
      * intros Hlookup.
        exact (IHrebuilt k0 params0 metadata0 handler0 target_env Hlookup
                 Htarget).
    + intros k0. simpl.
      destruct (Pos.eqb k0 k); [ intros H; discriminate H | exact (IHnone k0) ].
Qed.

Theorem let_cont_rec_rebuilt : let_cont_rec_rebuilt_statement.
Proof.
  intros good tenv target after handlers handlers' body body' Hcode Hcode'
    Hbind Hnone Havoid Hstables Hentries Hbody Hrebuilt vars statics hp rd
    valuation Hstart Hstatics Hrange.
  destruct (handlers_bind_statics handlers) eqn:Hbinds.
  { apply wrong_rebuilt_here.
    exact (let_cont_recursive_statics_wrong handlers body vars statics hp rd
             Hbinds). }
  pose proof
    (let_cont_recursive_alone handlers body vars statics hp rd Hcode Hstatics
       Hbinds)
    as Hsource.
  pose proof
    (let_cont_recursive_alone handlers' body' vars statics hp rd Hcode'
       Hstatics (Hbind eq_refl))
    as Htarget.
  simpl in Hcode. apply andb_true_iff in Hcode.
  destruct Hcode as [Hclosed Hbody_closed].
  destruct Hrange as (He & Hvars & Hstatics_range & Hheap). simpl in He.
  apply andb_true_iff in He. destruct He as [Hnumbers Hbody_numbers].
  pose proof
    (conj Hbody_numbers (conj Hvars (conj Hstatics_range Hheap)))
    as Hrange_body.
  destruct (Hbody vars statics hp rd valuation Hstart Hstatics Hrange_body)
    as [Hbody_progress Hbody_ends].
  pose proof
    (entered_body good tenv target handlers body vars statics hp rd valuation)
    as Hentered.
  split.
  - (* Where the group leaves, the rebuilt group ends. *)
    intros wf Hwf [o0 Ho0] Hnot.
    destruct (proj1 (Hsource (Leaves wf)) Hwf)
      as [[_ Heq] | (w0 & Hw0 & Hgroup)]; [ discriminate Heq | ].
    pose proof
      (Hentered w0 Hentries Hbody_closed Hstart Hstatics Hrange_body Hw0)
      as Hentered0.
    destruct (lookup (exit_cont w0) handlers)
      as [[params0 metadata0 handler0] | ] eqn:Hlookup0.
    + destruct (Hbody_progress w0 Hw0) as [ob Hob].
      { exists (Leaves w0).
        exact (proj2 (same_among_in handlers after vars w0 (Leaves w0) _
                        Hlookup0) eq_refl). }
      { intros HF.
        pose proof (proj1 (same_among_in handlers after vars w0 Fails _
                             Hlookup0) HF) as H.
        discriminate H. }
      destruct (Hbody_ends ob Hob) as [Hwrong | (w & Hw & HA)].
      { exfalso.
        pose proof (ends_unique _ (Leaves w0) Fails Hw0 Hwrong) as H.
        discriminate H. }
      rewrite (exits_world_unique _ _ _ Hw Hw0) in HA.
      pose proof (proj1 (same_among_in handlers after vars w0 ob _ Hlookup0)
                    HA) as ->.
      destruct
        (group_rebuilt_progress good tenv target after handlers handlers' body
           vars Hclosed Hnumbers Hvars Hnone Havoid Hstables Hentries Hrebuilt
           w0 (Leaves wf) Hgroup wf eq_refl Hentered0 (ex_intro _ o0 Ho0) Hnot)
        as [o' Hgroup'].
      exists o'. apply (proj2 (Htarget o')). right. exists w0.
      split; [ exact Hob | exact Hgroup' ].
    + pose proof
        (group_leaves_inv handlers vars w0 (Leaves wf) Hgroup Hlookup0)
        as Heq.
      injection Heq as ->.
      destruct (Hbody_progress w0 Hw0) as [ob Hob].
      { exists o0.
        exact (proj2 (same_among_out handlers after vars w0 o0 Hlookup0) Ho0).
      }
      { intros HF. apply Hnot.
        exact (proj1 (same_among_out handlers after vars w0 Fails Hlookup0)
                 HF). }
      destruct (Hbody_ends ob Hob) as [Hwrong | (w & Hw & HA)].
      { exfalso.
        pose proof (ends_unique _ (Leaves w0) Fails Hw0 Hwrong) as H.
        discriminate H. }
      rewrite (exits_world_unique _ _ _ Hw Hw0) in HA.
      pose proof (proj1 (same_among_out handlers after vars w0 ob Hlookup0)
                    HA) as HA'.
      destruct ob as [w0' | ]; [ | contradiction (Hnot HA') ].
      exists (Leaves w0'). apply (proj2 (Htarget (Leaves w0'))). right.
      exists w0'. split; [ exact Hob | ].
      exact
        (group_outside_leaves after handlers handlers' vars w0 w0' Hnone
           Havoid Hlookup0 HA' Hnot).
  - (* Where the rebuilt group ends, the group goes wrong, or leaves
       and the answers permit that ending. *)
    intros o' Ho'.
    destruct (proj1 (Htarget o') Ho')
      as [[Hwrong' ->] | (w0' & Hw0' & Hgroup')].
    + destruct (Hbody_ends Fails Hwrong') as [Hwrong | (w0 & Hw0 & HA)].
      * left. apply (proj2 (Hsource Fails)). left.
        split; [ exact Hwrong | reflexivity ].
      * destruct (lookup (exit_cont w0) handlers) as [h0 | ] eqn:Hlookup0.
        { pose proof (proj1 (same_among_in handlers after vars w0 Fails h0
                               Hlookup0) HA) as H.
          discriminate H. }
        right. exists w0. split.
        -- apply (proj2 (Hsource (Leaves w0))). right. exists w0.
           split; [ exact Hw0 | exact (Group_leaves handlers vars w0
                                         Hlookup0) ].
        -- exact (proj1 (same_among_out handlers after vars w0 Fails
                           Hlookup0) HA).
    + destruct (Hbody_ends (Leaves w0') Hw0') as [Hwrong | (w0 & Hw0 & HA)].
      * left. apply (proj2 (Hsource Fails)). left.
        split; [ exact Hwrong | reflexivity ].
      * pose proof
          (Hentered w0 Hentries Hbody_closed Hstart Hstatics Hrange_body Hw0)
          as Hentered0.
        destruct (lookup (exit_cont w0) handlers)
          as [[params0 metadata0 handler0] | ] eqn:Hlookup0.
        -- pose proof (proj1 (same_among_in handlers after vars w0
                                (Leaves w0') _ Hlookup0) HA) as Heq.
           injection Heq as ->.
           destruct
             (group_rebuilt_ends good tenv target after handlers handlers'
                body vars Hclosed Hnumbers Hvars Hnone Havoid Hstables
                Hentries Hrebuilt w0 o' Hgroup' params0 metadata0 handler0
                Hlookup0 Hentered0)
             as [Hfails | (wf & Hgroup & Hafter)].
           ++ left. apply (proj2 (Hsource Fails)). right. exists w0.
              split; [ exact Hw0 | exact Hfails ].
           ++ right. exists wf. split; [ | exact Hafter ].
              apply (proj2 (Hsource (Leaves wf))). right. exists w0.
              split; [ exact Hw0 | exact Hgroup ].
        -- pose proof (proj1 (same_among_out handlers after vars w0
                                (Leaves w0') Hlookup0) HA) as HA'.
           right. exists w0. split.
           ++ apply (proj2 (Hsource (Leaves w0))). right. exists w0.
              split; [ exact Hw0 | exact (Group_leaves handlers vars w0
                                            Hlookup0) ].
           ++ exact
                (group_outside_answers after handlers handlers' vars w0 w0' o'
                   Hnone Havoid Hlookup0 HA' Hgroup').
Qed.

(* THE WAY DOWN, after an exit from which the group goes on: an exit
   of the group is one of the uses, if the exit of the body or of the
   handler that it is, is. *)
Definition exit_covered (good : Typing_env.t -> static_env -> env -> Prop)
    (k0 : continuation) (metadata0 : handler_metadata)
    (uses : list (Typing_env.t * list simple)) (w : exit_world) : Prop :=
  exit_cont w = k0 ->
  map kind_of_value (exit_values w) = hm_params_kinds metadata0 ->
  values_of_subkinds (exit_statics w) (exit_values w)
    (hm_params_subkinds metadata0)
  = true ->
  ∃ (use : Typing_env.t * list simple) (vars_use valuation' : env),
    use ∈ uses
    ∧ starts good (fst use) (exit_statics w) vars_use valuation'
    ∧ eval_simples vars_use (snd use) = Some (exit_values w)
    ∧ env_in_range vars_use.

Lemma group_exits_covered (good : Typing_env.t -> static_env -> env -> Prop)
    (tenv : Typing_env.t) (target : continuation -> option Typing_env.t)
    (k0 : continuation) (metadata0 : handler_metadata)
    (handlers : list (continuation * continuation_handler)) (body : expr)
    (uses : list (Typing_env.t * list simple)) (def_vars : env) :
  forallb (fun '(_, h) => handler_code_closed h) handlers = true ->
  forallb (fun '(_, h) => handler_numbers_in_range h) handlers = true ->
  env_in_range def_vars ->
  entries_admit good tenv target handlers body ->
  (∀ (k : continuation) (params : list variable) (metadata : handler_metadata)
     (handler : expr) (target_env : Typing_env.t),
    lookup k handlers = Some (Handler params metadata handler) ->
    target k = Some target_env ->
    ∀ def_vars : env,
      exits_shown (within good tenv def_vars) target_env handler k0 metadata0
        uses) ->
  ∀ (w : exit_world) (o : ending),
    group_ends handlers def_vars w o ->
    ∀ w0 : exit_world,
      o = Leaves w0 ->
      entered good tenv target handlers def_vars w ->
      exit_covered good k0 metadata0 uses w ->
      exit_covered good k0 metadata0 uses w0.
Proof.
  intros Hclosed Hnumbers Hvars Hentries Hshown w o Hgroup.
  induction Hgroup
    as [w Hlookup | w params metadata handler Hlookup Hstart
        | w params metadata handler hv Hlookup Hstart Hwrong
        | w w1 params metadata handler hv o Hlookup Hstart Hw1 Hgroup1 IH];
    intros w0 Heq Hentered Hcovered.
  - injection Heq as <-. exact Hcovered.
  - discriminate Heq.
  - discriminate Heq.
  - destruct
      (entered_start good tenv target handlers def_vars w params metadata
         handler hv Hnumbers Hvars Hentered Hlookup Hstart)
      as (target_env & valuation & Htarget & Hstart_h & Hstatics_w
          & Hrange_h).
    apply (IH w0 Heq).
    + exact
        (entered_next good tenv target handlers body def_vars w params
           metadata handler hv w1 Hentries Hclosed Hnumbers Hvars Hentered
           Hlookup Hstart Hw1).
    + intros Hk0 Hkinds0 Hsubkinds0.
      destruct
        (Hshown (exit_cont w) params metadata handler target_env Hlookup
           Htarget def_vars hv (exit_statics w) (exit_heap w) (exit_reads w)
           w1 valuation Hstart_h Hstatics_w Hrange_h Hw1 Hk0 Hkinds0
           Hsubkinds0)
        as (use & vars_use & valuation' & Hin & Hstart_use & Hrest).
      exists use, vars_use, valuation'. split; [ exact Hin | ].
      split; [ | exact Hrest ].
      exact (starts_weaker _ good _ _ _ _ (fun H => proj1 H) Hstart_use).
Qed.

Theorem let_cont_rec_exits_shown : let_cont_rec_exits_shown_statement.
Proof.
  intros good tenv target k0 metadata0 handlers body uses Hcode Hentries
    Hshown_body Hshown_handlers vars statics hp rd w0 valuation Hstart
    Hstatics Hrange Hw0 Hk0 Hkinds0 Hsubkinds0.
  destruct (handlers_bind_statics handlers) eqn:Hbinds.
  { exfalso.
    pose proof
      (ends_unique _ (Leaves w0) Fails Hw0
         (let_cont_recursive_statics_wrong handlers body vars statics hp rd
            Hbinds))
      as H.
    discriminate H. }
  destruct
    (proj1
       (let_cont_recursive_alone handlers body vars statics hp rd Hcode
          Hstatics Hbinds (Leaves w0))
       Hw0)
    as [[_ Heq] | (w & Hw & Hgroup)]; [ discriminate Heq | ].
  simpl in Hcode. apply andb_true_iff in Hcode.
  destruct Hcode as [Hclosed Hbody_closed].
  destruct Hrange as (He & Hvars & Hstatics_range & Hheap). simpl in He.
  apply andb_true_iff in He. destruct He as [Hnumbers Hbody_numbers].
  pose proof
    (conj Hbody_numbers (conj Hvars (conj Hstatics_range Hheap)))
    as Hrange_body.
  exact
    (group_exits_covered good tenv target k0 metadata0 handlers body uses vars
       Hclosed Hnumbers Hvars Hentries Hshown_handlers w (Leaves w0) Hgroup w0
       eq_refl
       (entered_body good tenv target handlers body vars statics hp rd
          valuation w Hentries Hbody_closed Hstart Hstatics Hrange_body Hw)
       (Hshown_body vars statics hp rd w valuation Hstart Hstatics Hrange_body
          Hw)
       Hk0 Hkinds0 Hsubkinds0).
Qed.

(* ======================================================================== *)
(* An exit at which every ending is permitted                               *)
(* ======================================================================== *)

Theorem answers_same_fail_any : answers_same_fail_any_statement.
Proof. intros vars w H o. discriminate H. Qed.

Theorem answers_same_at_fail_any : answers_same_at_fail_any_statement.
Proof.
  intros k after Hfail vars w. unfold answers_same_at.
  destruct (Pos.eqb (exit_cont w) k);
    [ intros H; discriminate H | exact (Hfail vars w) ].
Qed.

Theorem answers_same_among_fail_any : answers_same_among_fail_any_statement.
Proof.
  intros ks after Hfail vars w. unfold answers_same_among.
  destruct (among (exit_cont w) ks);
    [ intros H; discriminate H | exact (Hfail vars w) ].
Qed.

Theorem answers_dropping_fail_any : answers_dropping_fail_any_statement.
Proof.
  intros k mask after Hfail vars w. unfold answers_dropping.
  destruct (Pos.eqb (exit_cont w) k); apply Hfail.
Qed.

Theorem answers_through_fail_any : answers_through_fail_any_statement.
Proof.
  intros k params metadata handler after Hfail vars w.
  unfold answers_through.
  destruct (Pos.eqb (exit_cont w) k); [ | exact (Hfail vars w) ].
  intros HF o Hnumbers Hclosed. specialize (HF Hnumbers Hclosed).
  destruct (handler_start params metadata vars w) as [hv | ]; [ | exact I ].
  destruct HF as [Hwrong | (w' & Hw' & Hafter)]; [ left; exact Hwrong | ].
  right. exists w'. split; [ exact Hw' | exact (Hfail vars w' Hafter o) ].
Qed.

Theorem answers_any_at_fail_any : answers_any_at_fail_any_statement.
Proof.
  intros k after Hfail vars w. unfold answers_any_at.
  destruct (Pos.eqb (exit_cont w) k);
    [ intros _ o; exact I | exact (Hfail vars w) ].
Qed.

Theorem answers_any_at_avoid : answers_any_at_avoid_statement.
Proof.
  intros k k0 after Havoid vars w w' Hne Hafter Hk o.
  unfold answers_any_at in Hafter |- *.
  destruct (Pos.eqb (exit_cont w) k0); [ exact I | ].
  exact (Havoid vars w w' Hne Hafter Hk o).
Qed.

Theorem answers_any_at_stable : answers_any_at_stable_statement.
Proof.
  intros params k after Hstable vars handler_vars vs Hbind w o.
  unfold answers_any_at.
  destruct (Pos.eqb (exit_cont w) k); [ reflexivity | ].
  exact (Hstable vars handler_vars vs Hbind w o).
Qed.

Theorem answers_closed_fail_any : answers_closed_fail_any_statement.
Proof. intros after vars w [H | H] o; right; exact H. Qed.

Theorem answers_closed_avoid : answers_closed_avoid_statement.
Proof.
  intros k after Havoid vars w w' Hne [H | HF] Hk o;
    [ left; exact (Havoid vars w w' Hne H Hk o) | right; exact HF ].
Qed.

Theorem answers_closed_stable : answers_closed_stable_statement.
Proof.
  intros params after Hstable vars handler_vars vs Hbind w o.
  unfold answers_closed.
  rewrite (Hstable vars handler_vars vs Hbind w o),
    (Hstable vars handler_vars vs Hbind w Fails).
  reflexivity.
Qed.

Theorem answers_closed_permits : answers_closed_permits_statement.
Proof. intros after vars w o H. left. exact H. Qed.

Theorem answers_closed_same : answers_closed_same_statement.
Proof.
  intros after vars w o Hfail. split.
  - intros [H | HF]; [ exact H | exact (Hfail vars w HF o) ].
  - intros H. left. exact H.
Qed.

Theorem answers_closed_least : answers_closed_least_statement.
Proof.
  intros after after' Hpermits Hfail vars w o [H | HF].
  - exact (Hpermits vars w o H).
  - exact (Hfail vars w (Hpermits vars w Fails HF) o).
Qed.

Theorem rebuilt_answers_weaker : rebuilt_answers_weaker_statement.
Proof.
  intros good tenv after after' e e' Hweaker Hrebuilt vars statics hp rd
    valuation Hstart Hstatics Hrange.
  destruct (Hrebuilt vars statics hp rd valuation Hstart Hstatics Hrange)
    as [Hprogress Hends].
  split.
  - intros w Hw Hsome Hnot.
    destruct
      (Hweaker vars statics hp rd valuation w Hstart Hstatics Hrange Hw)
      as [Himp Hans].
    apply (Hprogress w Hw); [ exact (Hans Hsome Hnot) | ].
    intros HF. exact (Hnot (Himp Fails HF)).
  - intros o Ho.
    destruct (Hends o Ho) as [Hwrong | (w & Hw & Hafter)];
      [ left; exact Hwrong | right ].
    exists w. split; [ exact Hw | ].
    exact
      (proj1
         (Hweaker vars statics hp rd valuation w Hstart Hstatics Hrange Hw) o
         Hafter).
Qed.

Theorem rebuilt_closed : rebuilt_closed_statement.
Proof.
  intros good tenv after e e'.
  apply (rebuilt_answers_weaker good tenv after (answers_closed after)).
  intros vars statics hp rd valuation w _ _ _ _. split.
  - intros o H. left. exact H.
  - intros [o [H | HF]] Hnot;
      [ exists o; exact H | contradiction (Hnot (or_intror HF)) ].
Qed.

Theorem apply_cont_any_rebuilt : apply_cont_any_rebuilt_statement.
Proof.
  intros good tenv after ac e' Hany vars statics hp rd valuation Hstart
    Hstatics Hrange.
  pose proof (apply_cont_alone ac vars statics hp rd) as Halone.
  destruct (eval_simples vars (ac_args ac)) as [vs | ] eqn:Hvs;
    [ | apply wrong_rebuilt_here; exact (proj2 (Halone Fails) eq_refl) ].
  set (w := Exit_world (ac_continuation ac) vs statics hp rd) in *.
  assert (Hw : exits_world (alone (Apply_cont ac) vars statics hp rd) w)
    by exact (proj2 (Halone (Leaves w)) eq_refl).
  split.
  - intros w0 Hw0 _ Hnot. exfalso. apply Hnot. apply Hany.
    rewrite (exits_world_unique _ _ _ Hw0 Hw). reflexivity.
  - intros o _. right. exists w.
    split; [ exact Hw | apply Hany; reflexivity ].
Qed.

(* What the start of a handler gives, at an exit of the body of its
   [Let_cont] by its continuation from a start of the body: the
   judgement of the handler, read at the variables of the
   [Let_cont]. *)
Lemma handler_judged (good good' : Typing_env.t -> static_env -> env -> Prop)
    (tenv target : Typing_env.t) (after : answers) (k : continuation)
    (params : list variable) (metadata : handler_metadata)
    (handler handler' body : expr) (vars : env) (statics : static_env)
    (hp : heap) (rd : read_record) (valuation : env) (w : exit_world)
    (hv : env) :
  answers_stable params after ->
  exits_admit good good' tenv body k params metadata target ->
  rebuilt_under good' target after handler handler' ->
  starts good tenv statics vars valuation ->
  static_code_closed statics ->
  start_in_range body vars statics hp ->
  exits_world (alone body vars statics hp rd) w ->
  exit_cont w = k ->
  numbers_in_range handler = true ->
  static_code_closed (exit_statics w) ->
  handler_start params metadata vars w = Some hv ->
  ∀ o : ending,
    ends (alone handler' hv (exit_statics w) (exit_heap w) (exit_reads w)) o ->
    behaves (alone handler hv (exit_statics w) (exit_heap w) (exit_reads w))
      Goes_wrong
    ∨ ∃ w' : exit_world,
        exits_world
          (alone handler hv (exit_statics w) (exit_heap w) (exit_reads w)) w'
        ∧ after vars w' o
        ∧ after hv w' o.
Proof.
  intros Hstable Hadmit Hhandler Hstart Hstatics Hrange Hw Hk Hnumbers Hclosed
    Hhs o Ho.
  destruct (handler_start_some params metadata vars w hv Hhs)
    as (Hkinds & Hsubkinds & Hbind).
  destruct
    (Hadmit vars statics hp rd w hv valuation Hstart Hstatics Hrange Hw Hk
       Hkinds Hsubkinds Hbind)
    as [valuation' Hstart'].
  destruct
    (exits_in_range _ w
       (proj1 (start_in_range_alone body vars statics hp rd) Hrange) Hw)
    as (Hvalues & Hstatics_w & Hheap_w).
  destruct Hrange as (_ & Hvars & _).
  destruct
    (Hhandler hv (exit_statics w) (exit_heap w) (exit_reads w) valuation'
       Hstart' Hclosed
       (conj Hnumbers
          (conj
             (bind_params_in_range params (exit_values w) vars hv Hvalues
                Hvars Hbind)
             (conj Hstatics_w Hheap_w))))
    as [_ Hends].
  destruct (Hends o Ho) as [Hwrong | (w' & Hw' & Hafter)];
    [ left; exact Hwrong | right ].
  exists w'. split; [ exact Hw' | ].
  split; [ | exact Hafter ].
  exact (proj1 (Hstable vars hv (exit_values w) Hbind w' o) Hafter).
Qed.

Theorem let_cont_invalid_rebuilt : let_cont_invalid_rebuilt_statement.
Proof.
  intros good good' tenv target after k params metadata handler body body'
    Hcode Hfail Hstable Hadmit Hhandler Hbody.
  apply (let_cont_through_rebuilt good tenv after k params metadata handler
           body body' Hcode).
  apply
    (rebuilt_answers_weaker good tenv (answers_any_at k after)
       (answers_through k params metadata handler after) body body');
    [ | exact Hbody ].
  intros vars statics hp rd valuation w Hstart Hstatics Hrange Hw.
  unfold answers_any_at, answers_through.
  destruct (Pos.eqb (exit_cont w) k) eqn:Hk.
  2: { split; [ intros o H; exact H | intros Hsome _; exact Hsome ]. }
  apply Pos.eqb_eq in Hk.
  split; [ | intros _ _; exists Fails; exact I ].
  intros o _ Hnumbers Hclosed.
  destruct (handler_start params metadata vars w) as [hv | ] eqn:Hhs;
    [ | exact I ].
  destruct
    (handler_judged good good' tenv target after k params metadata handler
       Invalid body vars statics hp rd valuation w hv Hstable Hadmit Hhandler
       Hstart Hstatics Hrange Hw Hk Hnumbers Hclosed Hhs Fails
       (proj2 (invalid_alone hv _ _ _ Fails) eq_refl))
    as [Hwrong | (w' & Hw' & Hafter & _)]; [ left; exact Hwrong | right ].
  exists w'. split; [ exact Hw' | exact (Hfail vars w' Hafter o) ].
Qed.

Theorem let_cont_forwarded_closed : let_cont_forwarded_closed_statement.
Proof.
  intros good good' tenv target_env after k params metadata handler target
    body body' Hcode Hdistinct Hfail Hstable Hadmit Hbody Hhandler.
  apply (let_cont_through_rebuilt good tenv after k params metadata handler
           body body' Hcode).
  apply
    (rebuilt_answers_weaker good tenv
       (answers_closed (answers_forwarded k params target after))
       (answers_through k params metadata handler after) body body');
    [ | exact Hbody ].
  intros vars statics hp rd valuation w Hstart Hstatics Hrange Hw.
  unfold answers_closed, answers_forwarded, answers_through.
  destruct (Pos.eqb (exit_cont w) k) eqn:Hk.
  2: { split.
       - intros o [H | HF]; [ exact H | exact (Hfail vars w HF o) ].
       - intros [o Ho] _. exists o. left. exact Ho. }
  apply Pos.eqb_eq in Hk. split.
  2: { intros _ _.
       destruct
         (eval_simples (combine params (exit_values w) ++ vars)
            (ac_args target))
         as [vs | ];
         [ eexists; left; reflexivity | exists Fails; left; reflexivity ]. }
  intros o HA Hnumbers Hclosed.
  destruct (handler_start params metadata vars w) as [hv | ] eqn:Hhs;
    [ | exact I ].
  destruct (handler_start_some params metadata vars w hv Hhs)
    as (_ & _ & Hbind).
  (* How the application ends from the start of the handler. *)
  assert (Happ :
    ∀ o' : ending,
      ends
        (alone (Apply_cont target) hv (exit_statics w) (exit_heap w)
           (exit_reads w))
        o'
      <-> match
            eval_simples (combine params (exit_values w) ++ vars)
              (ac_args target)
          with
          | Some vs =>
            o'
            = Leaves
                (Exit_world (ac_continuation target) vs (exit_statics w)
                   (exit_heap w) (exit_reads w))
          | None => o' = Fails
          end).
  { intros o'.
    rewrite
      (apply_cont_alone target hv (exit_statics w) (exit_heap w)
         (exit_reads w) o').
    rewrite
      (eval_simples_coincide hv (combine params (exit_values w) ++ vars)
         (ac_args target));
      [ reflexivity | ].
    intros x _.
    exact (bind_params_lookup params (exit_values w) vars hv x Hdistinct
             Hbind). }
  pose proof
    (handler_judged good good' tenv target_env after k params metadata
       handler (Apply_cont target) body vars statics hp rd valuation w hv
       Hstable Hadmit Hhandler Hstart Hstatics Hrange Hw Hk Hnumbers Hclosed
       Hhs)
    as Hjudged.
  revert HA Happ.
  destruct
    (eval_simples (combine params (exit_values w) ++ vars) (ac_args target))
    as [vs | ]; intros HA Happ.
  - destruct HA as [-> | HF]; [ | discriminate HF ].
    destruct (Hjudged _ (proj2 (Happ _) eq_refl))
      as [Hwrong | (w' & Hw' & Hafter & _)]; [ left; exact Hwrong | right ].
    exists w'. split; [ exact Hw' | exact Hafter ].
  - destruct (Hjudged Fails (proj2 (Happ Fails) eq_refl))
      as [Hwrong | (w' & Hw' & Hafter & _)]; [ left; exact Hwrong | right ].
    exists w'. split; [ exact Hw' | exact (Hfail vars w' Hafter o) ].
Qed.

(* ======================================================================== *)
(* A continuation that stays: its handler accepts the values, or not        *)
(* ======================================================================== *)

(* Whether the handler accepts the values is decided, by the test of
   the machine. *)
Lemma accepts_dec (metadata : handler_metadata) (w : exit_world) :
  accepts metadata w ∨ ~ accepts metadata w.
Proof.
  unfold accepts.
  destruct
    (kinds_eqb (map kind_of_value (exit_values w)) (hm_params_kinds metadata))
    eqn:Hkinds.
  - destruct
      (values_of_subkinds (exit_statics w) (exit_values w)
         (hm_params_subkinds metadata))
      eqn:Hsubkinds.
    + left. split; [ exact (proj1 (kinds_eqb_eq _ _) Hkinds) | reflexivity ].
    + right. intros [_ H]. discriminate H.
  - right. intros [H _]. apply (kinds_eqb_eq _ _) in H.
    rewrite H in Hkinds. discriminate Hkinds.
Qed.

(* Where the machine starts the handler, the handler accepts the
   values. *)
Lemma handler_start_accepts (params : list variable)
    (metadata : handler_metadata) (vars : env) (w : exit_world) (hv : env) :
  handler_start params metadata vars w = Some hv -> accepts metadata w.
Proof.
  intros Hstart.
  destruct (handler_start_some params metadata vars w hv Hstart)
    as (Hkinds & Hsubkinds & _).
  exact (conj Hkinds Hsubkinds).
Qed.

Lemma kept_at_k (k : continuation) (metadata : handler_metadata)
    (mask : option (list bool)) (after : answers) (vars : env)
    (w : exit_world) (o : ending) :
  exit_cont w = k ->
  answers_kept_at k metadata mask after vars w o
  <-> (accepts metadata w -> o = Leaves (world_kept mask w)).
Proof.
  intros Hk. unfold answers_kept_at. rewrite Hk, Pos.eqb_refl. reflexivity.
Qed.

Lemma kept_at_other (k : continuation) (metadata : handler_metadata)
    (mask : option (list bool)) (after : answers) (vars : env)
    (w : exit_world) (o : ending) :
  exit_cont w <> k ->
  answers_kept_at k metadata mask after vars w o <-> after vars w o.
Proof.
  intros Hne. unfold answers_kept_at.
  rewrite (proj2 (Pos.eqb_neq _ _) Hne). reflexivity.
Qed.

Theorem answers_kept_at_parts : answers_kept_at_parts_statement.
Proof.
  intros k metadata mask after vars w o. split; [ | split ].
  - intros Hk Haccepts.
    rewrite (kept_at_k k metadata mask after vars w o Hk).
    split; [ intros H; exact (H Haccepts) | intros H _; exact H ].
  - intros Hk Hnot. apply (kept_at_k k metadata mask after vars w o Hk).
    intros Haccepts. contradiction (Hnot Haccepts).
  - intros Hne. exact (kept_at_other k metadata mask after vars w o Hne).
Qed.

Theorem answers_kept_at_avoid : answers_kept_at_avoid_statement.
Proof.
  intros k k0 metadata mask after Havoid vars w w' Hne Hafter Hk o.
  destruct (Pos.eq_dec (exit_cont w) k0) as [Hk0 | Hne0].
  - apply (kept_at_k k0 metadata mask after vars w o Hk0). intros Haccepts.
    pose proof
      (proj1 (kept_at_k k0 metadata mask after vars w _ Hk0) Hafter Haccepts)
      as Heq.
    injection Heq as ->. contradiction (Hne Hk).
  - apply (kept_at_other k0 metadata mask after vars w o Hne0).
    apply (kept_at_other k0 metadata mask after vars w _ Hne0) in Hafter.
    exact (Havoid vars w w' Hne Hafter Hk o).
Qed.

Theorem answers_kept_at_stable : answers_kept_at_stable_statement.
Proof.
  intros params k metadata mask after Hstable vars handler_vars vs Hbind w o.
  unfold answers_kept_at.
  destruct (Pos.eqb (exit_cont w) k); [ reflexivity | ].
  exact (Hstable vars handler_vars vs Hbind w o).
Qed.

Theorem answers_kept_at_fail_any : answers_kept_at_fail_any_statement.
Proof.
  intros k metadata mask after Hfail vars w Hfails o.
  unfold answers_kept_at in Hfails |- *.
  destruct (Pos.eqb (exit_cont w) k).
  - intros Haccepts. specialize (Hfails Haccepts). discriminate Hfails.
  - exact (Hfail vars w Hfails o).
Qed.

Theorem answers_kept_at_permits : answers_kept_at_permits_statement.
Proof.
  intros k metadata mask after vars w o H.
  apply (dropping_same_at k mask after vars w o) in H.
  unfold answers_kept_at.
  destruct (Pos.eqb (exit_cont w) k); [ intros _; exact H | exact H ].
Qed.

Theorem rebuilt_kept_at : rebuilt_kept_at_statement.
Proof.
  intros good tenv after k metadata mask e e'.
  apply rebuilt_answers_weaker.
  intros vars statics hp rd valuation w _ _ _ _. split.
  - intros o. apply answers_kept_at_permits.
  - intros [o Ho] _.
    destruct (Pos.eq_dec (exit_cont w) k) as [Hk | Hne].
    + exists (Leaves (world_kept mask w)).
      apply (dropping_same_at k mask after vars w _).
      rewrite Hk, Pos.eqb_refl. reflexivity.
    + exists o. apply (dropping_same_at k mask after vars w o).
      rewrite (proj2 (Pos.eqb_neq _ _) Hne).
      exact (proj1 (kept_at_other k metadata mask after vars w o Hne) Ho).
Qed.

(* The rule of a [Let_cont] that stays and whose handler loses
   parameters, with the exits of the body by [k] that the handler
   does not accept set apart: the [Let_cont] goes wrong there. *)
Theorem let_cont_kept_rebuilt : let_cont_kept_rebuilt_statement.
Proof.
  intros good good' tenv target after k params metadata metadata' mask handler
    handler' body body' Hcode Hcode' Havoid Hstable Hfits Hkept Hadmit Hbody
    Hhandler vars statics hp rd valuation Hstart Hstatics Hrange.
  pose proof
    (let_cont_body_in_range k params metadata handler body vars statics hp
       Hrange)
    as Hrange_body.
  destruct (Hbody vars statics hp rd valuation Hstart Hstatics Hrange_body)
    as [Hbody_progress Hbody_ends].
  destruct
    (let_cont_alone k params metadata handler body vars statics hp rd Hcode
       Hstatics)
    as (Pwrong & Pended & Pk & Pother).
  destruct
    (let_cont_alone k (keep_all_or mask params) metadata' handler' body' vars
       statics hp rd Hcode' Hstatics)
    as (Pwrong' & Pended' & Pk' & Pother').
  assert (Hat_k :
    ∀ (w : exit_world) (o : ending),
      exit_cont w = k ->
      answers_kept_at k metadata mask after vars w o
      <-> (accepts metadata w -> o = Leaves (world_kept mask w))).
  { intros w o Hk. exact (kept_at_k k metadata mask after vars w o Hk). }
  assert (Hat_other :
    ∀ (w : exit_world) (o : ending),
      exit_cont w <> k ->
      answers_kept_at k metadata mask after vars w o <-> after vars w o).
  { intros w o Hne. exact (kept_at_other k metadata mask after vars w o Hne). }
  (* Where the body leaves by [k] with values that the handler
     accepts, the rebuilt body leaves by [k] with the values kept. *)
  assert (Hkept_exit :
    ∀ w : exit_world,
      exits_world (alone body vars statics hp rd) w ->
      exit_cont w = k ->
      accepts metadata w ->
      exits_world (alone body' vars statics hp rd) (world_kept mask w)).
  { intros w Hw Hk Haccepts.
    apply
      (rebuilt_here_exits (answers_kept_at k metadata mask after) body body'
         vars statics hp rd w (world_kept mask w)
         (conj Hbody_progress Hbody_ends) Hw).
    - apply (Hat_k w _ Hk). intros _. reflexivity.
    - intros o Ho. exact (proj1 (Hat_k w o Hk) Ho Haccepts). }
  (* The two handlers, from an exit of the body by [k]. *)
  assert (Hh :
    ∀ (w : exit_world) (hv : env),
      exits_world (alone body vars statics hp rd) w ->
      exit_cont w = k ->
      handler_start params metadata vars w = Some hv ->
      ∃ hv' : env,
        handler_start (keep_all_or mask params) metadata' vars
          (world_kept mask w)
        = Some hv'
        ∧ (∀ w0 : exit_world,
            exits_world
              (alone handler hv (exit_statics w) (exit_heap w) (exit_reads w))
              w0
            ->
            (∃ o : ending, after vars w0 o) ->
            ~ after vars w0 Fails ->
            ∃ o : ending,
              ends
                (alone handler' hv' (exit_statics w) (exit_heap w)
                   (exit_reads w))
                o)
        ∧ (∀ o : ending,
            ends
              (alone handler' hv' (exit_statics w) (exit_heap w)
                 (exit_reads w))
              o ->
            behaves
              (alone handler hv (exit_statics w) (exit_heap w) (exit_reads w))
              Goes_wrong
            ∨ ∃ w0 : exit_world,
                exits_world
                  (alone handler hv (exit_statics w) (exit_heap w)
                     (exit_reads w))
                  w0
                ∧ after vars w0 o)).
  { intros w hv Hw Hk Hhs.
    destruct (handler_start_some params metadata vars w hv Hhs)
      as (Hkinds & Hsubkinds & Hbind).
    destruct
      (handler_start_masked mask params metadata metadata' handler' vars w hv
         Hfits Hkept Hhs)
      as (hv' & Hhs' & Hagree).
    exists hv'. split; [ exact Hhs' | ].
    destruct
      (Hadmit vars statics hp rd w hv valuation Hstart Hstatics Hrange_body
         Hw Hk Hkinds Hsubkinds Hbind)
      as [valuation' Hstart'].
    destruct
      (Hhandler hv (exit_statics w) (exit_heap w) (exit_reads w) valuation'
         Hstart'
         (exits_statics_closed body vars statics hp rd w Hcode Hstatics Hw)
         (let_cont_handler_in_range k params metadata handler body vars
            statics hp rd w hv Hrange Hw Hbind))
      as [Hprogress Hends].
    pose proof
      (fun o : ending =>
         agree_ends handler' hv hv' (exit_statics w) (exit_heap w)
           (exit_reads w) o Hagree)
      as Hsame.
    split.
    - intros w0 Hw0 [o Ho] Hnot.
      destruct (Hprogress w0 Hw0) as [o' Ho'].
      { exists o. apply (Hstable vars hv _ Hbind). exact Ho. }
      { intros Hfails. apply Hnot. apply (Hstable vars hv _ Hbind).
        exact Hfails. }
      exists o'. apply (Hsame o'). exact Ho'.
    - intros o Ho. apply (Hsame o) in Ho.
      destruct (Hends o Ho) as [Hwrong | (w0 & Hw0 & Hafter)];
        [ left; exact Hwrong | right ].
      exists w0. split; [ exact Hw0 | ].
      apply (Hstable vars hv _ Hbind). exact Hafter. }
  split.
  - (* Where the [Let_cont] exits and the answers do not let the
       rebuilt one fail, the rebuilt one ends. *)
    intros w0 HP [o0 Ho0] Hnot0.
    destruct (Pended (Leaves w0) HP) as [Hwrong | [w Hw]].
    { exfalso.
      pose proof (ends_unique _ (Leaves w0) Fails HP (Pwrong Hwrong)) as Heq.
      discriminate Heq. }
    destruct (Pos.eq_dec (exit_cont w) k) as [Hk | Hne].
    + apply (Pk w Hw Hk (Leaves w0)) in HP.
      destruct (handler_start params metadata vars w) as [hv | ] eqn:Hhs;
        [ | discriminate HP ].
      destruct (Hh w hv Hw Hk Hhs) as (hv' & Hhs' & Hprogress & _).
      destruct (Hprogress w0 HP) as [o Ho];
        [ exists o0; exact Ho0 | exact Hnot0 | ].
      exists o.
      apply
        (Pk' (world_kept mask w)
           (Hkept_exit w Hw Hk
              (handler_start_accepts params metadata vars w hv Hhs))
           Hk o).
      rewrite Hhs'. exact Ho.
    + apply (Pother w Hw Hne (Leaves w0)) in HP. injection HP as ->.
      destruct (Hbody_progress w Hw) as [o1 Ho1].
      { exists o0. apply (Hat_other w o0 Hne). exact Ho0. }
      { intros Hfails. apply Hnot0. apply (Hat_other w Fails Hne).
        exact Hfails. }
      destruct (Hbody_ends o1 Ho1) as [Hwrong | (w2 & Hw2 & Hafter)].
      { exfalso.
        pose proof (ends_unique _ (Leaves w) Fails Hw Hwrong) as Heq.
        discriminate Heq. }
      rewrite (exits_world_unique _ _ _ Hw2 Hw) in Hafter.
      apply (Hat_other w o1 Hne) in Hafter.
      destruct o1 as [w1 | ]; [ | contradiction (Hnot0 Hafter) ].
      destruct (Pos.eq_dec (exit_cont w1) k) as [Hk1 | Hne1].
      * exfalso. apply Hnot0. exact (Havoid vars w w1 Hne Hafter Hk1 Fails).
      * exists (Leaves w1). apply (Pother' w1 Ho1 Hne1 (Leaves w1)).
        reflexivity.
  - (* Where the rebuilt [Let_cont] ends. *)
    intros o HP'.
    destruct (Pended' o HP') as [Hwrong' | [w1 Hw1]].
    + assert (Ho : o = Fails)
        by exact (ends_unique _ o Fails HP' (Pwrong' Hwrong')).
      subst o.
      destruct (Hbody_ends Fails Hwrong') as [Hwrong | (w & Hw & Hafter)];
        [ left; exact (Pwrong Hwrong) | ].
      destruct (Pos.eq_dec (exit_cont w) k) as [Hk | Hne].
      * pose proof (Pk w Hw Hk) as HP.
        destruct (handler_start params metadata vars w) as [hv | ] eqn:Hhs.
        -- pose proof
             (proj1 (Hat_k w Fails Hk) Hafter
                (handler_start_accepts params metadata vars w hv Hhs))
             as Heq.
           discriminate Heq.
        -- left. exact (proj2 (HP Fails) eq_refl).
      * apply (Hat_other w Fails Hne) in Hafter. right. exists w.
        split; [ | exact Hafter ].
        apply (Pother w Hw Hne (Leaves w)). reflexivity.
    + destruct (Hbody_ends (Leaves w1) Hw1)
        as [Hwrong | (w & Hw & Hafter)];
        [ left; exact (Pwrong Hwrong) | ].
      destruct (Pos.eq_dec (exit_cont w) k) as [Hk | Hne].
      * pose proof (Pk w Hw Hk) as HP.
        destruct (handler_start params metadata vars w) as [hv | ] eqn:Hhs.
        -- pose proof
             (proj1 (Hat_k w (Leaves w1) Hk) Hafter
                (handler_start_accepts params metadata vars w hv Hhs))
             as Heq.
           injection Heq as ->.
           apply (Pk' (world_kept mask w) Hw1 Hk o) in HP'.
           destruct (Hh w hv Hw Hk Hhs) as (hv' & Hhs' & _ & Hen).
           rewrite Hhs' in HP'.
           destruct (Hen o HP') as [Hwrong | (w0 & Hw0 & Hafter0)].
           ++ left. exact (proj2 (HP Fails) Hwrong).
           ++ right. exists w0.
              split; [ exact (proj2 (HP (Leaves w0)) Hw0) | exact Hafter0 ].
        -- left. exact (proj2 (HP Fails) eq_refl).
      * apply (Hat_other w (Leaves w1) Hne) in Hafter.
        destruct (Pos.eq_dec (exit_cont w1) k) as [Hk1 | Hne1].
        -- right. exists w.
           split; [ apply (Pother w Hw Hne (Leaves w)); reflexivity | ].
           exact (Havoid vars w w1 Hne Hafter Hk1 o).
        -- apply (Pother' w1 Hw1 Hne1 o) in HP'. subst o.
           right. exists w. split; [ | exact Hafter ].
           apply (Pother w Hw Hne (Leaves w)). reflexivity.
Qed.

(* ======================================================================== *)
(* A [Let_cont] that is not made again                                      *)
(* ======================================================================== *)

Theorem exits_admit_none : exits_admit_none_statement.
Proof.
  intros good good' tenv e k params metadata target Hshown vars statics hp rd
    w handler_vars valuation Hstart Hstatics Hrange Hw Hk Hkinds Hsubkinds _.
  destruct
    (Hshown vars statics hp rd w valuation Hstart Hstatics Hrange Hw Hk Hkinds
       Hsubkinds)
    as (use & vars_use & valuation' & [] & _).
Qed.

Theorem let_cont_no_use_rebuilt : let_cont_no_use_rebuilt_statement.
Proof.
  intros good tenv after k params metadata handler body body' Hcode Hshown
    Hbody vars statics hp rd valuation Hstart Hstatics Hrange.
  pose proof
    (let_cont_body_in_range k params metadata handler body vars statics hp
       Hrange)
    as Hrange_body.
  destruct (Hbody vars statics hp rd valuation Hstart Hstatics Hrange_body)
    as [Hprogress Hends].
  destruct
    (let_cont_alone k params metadata handler body vars statics hp rd Hcode
       Hstatics)
    as (Pwrong & Pended & Pk & Pother).
  (* At an exit of the body by [k] the [Let_cont] goes wrong: the
     handler does not accept the values. *)
  assert (Hk_wrong :
    ∀ w : exit_world,
      exits_world (alone body vars statics hp rd) w ->
      exit_cont w = k ->
      ends
        (alone (Let_cont_non_recursive k (Handler params metadata handler) body)
           vars statics hp rd)
        Fails).
  { intros w Hw Hk. apply (Pk w Hw Hk Fails).
    destruct (handler_start params metadata vars w) as [hv | ] eqn:Hhs;
      [ exfalso | reflexivity ].
    destruct (handler_start_some params metadata vars w hv Hhs)
      as (Hkinds & Hsubkinds & _).
    destruct
      (Hshown vars statics hp rd w valuation Hstart Hstatics Hrange_body Hw
         Hk Hkinds Hsubkinds)
      as (use & vars_use & valuation' & [] & _). }
  assert (Hat_other :
    ∀ (w : exit_world) (o : ending),
      exit_cont w <> k -> answers_any_at k after vars w o <-> after vars w o).
  { intros w o Hne. unfold answers_any_at.
    rewrite (proj2 (Pos.eqb_neq _ _) Hne). reflexivity. }
  split.
  - intros w0 HP [o0 Ho0] Hnot0.
    destruct (Pended (Leaves w0) HP) as [Hwrong | [w Hw]].
    { exfalso.
      pose proof (ends_unique _ (Leaves w0) Fails HP (Pwrong Hwrong)) as Heq.
      discriminate Heq. }
    destruct (Pos.eq_dec (exit_cont w) k) as [Hk | Hne].
    + exfalso.
      pose proof (ends_unique _ (Leaves w0) Fails HP (Hk_wrong w Hw Hk))
        as Heq.
      discriminate Heq.
    + apply (Pother w Hw Hne (Leaves w0)) in HP. injection HP as ->.
      apply (Hprogress w Hw).
      * exists o0. apply (Hat_other w o0 Hne). exact Ho0.
      * intros Hfails. apply Hnot0. apply (Hat_other w Fails Hne).
        exact Hfails.
  - intros o Ho.
    destruct (Hends o Ho) as [Hwrong | (w & Hw & Hafter)];
      [ left; exact (Pwrong Hwrong) | ].
    destruct (Pos.eq_dec (exit_cont w) k) as [Hk | Hne].
    + left. exact (Hk_wrong w Hw Hk).
    + right. exists w.
      split; [ apply (Pother w Hw Hne (Leaves w)); reflexivity | ].
      apply (Hat_other w o Hne). exact Hafter.
Qed.

Theorem rebuilt_let_cont_jump : rebuilt_let_cont_jump_statement.
Proof.
  intros good tenv after e k metadata handler Hkinds.
  apply rebuilt_target_as.
  intros vars statics hp rd valuation _ Hstatics _ o.
  destruct
    (let_cont_alone k [] metadata handler
       (Apply_cont (Apply_cont_expr k [] None)) vars statics hp rd eq_refl
       Hstatics)
    as (_ & _ & Pk & _).
  set (w := Exit_world k [] statics hp rd).
  assert (Hw :
    exits_world
      (alone (Apply_cont (Apply_cont_expr k [] None)) vars statics hp rd) w).
  { apply
      (apply_cont_alone (Apply_cont_expr k [] None) vars statics hp rd
         (Leaves w)).
    reflexivity. }
  rewrite (Pk w Hw eq_refl o).
  unfold handler_start.
  cbn [w exit_values exit_statics exit_heap exit_reads map].
  rewrite Hkinds. destruct (hm_params_subkinds metadata); reflexivity.
Qed.

Theorem rebuilt_let_cont_unused : rebuilt_let_cont_unused_statement.
Proof.
  intros good tenv after e k [params metadata handler] body Hcode Hfree.
  apply rebuilt_target_as.
  intros vars statics hp rd valuation _ Hstatics _ o.
  destruct
    (let_cont_alone k params metadata handler body vars statics hp rd Hcode
       Hstatics)
    as (Pwrong & Pended & _ & Pother).
  assert (Hne :
    ∀ w : exit_world,
      exits_world (alone body vars statics hp rd) w -> exit_cont w <> k).
  { intros w Hw.
    exact
      (leaves_by_free body vars statics hp rd w k Hcode Hstatics Hfree Hw). }
  split.
  - intros Ho. destruct o as [w | ].
    + apply (Pother w Ho (Hne w Ho) (Leaves w)). reflexivity.
    + exact (Pwrong Ho).
  - intros Ho. destruct (Pended o Ho) as [Hwrong | [w Hw]].
    + rewrite (ends_unique _ o Fails Ho (Pwrong Hwrong)). exact Hwrong.
    + pose proof (proj1 (Pother w Hw (Hne w Hw) o) Ho) as Heq. subst o.
      exact Hw.
Qed.

(* ======================================================================== *)
(* A unit, from an environment that is not the empty one                    *)
(* ======================================================================== *)

Theorem refines_from_start_unit : refines_from_start_unit_statement.
Proof.
  intros good imports tenv source target valuation Hstart Hnumbers Hrefines.
  apply (Hrefines [] [] _ _ _ valuation Hstart).
  - unfold static_code_closed. simpl. constructor.
  - exact (unit_start_in_range imports source Hnumbers).
Qed.

Theorem imports_statics_valid : imports_statics_valid_statement.
Proof.
  intros imports. unfold FlambdaClosuresSpec.statics_valid, imports_statics.
  simpl. apply Forall_forall. intros [s allocated] Hin.
  apply in_map_iff in Hin. destruct Hin as [[s0 c] [Heq _]].
  injection Heq as _ <-. reflexivity.
Qed.

Theorem refines_from_valid_unit : refines_from_valid_unit_statement.
Proof.
  intros imports source target Hnumbers Hrefines.
  destruct
    (proj2 (starts_always Typing_env.create (imports_statics imports) [])
       (create_satisfied _ _))
    as [valuation (Hbound & Hsat & Hagrees & _)].
  apply
    (refines_from_unit
       (with_range
          (with_tags
             (fun (_ : Typing_env.t) (statics : static_env) (_ : env) =>
                FlambdaClosuresSpec.statics_valid statics)))
       imports source target valuation);
    [ | exact Hnumbers | exact Hrefines ].
  split; [ exact Hbound | ]. split; [ exact Hsat | ].
  split; [ exact Hagrees | ]. split.
  - split; [ apply imports_statics_valid | apply tags_create ].
  - apply range_create.
    exact (proj1 (proj2 (proj2 (unit_start_in_range imports source Hnumbers)))).
Qed.

Theorem refines_from_valid_tags_unit : refines_from_valid_tags_unit_statement.
Proof.
  intros imports source target Hnumbers Hrefines.
  destruct
    (proj2 (starts_always Typing_env.create (imports_statics imports) [])
       (create_satisfied _ _))
    as [valuation (Hbound & Hsat & Hagrees & _)].
  apply
    (refines_from_unit
       (with_tags
          (fun (_ : Typing_env.t) (statics : static_env) (_ : env) =>
             FlambdaClosuresSpec.statics_valid statics))
       imports source target valuation);
    [ | exact Hnumbers | exact Hrefines ].
  split; [ exact Hbound | ]. split; [ exact Hsat | ].
  split; [ exact Hagrees | ].
  split; [ apply imports_statics_valid | apply tags_create ].
Qed.

Theorem expr_refines_from_stronger : expr_refines_from_stronger_statement.
Proof.
  intros good good' tenv source target Himplies Hrefines vars conts statics hp
    rd valuation Hstart Hstatics Hrange.
  apply (Hrefines vars conts statics hp rd valuation);
    [ | exact Hstatics | exact Hrange ].
  exact
    (starts_weaker good' good tenv statics vars valuation
       (Himplies statics valuation) Hstart).
Qed.

Theorem rebuilt_under_stronger : rebuilt_under_stronger_statement.
Proof.
  intros good good' tenv after e e' Himplies Hrebuilt vars statics hp rd
    valuation Hstart Hstatics Hrange.
  apply (Hrebuilt vars statics hp rd valuation);
    [ | exact Hstatics | exact Hrange ].
  exact
    (starts_weaker good' good tenv statics vars valuation
       (Himplies statics valuation) Hstart).
Qed.

Theorem exits_shown_stronger : exits_shown_stronger_statement.
Proof.
  intros good good' tenv e k metadata uses Himplies Huses Hshown vars statics
    hp rd w valuation Hstart Hstatics Hrange Hw Hk Hkinds Hsubkinds.
  pose proof
    (starts_weaker good' good tenv statics vars valuation
       (Himplies statics valuation) Hstart)
    as Hstart0.
  destruct
    (Hshown vars statics hp rd w valuation Hstart0 Hstatics Hrange Hw Hk
       Hkinds Hsubkinds)
    as (use & vars_use & valuation' & Hin & Hstart_use & Hargs & Hin_range).
  destruct (exit_in_range e vars statics hp rd w Hrange Hw)
    as (_ & Hstatics_range & _).
  destruct
    (Huses use (exit_statics w) vars_use valuation' Hin Hstart_use Hin_range
       Hstatics_range)
    as (valuation'' & Hstart').
  exists use, vars_use, valuation''.
  exact (conj Hin (conj Hstart' (conj Hargs Hin_range))).
Qed.

(* ======================================================================== *)
(* An [Apply_cont]: the answers at its own exits, and values mapped         *)
(* ======================================================================== *)

Theorem apply_cont_answers_at : apply_cont_answers_at_statement.
Proof.
  intros good tenv after after' ac e' Hsame.
  apply rebuilt_answers_at_exits.
  intros vars statics hp rd valuation w _ _ _ Hw o. apply Hsame.
  apply (apply_cont_alone ac vars statics hp rd (Leaves w)) in Hw.
  destruct (eval_simples vars (ac_args ac)); [ | discriminate Hw ].
  injection Hw as ->. reflexivity.
Qed.

Theorem answers_mapped_avoid : answers_mapped_avoid_statement.
Proof.
  intros k k0 g after Havoid vars w w' Hne Hafter Hk o.
  unfold answers_mapped in Hafter |- *.
  destruct (Pos.eqb (exit_cont w) k0).
  - exact (Havoid vars (world_with (g (exit_values w)) w) w' Hne Hafter Hk o).
  - exact (Havoid vars w w' Hne Hafter Hk o).
Qed.

Theorem answers_mapped_stable : answers_mapped_stable_statement.
Proof.
  intros params k g after Hstable vars handler_vars vs Hbind w o.
  unfold answers_mapped.
  destruct (Pos.eqb (exit_cont w) k);
    exact (Hstable vars handler_vars vs Hbind _ o).
Qed.

Theorem answers_mapped_fail_any : answers_mapped_fail_any_statement.
Proof.
  intros k g after Hfail vars w Hfails o.
  unfold answers_mapped in Hfails |- *.
  destruct (Pos.eqb (exit_cont w) k); exact (Hfail vars _ Hfails o).
Qed.

Theorem apply_cont_mapped_rebuilt : apply_cont_mapped_rebuilt_statement.
Proof.
  intros good tenv after g ac args' e' Hargs' Hnumbers Hrebuilt vars statics hp
    rd valuation Hstart Hstatics Hrange.
  pose proof (apply_cont_alone ac vars statics hp rd) as Halone.
  destruct (eval_simples vars (ac_args ac)) as [vs | ] eqn:Hargs;
    [ | apply wrong_rebuilt_here; exact (proj2 (Halone Fails) eq_refl) ].
  set (w := Exit_world (ac_continuation ac) vs statics hp rd) in *.
  (* The application with the new arguments leaves with the values
     mapped. *)
  pose proof
    (apply_cont_alone
       (Apply_cont_expr (ac_continuation ac) args' (ac_trap_action ac)) vars
       statics hp rd)
    as Hmapped.
  cbn [ac_args ac_continuation] in Hmapped.
  rewrite (Hargs' statics vars valuation vs Hstart Hargs) in Hmapped.
  change (Exit_world (ac_continuation ac) (g vs) statics hp rd)
    with (world_with (g (exit_values w)) w) in Hmapped.
  assert (Hw : exits_world (alone (Apply_cont ac) vars statics hp rd) w)
    by exact (proj2 (Halone (Leaves w)) eq_refl).
  assert (Hat :
    ∀ o : ending,
      answers_mapped (ac_continuation ac) g after vars w o
      <-> after vars (world_with (g (exit_values w)) w) o).
  { intros o. unfold answers_mapped. cbn [w exit_cont].
    rewrite Pos.eqb_refl. reflexivity. }
  assert (Hrange' :
    start_in_range
      (Apply_cont
         (Apply_cont_expr (ac_continuation ac) args' (ac_trap_action ac)))
      vars statics hp).
  { destruct Hrange as (He & Hrest).
    split; [ exact (Hnumbers He) | exact Hrest ]. }
  destruct (Hrebuilt vars statics hp rd valuation Hstart Hstatics Hrange')
    as [Hprogress Hends].
  split.
  - intros w0 Hw0 [o Ho] Hnot.
    rewrite (exits_world_unique _ _ _ Hw0 Hw) in Ho, Hnot.
    apply (Hprogress (world_with (g (exit_values w)) w)
             (proj2 (Hmapped (Leaves _)) eq_refl)).
    + exists o. exact (proj1 (Hat o) Ho).
    + intros Hfails. apply Hnot. exact (proj2 (Hat Fails) Hfails).
  - intros o Ho. right. exists w. split; [ exact Hw | ].
    apply (Hat o).
    destruct (Hends o Ho) as [Hwrong | (w2 & Hw2 & Hafter)].
    + exfalso.
      pose proof (proj1 (Hmapped Fails) Hwrong) as Heq. discriminate Heq.
    + pose proof (proj1 (Hmapped (Leaves w2)) Hw2) as Heq.
      injection Heq as ->. exact Hafter.
Qed.

Theorem apply_cont_reordered_rebuilt : apply_cont_reordered_rebuilt_statement.
Proof.
  intros good tenv after ac inv used e' Hrebuilt. unfold answers_reordered.
  apply
    (apply_cont_mapped_rebuilt good tenv after
       (fun vs : list value => keep inv vs ++ keep used vs) ac
       (keep inv (ac_args ac) ++ keep used (ac_args ac)) e');
    [ | | exact Hrebuilt ].
  - intros statics vars valuation vs _ Hvs.
    rewrite eval_simples_app,
      (eval_simples_keep inv (ac_args ac) vars vars vs Hvs
         (fun _ _ => eq_refl)),
      (eval_simples_keep used (ac_args ac) vars vars vs Hvs
         (fun _ _ => eq_refl)).
    reflexivity.
  - intros He.
    change (forallb simple_in_range (ac_args ac) = true) in He.
    change
      (forallb simple_in_range
         (keep inv (ac_args ac) ++ keep used (ac_args ac))
       = true).
    rewrite forallb_app, (forallb_keep simple_in_range inv _ He),
      (forallb_keep simple_in_range used _ He).
    reflexivity.
Qed.

Theorem answers_first_free_avoid : answers_first_free_avoid_statement.
Proof.
  intros k k0 after Havoid vars w w' Hne Hafter Hk o.
  unfold answers_first_free in Hafter |- *.
  destruct (Pos.eqb (exit_cont w) k0).
  - destruct Hafter as [v Hafter]. exists v.
    exact (Havoid vars (world_first v w) w' Hne Hafter Hk o).
  - exact (Havoid vars w w' Hne Hafter Hk o).
Qed.

Theorem answers_first_free_stable : answers_first_free_stable_statement.
Proof.
  intros params k after Hstable vars handler_vars vs Hbind w o.
  unfold answers_first_free.
  destruct (Pos.eqb (exit_cont w) k);
    [ | exact (Hstable vars handler_vars vs Hbind w o) ].
  split; intros [v H]; exists v;
    apply (Hstable vars handler_vars vs Hbind (world_first v w) o); exact H.
Qed.

Theorem answers_first_free_fail_any : answers_first_free_fail_any_statement.
Proof.
  intros k after Hfail vars w Hfails o.
  unfold answers_first_free in Hfails |- *.
  destruct (Pos.eqb (exit_cont w) k).
  - destruct Hfails as [v Hfails]. exists v.
    exact (Hfail vars (world_first v w) Hfails o).
  - exact (Hfail vars w Hfails o).
Qed.

Theorem apply_cont_first_rebuilt : apply_cont_first_rebuilt_statement.
Proof.
  intros good tenv after k a c args args' action action' Hargs Hafter vars
    statics hp rd valuation Hstart Hstatics _.
  pose proof
    (apply_cont_alone (Apply_cont_expr k (a :: args) action) vars statics hp
       rd)
    as Halone.
  pose proof
    (apply_cont_alone (Apply_cont_expr k (Const c :: args') action') vars
       statics hp rd)
    as Hreplaced.
  cbn [ac_args ac_continuation] in Halone, Hreplaced.
  pose proof
    (simples_as_eval good tenv args args' statics vars valuation Hargs Hstart)
    as Hvs'.
  cbn [eval_simples] in Halone, Hreplaced.
  destruct (eval_simple vars a) as [va | ];
    [ | apply wrong_rebuilt_here; exact (proj2 (Halone Fails) eq_refl) ].
  destruct (eval_simples vars args) as [vs | ] eqn:Hvs;
    [ | apply wrong_rebuilt_here; exact (proj2 (Halone Fails) eq_refl) ].
  rewrite Hvs' in Hreplaced. cbn in Halone, Hreplaced.
  set (w := Exit_world k (va :: vs) statics hp rd) in *.
  assert (Hw :
    exits_world
      (alone (Apply_cont (Apply_cont_expr k (a :: args) action)) vars statics
         hp rd)
      w)
    by exact (proj2 (Halone (Leaves w)) eq_refl).
  split.
  - intros w0 _ _ _. exists (Leaves (world_first (Value_const c) w)).
    exact (proj2 (Hreplaced (Leaves _)) eq_refl).
  - intros o Ho. right. exists w. split; [ exact Hw | ].
    pose proof (proj1 (Hreplaced o) Ho) as Heq. subst o.
    unfold answers_first_free. cbn [w exit_cont]. rewrite Pos.eqb_refl.
    exists (Value_const c). exact (Hafter vars w eq_refl).
Qed.

(* ======================================================================== *)
(* What a list of outer places knew                                         *)
(* ======================================================================== *)

Theorem within_all_nil : within_all_nil_statement.
Proof. intros good. reflexivity. Qed.

Theorem within_all_cons : within_all_cons_statement.
Proof. intros good outer vars_outer outers. reflexivity. Qed.

Theorem within_all_parts : within_all_parts_statement.
Proof.
  intros good outers tenv statics valuation.
  induction outers as [ | [outer vars_outer] rest IH ]; simpl.
  - split.
    + intros Hgood. split; [ exact Hgood | ]. intros outer vars_outer [].
    + intros [Hgood _]. exact Hgood.
  - split.
    + intros (Hrest & Hsat & Hagrees).
      destruct (proj1 IH Hrest) as (Hgood & Hall).
      split; [ exact Hgood | ].
      intros outer0 vars0 [Heq | Hin].
      * injection Heq as <- <-. exact (conj Hsat Hagrees).
      * exact (Hall outer0 vars0 Hin).
    + intros (Hgood & Hall).
      destruct (Hall outer vars_outer (or_introl eq_refl)) as (Hsat & Hagrees).
      refine (conj _ (conj Hsat Hagrees)).
      apply (proj2 IH). split; [ exact Hgood | ].
      intros outer0 vars0 Hin. exact (Hall outer0 vars0 (or_intror Hin)).
Qed.

Theorem outers_known_parts : outers_known_parts_statement.
Proof. intros tenv outers. unfold outers_known. tauto. Qed.

Theorem outers_known_nil : outers_known_nil_statement.
Proof. intros tenv outer vars_outer []. Qed.

Theorem outers_known_cons : outers_known_cons_statement.
Proof.
  intros tenv outer vars_outer outers Hwf Hknows Hknown outer0 vars0
    [Heq | Hin].
  - injection Heq as <- <-. exact (conj Hwf Hknows).
  - exact (Hknown outer0 vars0 Hin).
Qed.

Theorem outers_known_here : outers_known_here_statement.
Proof.
  intros tenv vars outers Hwf Hknown.
  apply outers_known_cons; [ exact Hwf | | exact Hknown ].
  intros x Hx. exact Hx.
Qed.

Theorem outers_known_more : outers_known_more_statement.
Proof.
  intros tenv tenv' outers Hmore Hknown outer vars_outer Hin.
  destruct (Hknown outer vars_outer Hin) as (Hwf & Hknows).
  split; [ exact Hwf | ]. intros x Hx. exact (Hmore x (Hknows x Hx)).
Qed.

(* A variable that the environment does not know is known to no
   environment of the list. *)
Lemma outers_known_fresh (tenv : Typing_env.t)
    (outers : list (Typing_env.t * env)) (x : variable) (outer : Typing_env.t)
    (vars_outer : env) :
  outers_known tenv outers ->
  Typing_env.mem None tenv (Name_var x) = false ->
  (outer, vars_outer) ∈ outers ->
  typing_env_well_formed outer = true
  ∧ Typing_env.mem None outer (Name_var x) = false.
Proof.
  intros Hknown Hfresh Hin.
  destruct (Hknown outer vars_outer Hin) as (Hwf & Hknows).
  split; [ exact Hwf | ].
  destruct (Typing_env.mem None outer (Name_var x)) eqn:Hmem;
    [ | reflexivity ].
  rewrite (Hknows x Hmem) in Hfresh. discriminate Hfresh.
Qed.

(* The list without its first pair. *)
Lemma outers_known_tail (tenv : Typing_env.t) (pair : Typing_env.t * env)
    (outers : list (Typing_env.t * env)) :
  outers_known tenv (pair :: outers) -> outers_known tenv outers.
Proof.
  intros Hknown outer vars_outer Hin.
  exact (Hknown outer vars_outer (or_intror Hin)).
Qed.

Theorem within_all_follows : within_all_follows_statement.
Proof.
  intros good good' outers tenv x kind d tenv' Hknown Hfresh Hfollows.
  induction outers as [ | [outer vars_outer] rest IH ]; simpl.
  - exact Hfollows.
  - destruct
      (outers_known_fresh tenv _ x outer vars_outer Hknown Hfresh
         (or_introl eq_refl))
      as (Hwf & Hfresh_outer).
    apply within_follows; [ exact Hwf | exact Hfresh_outer | ].
    exact (IH (outers_known_tail tenv _ rest Hknown)).
Qed.

Theorem within_all_defined : within_all_defined_statement.
Proof.
  intros good good' outers tenv tenv' statics valuation x v Hknown Hfresh.
  induction outers as [ | [outer vars_outer] rest IH ]; simpl.
  - intros _ Hgood. exact Hgood.
  - intros Hwithin Hgood.
    destruct
      (outers_known_fresh tenv _ x outer vars_outer Hknown Hfresh
         (or_introl eq_refl))
      as (Hwf & Hfresh_outer).
    apply
      (within_defined (within_all good rest) (within_all good' rest) outer
         vars_outer tenv tenv' statics valuation x v Hwf Hfresh_outer
         Hwithin).
    apply (IH (outers_known_tail tenv _ rest Hknown)); [ | exact Hgood ].
    exact (proj1 (proj1 (within_parts _ _ _ _ _ _) Hwithin)).
Qed.

Theorem within_all_extended : within_all_extended_statement.
Proof.
  intros good good' outers tenv tenv' statics valuation valuation' Hknown
    Hext.
  induction outers as [ | [outer vars_outer] rest IH ]; simpl.
  - intros _ Hgood. exact Hgood.
  - intros Hwithin Hgood.
    destruct (Hknown outer vars_outer (or_introl eq_refl)) as (Hwf & Hknows).
    apply
      (within_extended (within_all good rest) (within_all good' rest) outer
         vars_outer tenv tenv' statics valuation valuation' Hwf Hknows Hext
         Hwithin).
    apply (IH (outers_known_tail tenv _ rest Hknown)); [ | exact Hgood ].
    exact (proj1 (proj1 (within_parts _ _ _ _ _ _) Hwithin)).
Qed.

Theorem exits_shown_all_here : exits_shown_all_here_statement.
Proof.
  intros good tenv e k metadata uses Hall.
  exact (Hall [] (outers_known_nil tenv)).
Qed.

Theorem exits_shown_all_within : exits_shown_all_within_statement.
Proof.
  intros good tenv e k metadata uses outers Hwf Hknown Hall vars.
  exact
    (Hall ((tenv, vars) :: outers)
       (outers_known_here tenv vars outers Hwf Hknown)).
Qed.
