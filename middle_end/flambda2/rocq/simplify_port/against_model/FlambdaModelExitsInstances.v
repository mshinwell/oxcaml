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

(* CLOSED INSTANCES of the rules of a recursive [Let_cont] and of an
   exit at which every ending is permitted (FlambdaModelExitsSpec.v):
   terms and environments written out, of which ALL THE PREMISES of a
   rule are proved together, so that its premises can hold together.
   A fault shows that a premise is needed; an instance shows that it
   can be had. The first term is a loop that a run enters and enters
   again, with a second handler that no run enters and that has no
   environment; the others are a non-recursive [Let_cont] around the
   body of the loop, whose handler goes wrong, and one whose handler
   is one application. Nothing here is about Simplify. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaMapSpec FlambdaValueSpec FlambdaHeapSpec FlambdaSemanticsSpec
  FlambdaExitWorldSpec FlambdaBindersSpec FlambdaRunUnderSpec
  FlambdaWellFormedSpec FlambdaRangeSpec FlambdaForwardSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaBindingTime FlambdaTypingEnv FlambdaTypingEnvSpec
  FlambdaTypingEnvProofs FlambdaTypingEnvInvariantSpec
  FlambdaSimplifyPassSpec.
From SimplifyPortAgainstModel Require Import FlambdaModelParamsDroppedSpec
  FlambdaModelTagsSpec FlambdaModelExitsSpec FlambdaModelExitsProofs.
Import ListNotations.

(* ======================================================================== *)
(* The loop                                                                 *)
(* ======================================================================== *)

(* The body enters the handler of [loop_k] with 0. That handler, at 0,
   enters itself with 1; at 1 it leaves by [loop_out], which the term
   does not bind. The handler of [loop_dead] is applied nowhere. *)
Definition loop_k : continuation := 1%positive.
Definition loop_dead : continuation := 2%positive.
Definition loop_out : continuation := 3%positive.
Definition loop_x : variable := 1%positive.
Definition loop_kind : flambda_kind := Naked_number Kind_naked_immediate.
Definition loop_metadata : handler_metadata :=
  make_handler_metadata [loop_kind].
Definition no_metadata : handler_metadata := make_handler_metadata [].

Definition enter : apply_cont :=
  Apply_cont_expr loop_k [Const (Naked_immediate 0)] None.
Definition again : apply_cont :=
  Apply_cont_expr loop_k [Const (Naked_immediate 1)] None.
Definition out : apply_cont := Apply_cont_expr loop_out [] None.

Definition loop_body : expr := Apply_cont enter.
Definition loop_handler : expr :=
  Switch (Var loop_x) [(0%Z, again); (1%Z, out)].
Definition live : continuation * continuation_handler :=
  (loop_k, Handler [loop_x] loop_metadata loop_handler).
Definition dead : continuation * continuation_handler :=
  (loop_dead, Handler [] no_metadata (Apply_cont out)).
Definition loop_handlers : list (continuation * continuation_handler) :=
  [live; dead].
Definition loop : expr := Let_cont_recursive loop_handlers loop_body.

(* The environment of the handler of [loop_k]: its parameter defined,
   at its kind. The handler of [loop_dead] has none. *)
Definition loop_env : Typing_env.t :=
  Typing_env.add_variable_definition Typing_env.create loop_x loop_kind
    Name_mode.normal.
Definition loop_target (k : continuation) : option Typing_env.t :=
  if Pos.eqb k loop_k then Some loop_env else None.

(* ======================================================================== *)
(* A run of it                                                              *)
(* ======================================================================== *)

Definition loop_start : state :=
  alone loop [] empty_static_env empty_heap [].

(* The start is one that the judgements count: under the environment
   that knows nothing, with closed static code, in range. *)
Lemma loop_start_counted :
  (∃ valuation : env,
    starts good_always Typing_env.create empty_static_env [] valuation)
  ∧ static_code_closed empty_static_env
  ∧ start_in_range loop [] empty_static_env empty_heap.
Proof.
  split; [ | split ].
  - exact
      (proj2 (starts_always Typing_env.create empty_static_env [])
         (create_satisfied _ _)).
  - unfold static_code_closed. simpl. constructor.
  - split; [ reflexivity | ]. split; [ intros x v [] | ].
    split; [ | intros l c [] ].
    split; [ intros id c [] | intros s allocated [] ].
Qed.

(* The run enters the handler of [loop_k] with 0, enters it again with
   1, and leaves by [loop_out]. *)
Lemma loop_enters :
  ∃ conts : cont_env,
    run 2 loop_start
    = Step
        (State loop_handler [(loop_x, Value_const (Naked_immediate 0))] conts
           empty_static_env empty_heap []).
Proof. eexists. reflexivity. Qed.

Lemma loop_enters_again :
  ∃ conts : cont_env,
    run 4 loop_start
    = Step
        (State loop_handler [(loop_x, Value_const (Naked_immediate 1))] conts
           empty_static_env empty_heap []).
Proof. eexists. reflexivity. Qed.

Lemma loop_leaves :
  exits_world loop_start
    (Exit_world loop_out [] empty_static_env empty_heap []).
Proof.
  exists 5%nat. eexists. split; [ reflexivity | ]. split; reflexivity.
Qed.

(* ======================================================================== *)
(* The entries                                                              *)
(* ======================================================================== *)

(* A value of the kind of the parameter starts a run under the
   environment of the handler, over any variables, with a valuation
   that keeps what the place of the [Let_cont] knew. *)
Lemma loop_env_starts (def_vars : env) (statics : static_env) (v : value) :
  kind_of_value v = loop_kind ->
  ∃ valuation : env,
    starts (within good_always Typing_env.create def_vars) loop_env statics
      ((loop_x, v) :: def_vars) valuation.
Proof.
  intros Hkind.
  destruct
    (proj2 (starts_always Typing_env.create statics def_vars)
       (create_satisfied _ _))
    as [valuation Hstart].
  assert
    (Hwithin :
      within good_always Typing_env.create def_vars Typing_env.create statics
        valuation).
  { destruct Hstart as (_ & Hsatisfied & Hagrees & _).
    split; [ exact I | split; assumption ]. }
  exists ((loop_x, v) :: valuation).
  apply
    (starts_defined good_always (within good_always Typing_env.create def_vars)
       Typing_env.create statics def_vars valuation loop_x loop_kind v
       eq_refl eq_refl Hkind Hstart).
  exact
    (within_defined good_always good_always Typing_env.create def_vars
       Typing_env.create loop_env statics valuation loop_x v eq_refl eq_refl
       Hwithin I).
Qed.

(* So every exit by [loop_k] that the rules count as an entry (one
   value, of the kind of the parameter), of any term, starts a run
   under that environment. *)
Lemma loop_k_entered (tenv : Typing_env.t) (bound : list variable) (e : expr) :
  exits_admit_outside (within good_always Typing_env.create) tenv bound e
    loop_k [loop_x] loop_metadata (Some loop_env).
Proof.
  intros def_vars bound_values vars statics hp rd w handler_vars valuation _ _
    _ _ _ _ Hkinds _ Hbind.
  destruct (exit_values w) as [ | v [ | v' vs]]; try discriminate Hbind.
  injection Hbind as <-. injection Hkinds as Hkind.
  exact (loop_env_starts def_vars (exit_statics w) v Hkind).
Qed.

(* No arm of the handler applies [loop_dead], and no arm applies
   another continuation than [loop_k] and [loop_out]. *)
Lemma loop_arms (d : Z) (ac : apply_cont) :
  find_arm d [(0%Z, again); (1%Z, out)] = Some ac -> ac = again ∨ ac = out.
Proof.
  simpl. destruct (Z.eqb d 0); [ intros [= <-]; left; reflexivity | ].
  destruct (Z.eqb d 1); [ intros [= <-]; right; reflexivity | ].
  intros Hnone. discriminate Hnone.
Qed.

(* The way down of the handler, for [loop_dead]: no use. *)
Lemma loop_handler_no_dead (good : Typing_env.t -> static_env -> env -> Prop) :
  exits_shown good loop_env loop_handler loop_dead no_metadata [].
Proof.
  apply switch_exits_shown. intros d ac Hfind. right. exists loop_env, [].
  split; [ apply arm_starts_same | ]. split; [ | intros use [] ].
  apply apply_cont_exits_shown_other.
  destruct (loop_arms d ac Hfind) as [-> | ->]; discriminate.
Qed.

(* What [lookup] finds in the group. *)
Lemma loop_lookup (k : continuation) :
  lookup k loop_handlers
  = if Pos.eqb k loop_k
    then Some (Handler [loop_x] loop_metadata loop_handler)
    else
      if Pos.eqb k loop_dead
      then Some (Handler [] no_metadata (Apply_cont out))
      else None.
Proof. reflexivity. Qed.

(* THE PREMISE ON THE ENVIRONMENTS, whole: an entry into the handler
   of [loop_k], from the body and from that handler, starts a run
   under [loop_env]; and there is no entry into the handler of
   [loop_dead], which has no environment, by the way down that records
   no use of it ([exits_admit_outside_none], with all its premises). *)
Lemma loop_entries :
  entries_admit good_always Typing_env.create loop_target loop_handlers
    loop_body.
Proof.
  intros k params metadata handler Hlookup. rewrite loop_lookup in Hlookup.
  unfold loop_target.
  destruct (Pos.eqb k loop_k) eqn:Hk.
  - apply Pos.eqb_eq in Hk. subst k. injection Hlookup as <- <- <-.
    split; [ apply loop_k_entered | ].
    intros k_from params_from metadata_from handler_from target_from _ _.
    apply loop_k_entered.
  - destruct (Pos.eqb k loop_dead) eqn:Hdead; [ | discriminate Hlookup ].
    apply Pos.eqb_eq in Hdead. subst k. injection Hlookup as <- <- <-.
    split.
    + apply exits_admit_outside_none. intros def_vars.
      apply apply_cont_exits_shown_other. discriminate.
    + intros k_from params_from metadata_from handler_from target_from
        Hfrom Htarget.
      destruct (Pos.eqb k_from loop_k) eqn:Hk_from;
        [ | discriminate Htarget ].
      apply Pos.eqb_eq in Hk_from. subst k_from.
      injection Htarget as <-. rewrite loop_lookup in Hfrom.
      injection Hfrom as <- <- <-.
      apply exits_admit_outside_none. intros def_vars.
      apply loop_handler_no_dead.
Qed.

(* ======================================================================== *)
(* The way up                                                               *)
(* ======================================================================== *)

(* The answers at the top, with the exits by a list of continuations
   left as they are: one answer for every exit, the exit. *)
Lemma loop_answers (ks : list continuation) (vars : env) (w : exit_world)
    (o : ending) :
  answers_same_among ks answers_same vars w o <-> o = Leaves w.
Proof.
  unfold answers_same_among, answers_same.
  destruct (among (exit_cont w) ks); reflexivity.
Qed.

(* The handler of [loop_k] is a rebuilding of itself under its
   environment, by the rule of a [Switch] that is kept. *)
Lemma loop_handler_rebuilt (ks : list continuation) :
  rebuilt_under good_always loop_env (answers_same_among ks answers_same)
    loop_handler loop_handler.
Proof.
  apply switch_rebuilt; [ apply simple_as_same | ].
  intros d ac Hfind. right. exists good_always, loop_env.
  split; [ apply arm_starts_same | ].
  unfold arm_expr. rewrite Hfind. apply apply_cont_rebuilt_same.
  intros vars w o _. apply loop_answers.
Qed.

Lemma loop_body_rebuilt (ks : list continuation) :
  rebuilt_under good_always Typing_env.create
    (answers_same_among ks answers_same) loop_body loop_body.
Proof.
  apply apply_cont_rebuilt_same. intros vars w o _. apply loop_answers.
Qed.

(* THE WAY UP, THE HANDLER THAT HAS NO ENVIRONMENT GONE: all the
   premises of [let_cont_rec_rebuilt], at the answers of the top. *)
Lemma loop_rebuilt_dead_gone :
  rebuilt_under good_always Typing_env.create answers_same loop
    (Let_cont_recursive [live] loop_body).
Proof.
  apply
    (let_cont_rec_rebuilt good_always Typing_env.create loop_target
       answers_same loop_handlers [live] loop_body loop_body eq_refl eq_refl
       (fun _ => eq_refl)).
  - intros k. rewrite loop_lookup.
    assert
      (Hlive :
        lookup k [live]
        = if Pos.eqb k loop_k
          then Some (Handler [loop_x] loop_metadata loop_handler)
          else None)
      by reflexivity.
    rewrite Hlive.
    destruct (Pos.eqb k loop_k); [ intros Hsome; discriminate Hsome | ].
    intros _. reflexivity.
  - intros k _. apply answers_same_avoid.
  - intros k params metadata handler _ _. apply answers_same_stable.
  - exact loop_entries.
  - apply loop_body_rebuilt.
  - intros k params metadata handler target_env Hlookup Htarget.
    unfold loop_target in Htarget.
    destruct (Pos.eqb k loop_k) eqn:Hk; [ | discriminate Htarget ].
    apply Pos.eqb_eq in Hk. subst k. injection Htarget as <-.
    rewrite loop_lookup in Hlookup. injection Hlookup as <- <- <-.
    exists loop_handler. split; [ reflexivity | apply loop_handler_rebuilt ].
Qed.

(* THE WAY UP, THE HANDLER THAT HAS NO ENVIRONMENT CHANGED AND KEPT:
   the two groups given handler by handler
   ([handlers_rebuilt_in_order], with its premise); the answers avoid
   [loop_dead] too, which the rebuilt group binds. *)
Definition dead_changed : continuation * continuation_handler :=
  (loop_dead, Handler [] no_metadata Invalid).

Lemma loop_rebuilt_dead_changed :
  rebuilt_under good_always Typing_env.create answers_same loop
    (Let_cont_recursive [live; dead_changed] loop_body).
Proof.
  destruct
    (handlers_rebuilt_in_order good_always loop_target
       (answers_same_among (map fst loop_handlers) answers_same) loop_handlers
       [live; dead_changed])
    as [Hrebuilt Hnone].
  { constructor; [ | constructor; [ | constructor ] ].
    - split; [ reflexivity | ]. split; [ reflexivity | ].
      split; [ reflexivity | ]. intros target_env Htarget.
      injection Htarget as <-. apply loop_handler_rebuilt.
    - split; [ reflexivity | ]. split; [ reflexivity | ].
      split; [ reflexivity | ]. intros target_env Htarget.
      cbv in Htarget. discriminate Htarget. }
  apply
    (let_cont_rec_rebuilt good_always Typing_env.create loop_target
       answers_same loop_handlers [live; dead_changed] loop_body loop_body
       eq_refl eq_refl (fun _ => eq_refl) Hnone).
  - intros k _. apply answers_same_avoid.
  - intros k params metadata handler _ _. apply answers_same_stable.
  - exact loop_entries.
  - apply loop_body_rebuilt.
  - exact Hrebuilt.
Qed.

(* What the rule gives of the run above: the rebuilt term ends. *)
Lemma loop_rebuilt_ends :
  ∃ o : ending,
    ends
      (alone (Let_cont_recursive [live] loop_body) [] empty_static_env
         empty_heap [])
      o.
Proof.
  destruct loop_start_counted as ([valuation Hstart] & Hstatics & Hrange).
  destruct
    (loop_rebuilt_dead_gone [] empty_static_env empty_heap [] valuation Hstart
       Hstatics Hrange)
    as [Hends _].
  apply (Hends (Exit_world loop_out [] empty_static_env empty_heap []));
    [ exact loop_leaves | eexists; reflexivity | ].
  intros Hfails. discriminate Hfails.
Qed.

(* ======================================================================== *)
(* The way down                                                             *)
(* ======================================================================== *)

(* THE WAY DOWN, for [loop_out]: all the premises of
   [let_cont_rec_exits_shown]. One use covers the exits: the
   environment of the handler of [loop_k], no argument. *)
Lemma loop_exits_shown :
  exits_shown good_always Typing_env.create loop loop_out no_metadata
    [(loop_env, [])].
Proof.
  apply
    (let_cont_rec_exits_shown good_always Typing_env.create loop_target
       loop_out no_metadata loop_handlers loop_body [(loop_env, [])] eq_refl
       loop_entries).
  - apply
      (exits_shown_included good_always Typing_env.create loop_body loop_out
         no_metadata [] [(loop_env, [])]);
      [ intros use [] | ].
    apply apply_cont_exits_shown_other. discriminate.
  - intros k params metadata handler target_env Hlookup Htarget def_vars.
    unfold loop_target in Htarget.
    destruct (Pos.eqb k loop_k) eqn:Hk; [ | discriminate Htarget ].
    apply Pos.eqb_eq in Hk. subst k. injection Htarget as <-.
    rewrite loop_lookup in Hlookup. injection Hlookup as <- <- <-.
    apply switch_exits_shown. intros d ac Hfind. right.
    destruct (loop_arms d ac Hfind) as [-> | ->].
    + exists loop_env, []. split; [ apply arm_starts_same | ].
      split; [ | intros use [] ].
      apply apply_cont_exits_shown_other. discriminate.
    + exists loop_env, [(loop_env, [])]. split; [ apply arm_starts_same | ].
      split; [ | intros use Huse; exact Huse ].
      exact (apply_cont_exits_shown _ loop_env out no_metadata).
Qed.

(* What the rule gives of the run above: its exit is the use. *)
Lemma loop_exit_covered :
  ∃ vars_use valuation : env,
    starts good_always loop_env empty_static_env vars_use valuation.
Proof.
  destruct loop_start_counted as ([valuation Hstart] & Hstatics & Hrange).
  destruct
    (loop_exits_shown [] empty_static_env empty_heap []
       (Exit_world loop_out [] empty_static_env empty_heap []) valuation
       Hstart Hstatics Hrange loop_leaves eq_refl eq_refl eq_refl)
    as (use & vars_use & valuation' & Hin & Huse & _).
  destruct Hin as [<- | []]. exists vars_use, valuation'. exact Huse.
Qed.

(* ======================================================================== *)
(* The small statements                                                     *)
(* ======================================================================== *)

(* [answers_same_among] keeps the two properties, here those of the
   answers of the top. *)
Lemma loop_answers_avoid :
  answers_avoid loop_out
    (answers_same_among [loop_k; loop_dead] answers_same).
Proof. apply answers_same_among_avoid, answers_same_avoid. Qed.

Lemma loop_answers_stable :
  answers_stable [loop_x]
    (answers_same_among [loop_k; loop_dead] answers_same).
Proof. apply answers_same_among_stable, answers_same_stable. Qed.

(* [exits_admit_outside_here], with its premise: the exit of the body
   admits the environment of the handler, for a handler defined where
   the run started, at the property of each place. *)
Lemma loop_body_admits (def_vars : env) :
  exits_admit (within good_always Typing_env.create def_vars)
    (within good_always Typing_env.create def_vars) Typing_env.create
    loop_body loop_k [loop_x] loop_metadata loop_env.
Proof.
  intros vars statics hp rd w handler_vars valuation Hstart _ _ Hw _ _ _
    Hbind.
  apply (proj1 (apply_cont_alone enter vars statics hp rd (Leaves w))) in Hw.
  simpl in Hw. injection Hw as ->. simpl in Hbind. injection Hbind as <-.
  exists ((loop_x, Value_const (Naked_immediate 0)) :: valuation).
  apply
    (starts_defined (within good_always Typing_env.create def_vars)
       (within good_always Typing_env.create def_vars) Typing_env.create
       statics vars valuation loop_x loop_kind
       (Value_const (Naked_immediate 0)) eq_refl eq_refl eq_refl Hstart).
  destruct Hstart as (_ & _ & _ & Hwithin).
  exact
    (within_defined good_always good_always Typing_env.create def_vars
       Typing_env.create loop_env statics valuation loop_x
       (Value_const (Naked_immediate 0)) eq_refl eq_refl Hwithin I).
Qed.

Lemma loop_body_entered_here :
  exits_admit_outside (within good_always Typing_env.create) Typing_env.create
    [] loop_body loop_k [loop_x] loop_metadata (Some loop_env).
Proof. apply exits_admit_outside_here. exact loop_body_admits. Qed.

(* ======================================================================== *)
(* An exit at which every ending is permitted                               *)
(* ======================================================================== *)

(* The property that keeps what the empty start knew. *)
Definition top_good : Typing_env.t -> static_env -> env -> Prop :=
  within good_always Typing_env.create [].

(* THE THIRD PROPERTY: the answers of the top have it, and each form
   keeps it from them. *)
Lemma loop_fail_any_same_at :
  answers_fail_any (answers_same_at loop_k answers_same).
Proof. apply answers_same_at_fail_any, answers_same_fail_any. Qed.

Lemma loop_fail_any_same_among :
  answers_fail_any (answers_same_among [loop_k; loop_dead] answers_same).
Proof. apply answers_same_among_fail_any, answers_same_fail_any. Qed.

Lemma loop_fail_any_dropping :
  answers_fail_any (answers_dropping loop_k (Some [false]) answers_same).
Proof. apply answers_dropping_fail_any, answers_same_fail_any. Qed.

Lemma loop_fail_any_through :
  answers_fail_any
    (answers_through loop_k [loop_x] loop_metadata (Apply_cont out)
       answers_same).
Proof. apply answers_through_fail_any, answers_same_fail_any. Qed.

Lemma loop_any_at :
  answers_fail_any (answers_any_at loop_k answers_same)
  ∧ answers_avoid loop_out (answers_any_at loop_k answers_same)
  ∧ answers_stable [loop_x] (answers_any_at loop_k answers_same).
Proof.
  split; [ apply answers_any_at_fail_any, answers_same_fail_any | ].
  split; [ apply answers_any_at_avoid, answers_same_avoid | ].
  apply answers_any_at_stable, answers_same_stable.
Qed.

Lemma loop_closed :
  answers_avoid loop_out (answers_closed answers_same)
  ∧ answers_stable [loop_x] (answers_closed answers_same)
  ∧ ∀ (vars : env) (w : exit_world) (o : ending),
      answers_closed answers_same vars w o <-> answers_same vars w o.
Proof.
  split; [ apply answers_closed_avoid, answers_same_avoid | ].
  split; [ apply answers_closed_stable, answers_same_stable | ].
  intros vars w o.
  exact (answers_closed_same answers_same vars w o answers_same_fail_any).
Qed.

(* [answers_forwarded] NEED NOT HAVE THE PROPERTY. THESE ANSWERS HAVE
   IT NOT: an application forwarded to one whose argument has no
   value. At an exit by [loop_k] they permit [Fails] and no exit. *)
Definition stuck : apply_cont :=
  Apply_cont_expr loop_out [Var 9%positive] None.

Lemma forwarded_not_fail_any :
  ~ answers_fail_any (answers_forwarded loop_k [loop_x] stuck answers_same).
Proof.
  intros Hfail.
  set (w :=
    Exit_world loop_k [Value_const (Naked_immediate 0)] empty_static_env
      empty_heap []).
  pose proof (Hfail [] w eq_refl (Leaves w)) as Hleaves.
  cbv in Hleaves. discriminate Hleaves.
Qed.

(* Their closure has it, and is the least: here it permits no more
   than the answers that permit every ending at [loop_k]
   ([answers_closed_least], with its two premises). *)
Lemma forwarded_closed_least (vars : env) (w : exit_world) (o : ending) :
  answers_closed (answers_forwarded loop_k [loop_x] stuck answers_same) vars w
    o ->
  answers_any_at loop_k answers_same vars w o.
Proof.
  apply
    (answers_closed_least
       (answers_forwarded loop_k [loop_x] stuck answers_same)
       (answers_any_at loop_k answers_same)).
  - intros vars0 w0 o0. unfold answers_forwarded, answers_any_at.
    destruct (Pos.eqb (exit_cont w0) loop_k);
      [ intros _; exact I | intros Hsame; exact Hsame ].
  - apply answers_any_at_fail_any, answers_same_fail_any.
Qed.

Lemma forwarded_closed_permits (vars : env) (w : exit_world) (o : ending) :
  answers_forwarded loop_k [loop_x] stuck answers_same vars w o ->
  answers_closed (answers_forwarded loop_k [loop_x] stuck answers_same) vars w
    o.
Proof. apply answers_closed_permits. Qed.

(* WEAKER ANSWERS, with the two premises: the body of the loop, a
   rebuilding of itself where the exits by [loop_k] are left as they
   are, is one where every ending is permitted there; and one under
   the closure of its answers. *)
Lemma loop_body_weaker :
  rebuilt_under good_always Typing_env.create
    (answers_any_at loop_k answers_same) loop_body loop_body.
Proof.
  apply
    (rebuilt_answers_weaker good_always Typing_env.create
       (answers_same_among [loop_k] answers_same)
       (answers_any_at loop_k answers_same) loop_body loop_body);
    [ | apply loop_body_rebuilt ].
  intros vars statics hp rd valuation w _ _ _ _. unfold answers_any_at.
  destruct (Pos.eqb (exit_cont w) loop_k).
  - split; [ intros o _; exact I | ]. intros _ Hnot.
    contradiction (Hnot I).
  - split.
    + intros o Ho. exact (proj1 (loop_answers [loop_k] vars w o) Ho).
    + intros _ _. exists (Leaves w).
      exact (proj2 (loop_answers [loop_k] vars w (Leaves w)) eq_refl).
Qed.

Lemma loop_body_closed :
  rebuilt_under good_always Typing_env.create
    (answers_closed (answers_same_among [loop_k] answers_same)) loop_body
    loop_body.
Proof. apply rebuilt_closed, loop_body_rebuilt. Qed.

(* THE LEAF: where every ending is permitted at the exits by [loop_k],
   the body of the loop is rebuilt to an application of another
   continuation. *)
Lemma loop_body_any :
  rebuilt_under top_good Typing_env.create
    (answers_any_at loop_k answers_same) loop_body (Apply_cont out).
Proof.
  apply apply_cont_any_rebuilt. intros vars w o Hk. unfold answers_any_at.
  rewrite Hk. exact I.
Qed.

(* THE [Let_cont] GONE, with all its premises. The handler is a
   [Switch] with no arm, which goes wrong from every start, and so is
   rebuilt to [Invalid]; the body is rebuilt to an application of
   another continuation. *)
Definition wrong_handler : expr := Switch (Var loop_x) [].
Definition gone : expr :=
  Let_cont_non_recursive loop_k (Handler [loop_x] loop_metadata wrong_handler)
    loop_body.

Lemma gone_rebuilt :
  rebuilt_under top_good Typing_env.create answers_same gone (Apply_cont out).
Proof.
  apply
    (let_cont_invalid_rebuilt top_good top_good Typing_env.create loop_env
       answers_same loop_k [loop_x] loop_metadata wrong_handler loop_body
       (Apply_cont out) eq_refl answers_same_fail_any
       (answers_same_stable [loop_x]) (loop_body_admits [])).
  - apply wrong_rebuilt, switch_wrong. intros d ac Hfind.
    discriminate Hfind.
  - exact loop_body_any.
Qed.

(* A run of that [Let_cont] from the empty start goes wrong, and the
   rebuilt term leaves: the answers of the top permit it because the
   term goes wrong. *)
Lemma gone_goes_wrong :
  behaves (alone gone [] empty_static_env empty_heap []) Goes_wrong.
Proof. exists 3%nat. reflexivity. Qed.

Lemma gone_rebuilt_leaves :
  exits_world (alone (Apply_cont out) [] empty_static_env empty_heap [])
    (Exit_world loop_out [] empty_static_env empty_heap []).
Proof.
  exists 0%nat. eexists. split; [ reflexivity | ]. split; reflexivity.
Qed.

(* THE SHORTCUT WITH THE CLOSED ANSWERS, with all its premises. The
   handler is one application, of [loop_out] to its parameter; the
   body is rebuilt to that application with its argument put for the
   parameter (the leaf of the shortcut, and [rebuilt_closed]). *)
Definition pass : apply_cont := Apply_cont_expr loop_out [Var loop_x] None.
Definition short : expr :=
  Let_cont_non_recursive loop_k
    (Handler [loop_x] loop_metadata (Apply_cont pass)) loop_body.

Lemma short_rebuilt :
  rebuilt_under top_good Typing_env.create answers_same short
    (Apply_cont
       (FlambdaForwardSpec.forwarded_keeping None [loop_x]
          [Const (Naked_immediate 0)] pass)).
Proof.
  apply
    (let_cont_forwarded_closed top_good top_good Typing_env.create loop_env
       answers_same loop_k [loop_x] loop_metadata (Apply_cont pass) pass
       loop_body _ eq_refl eq_refl answers_same_fail_any
       (answers_same_stable [loop_x]) (loop_body_admits [])).
  - apply rebuilt_closed.
    apply
      (apply_cont_forwarded_rebuilt top_good Typing_env.create answers_same
         loop_k [loop_x] pass [Const (Naked_immediate 0)]
         [Const (Naked_immediate 0)] None None).
    constructor; [ apply simple_as_same | constructor ].
  - apply apply_cont_rebuilt_same. intros vars w o _. reflexivity.
Qed.

(* A run of that [Let_cont] from the empty start leaves by [loop_out]
   with 0, and so does the rebuilt term. *)
Lemma short_leaves :
  exits_world (alone short [] empty_static_env empty_heap [])
    (Exit_world loop_out [Value_const (Naked_immediate 0)] empty_static_env
       empty_heap []).
Proof.
  exists 2%nat. eexists. split; [ reflexivity | ]. split; reflexivity.
Qed.

Lemma short_rebuilt_leaves :
  exits_world
    (alone
       (Apply_cont
          (FlambdaForwardSpec.forwarded_keeping None [loop_x]
             [Const (Naked_immediate 0)] pass))
       [] empty_static_env empty_heap [])
    (Exit_world loop_out [Value_const (Naked_immediate 0)] empty_static_env
       empty_heap []).
Proof.
  exists 0%nat. eexists. split; [ reflexivity | ]. split; reflexivity.
Qed.
