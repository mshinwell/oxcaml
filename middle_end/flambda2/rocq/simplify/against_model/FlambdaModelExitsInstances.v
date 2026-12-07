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

(* CLOSED INSTANCES of the rules of a recursive [Let_cont], of an
   exit at which every ending is permitted, and of the sections of
   FlambdaModelExitsSpec.v after them: terms and environments written
   out, of which ALL THE PREMISES of a rule are proved together, so
   that its premises can hold together. A fault shows that the proof
   of a rule uses a premise: Rocq refuses the proof where the
   premise is taken out. It does not show that the rule is false
   without the premise. An instance shows that the premises of a
   rule can be had together. The first term
   is a loop that a run enters and enters again, with a second
   handler that no run enters and that has no environment; then a
   non-recursive [Let_cont] around the body of the loop, whose
   handler goes wrong, and one whose handler is one application.
   For a continuation that stays: a [Let_cont] whose handler accepts
   the value of the exit of its body, and one whose handler does not
   (under the answers [answers_dropping], the term that its body is
   rebuilt to here is not a rebuilding of that body, and that is
   proved). For a [Let_cont] that is not made
   again: one whose continuation has no use, and one whose body is
   one application of it. Then a unit that imports one symbol,
   judged under an environment that knows the symbol; applications
   whose arguments are put in another order, or whose first is
   replaced by a constant; and lists of outer places, with the way
   down of a [Let_cont] at the property with any list kept. Nothing
   here is about Simplify. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec FlambdaValueSpec FlambdaHeapSpec FlambdaSemanticsSpec
  FlambdaExitWorldSpec FlambdaBindersSpec FlambdaRunUnderSpec
  FlambdaImportsSpec FlambdaNominalSpec FlambdaUnusedParamsSpec
  FlambdaWellFormedSpec FlambdaRangeSpec FlambdaForwardSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaBindingTime FlambdaTypingEnv FlambdaTypingEnvSpec
  FlambdaTypingEnvProofs FlambdaTypingEnvInvariantSpec
  FlambdaTypingEnvOperationsSpec FlambdaTypingEnvOperationsProofs
  FlambdaSimplifyPassSpec.
From OxCamlFlambda2 Require FlambdaClosuresSpec.
From SimplifyAgainstModel Require Import FlambdaModelParamsDroppedSpec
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

(* ======================================================================== *)
(* A continuation that stays: its handler accepts the values, or not        *)
(* ======================================================================== *)

(* The empty start has the property that keeps what it knew. *)
Lemma top_start :
  ∃ valuation : env,
    starts top_good Typing_env.create empty_static_env [] valuation.
Proof.
  destruct
    (proj2 (starts_always Typing_env.create empty_static_env [])
       (create_satisfied _ _))
    as [valuation (Hbound & Hsat & Hagrees & _)].
  exists valuation. split; [ exact Hbound | ]. split; [ exact Hsat | ].
  split; [ exact Hagrees | ]. split; [ exact I | ].
  split; [ exact Hsat | exact Hagrees ].
Qed.

Lemma top_start_counted (e : expr) :
  numbers_in_range e = true ->
  static_code_closed empty_static_env
  ∧ start_in_range e [] empty_static_env empty_heap.
Proof.
  intros Hnumbers. split; [ unfold static_code_closed; simpl; constructor | ].
  split; [ exact Hnumbers | ]. split; [ intros x v [] | ].
  split; [ | intros l c [] ].
  split; [ intros id c [] | intros s allocated [] ].
Qed.

(* Two worlds of an exit by [loop_k]: with the value that the body of
   the loop gives, which the handler of [loop_k] accepts; and with no
   value, which it does not accept. *)
Definition entered : exit_world :=
  Exit_world loop_k [Value_const (Naked_immediate 0)] empty_static_env
    empty_heap [].
Definition empty_handed : exit_world :=
  Exit_world loop_k [] empty_static_env empty_heap [].

Lemma entered_accepted : accepts loop_metadata entered.
Proof. split; reflexivity. Qed.

Lemma empty_handed_refused : ~ accepts loop_metadata empty_handed.
Proof. intros [H _]. cbv in H. discriminate H. Qed.

(* [answers_kept_at_parts] at the two worlds: at the first the answer
   is to leave as the term does; at the second every ending is
   permitted. *)
Lemma kept_at_entered (o : ending) :
  answers_kept_at loop_k loop_metadata None answers_same [] entered o
  <-> o = Leaves entered.
Proof.
  exact
    (proj1
       (answers_kept_at_parts loop_k loop_metadata None answers_same []
          entered o)
       eq_refl entered_accepted).
Qed.

Lemma kept_at_empty_handed (o : ending) :
  answers_kept_at loop_k loop_metadata None answers_same [] empty_handed o.
Proof.
  exact
    (proj1
       (proj2
          (answers_kept_at_parts loop_k loop_metadata None answers_same []
             empty_handed o))
       eq_refl empty_handed_refused).
Qed.

(* The form keeps the three properties, from the answers of the top. *)
Lemma kept_at_keeps :
  answers_fail_any (answers_kept_at loop_k loop_metadata None answers_same)
  ∧ answers_avoid loop_k
      (answers_kept_at loop_k loop_metadata None answers_same)
  ∧ answers_stable [loop_x]
      (answers_kept_at loop_k loop_metadata None answers_same).
Proof.
  split; [ apply answers_kept_at_fail_any, answers_same_fail_any | ].
  split; [ apply answers_kept_at_avoid, answers_same_avoid | ].
  apply answers_kept_at_stable, answers_same_stable.
Qed.

(* The body of the loop under the form of an [Apply_cont], and so
   under the form of this section ([rebuilt_kept_at], with its
   premise). *)
Lemma loop_body_dropping :
  rebuilt_under top_good Typing_env.create
    (answers_dropping loop_k None (answers_same_at loop_k answers_same))
    loop_body loop_body.
Proof.
  apply
    (apply_cont_dropping_rebuilt top_good Typing_env.create
       (answers_same_at loop_k answers_same) enter None (Apply_cont enter)).
  apply apply_cont_rebuilt_same. intros vars w o Hk.
  unfold answers_same_at. simpl in Hk. rewrite Hk. reflexivity.
Qed.

Lemma loop_body_kept :
  rebuilt_under top_good Typing_env.create
    (answers_kept_at loop_k loop_metadata None answers_same) loop_body
    loop_body.
Proof. apply rebuilt_kept_at, loop_body_dropping. Qed.

Lemma loop_body_kept_permits (vars : env) (w : exit_world) (o : ending) :
  answers_dropping loop_k None (answers_same_at loop_k answers_same) vars w o
  -> answers_kept_at loop_k loop_metadata None answers_same vars w o.
Proof. apply answers_kept_at_permits. Qed.

(* THE [Let_cont] THAT STAYS, the values accepted, with all its
   premises: [short], whose body enters the handler with 0, is a
   rebuilding of itself. *)
Lemma stays_rebuilt :
  rebuilt_under top_good Typing_env.create answers_same short short.
Proof.
  apply
    (let_cont_kept_rebuilt top_good top_good Typing_env.create loop_env
       answers_same loop_k [loop_x] loop_metadata loop_metadata None
       (Apply_cont pass) (Apply_cont pass) loop_body loop_body eq_refl
       eq_refl (answers_same_avoid loop_k) (answers_same_stable [loop_x]) I
       (conj eq_refl eq_refl) (loop_body_admits []) loop_body_kept).
  apply apply_cont_rebuilt_same. intros vars w o _. reflexivity.
Qed.

(* THE VALUES NOT ACCEPTED. The body applies [loop_k] to no argument,
   and the handler has one parameter: the [Let_cont] goes wrong. Under
   the form of this section an application of another continuation is
   a rebuilding of that body; under the form of an [Apply_cont] it is
   not. *)
Definition empty_enter : apply_cont := Apply_cont_expr loop_k [] None.
Definition refused : expr :=
  Let_cont_non_recursive loop_k
    (Handler [loop_x] loop_metadata (Apply_cont pass)) (Apply_cont empty_enter).
Definition unused : expr :=
  Let_cont_non_recursive loop_k
    (Handler [loop_x] loop_metadata (Apply_cont pass)) (Apply_cont out).

Lemma refused_body_kept :
  rebuilt_under top_good Typing_env.create
    (answers_kept_at loop_k loop_metadata None answers_same)
    (Apply_cont empty_enter) (Apply_cont out).
Proof.
  apply
    (rebuilt_answers_at_exits top_good Typing_env.create
       (answers_any_at loop_k answers_same)
       (answers_kept_at loop_k loop_metadata None answers_same)
       (Apply_cont empty_enter) (Apply_cont out)).
  - intros vars statics hp rd valuation w _ _ _ Hw o.
    apply (proj1 (apply_cont_alone empty_enter vars statics hp rd (Leaves w)))
      in Hw.
    simpl in Hw. injection Hw as ->.
    unfold answers_kept_at, answers_any_at. simpl.
    split; [ intros _; exact I | ].
    intros _ [H _]. cbv in H. discriminate H.
  - apply apply_cont_any_rebuilt. intros vars w o Hk. unfold answers_any_at.
    rewrite Hk. exact I.
Qed.

Lemma refused_body_not_dropping :
  ~ rebuilt_under top_good Typing_env.create
      (answers_dropping loop_k None (answers_same_at loop_k answers_same))
      (Apply_cont empty_enter) (Apply_cont out).
Proof.
  intros Hrebuilt. destruct top_start as [valuation Hstart].
  destruct (top_start_counted (Apply_cont empty_enter) eq_refl)
    as [Hclosed Hrange].
  destruct
    (Hrebuilt [] empty_static_env empty_heap [] valuation Hstart Hclosed
       Hrange)
    as [_ Hends].
  destruct
    (Hends (Leaves (Exit_world loop_out [] empty_static_env empty_heap [])))
    as [Hwrong | (w & Hw & Hafter)].
  - exists 0%nat. eexists. split; [ reflexivity | split; reflexivity ].
  - pose proof
      (proj1
         (apply_cont_alone empty_enter [] empty_static_env empty_heap [] Fails)
         Hwrong)
      as H.
    simpl in H. discriminate H.
  - apply
      (proj1
         (apply_cont_alone empty_enter [] empty_static_env empty_heap []
            (Leaves w)))
      in Hw.
    simpl in Hw. injection Hw as ->. cbv in Hafter. discriminate Hafter.
Qed.

(* THE [Let_cont] THAT STAYS, the values not accepted, with all its
   premises. No exit of the body is one that the handler accepts, so
   every environment is admitted. *)
Lemma refused_admits :
  exits_admit top_good top_good Typing_env.create (Apply_cont empty_enter)
    loop_k [loop_x] loop_metadata loop_env.
Proof.
  intros vars statics hp rd w handler_vars valuation _ _ _ Hw _ Hkinds _ _.
  apply (proj1 (apply_cont_alone empty_enter vars statics hp rd (Leaves w)))
    in Hw.
  simpl in Hw. injection Hw as ->. cbv in Hkinds. discriminate Hkinds.
Qed.

Lemma refused_rebuilt :
  rebuilt_under top_good Typing_env.create answers_same refused unused.
Proof.
  apply
    (let_cont_kept_rebuilt top_good top_good Typing_env.create loop_env
       answers_same loop_k [loop_x] loop_metadata loop_metadata None
       (Apply_cont pass) (Apply_cont pass) (Apply_cont empty_enter)
       (Apply_cont out) eq_refl eq_refl (answers_same_avoid loop_k)
       (answers_same_stable [loop_x]) I (conj eq_refl eq_refl) refused_admits
       refused_body_kept).
  apply apply_cont_rebuilt_same. intros vars w o _. reflexivity.
Qed.

(* A run of each from the empty start: the first goes wrong, the
   second leaves by [loop_out]. *)
Lemma refused_goes_wrong :
  behaves (alone refused [] empty_static_env empty_heap []) Goes_wrong.
Proof. exists 2%nat. reflexivity. Qed.

Lemma unused_leaves :
  exits_world (alone unused [] empty_static_env empty_heap [])
    (Exit_world loop_out [] empty_static_env empty_heap []).
Proof.
  exists 1%nat. eexists. split; [ reflexivity | ]. split; reflexivity.
Qed.

(* ======================================================================== *)
(* A [Let_cont] that is not made again                                      *)
(* ======================================================================== *)

(* NO USE. An application of [loop_out] has no exit by [loop_k]; so
   it admits any environment for a handler ([exits_admit_none]), and
   it is a rebuilding of [unused], of whose handler nothing is asked
   ([let_cont_no_use_rebuilt], with all its premises). *)
Lemma out_shows_none :
  exits_shown top_good Typing_env.create (Apply_cont out) loop_k loop_metadata
    [].
Proof. apply apply_cont_exits_shown_other. intros H. discriminate H. Qed.

Lemma out_admits :
  exits_admit top_good top_good Typing_env.create (Apply_cont out) loop_k
    [loop_x] loop_metadata loop_env.
Proof. apply exits_admit_none, out_shows_none. Qed.

Lemma out_any :
  rebuilt_under top_good Typing_env.create
    (answers_any_at loop_k answers_same) (Apply_cont out) (Apply_cont out).
Proof.
  apply apply_cont_rebuilt_same. intros vars w o Hk. unfold answers_any_at.
  simpl in Hk. rewrite Hk. reflexivity.
Qed.

Lemma unused_no_use_rebuilt :
  rebuilt_under top_good Typing_env.create answers_same unused
    (Apply_cont out).
Proof.
  exact
    (let_cont_no_use_rebuilt top_good Typing_env.create answers_same loop_k
       [loop_x] loop_metadata (Apply_cont pass) (Apply_cont out)
       (Apply_cont out) eq_refl out_shows_none out_any).
Qed.

(* THE CONTINUATION DOES NOT OCCUR IN THE REBUILT BODY. [unused] is a
   rebuilding of itself by the rule of a [Let_cont] that keeps its
   parameters; its body does not name [loop_k], so the body may be
   put for it ([rebuilt_let_cont_unused], with its premises). *)
Lemma unused_rebuilt_itself :
  rebuilt_under top_good Typing_env.create answers_same unused unused.
Proof.
  apply
    (let_cont_rebuilt top_good top_good Typing_env.create loop_env
       answers_same loop_k [loop_x] loop_metadata (Apply_cont pass)
       (Apply_cont pass) (Apply_cont out) (Apply_cont out) eq_refl eq_refl
       (answers_same_avoid loop_k) (answers_same_stable [loop_x]) out_admits).
  - apply apply_cont_rebuilt_same. intros vars w o Hk.
    unfold answers_same_at. simpl in Hk. rewrite Hk. reflexivity.
  - apply apply_cont_rebuilt_same. intros vars w o _. reflexivity.
Qed.

Lemma unused_dropped :
  rebuilt_under top_good Typing_env.create answers_same unused
    (Apply_cont out).
Proof.
  apply
    (rebuilt_let_cont_unused top_good Typing_env.create answers_same unused
       loop_k (Handler [loop_x] loop_metadata (Apply_cont pass))
       (Apply_cont out) eq_refl);
    [ | exact unused_rebuilt_itself ].
  intros [H | []]. discriminate H.
Qed.

(* THE REBUILT BODY IS ONE APPLICATION OF THE CONTINUATION. A
   [Let_cont] whose handler has no parameter and whose body applies
   its continuation: it is a rebuilding of itself, and its handler
   may be put for it ([rebuilt_let_cont_jump], with its premises). *)
Definition jump_to : apply_cont := Apply_cont_expr loop_dead [] None.
Definition jump : expr :=
  Let_cont_non_recursive loop_dead (Handler [] no_metadata (Apply_cont out))
    (Apply_cont jump_to).

Lemma jump_admits :
  exits_admit top_good top_good Typing_env.create (Apply_cont jump_to)
    loop_dead [] no_metadata Typing_env.create.
Proof.
  intros vars statics hp rd w handler_vars valuation Hstart _ _ Hw _ _ _
    Hbind.
  apply (proj1 (apply_cont_alone jump_to vars statics hp rd (Leaves w))) in Hw.
  simpl in Hw. injection Hw as ->. simpl in Hbind. injection Hbind as <-.
  exists valuation. exact Hstart.
Qed.

Lemma jump_rebuilt_itself :
  rebuilt_under top_good Typing_env.create answers_same jump jump.
Proof.
  apply
    (let_cont_rebuilt top_good top_good Typing_env.create Typing_env.create
       answers_same loop_dead [] no_metadata (Apply_cont out) (Apply_cont out)
       (Apply_cont jump_to) (Apply_cont jump_to) eq_refl eq_refl
       (answers_same_avoid loop_dead) (answers_same_stable []) jump_admits).
  - apply apply_cont_rebuilt_same. intros vars w o Hk.
    unfold answers_same_at. simpl in Hk. rewrite Hk. reflexivity.
  - apply apply_cont_rebuilt_same. intros vars w o _. reflexivity.
Qed.

Lemma jump_handler_alone :
  rebuilt_under top_good Typing_env.create answers_same jump (Apply_cont out).
Proof.
  exact
    (rebuilt_let_cont_jump top_good Typing_env.create answers_same jump
       loop_dead no_metadata (Apply_cont out) eq_refl jump_rebuilt_itself).
Qed.

Lemma jump_leaves :
  exits_world (alone jump [] empty_static_env empty_heap [])
    (Exit_world loop_out [] empty_static_env empty_heap []).
Proof.
  exists 2%nat. eexists. split; [ reflexivity | ]. split; reflexivity.
Qed.

(* ======================================================================== *)
(* A unit, from an environment that is not the empty one                    *)
(* ======================================================================== *)

(* A unit that imports one symbol and gives it to its way out, under
   the environment that knows that symbol. The start of the unit is a
   start under it, the unit is a refinement of itself from it, and so
   the unit refines itself ([refines_from_start_unit], with all its
   premises). *)
Definition unit_symbol : symbol := 1%positive.
Definition unit_imports : list (symbol * import_class) :=
  [(unit_symbol, Import_unknown)].
Definition unit_env : Typing_env.t :=
  Typing_env.add_symbol_definition Typing_env.create unit_symbol.
Definition unit_term : expr :=
  Apply_cont (Apply_cont_expr loop_out [Symbol unit_symbol] None).

Lemma unit_start :
  ∃ valuation : env,
    starts good_always unit_env (imports_statics unit_imports) [] valuation.
Proof.
  destruct
    (proj2
       (starts_always Typing_env.create (imports_statics unit_imports) [])
       (create_satisfied _ _))
    as [valuation (_ & Hsat & _ & _)].
  exists valuation.
  split; [ intros x Hx; discriminate Hx | ].
  split;
    [ exact
        (proj2
           (add_symbol_definition_satisfied (fun _ => False)
              (imports_statics unit_imports) valuation Typing_env.create
              unit_symbol)
           Hsat)
    | ].
  split; [ intros x Hx; discriminate Hx | exact I ].
Qed.

Lemma unit_term_refines :
  expr_refines_from good_always unit_env unit_term unit_term.
Proof.
  apply rebuilt_same_refines; [ reflexivity | reflexivity | ].
  apply apply_cont_rebuilt_same. intros vars w o _. reflexivity.
Qed.

Lemma unit_refines_itself : unit_refines unit_imports unit_term unit_term.
Proof.
  destruct unit_start as [valuation Hstart].
  exact
    (refines_from_start_unit good_always unit_imports unit_env unit_term
       unit_term valuation Hstart eq_refl unit_term_refines).
Qed.

(* What that unit imports is valid; and the unit refines itself by
   the judgement with the property that the static environment is
   valid, with those of the tags and of the range
   ([refines_from_valid_unit], with its premises). *)
Lemma unit_imports_valid :
  FlambdaClosuresSpec.statics_valid (imports_statics unit_imports).
Proof. apply imports_statics_valid. Qed.

Lemma unit_valid_refines : unit_refines unit_imports unit_term unit_term.
Proof.
  apply refines_from_valid_unit; [ reflexivity | ].
  apply rebuilt_same_refines; [ reflexivity | reflexivity | ].
  apply apply_cont_rebuilt_same. intros vars w o _. reflexivity.
Qed.

Lemma unit_valid_tags_refines :
  unit_refines unit_imports unit_term unit_term.
Proof.
  apply refines_from_valid_tags_unit; [ reflexivity | ].
  apply rebuilt_same_refines; [ reflexivity | reflexivity | ].
  apply apply_cont_rebuilt_same. intros vars w o _. reflexivity.
Qed.

(* A JUDGEMENT AT A STRONGER PROPERTY: the unit judged at the property
   that every valuation has is judged at that property with the
   range; and so is a rebuilding of the body of the loop. *)
Lemma unit_term_refines_in_range :
  expr_refines_from (with_range good_always) unit_env unit_term unit_term.
Proof.
  apply (expr_refines_from_stronger good_always (with_range good_always));
    [ intros statics valuation _; exact I | exact unit_term_refines ].
Qed.

Lemma loop_body_kept_in_range :
  rebuilt_under (with_range top_good) Typing_env.create
    (answers_kept_at loop_k loop_metadata None answers_same) loop_body
    loop_body.
Proof.
  apply (rebuilt_under_stronger top_good (with_range top_good));
    [ intros statics valuation [H _]; exact H | exact loop_body_kept ].
Qed.

(* A run of the unit: it leaves with the symbol. *)
Lemma unit_leaves :
  exits_world (alone unit_term [] (imports_statics unit_imports) empty_heap [])
    (Exit_world loop_out [Value_symbol unit_symbol]
       (imports_statics unit_imports) empty_heap []).
Proof.
  exists 0%nat. eexists. split; [ reflexivity | ]. split; reflexivity.
Qed.

(* ======================================================================== *)
(* An [Apply_cont]: the answers at its own exits, and values mapped         *)
(* ======================================================================== *)

(* THE ANSWERS AT ITS OWN EXITS. The body of the loop, a rebuilding
   of itself where the exits by [loop_k] are left as they are, is
   one under answers that say something else of the exits by
   [loop_out] ([apply_cont_answers_at], with its premise). *)
Lemma loop_body_answers_at :
  rebuilt_under top_good Typing_env.create
    (answers_same_at loop_k (answers_any_at loop_out answers_same)) loop_body
    loop_body.
Proof.
  apply
    (apply_cont_answers_at top_good Typing_env.create
       (answers_same_at loop_k answers_same)
       (answers_same_at loop_k (answers_any_at loop_out answers_same)) enter
       (Apply_cont enter)).
  - intros vars w o Hk. unfold answers_same_at. simpl in Hk. rewrite Hk.
    reflexivity.
  - apply apply_cont_rebuilt_same. intros vars w o Hk.
    unfold answers_same_at. simpl in Hk. rewrite Hk. reflexivity.
Qed.

(* An application of [loop_out] to 0 and 1, and the same to 1 and 0. *)
Definition two : apply_cont :=
  Apply_cont_expr loop_out
    [Const (Naked_immediate 0); Const (Naked_immediate 1)] None.
Definition two_swapped : apply_cont :=
  Apply_cont_expr loop_out
    [Const (Naked_immediate 1); Const (Naked_immediate 0)] None.

Lemma two_swapped_same :
  rebuilt_under top_good Typing_env.create answers_same
    (Apply_cont two_swapped) (Apply_cont two_swapped).
Proof. apply apply_cont_rebuilt_same. intros vars w o _. reflexivity. Qed.

(* THE VALUES MAPPED, with all the premises of the leaf: the values
   in the other order. *)
Lemma two_mapped :
  rebuilt_under top_good Typing_env.create
    (answers_mapped loop_out (@rev value) answers_same) (Apply_cont two)
    (Apply_cont two_swapped).
Proof.
  apply
    (apply_cont_mapped_rebuilt top_good Typing_env.create answers_same
       (@rev value) two
       [Const (Naked_immediate 1); Const (Naked_immediate 0)]
       (Apply_cont two_swapped)).
  - intros statics vars valuation vs _ Hvs. simpl in Hvs.
    injection Hvs as <-. reflexivity.
  - intros _. reflexivity.
  - exact two_swapped_same.
Qed.

(* THE ARGUMENTS REORDERED: those that a first mask keeps, then those
   that a second keeps. *)
Lemma two_reordered :
  rebuilt_under top_good Typing_env.create
    (answers_reordered loop_out [false; true] [true; false] answers_same)
    (Apply_cont two) (Apply_cont two_swapped).
Proof.
  exact
    (apply_cont_reordered_rebuilt top_good Typing_env.create answers_same two
       [false; true] [true; false] (Apply_cont two_swapped) two_swapped_same).
Qed.

(* THE FIRST ARGUMENT REPLACED BY A CONSTANT, with its premises. *)
Definition two_first : apply_cont :=
  Apply_cont_expr loop_out
    [Const (Naked_immediate 7); Const (Naked_immediate 1)] None.

Lemma two_first_rebuilt :
  rebuilt_under top_good Typing_env.create
    (answers_first_free loop_out answers_same) (Apply_cont two)
    (Apply_cont two_first).
Proof.
  apply
    (apply_cont_first_rebuilt top_good Typing_env.create answers_same loop_out
       (Const (Naked_immediate 0)) (Naked_immediate 7)
       [Const (Naked_immediate 1)] [Const (Naked_immediate 1)] None None).
  - constructor; [ apply simple_as_same | constructor ].
  - intros vars w _. reflexivity.
Qed.

(* The two forms keep the three properties, from the answers of the
   top. *)
Lemma mapped_keeps :
  answers_fail_any (answers_mapped loop_out (@rev value) answers_same)
  ∧ answers_avoid loop_k (answers_mapped loop_out (@rev value) answers_same)
  ∧ answers_stable [loop_x]
      (answers_mapped loop_out (@rev value) answers_same).
Proof.
  split; [ apply answers_mapped_fail_any, answers_same_fail_any | ].
  split; [ apply answers_mapped_avoid, answers_same_avoid | ].
  apply answers_mapped_stable, answers_same_stable.
Qed.

Lemma first_free_keeps :
  answers_fail_any (answers_first_free loop_out answers_same)
  ∧ answers_avoid loop_k (answers_first_free loop_out answers_same)
  ∧ answers_stable [loop_x] (answers_first_free loop_out answers_same).
Proof.
  split; [ apply answers_first_free_fail_any, answers_same_fail_any | ].
  split; [ apply answers_first_free_avoid, answers_same_avoid | ].
  apply answers_first_free_stable, answers_same_stable.
Qed.

(* A run of each of the three applications from the empty start. *)
Lemma two_leaves :
  exits_world (alone (Apply_cont two) [] empty_static_env empty_heap [])
    (Exit_world loop_out
       [Value_const (Naked_immediate 0); Value_const (Naked_immediate 1)]
       empty_static_env empty_heap []).
Proof.
  exists 0%nat. eexists. split; [ reflexivity | ]. split; reflexivity.
Qed.

Lemma two_swapped_leaves :
  exits_world
    (alone (Apply_cont two_swapped) [] empty_static_env empty_heap [])
    (Exit_world loop_out
       [Value_const (Naked_immediate 1); Value_const (Naked_immediate 0)]
       empty_static_env empty_heap []).
Proof.
  exists 0%nat. eexists. split; [ reflexivity | ]. split; reflexivity.
Qed.

Lemma two_first_leaves :
  exits_world (alone (Apply_cont two_first) [] empty_static_env empty_heap [])
    (Exit_world loop_out
       [Value_const (Naked_immediate 7); Value_const (Naked_immediate 1)]
       empty_static_env empty_heap []).
Proof.
  exists 0%nat. eexists. split; [ reflexivity | ]. split; reflexivity.
Qed.

(* ======================================================================== *)
(* What a list of outer places knew                                         *)
(* ======================================================================== *)

(* The environment that knows nothing knows no variable, and the
   environment of the handler of the loop is well formed. *)
Lemma create_knows_none (x : variable) :
  Typing_env.mem None Typing_env.create (Name_var x) = false.
Proof. reflexivity. Qed.

Lemma loop_env_well_formed : typing_env_well_formed loop_env = true.
Proof. reflexivity. Qed.

(* A list of one place, the empty start; and a list of two, with the
   environment of the handler of the loop, its parameter at 0, put in
   front. *)
Definition one_place : list (Typing_env.t * env) := [(Typing_env.create, [])].
Definition two_places : list (Typing_env.t * env) :=
  (loop_env, [(loop_x, Value_const (Naked_immediate 0))]) :: one_place.

(* THE LISTS, each statement with its premises: [outers_known_nil]
   and [outers_known_here]; [outers_known_more]; [outers_known_cons]. *)
Lemma one_place_known : outers_known Typing_env.create one_place.
Proof.
  exact
    (outers_known_here Typing_env.create [] [] eq_refl
       (outers_known_nil Typing_env.create)).
Qed.

Lemma one_place_known_more : outers_known loop_env one_place.
Proof.
  apply (outers_known_more Typing_env.create loop_env one_place);
    [ | exact one_place_known ].
  intros x Hx. rewrite create_knows_none in Hx. discriminate Hx.
Qed.

Lemma two_places_known : outers_known loop_env two_places.
Proof.
  apply outers_known_cons;
    [ exact loop_env_well_formed | | exact one_place_known_more ].
  intros x Hx. exact Hx.
Qed.

(* What the list says of a pair is what the definition says
   ([outers_known_parts]). *)
Lemma two_places_first :
  typing_env_well_formed loop_env = true
  ∧ ∀ x : variable,
      Typing_env.mem None loop_env (Name_var x) = true ->
      Typing_env.mem None loop_env (Name_var x) = true.
Proof.
  exact
    (proj1 (outers_known_parts loop_env two_places) two_places_known loop_env
       _ (or_introl eq_refl)).
Qed.

(* THE PROPERTY. [within_all_nil] and [within_all_cons]: with the two
   places it is [within] twice, that of the place in front
   outermost. *)
Lemma two_places_unfolded :
  within_all good_always two_places
  = within (within good_always Typing_env.create []) loop_env
      [(loop_x, Value_const (Naked_immediate 0))].
Proof.
  unfold two_places, one_place.
  rewrite (within_all_cons good_always loop_env _ _).
  rewrite (within_all_cons good_always Typing_env.create _ _).
  exact
    (f_equal
       (fun g : Typing_env.t -> static_env -> env -> Prop =>
          within (within g Typing_env.create []) loop_env
            [(loop_x, Value_const (Naked_immediate 0))])
       (within_all_nil good_always)).
Qed.

(* The empty start has the property with the list of one place. *)
Lemma one_place_start :
  ∃ valuation : env,
    starts (within_all good_always one_place) Typing_env.create
      empty_static_env [] valuation.
Proof. exact top_start. Qed.

(* [within_all_parts], from right to left: a start under the
   environment of the handler, with its parameter at 0, has the
   property with the two places. *)
Lemma two_places_start (statics : static_env) :
  ∃ valuation : env,
    starts (within_all good_always two_places) loop_env statics
      [(loop_x, Value_const (Naked_immediate 0))] valuation.
Proof.
  destruct
    (loop_env_starts [] statics (Value_const (Naked_immediate 0)) eq_refl)
    as [valuation Hstart].
  exists valuation.
  destruct (proj1 (starts_parts _ _ _ _ _) Hstart)
    as (Hbound & Hsat & Hagrees & Hwithin).
  destruct (proj1 (within_parts _ _ _ _ _ _) Hwithin)
    as (_ & Hsat0 & Hagrees0).
  apply (proj2 (starts_parts _ _ _ _ _)).
  refine (conj Hbound (conj Hsat (conj Hagrees _))).
  apply
    (proj2
       (within_all_parts good_always two_places loop_env statics valuation)).
  split; [ exact I | ].
  intros outer vars_outer [Heq | [Heq | []]]; injection Heq as <- <-.
  - exact (conj Hsat Hagrees).
  - exact (conj Hsat0 Hagrees0).
Qed.

(* THE PROPERTY IS KEPT. [within_all_defined], with all its premises,
   in [starts_defined]: with the parameter of the loop defined and
   bound to a value of its kind, a start with any list kept under
   the empty environment gives one under the environment of the
   handler. *)
Lemma loop_x_defined (outers : list (Typing_env.t * env))
    (statics : static_env) (vars valuation : env) (v : value) :
  outers_known Typing_env.create outers ->
  kind_of_value v = loop_kind ->
  starts (within_all good_always outers) Typing_env.create statics vars
    valuation ->
  starts (within_all good_always outers) loop_env statics
    ((loop_x, v) :: vars) ((loop_x, v) :: valuation).
Proof.
  intros Hknown Hkind Hstart.
  apply
    (starts_defined (within_all good_always outers)
       (within_all good_always outers) Typing_env.create statics vars
       valuation loop_x loop_kind v eq_refl eq_refl Hkind Hstart).
  destruct (proj1 (starts_parts _ _ _ _ _) Hstart)
    as (_ & _ & _ & Hwithin).
  exact
    (within_all_defined good_always good_always outers Typing_env.create
       loop_env statics valuation loop_x v Hknown eq_refl Hwithin I).
Qed.

(* [within_all_extended], with all its premises: the valuation with
   one variable more, which the empty environment does not know,
   keeps what the empty environment knew. *)
Lemma one_place_extended (statics : static_env) (valuation : env) (v : value) :
  within_all good_always one_place Typing_env.create statics valuation ->
  within_all good_always one_place loop_env statics ((loop_x, v) :: valuation).
Proof.
  intros Hwithin.
  apply
    (within_all_extended good_always good_always one_place Typing_env.create
       loop_env statics valuation ((loop_x, v) :: valuation) one_place_known);
    [ | exact Hwithin | exact I ].
  intros x Hx. rewrite create_knows_none in Hx. discriminate Hx.
Qed.

(* [within_all_follows], with all its premises: the property follows
   a [Let] of the parameter of the loop, of any defining expression,
   from the empty environment. *)
Lemma one_place_follows (d : named) :
  good_follows (within_all good_always one_place)
    (within_all good_always one_place) Typing_env.create loop_x loop_kind d
    loop_env.
Proof.
  apply
    (within_all_follows good_always good_always one_place Typing_env.create
       loop_x loop_kind d loop_env one_place_known eq_refl).
  apply good_always_follows.
Qed.

(* THE WAY DOWN WITH EVERY LIST KEPT, of a [Let_cont]: [short], whose
   handler is one application of [loop_out] to its parameter. The
   leaves: the body, by the continuation of the [Let_cont] and by
   [loop_out]; and the handler. *)
Lemma loop_body_shown_all :
  exits_shown_all good_always Typing_env.create loop_body loop_k loop_metadata
    [(Typing_env.create, [Const (Naked_immediate 0)])].
Proof.
  intros outers _.
  exact
    (apply_cont_exits_shown (within_all good_always outers) Typing_env.create
       enter loop_metadata).
Qed.

Lemma loop_body_shown_all_out :
  exits_shown_all good_always Typing_env.create loop_body loop_out
    loop_metadata [].
Proof. intros outers _. apply apply_cont_exits_shown_other. discriminate. Qed.

Lemma pass_shown_all :
  exits_shown_all good_always loop_env (Apply_cont pass) loop_out loop_metadata
    [(loop_env, [Var loop_x])].
Proof.
  intros outers _.
  exact
    (apply_cont_exits_shown (within_all good_always outers) loop_env pass
       loop_metadata).
Qed.

(* [exits_shown_all_here]: the exits at the property itself. *)
Lemma loop_body_shown_here :
  exits_shown good_always Typing_env.create loop_body loop_k loop_metadata
    [(Typing_env.create, [Const (Naked_immediate 0)])].
Proof. exact (exits_shown_all_here _ _ _ _ _ _ loop_body_shown_all). Qed.

(* [exits_shown_all_within], with its premises: the family that the
   rules of a [Let_cont] ask of the body, at the property with any
   list kept. *)
Lemma loop_body_shown_within (outers : list (Typing_env.t * env))
    (vars : env) :
  outers_known Typing_env.create outers ->
  exits_shown (within (within_all good_always outers) Typing_env.create vars)
    Typing_env.create loop_body loop_k loop_metadata
    [(Typing_env.create, [Const (Naked_immediate 0)])].
Proof.
  intros Hknown.
  exact
    (exits_shown_all_within good_always Typing_env.create loop_body loop_k
       loop_metadata _ outers eq_refl Hknown loop_body_shown_all vars).
Qed.

(* The exit of the body by [loop_k] admits the environment of the
   handler, at the property with any list kept. *)
Lemma loop_body_admits_all (outers : list (Typing_env.t * env)) :
  outers_known Typing_env.create outers ->
  exits_admit (within_all good_always outers) (within_all good_always outers)
    Typing_env.create loop_body loop_k [loop_x] loop_metadata loop_env.
Proof.
  intros Hknown vars statics hp rd w handler_vars valuation Hstart _ _ Hw _ _
    _ Hbind.
  apply (proj1 (apply_cont_alone enter vars statics hp rd (Leaves w))) in Hw.
  simpl in Hw. injection Hw as ->. simpl in Hbind. injection Hbind as <-.
  exists ((loop_x, Value_const (Naked_immediate 0)) :: valuation).
  exact
    (loop_x_defined outers statics vars valuation
       (Value_const (Naked_immediate 0)) Hknown eq_refl Hstart).
Qed.

(* THE [Let_cont], by [let_cont_exits_shown] at the property with any
   list kept, with all its premises. What the body says is used at
   the list; what the handler says is used at the same list, which
   its environment knows ([outers_known_more], with its premise). *)
Lemma short_shown_all :
  exits_shown_all good_always Typing_env.create short loop_out loop_metadata
    [(loop_env, [Var loop_x])].
Proof.
  intros outers Hknown.
  apply
    (let_cont_exits_shown (within_all good_always outers) Typing_env.create
       loop_env loop_k loop_out [loop_x] loop_metadata loop_metadata
       (Apply_cont pass) loop_body [] [(loop_env, [Var loop_x])] eq_refl
       (loop_body_admits_all outers Hknown)).
  - exact (loop_body_shown_all_out outers Hknown).
  - apply pass_shown_all.
    apply (outers_known_more Typing_env.create loop_env outers);
      [ | exact Hknown ].
    intros x Hx. rewrite create_knows_none in Hx. discriminate Hx.
Qed.

(* What that gives of the run of [short] above ([short_leaves]), at
   the list of one place: its exit is the use, the argument of the
   use has the value of the exit, and the valuation of the use keeps
   what the empty start knew. *)
Lemma short_exit_covered :
  ∃ vars_use valuation : env,
    starts (within_all good_always one_place) loop_env empty_static_env
      vars_use valuation
    ∧ eval_simples vars_use [Var loop_x]
      = Some [Value_const (Naked_immediate 0)].
Proof.
  destruct top_start as [valuation Hstart].
  destruct (top_start_counted short eq_refl) as (Hstatics & Hrange).
  destruct
    (short_shown_all one_place one_place_known [] empty_static_env empty_heap
       []
       (Exit_world loop_out [Value_const (Naked_immediate 0)] empty_static_env
          empty_heap [])
       valuation Hstart Hstatics Hrange short_leaves eq_refl eq_refl eq_refl)
    as (use & vars_use & valuation' & Hin & Huse & Hargs & _).
  destruct Hin as [<- | []]. exists vars_use, valuation'.
  exact (conj Huse Hargs).
Qed.

(* THE WAY DOWN AT A STRONGER PROPERTY: [exits_shown_stronger], with
   its premises. The exit of the body of the loop, shown at the
   property that every valuation has, is shown at that property with
   the range: its use is under the environment that knows nothing,
   where a start whose static environment is in range has it. *)
Lemma loop_body_shown_in_range :
  exits_shown (with_range good_always) Typing_env.create loop_body loop_k
    loop_metadata [(Typing_env.create, [Const (Naked_immediate 0)])].
Proof.
  apply
    (exits_shown_stronger good_always (with_range good_always)
       Typing_env.create loop_body loop_k loop_metadata _);
    [ | | exact loop_body_shown_here ].
  - intros statics valuation _. exact I.
  - intros use statics vars_use valuation [<- | []] Hstart _ Hstatics.
    exists valuation.
    apply
      (starts_weaker good_always (with_range good_always) Typing_env.create
         statics vars_use valuation);
      [ | exact Hstart ].
    intros _.
    apply (proj2 (with_range_parts good_always Typing_env.create statics
                    valuation)).
    split; [ exact I | ]. exact (range_create statics valuation Hstatics).
Qed.
