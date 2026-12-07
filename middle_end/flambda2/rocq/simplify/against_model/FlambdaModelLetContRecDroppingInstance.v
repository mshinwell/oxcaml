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

(* THE ORIGIN OF THIS FILE. The term, its environments and the lemmas
   on them are those of the first instance of
   FlambdaModelExitsInstances.v, a file of this folder (the loop
   and [loop_start_counted], [loop_env_starts], [loop_k_entered],
   [loop_entries], [loop_rebuilt_dead_gone], [loop_rebuilt_ends]),
   written again for a handler of two parameters that loses one. No
   file of the compiler was read for this file. *)

(* AN INSTANCE of the rule of a recursive [Let_cont] whose
   handlers lose parameters
   (FlambdaModelLetContRecDroppingSpec.let_cont_rec_dropping_rebuilt_statement):
   a term and its environments written out, of which ALL THE PREMISES
   of the rule are proved together, so that its premises can hold
   together. It shows no more: not that the rule is false without one
   of them.

   The term is a loop of one handler with two parameters, of which
   the handler reads the first only. The body enters the handler, and
   the handler enters itself once and then leaves. The rebuilt term is
   the loop with the one parameter that is read, each of the two
   applications having lost its second argument. THE MASK IS USED: the
   mask of the continuation of the loop is not the mask that keeps
   every parameter ([fewer_mask_used]), and the rebuilt handler has
   one parameter where the handler has two.

   Nothing here is about Simplify. Nothing here needs review but that
   the instance is of the rule ([fewer_rebuilt]) and that every lemma
   ends in Qed. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec FlambdaValueSpec FlambdaHeapSpec FlambdaSemanticsSpec
  FlambdaExitWorldSpec FlambdaBindersSpec FlambdaRunUnderSpec
  FlambdaNominalSpec FlambdaUnusedParamsSpec FlambdaWellFormedSpec
  FlambdaRangeSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaBindingTime FlambdaTypingEnv FlambdaTypingEnvSpec
  FlambdaTypingEnvProofs.
From SimplifyAgainstModel Require Import FlambdaModelParamsDroppedSpec
  FlambdaModelTagsSpec FlambdaModelExitsSpec FlambdaModelExitsProofs
  FlambdaModelLetContRecDroppingSpec FlambdaModelLetContRecDroppingProofs.
Import ListNotations.

(* ======================================================================== *)
(* The loop, and the loop with one parameter                                *)
(* ======================================================================== *)

(* The body enters the handler of [fewer_k] with 0 and 5. That
   handler reads its first parameter only: at 0 it enters itself with
   1 and 7; at 1 it leaves by [fewer_out], which the term does not
   bind. *)
Definition fewer_k : continuation := 1%positive.
Definition fewer_out : continuation := 3%positive.
Definition fewer_x : variable := 1%positive.
Definition fewer_y : variable := 2%positive.
Definition fewer_kind : flambda_kind := Naked_number Kind_naked_immediate.
Definition fewer_metadata : handler_metadata :=
  make_handler_metadata [fewer_kind; fewer_kind].

Definition fewer_enter : apply_cont :=
  Apply_cont_expr fewer_k
    [Const (Naked_immediate 0); Const (Naked_immediate 5)] None.
Definition fewer_again : apply_cont :=
  Apply_cont_expr fewer_k
    [Const (Naked_immediate 1); Const (Naked_immediate 7)] None.
Definition fewer_leave : apply_cont := Apply_cont_expr fewer_out [] None.

Definition fewer_body : expr := Apply_cont fewer_enter.
Definition fewer_handler : expr :=
  Switch (Var fewer_x) [(0%Z, fewer_again); (1%Z, fewer_leave)].
Definition fewer_group : list (continuation * continuation_handler) :=
  [(fewer_k, Handler [fewer_x; fewer_y] fewer_metadata fewer_handler)].
Definition fewer_term : expr := Let_cont_recursive fewer_group fewer_body.

(* The mask of [fewer_k] keeps the first parameter and drops the
   second; no other continuation has a mask. *)
Definition fewer_mask (k : continuation) : option (list bool) :=
  if Pos.eqb k fewer_k then Some [true; false] else None.

(* The rebuilt term: the handler has the first parameter only, and
   each application of [fewer_k] its first argument only. *)
Definition fewer_metadata_kept : handler_metadata :=
  make_handler_metadata [fewer_kind].
Definition fewer_enter_kept : apply_cont :=
  Apply_cont_expr fewer_k [Const (Naked_immediate 0)] None.
Definition fewer_again_kept : apply_cont :=
  Apply_cont_expr fewer_k [Const (Naked_immediate 1)] None.
Definition fewer_body_kept : expr := Apply_cont fewer_enter_kept.
Definition fewer_handler_kept : expr :=
  Switch (Var fewer_x) [(0%Z, fewer_again_kept); (1%Z, fewer_leave)].
Definition fewer_group_kept : list (continuation * continuation_handler) :=
  [(fewer_k, Handler [fewer_x] fewer_metadata_kept fewer_handler_kept)].
Definition fewer_term_kept : expr :=
  Let_cont_recursive fewer_group_kept fewer_body_kept.

(* THE MASK IS USED: it is not the mask that keeps every parameter. *)
Lemma fewer_mask_used :
  fewer_mask fewer_k = Some [true; false]
  ∧ keep_all_or (fewer_mask fewer_k) [fewer_x; fewer_y] = [fewer_x].
Proof. split; reflexivity. Qed.

(* The environment of the handler of [fewer_k]: its two parameters
   defined, at their kind, in their order. *)
Definition fewer_env_x : Typing_env.t :=
  Typing_env.add_variable_definition Typing_env.create fewer_x fewer_kind
    Name_mode.normal.
Definition fewer_env : Typing_env.t :=
  Typing_env.add_variable_definition fewer_env_x fewer_y fewer_kind
    Name_mode.normal.
Definition fewer_target (k : continuation) : option Typing_env.t :=
  if Pos.eqb k fewer_k then Some fewer_env else None.

(* ======================================================================== *)
(* A run of each                                                            *)
(* ======================================================================== *)

(* The start is one that the judgements count: under the environment
   that knows nothing, with closed static code, in range. *)
Lemma fewer_start_counted :
  (∃ valuation : env,
    starts good_always Typing_env.create empty_static_env [] valuation)
  ∧ static_code_closed empty_static_env
  ∧ start_in_range fewer_term [] empty_static_env empty_heap.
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

(* The term enters its handler with 0 and 5, enters it again with 1
   and 7, and leaves by [fewer_out]; the rebuilt term enters its
   handler with 0, again with 1, and leaves by [fewer_out]. *)
Lemma fewer_enters_again :
  ∃ conts : cont_env,
    run 4 (alone fewer_term [] empty_static_env empty_heap [])
    = Step
        (State fewer_handler
           [(fewer_y, Value_const (Naked_immediate 7));
            (fewer_x, Value_const (Naked_immediate 1))]
           conts empty_static_env empty_heap []).
Proof. eexists. reflexivity. Qed.

Lemma fewer_leaves :
  exits_world (alone fewer_term [] empty_static_env empty_heap [])
    (Exit_world fewer_out [] empty_static_env empty_heap []).
Proof.
  exists 5%nat. eexists. split; [ reflexivity | ]. split; reflexivity.
Qed.

Lemma fewer_kept_enters_again :
  ∃ conts : cont_env,
    run 4 (alone fewer_term_kept [] empty_static_env empty_heap [])
    = Step
        (State fewer_handler_kept
           [(fewer_x, Value_const (Naked_immediate 1))] conts
           empty_static_env empty_heap []).
Proof. eexists. reflexivity. Qed.

(* ======================================================================== *)
(* The entries                                                              *)
(* ======================================================================== *)

(* Two values of the kind of the parameters start a run under the
   environment of the handler, over any variables, with a valuation
   that keeps what the place of the [Let_cont] knew. *)
Lemma fewer_env_starts (def_vars : env) (statics : static_env)
    (vx vy : value) :
  kind_of_value vx = fewer_kind ->
  kind_of_value vy = fewer_kind ->
  ∃ valuation : env,
    starts (within good_always Typing_env.create def_vars) fewer_env statics
      ((fewer_y, vy) :: (fewer_x, vx) :: def_vars) valuation.
Proof.
  intros Hx Hy.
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
  pose proof
    (within_defined good_always good_always Typing_env.create def_vars
       Typing_env.create fewer_env_x statics valuation fewer_x vx eq_refl
       eq_refl Hwithin I)
    as Hwithin_x.
  pose proof
    (starts_defined good_always (within good_always Typing_env.create def_vars)
       Typing_env.create statics def_vars valuation fewer_x fewer_kind vx
       eq_refl eq_refl Hx Hstart Hwithin_x)
    as Hstart_x.
  exists ((fewer_y, vy) :: (fewer_x, vx) :: valuation).
  apply
    (starts_defined (within good_always Typing_env.create def_vars)
       (within good_always Typing_env.create def_vars) fewer_env_x statics
       ((fewer_x, vx) :: def_vars) ((fewer_x, vx) :: valuation) fewer_y
       fewer_kind vy eq_refl eq_refl Hy Hstart_x).
  exact
    (within_defined good_always good_always Typing_env.create def_vars
       fewer_env_x fewer_env statics ((fewer_x, vx) :: valuation) fewer_y vy
       eq_refl eq_refl Hwithin_x I).
Qed.

(* So every exit by [fewer_k] that the rules count as an entry (two
   values, of the kind of the parameters), of any term, starts a run
   under that environment. *)
Lemma fewer_k_entered (tenv : Typing_env.t) (bound : list variable)
    (e : expr) :
  exits_admit_outside (within good_always Typing_env.create) tenv bound e
    fewer_k [fewer_x; fewer_y] fewer_metadata (Some fewer_env).
Proof.
  intros def_vars bound_values vars statics hp rd w handler_vars valuation _ _
    _ _ _ _ Hkinds _ Hbind.
  destruct (exit_values w) as [ | vx [ | vy [ | v' vs]]];
    try discriminate Hbind.
  injection Hbind as <-. simpl in Hkinds.
  assert (Hx : kind_of_value vx = fewer_kind) by congruence.
  assert (Hy : kind_of_value vy = fewer_kind) by congruence.
  exact (fewer_env_starts def_vars (exit_statics w) vx vy Hx Hy).
Qed.

(* What [lookup] finds in the group. *)
Lemma fewer_lookup (k : continuation) :
  lookup k fewer_group
  = if Pos.eqb k fewer_k
    then Some (Handler [fewer_x; fewer_y] fewer_metadata fewer_handler)
    else None.
Proof. reflexivity. Qed.

(* THE PREMISE ON THE ENVIRONMENTS, whole: an entry into the handler,
   from the body and from the handler, starts a run under
   [fewer_env], with both parameters bound. *)
Lemma fewer_entries :
  entries_admit good_always Typing_env.create fewer_target fewer_group
    fewer_body.
Proof.
  intros k params metadata handler Hlookup. rewrite fewer_lookup in Hlookup.
  unfold fewer_target.
  destruct (Pos.eqb k fewer_k) eqn:Hk; [ | discriminate Hlookup ].
  apply Pos.eqb_eq in Hk. subst k. injection Hlookup as <- <- <-.
  split; [ apply fewer_k_entered | ].
  intros k_from params_from metadata_from handler_from target_from _ _.
  apply fewer_k_entered.
Qed.

(* ======================================================================== *)
(* The way up                                                               *)
(* ======================================================================== *)

(* The body, rebuilt: its application of [fewer_k] with the argument
   that the mask keeps (the leaf of the rule). *)
Lemma fewer_body_rebuilt :
  rebuilt_under good_always Typing_env.create
    (answers_dropping_among fewer_mask (map fst fewer_group) answers_same)
    fewer_body fewer_body_kept.
Proof.
  exact
    (apply_cont_dropping_among good_always Typing_env.create fewer_mask
       (map fst fewer_group) answers_same fewer_enter eq_refl).
Qed.

(* The handler, rebuilt under its environment, by the rule of a
   [Switch] that is kept: the arm that enters the handler again has
   lost its second argument, and the arm that leaves stays. *)
Lemma fewer_handler_rebuilt :
  rebuilt_under good_always fewer_env
    (answers_dropping_among fewer_mask (map fst fewer_group) answers_same)
    fewer_handler fewer_handler_kept.
Proof.
  apply switch_rebuilt; [ apply simple_as_same | ].
  intros d ac Hfind. right. exists good_always, fewer_env.
  split; [ apply arm_starts_same | ].
  revert Hfind. unfold arm_expr. simpl.
  destruct (Z.eqb d 0).
  - intros [= <-].
    exact
      (apply_cont_dropping_among good_always fewer_env fewer_mask
         (map fst fewer_group) answers_same fewer_again eq_refl).
  - destruct (Z.eqb d 1); [ | intros Hnone; discriminate Hnone ].
    intros [= <-]. apply apply_cont_rebuilt_same. intros vars w o Hk.
    apply
      (proj2
         (dropping_among_parts fewer_mask (map fst fewer_group) answers_same
            vars w o)).
    rewrite Hk. reflexivity.
Qed.

(* The rebuilt handler does not use the parameter that goes. *)
Lemma fewer_mask_fits :
  mask_fits (fewer_mask fewer_k) [fewer_x; fewer_y] fewer_handler_kept.
Proof.
  split; [ reflexivity | ]. intros z [<- | []] [Heq | Harms].
  - discriminate Heq.
  - apply Exists_exists in Harms.
    destruct Harms as (arm & [<- | [<- | []]] & Hargs);
      apply Exists_exists in Hargs.
    + destruct Hargs as (s & [<- | []] & Hs). exact Hs.
    + destruct Hargs as (s & [] & _).
Qed.

(* THE HANDLERS REBUILT, with the parameter that the mask keeps. *)
Lemma fewer_handlers_rebuilt :
  handlers_rebuilt_dropping good_always fewer_target fewer_mask
    (answers_dropping_among fewer_mask (map fst fewer_group) answers_same)
    fewer_group fewer_group_kept.
Proof.
  intros k params metadata handler target_env Hlookup Htarget.
  unfold fewer_target in Htarget.
  destruct (Pos.eqb k fewer_k) eqn:Hk; [ | discriminate Htarget ].
  apply Pos.eqb_eq in Hk. subst k. injection Htarget as <-.
  rewrite fewer_lookup in Hlookup. injection Hlookup as <- <- <-.
  exists fewer_metadata_kept, fewer_handler_kept.
  split; [ reflexivity | ]. split; [ exact fewer_mask_fits | ].
  split; [ split; reflexivity | exact fewer_handler_rebuilt ].
Qed.

(* THE WAY UP: all the premises of [let_cont_rec_dropping_rebuilt],
   at the answers of the top. *)
Lemma fewer_rebuilt :
  rebuilt_under good_always Typing_env.create answers_same fewer_term
    fewer_term_kept.
Proof.
  apply
    (let_cont_rec_dropping_rebuilt good_always Typing_env.create fewer_target
       fewer_mask answers_same fewer_group fewer_group_kept fewer_body
       fewer_body_kept eq_refl eq_refl (fun _ => eq_refl)).
  - intros k. rewrite fewer_lookup.
    assert
      (Hkept :
        lookup k fewer_group_kept
        = if Pos.eqb k fewer_k
          then
            Some (Handler [fewer_x] fewer_metadata_kept fewer_handler_kept)
          else None)
      by reflexivity.
    rewrite Hkept.
    destruct (Pos.eqb k fewer_k); [ intros Hsome; discriminate Hsome | ].
    intros _. reflexivity.
  - intros k _. apply answers_same_avoid.
  - intros k params metadata handler _ _. apply answers_same_stable.
  - exact fewer_entries.
  - exact fewer_body_rebuilt.
  - exact fewer_handlers_rebuilt.
Qed.

(* What the rule gives of the run above: the rebuilt term ends. *)
Lemma fewer_rebuilt_ends :
  ∃ o : ending,
    ends (alone fewer_term_kept [] empty_static_env empty_heap []) o.
Proof.
  destruct fewer_start_counted as ([valuation Hstart] & Hstatics & Hrange).
  destruct
    (fewer_rebuilt [] empty_static_env empty_heap [] valuation Hstart Hstatics
       Hrange)
    as [Hends _].
  apply (Hends (Exit_world fewer_out [] empty_static_env empty_heap []));
    [ exact fewer_leaves | eexists; reflexivity | ].
  intros Hfails. discriminate Hfails.
Qed.
