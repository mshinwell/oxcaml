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

(* CLOSED INSTANCES of the rules of FlambdaModelCallsSpec.v: a call,
   its environment and a static environment written out, of which ALL
   THE PREMISES of a rule are proved together. An instance shows that
   the premises of a rule can be had together; it does not show that
   a rule is used so of a term of the compiler.

   The static environment binds one code, which returns its
   argument. The term is a call of unknown arity of a variable that
   holds a closure of that code, to one argument, a variable that
   holds the tagged immediate 0; its return continuation and its
   exception continuation are two continuations that it does not
   bind. A run of it leaves by the return continuation with the
   argument. The environment of the call defines the two variables.
   For the way down, the use is at that environment with one variable
   more, defined at the kind [Value]: at the property that every
   valuation has, and at a property with a list of one outer place,
   the tags of blocks and the values in range. For the way up, the
   call is rebuilt to the call of the same variable to the constant,
   under a property of valuations that says that the argument holds
   the constant.

   THE SECOND PART, of the same call. It is rebuilt to the call with
   two other continuations, under answers that permit the same values
   by those two; and to the call under a new continuation whose
   handler states the kind only, at the answers of the top. The
   environment of the use is then given, for its variable, the
   model's type of the kind [Value] with no restriction of subkind,
   for a handler that states of its parameter that it is not null:
   at the property that every valuation has, and at the property
   with a list, the tags and the range. Under a property of
   valuations that says that the callee holds the closure, the call
   is made direct. The rule of a use at a handler that states less
   has its premises, all together, of an application of a
   continuation to a constant that is not null, and not of a call.
   Nothing here is about Simplify. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec FlambdaValueSpec FlambdaHeapSpec FlambdaSemanticsSpec
  FlambdaSubkindSpec FlambdaExitWorldSpec FlambdaBindersSpec
  FlambdaRunUnderSpec FlambdaNominalSpec FlambdaWellFormedSpec
  FlambdaRangeSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaTypeCreatorsSpec FlambdaTypeCreatorsProofs
  FlambdaBindingTime FlambdaTypingEnv FlambdaTypingEnvSpec
  FlambdaTypingEnvProofs FlambdaTypingEnvInvariantSpec
  FlambdaTypingEnvInvariantProofs.
From OxCamlFlambda2Types Require FlambdaSimplifyApplySpec.
From SimplifyAgainstModel Require Import FlambdaModelParamsDroppedSpec
  FlambdaModelTagsSpec FlambdaModelExitsSpec FlambdaModelExitsProofs
  FlambdaModelCallsSpec FlambdaModelCallsProofs.
Import ListNotations.

(* ======================================================================== *)
(* The call                                                                 *)
(* ======================================================================== *)

Definition call_f : variable := 1%positive.
Definition call_a : variable := 2%positive.
Definition call_y : variable := 3%positive.
Definition call_k : continuation := 1%positive.
Definition call_exn : continuation := 2%positive.

(* The code: one parameter of kind [Value], given to the return
   continuation of the code. *)
Definition id_code_id : code_id := 1%positive.
Definition id_x : variable := 4%positive.
Definition id_closure : variable := 5%positive.
Definition id_return : continuation := 3%positive.
Definition id_exn : continuation := 4%positive.
Definition id_code : code :=
  Code [id_x] id_closure id_return id_exn
    (make_code_metadata [Singleton Value] [Singleton Value])
    (Apply_cont (Apply_cont_expr id_return [Var id_x] None)).

Definition call_statics : static_env := Static_env [(id_code_id, id_code)] [].
Definition call_closure : value := Value_closure id_code_id [].
Definition call_arg : value := Value_const (Tagged_immediate 0).
Definition call_vars : env := [(call_a, call_arg); (call_f, call_closure)].

Definition the_call : apply_expr :=
  Apply_expr (Some (Var call_f)) Indirect_unknown_arity [Var call_a] call_k
    call_exn [] [Singleton Value] [Singleton Value].

(* The environment of the call: the two variables defined, at the
   kind [Value]. The environment of the use: one variable more. *)
Definition call_params : list (variable * flambda_kind) :=
  [(call_f, Value); (call_a, Value)].
Definition call_env : Typing_env.t :=
  Typing_env.add_definitions_of_params Typing_env.create call_params.
Definition value_metadata : handler_metadata := make_handler_metadata [Value].
Definition result_params : list (variable * flambda_kind) :=
  [(call_y, Value)].
Definition result_env : Typing_env.t :=
  Typing_env.add_definitions_of_params call_env result_params.

(* ======================================================================== *)
(* A start, and a run                                                       *)
(* ======================================================================== *)

Lemma call_statics_closed : static_code_closed call_statics.
Proof. constructor; [ reflexivity | constructor ]. Qed.

Lemma call_statics_in_range : statics_in_range call_statics.
Proof.
  split; [ | intros s allocated [] ].
  intros id c [Heq | []]. injection Heq as <- <-. reflexivity.
Qed.

Lemma call_vars_in_range : env_in_range call_vars.
Proof.
  intros x v [Heq | [Heq | []]]; injection Heq as <- <-; reflexivity.
Qed.

Lemma create_fresh (xs : list variable) (x : variable) :
  x ∈ xs -> Typing_env.mem None Typing_env.create (Name_var x) = false.
Proof. intros _. reflexivity. Qed.

(* The start is one that the judgements count: under the environment
   of the call, with closed static code, in range. *)
Lemma call_start_counted :
  (∃ valuation : env,
    starts good_always call_env call_statics call_vars valuation)
  ∧ static_code_closed call_statics
  ∧ start_in_range (Apply the_call) call_vars call_statics empty_heap.
Proof.
  split; [ | split; [ exact call_statics_closed | ] ].
  - destruct
      (proj2 (starts_always Typing_env.create call_statics [])
         (create_satisfied _ _))
      as [valuation Hstart].
    exists ((call_a, call_arg) :: (call_f, call_closure) :: valuation).
    exact
      (starts_params good_always call_statics call_params good_always
         Typing_env.create [] valuation _ _ [call_closure; call_arg]
         create_invariant eq_refl (create_fresh _) eq_refl eq_refl eq_refl
         Hstart I).
  - split; [ reflexivity | ]. split; [ exact call_vars_in_range | ].
    split; [ exact call_statics_in_range | intros l c [] ].
Qed.

(* The call runs the code, which returns its argument: the run leaves
   by the return continuation of the call. *)
Definition returned : exit_world :=
  Exit_world call_k [call_arg] call_statics empty_heap [].

Lemma the_call_leaves :
  exits_world (alone (Apply the_call) call_vars call_statics empty_heap [])
    returned.
Proof.
  exists 1%nat. eexists. split; [ reflexivity | ]. split; reflexivity.
Qed.

(* ======================================================================== *)
(* What the machine does at a call                                          *)
(* ======================================================================== *)

(* [quiet_keeps_statics]: the call under a [Let_static] that binds
   deleted code only binds nothing static, and leaves the static
   environment of the start. *)
Definition under_deleted : expr :=
  Let_static [Bind_deleted_code 2%positive] (Apply the_call).

Lemma under_deleted_leaves :
  exits_world (alone under_deleted call_vars call_statics empty_heap [])
    returned.
Proof.
  exists 2%nat. eexists. split; [ reflexivity | ]. split; reflexivity.
Qed.

Lemma under_deleted_keeps_statics : exit_statics returned = call_statics.
Proof.
  exact
    (quiet_keeps_statics under_deleted call_vars call_statics empty_heap []
       returned eq_refl under_deleted_leaves).
Qed.

(* [apply_leaves_by] and [apply_returns_kinds], of the run above. *)
Lemma the_call_leaves_by :
  exit_cont returned = call_k ∨ exit_cont returned = call_exn.
Proof.
  exact
    (apply_leaves_by the_call call_vars call_statics empty_heap [] returned
       call_statics_closed the_call_leaves).
Qed.

Lemma the_call_returns_kinds :
  map kind_of_value (exit_values returned) = unarize [Singleton Value].
Proof.
  apply
    (apply_returns_kinds the_call call_vars call_statics empty_heap []
       returned call_statics_closed);
    [ discriminate | exact the_call_leaves | reflexivity ].
Qed.

(* ======================================================================== *)
(* The way down, at the property that every valuation has                   *)
(* ======================================================================== *)

Lemma call_env_invariant : typing_env_invariant call_env.
Proof.
  exact
    (add_definitions_of_params_invariant Typing_env.create call_params
       create_invariant eq_refl (create_fresh _)).
Qed.

Lemma call_y_fresh (x : variable) :
  x ∈ map fst result_params ->
  Typing_env.mem None call_env (Name_var x) = false.
Proof. intros [<- | []]. reflexivity. Qed.

(* [results_start_declared] with [good_declares_always]: all the
   premises. *)
Lemma result_follows :
  results_start good_always call_env value_metadata result_env [Var call_y].
Proof.
  exact
    (results_start_declared good_always call_env value_metadata result_params
       call_env_invariant eq_refl call_y_fresh eq_refl
       (good_declares_always call_env result_params)).
Qed.

(* [apply_exits_shown]: the use of the return continuation. *)
Lemma the_call_shown :
  exits_shown good_always call_env (Apply the_call) call_k value_metadata
    [(result_env, [Var call_y])].
Proof.
  exact
    (apply_exits_shown good_always call_env the_call call_k value_metadata
       result_env [Var call_y] result_follows).
Qed.

(* What the rule gives of the run above: its exit is the use, and the
   variable of the use holds the value that the call returned. *)
Lemma the_call_exit_covered :
  ∃ vars_use valuation : env,
    starts good_always result_env call_statics vars_use valuation
    ∧ eval_simples vars_use [Var call_y] = Some [call_arg].
Proof.
  destruct call_start_counted as ([valuation Hstart] & Hstatics & Hrange).
  destruct
    (the_call_shown call_vars call_statics empty_heap [] returned valuation
       Hstart Hstatics Hrange the_call_leaves eq_refl eq_refl eq_refl)
    as (use & vars_use & valuation' & Hin & Huse & Hvalues & _).
  destruct Hin as [<- | []]. exists vars_use, valuation'.
  split; [ exact Huse | exact Hvalues ].
Qed.

(* [apply_exits_shown_other]: a continuation that is neither of the
   two of the call. *)
Lemma the_call_shown_other :
  exits_shown good_always call_env (Apply the_call) id_return value_metadata
    [].
Proof.
  apply apply_exits_shown_other; discriminate.
Qed.

(* ======================================================================== *)
(* The way down, at a property with a list, the tags and the range          *)
(* ======================================================================== *)

Definition call_places : list (Typing_env.t * env) := [(call_env, call_vars)].
Definition call_good : Typing_env.t -> static_env -> env -> Prop :=
  within_all (with_range (with_tags good_always)) call_places.

Lemma call_places_known : outers_known call_env call_places.
Proof.
  exact
    (outers_known_here call_env call_vars [] (proj1 call_env_invariant)
       (outers_known_nil call_env)).
Qed.

(* [declared_knows] with its premise, in [outers_known_more]: the
   list is known to the environment of the use. *)
Lemma call_places_known_more : outers_known result_env call_places.
Proof.
  apply (outers_known_more call_env result_env call_places);
    [ | exact call_places_known ].
  intros x Hx. exact (declared_knows call_env result_params (Name_var x) Hx).
Qed.

(* [good_declares_tags], [good_declares_range] and
   [good_declares_within_all], each with all its premises. *)
Lemma result_declares_tags :
  good_declares (with_tags good_always) call_env result_params.
Proof.
  exact
    (good_declares_tags good_always call_env result_params call_env_invariant
       eq_refl call_y_fresh (good_declares_always call_env result_params)).
Qed.

Lemma result_declares_range :
  good_declares (with_range (with_tags good_always)) call_env result_params.
Proof.
  exact
    (good_declares_range (with_tags good_always) call_env result_params
       result_declares_tags).
Qed.

Lemma result_declares_all : good_declares call_good call_env result_params.
Proof.
  exact
    (good_declares_within_all (with_range (with_tags good_always)) call_places
       call_env result_params call_places_known call_y_fresh
       result_declares_range).
Qed.

(* A start of the call has the property. *)
Lemma call_start_all :
  ∃ valuation : env, starts call_good call_env call_statics call_vars valuation.
Proof.
  destruct
    (proj2 (starts_always Typing_env.create call_statics [])
       (create_satisfied _ _))
    as [valuation Hstart].
  exists ((call_a, call_arg) :: (call_f, call_closure) :: valuation).
  assert (Hinner :
    starts (with_range (with_tags good_always)) call_env call_statics
      call_vars ((call_a, call_arg) :: (call_f, call_closure) :: valuation)).
  { apply
      (starts_params (with_range (with_tags good_always)) call_statics
         call_params good_always Typing_env.create [] valuation _ _
         [call_closure; call_arg] create_invariant eq_refl (create_fresh _)
         eq_refl eq_refl eq_refl Hstart).
    apply (proj2 (with_range_parts _ _ _ _)). split.
    - apply (proj2 (with_tags_parts _ _ _ _)). split; [ exact I | ].
      exact
        (tags_params valuation _ Typing_env.create call_params
           [call_closure; call_arg] create_invariant eq_refl (create_fresh _)
           eq_refl (tags_create valuation)).
    - exact
        (range_params Typing_env.create call_statics valuation _ call_params
           [call_closure; call_arg] eq_refl eq_refl
           (range_create call_statics valuation call_statics_in_range)). }
  destruct (proj1 (starts_parts _ _ _ _ _) Hinner)
    as (Hbound & Hsat & Hagrees & Hgood).
  apply (proj2 (starts_parts _ _ _ _ _)).
  refine (conj Hbound (conj Hsat (conj Hagrees _))).
  apply (proj2 (within_all_parts _ call_places call_env call_statics _)).
  split; [ exact Hgood | ].
  intros outer vars_outer [Heq | []]. injection Heq as <- <-.
  exact (conj Hsat Hagrees).
Qed.

(* The use at that property, and what the rule gives of the run. *)
Lemma result_follows_all :
  results_start call_good call_env value_metadata result_env [Var call_y].
Proof.
  exact
    (results_start_declared call_good call_env value_metadata result_params
       call_env_invariant eq_refl call_y_fresh eq_refl result_declares_all).
Qed.

Lemma the_call_shown_all :
  exits_shown call_good call_env (Apply the_call) call_k value_metadata
    [(result_env, [Var call_y])].
Proof.
  exact
    (apply_exits_shown call_good call_env the_call call_k value_metadata
       result_env [Var call_y] result_follows_all).
Qed.

Lemma the_call_exit_covered_all :
  ∃ vars_use valuation : env,
    starts call_good result_env call_statics vars_use valuation
    ∧ eval_simples vars_use [Var call_y] = Some [call_arg].
Proof.
  destruct call_start_all as [valuation Hstart].
  destruct call_start_counted as (_ & Hstatics & Hrange).
  destruct
    (the_call_shown_all call_vars call_statics empty_heap [] returned
       valuation Hstart Hstatics Hrange the_call_leaves eq_refl eq_refl
       eq_refl)
    as (use & vars_use & valuation' & Hin & Huse & Hvalues & _).
  destruct Hin as [<- | []]. exists vars_use, valuation'.
  split; [ exact Huse | exact Hvalues ].
Qed.

(* ======================================================================== *)
(* The way up                                                               *)
(* ======================================================================== *)

(* A property of valuations: the argument of the call holds the
   constant. *)
Definition pinned : Typing_env.t -> static_env -> env -> Prop :=
  fun (_ : Typing_env.t) (_ : static_env) (valuation : env) =>
    lookup call_a valuation = Some call_arg.

Lemma call_start_pinned :
  ∃ valuation : env, starts pinned call_env call_statics call_vars valuation.
Proof.
  destruct
    (proj2 (starts_always Typing_env.create call_statics [])
       (create_satisfied _ _))
    as [valuation Hstart].
  exists ((call_a, call_arg) :: (call_f, call_closure) :: valuation).
  exact
    (starts_params pinned call_statics call_params good_always
       Typing_env.create [] valuation _ _ [call_closure; call_arg]
       create_invariant eq_refl (create_fresh _) eq_refl eq_refl eq_refl
       Hstart eq_refl).
Qed.

(* From a start with the property, the constant has the value of the
   argument. *)
Lemma arg_as_const :
  simple_as pinned call_env (Var call_a) (Const (Tagged_immediate 0)).
Proof.
  intros statics vars valuation Hstart.
  destruct (proj1 (starts_parts _ _ _ _ _) Hstart)
    as (_ & _ & Hagrees & Hpinned).
  simpl. rewrite <- (Hagrees call_a eq_refl). symmetry. exact Hpinned.
Qed.

(* The call of the same variable to the constant. *)
Definition the_call_const : apply_expr :=
  FlambdaSimplifyApplySpec.with_callee_and_args the_call (Var call_f)
    [Const (Tagged_immediate 0)].

(* [call_as_simples], [call_as_same] and [call_as_trans], each with
   all its premises. *)
Lemma the_call_as_const : call_as pinned call_env the_call the_call_const.
Proof.
  apply
    (call_as_simples pinned call_env the_call (Var call_f) (Var call_f)
       [Const (Tagged_immediate 0)] eq_refl
       (simple_as_same pinned call_env (Var call_f))).
  constructor; [ exact arg_as_const | constructor ].
Qed.

Lemma the_call_as_itself : call_as pinned call_env the_call the_call.
Proof. exact (call_as_same pinned call_env the_call). Qed.

Lemma the_call_as_const_in_two :
  call_as pinned call_env the_call the_call_const.
Proof.
  exact
    (call_as_trans pinned call_env the_call the_call the_call_const
       the_call_as_itself the_call_as_const).
Qed.

(* [apply_rebuilt_as], at the answers of the top: all its premises. *)
Lemma the_call_rebuilt :
  rebuilt_under pinned call_env answers_same (Apply the_call)
    (Apply the_call_const).
Proof.
  apply (apply_rebuilt_as pinned call_env answers_same the_call the_call_const);
    [ exact the_call_as_const | ].
  intros vars statics hp rd valuation w _ _ _ _. reflexivity.
Qed.

(* What the rule gives of the run above: the rebuilt call ends, and
   it leaves as the call does. *)
Lemma the_call_rebuilt_ends :
  ∃ o : ending,
    ends (alone (Apply the_call_const) call_vars call_statics empty_heap [])
      o.
Proof.
  destruct call_start_pinned as [valuation Hstart].
  destruct call_start_counted as (_ & Hstatics & Hrange).
  destruct
    (the_call_rebuilt call_vars call_statics empty_heap [] valuation Hstart
       Hstatics Hrange)
    as [Hends _].
  apply (Hends returned); [ exact the_call_leaves | eexists; reflexivity | ].
  intros Hfails. discriminate Hfails.
Qed.

Lemma the_call_const_leaves :
  exits_world
    (alone (Apply the_call_const) call_vars call_statics empty_heap [])
    returned.
Proof.
  exists 1%nat. eexists. split; [ reflexivity | ]. split; reflexivity.
Qed.

(* ======================================================================== *)
(* The call with other continuations                                        *)
(* ======================================================================== *)

Definition call_k2 : continuation := 5%positive.
Definition call_exn2 : continuation := 6%positive.

(* [with_continuations_same] and [world_renamed_parts], of the call
   and of its run. *)
Lemma the_call_with_its_own :
  with_continuations the_call call_k call_exn = the_call.
Proof. exact (with_continuations_same the_call). Qed.

Lemma returned_renamed :
  world_renamed the_call call_k2 call_exn2 returned = world_by call_k2 returned.
Proof.
  exact
    (proj1 (world_renamed_parts the_call call_k2 call_exn2 returned) eq_refl).
Qed.

(* The answers that the rebuilt term leaves by the two other
   continuations, with the same values. *)
Definition answers_renamed : answers :=
  fun (_ : env) (w : exit_world) (o : ending) =>
    o = Leaves (world_renamed the_call call_k2 call_exn2 w).

Definition the_call_renamed : apply_expr :=
  with_continuations the_call call_k2 call_exn2.

(* [apply_renamed_rebuilt]: all its premises. *)
Lemma the_call_renamed_rebuilt :
  rebuilt_under good_always call_env answers_renamed (Apply the_call)
    (Apply the_call_renamed).
Proof.
  apply
    (apply_renamed_rebuilt good_always call_env answers_renamed the_call
       the_call_renamed call_k2 call_exn2);
    [ discriminate
    | exact (call_as_same good_always call_env the_call_renamed)
    | ].
  intros vars statics hp rd valuation w _ _ _ _. reflexivity.
Qed.

(* What the rule gives of the run of the call: the rebuilt call
   ends. *)
Lemma the_call_renamed_ends :
  ∃ o : ending,
    ends (alone (Apply the_call_renamed) call_vars call_statics empty_heap [])
      o.
Proof.
  destruct call_start_counted as ([valuation Hstart] & Hstatics & Hrange).
  destruct
    (the_call_renamed_rebuilt call_vars call_statics empty_heap [] valuation
       Hstart Hstatics Hrange)
    as [Hends _].
  apply (Hends returned); [ exact the_call_leaves | eexists; reflexivity | ].
  intros Hfails. discriminate Hfails.
Qed.

(* ======================================================================== *)
(* The call under a new continuation                                        *)
(* ======================================================================== *)

(* [returns_accepted_kinds] and [returns_accepted_kept_at], each with
   all its premises. *)
Lemma the_call_returns_accepted :
  returns_accepted good_always call_env answers_same the_call value_metadata.
Proof.
  apply
    (returns_accepted_kinds good_always call_env answers_same the_call
       value_metadata);
    [ discriminate | reflexivity | reflexivity ].
Qed.

Lemma the_call_returns_accepted_kept :
  returns_accepted good_always call_env
    (answers_kept_at call_k value_metadata None answers_same) the_call
    value_metadata.
Proof.
  exact
    (returns_accepted_kept_at good_always call_env answers_same the_call
       value_metadata value_metadata None (fun _ Haccepts => Haccepts)).
Qed.

(* A term is a rebuilding of itself at the answers of the top. *)
Lemma rebuilt_itself (good : Typing_env.t -> static_env -> env -> Prop)
    (tenv : Typing_env.t) (e : expr) :
  rebuilt_under good tenv answers_same e e.
Proof.
  intros vars statics hp rd valuation _ _ _. split.
  - intros w Hw _ _. exists (Leaves w). exact Hw.
  - intros [w | ] Ho; [ right | left; exact Ho ].
    exists w. split; [ exact Ho | reflexivity ].
Qed.

Definition the_call_under_new : expr :=
  call_under_new the_call call_k2 [call_y] value_metadata.

(* [apply_under_new_rebuilt]: all its premises. *)
Lemma the_call_under_new_rebuilt :
  rebuilt_under good_always call_env answers_same (Apply the_call)
    the_call_under_new.
Proof.
  apply
    (apply_under_new_rebuilt good_always call_env answers_same the_call
       call_k2 [call_y] value_metadata the_call_under_new);
    [ discriminate | discriminate | reflexivity | reflexivity
    | exact the_call_returns_accepted
    | exact (rebuilt_itself good_always call_env the_call_under_new) ].
Qed.

(* What the rule gives of the run of the call: the call under the new
   continuation ends; and it leaves as the call does. *)
Lemma the_call_under_new_ends :
  ∃ o : ending,
    ends (alone the_call_under_new call_vars call_statics empty_heap []) o.
Proof.
  destruct call_start_counted as ([valuation Hstart] & Hstatics & Hrange).
  destruct
    (the_call_under_new_rebuilt call_vars call_statics empty_heap [] valuation
       Hstart Hstatics Hrange)
    as [Hends _].
  apply (Hends returned); [ exact the_call_leaves | eexists; reflexivity | ].
  intros Hfails. discriminate Hfails.
Qed.

Lemma the_call_under_new_leaves :
  exits_world (alone the_call_under_new call_vars call_statics empty_heap [])
    returned.
Proof.
  exists 3%nat. eexists. split; [ reflexivity | ]. split; reflexivity.
Qed.

(* ======================================================================== *)
(* The environment of parameters bound to what a call gives                 *)
(* ======================================================================== *)

(* A handler that states of its parameter that it is not null. *)
Definition stated_metadata : handler_metadata :=
  {| hm_params_kinds := [Value];
     hm_params_subkinds := [(false, Subkind_anything)];
     hm_is_exn_handler := false |}.

(* [params_start_declared] with [good_declares_always]: all the
   premises. *)
Lemma result_params_start :
  params_start good_always good_always call_env stated_metadata [call_y]
    result_env.
Proof.
  exact
    (params_start_declared good_always call_env stated_metadata result_params
       call_env_invariant eq_refl call_y_fresh eq_refl
       (good_declares_always call_env result_params)).
Qed.

(* [declared_in_scope]: the variable may occur in terms. *)
Lemma call_y_in_scope : in_scope_in_terms result_env call_y.
Proof.
  exact
    (declared_in_scope call_env result_params call_y call_env_invariant
       eq_refl call_y_fresh (or_introl eq_refl)).
Qed.

(* The type that the variable is given: the model's type of the kind
   [Value] with no restriction of subkind. Every value of the kind
   has it. *)
Definition result_type : flambda_type := unknown_with_subkind Value.
Definition typed_env : Typing_env.t :=
  Typing_env.replace_equation result_env (Name_var call_y) result_type.

Lemma result_type_of_all (statics : static_env) (vars : env) (v : value) :
  kind_of_value v = Value ->
  value_at statics (false, Subkind_anything) v = true ->
  type_satisfied statics vars v result_type.
Proof.
  intros Hkind _.
  exact (proj2 (unknown_with_subkind_satisfied statics vars v Value) Hkind).
Qed.

(* [params_start_equation] with [good_typed_always]: all the
   premises. *)
Lemma typed_params_start :
  params_start good_always good_always call_env stated_metadata [call_y]
    typed_env.
Proof.
  apply
    (params_start_equation good_always good_always good_always call_env
       result_env stated_metadata [call_y] 0 call_y Value
       (false, Subkind_anything) result_type result_params_start eq_refl
       eq_refl eq_refl eq_refl call_y_in_scope);
    [ intros y []
    | exact result_type_of_all
    | exact (good_typed_always good_always result_env call_y result_type) ].
Qed.

(* [results_start_bound]: that environment and the variable follow
   the call; and [apply_exits_shown] of the first part, with it. *)
Lemma typed_follows :
  results_start good_always call_env stated_metadata typed_env [Var call_y].
Proof.
  exact
    (results_start_bound good_always call_env typed_env stated_metadata
       [call_y] eq_refl eq_refl typed_params_start).
Qed.

Lemma the_call_shown_typed :
  exits_shown good_always call_env (Apply the_call) call_k stated_metadata
    [(typed_env, [Var call_y])].
Proof.
  exact
    (apply_exits_shown good_always call_env the_call call_k stated_metadata
       typed_env [Var call_y] typed_follows).
Qed.

(* What the rule gives of the run of the call: its exit is the use at
   the environment with the type. *)
Lemma the_call_exit_covered_typed :
  ∃ vars_use valuation : env,
    starts good_always typed_env call_statics vars_use valuation
    ∧ eval_simples vars_use [Var call_y] = Some [call_arg].
Proof.
  destruct call_start_counted as ([valuation Hstart] & Hstatics & Hrange).
  destruct
    (the_call_shown_typed call_vars call_statics empty_heap [] returned
       valuation Hstart Hstatics Hrange the_call_leaves eq_refl eq_refl
       eq_refl)
    as (use & vars_use & valuation' & Hin & Huse & Hvalues & _).
  destruct Hin as [<- | []]. exists vars_use, valuation'.
  split; [ exact Huse | exact Hvalues ].
Qed.

(* [apply_exits_admit]: that environment is admitted by the exits of
   the call by its return continuation. *)
Lemma the_call_admits_typed :
  exits_admit good_always good_always call_env (Apply the_call) call_k
    [call_y] stated_metadata typed_env.
Proof.
  exact
    (apply_exits_admit good_always good_always call_env typed_env the_call
       call_k [call_y] stated_metadata typed_params_start).
Qed.

(* What the rule gives of the run: a run starts under that
   environment with the variable bound to what the call returned. *)
Lemma the_call_exit_admitted :
  ∃ valuation : env,
    starts good_always typed_env call_statics ((call_y, call_arg) :: call_vars)
      valuation.
Proof.
  destruct call_start_counted as ([valuation Hstart] & Hstatics & Hrange).
  exact
    (the_call_admits_typed call_vars call_statics empty_heap [] returned
       ((call_y, call_arg) :: call_vars) valuation Hstart Hstatics Hrange
       the_call_leaves eq_refl eq_refl eq_refl eq_refl).
Qed.

(* The equation at the property with a list, the tags and the range:
   [good_typed_tags], [good_typed_range] and [good_typed_within_all],
   each with all its premises. *)
Lemma result_type_tags (valuation : env) :
  type_tags_of_blocks valuation result_type.
Proof. intros x w []. Qed.

Lemma result_typed_tags :
  good_typed (with_tags good_always) (with_tags good_always) result_env call_y
    result_type.
Proof.
  exact
    (good_typed_tags good_always good_always result_env call_y result_type
       result_type_tags
       (good_typed_always good_always result_env call_y result_type)).
Qed.

Lemma result_typed_range :
  good_typed (with_range (with_tags good_always))
    (with_range (with_tags good_always)) result_env call_y result_type.
Proof.
  exact
    (good_typed_range (with_tags good_always) (with_tags good_always)
       result_env call_y result_type result_typed_tags).
Qed.

Lemma result_typed_all :
  good_typed call_good call_good result_env call_y result_type.
Proof.
  exact
    (good_typed_within_all (with_range (with_tags good_always))
       (with_range (with_tags good_always)) call_places result_env call_y
       result_type result_typed_range).
Qed.

(* The environment with the type follows the binding at that
   property too. *)
Lemma typed_params_start_all :
  params_start call_good call_good call_env stated_metadata [call_y] typed_env.
Proof.
  apply
    (params_start_equation call_good call_good call_good call_env result_env
       stated_metadata [call_y] 0 call_y Value (false, Subkind_anything)
       result_type
       (params_start_declared call_good call_env stated_metadata result_params
          call_env_invariant eq_refl call_y_fresh eq_refl result_declares_all)
       eq_refl eq_refl eq_refl eq_refl call_y_in_scope);
    [ intros y [] | exact result_type_of_all | exact result_typed_all ].
Qed.

(* [fresh_params_exist], of the environment of the call. *)
Lemma call_env_fresh_params :
  ∃ params : list (variable * flambda_kind),
    map snd params = [Value]
    ∧ distinct (map fst params) = true
    ∧ ∀ x : variable,
        x ∈ map fst params -> Typing_env.mem None call_env (Name_var x) = false.
Proof. exact (fresh_params_exist call_env [Value]). Qed.

(* ======================================================================== *)
(* The call made direct                                                     *)
(* ======================================================================== *)

(* A property of valuations: the callee holds the closure. *)
Definition callee_pinned : Typing_env.t -> static_env -> env -> Prop :=
  fun (_ : Typing_env.t) (_ : static_env) (valuation : env) =>
    lookup call_f valuation = Some call_closure.

Lemma call_start_callee_pinned :
  ∃ valuation : env,
    starts callee_pinned call_env call_statics call_vars valuation.
Proof.
  destruct
    (proj2 (starts_always Typing_env.create call_statics [])
       (create_satisfied _ _))
    as [valuation Hstart].
  exists ((call_a, call_arg) :: (call_f, call_closure) :: valuation).
  exact
    (starts_params callee_pinned call_statics call_params good_always
       Typing_env.create [] valuation _ _ [call_closure; call_arg]
       create_invariant eq_refl (create_fresh _) eq_refl eq_refl eq_refl
       Hstart eq_refl).
Qed.

Definition the_call_direct : apply_expr :=
  FlambdaSimplifyApplySpec.with_call_kind the_call (Direct id_code_id).

(* [call_as_direct]: all its premises. *)
Lemma the_call_as_direct :
  call_as callee_pinned call_env the_call the_call_direct.
Proof.
  apply
    (call_as_direct callee_pinned call_env the_call (Var call_f) id_code_id
       eq_refl).
  intros statics vars valuation v Hstart Hv.
  destruct (proj1 (starts_parts _ _ _ _ _) Hstart)
    as (_ & _ & Hagrees & Hpinned).
  simpl in Hv. rewrite <- (Hagrees call_f eq_refl), Hpinned in Hv.
  injection Hv as <-. exists []. reflexivity.
Qed.

(* With [apply_rebuilt_as] of the first part: the direct call is a
   rebuilding of the call; and it leaves as the call does. *)
Lemma the_call_direct_rebuilt :
  rebuilt_under callee_pinned call_env answers_same (Apply the_call)
    (Apply the_call_direct).
Proof.
  apply
    (apply_rebuilt_as callee_pinned call_env answers_same the_call
       the_call_direct);
    [ exact the_call_as_direct | ].
  intros vars statics hp rd valuation w _ _ _ _. reflexivity.
Qed.

Lemma the_call_direct_leaves :
  exits_world
    (alone (Apply the_call_direct) call_vars call_statics empty_heap [])
    returned.
Proof.
  exists 1%nat. eexists. split; [ reflexivity | ]. split; reflexivity.
Qed.

(* ======================================================================== *)
(* A use whose types say more than the handler states                       *)
(* ======================================================================== *)

(* An application of a continuation to a constant that is not null.
   Every exit of it has that constant, which a handler that states
   that its parameter is not null accepts. *)
Definition gives_const : apply_cont :=
  Apply_cont_expr call_k [Const (Tagged_immediate 0)] None.

Lemma gives_const_accepted (vars : env) (statics : static_env) (hp : heap)
    (rd : read_record) (w : exit_world) :
  exits_world (alone (Apply_cont gives_const) vars statics hp rd) w ->
  accepts stated_metadata w.
Proof.
  intros Hw.
  pose proof
    (proj1 (apply_cont_alone gives_const vars statics hp rd (Leaves w)) Hw)
    as Hends.
  simpl in Hends. injection Hends as ->. split; reflexivity.
Qed.

(* [exits_shown_accepted]: all its premises. The use of the
   application is shown for a handler that states that its parameter
   is not null ([apply_cont_exits_shown] of FlambdaModelExitsProofs.v),
   so it is shown for a handler that states the kind only. (At this
   term [apply_cont_exits_shown] gives the conclusion too, for any
   handler: the instance shows that the premises of the rule hold
   together, not that the rule is needed here.) *)
Lemma gives_const_shown :
  exits_shown good_always call_env (Apply_cont gives_const) call_k
    value_metadata
    [(call_env, [Const (Tagged_immediate 0)])].
Proof.
  apply
    (exits_shown_accepted good_always call_env (Apply_cont gives_const)
       call_k value_metadata stated_metadata).
  - intros vars statics hp rd valuation w _ _ _ Hw _ _.
    exact (gives_const_accepted vars statics hp rd w Hw).
  - exact
      (apply_cont_exits_shown good_always call_env gives_const
         stated_metadata).
Qed.

(* What the rule gives of a run: the exit of the application is the
   use. *)
Lemma gives_const_exit_covered :
  ∃ vars_use valuation : env,
    starts good_always call_env call_statics vars_use valuation
    ∧ eval_simples vars_use [Const (Tagged_immediate 0)] = Some [call_arg].
Proof.
  destruct call_start_counted as ([valuation Hstart] & Hstatics & _).
  assert (Hrange :
    start_in_range (Apply_cont gives_const) call_vars call_statics
      empty_heap).
  { split; [ reflexivity | ]. split; [ exact call_vars_in_range | ].
    split; [ exact call_statics_in_range | intros l c [] ]. }
  assert (Hw :
    exits_world
      (alone (Apply_cont gives_const) call_vars call_statics empty_heap [])
      returned).
  { exact
      (proj2
         (apply_cont_alone gives_const call_vars call_statics empty_heap []
            (Leaves returned))
         eq_refl). }
  destruct
    (gives_const_shown call_vars call_statics empty_heap [] returned
       valuation Hstart Hstatics Hrange Hw eq_refl eq_refl eq_refl)
    as (use & vars_use & valuation' & Hin & Huse & Hvalues & _).
  destruct Hin as [<- | []]. exists vars_use, valuation'.
  split; [ exact Huse | exact Hvalues ].
Qed.
