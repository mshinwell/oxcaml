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
   the constant. Nothing here is about Simplify. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaMapSpec FlambdaValueSpec FlambdaHeapSpec FlambdaSemanticsSpec
  FlambdaExitWorldSpec FlambdaBindersSpec FlambdaRunUnderSpec
  FlambdaNominalSpec FlambdaWellFormedSpec FlambdaRangeSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaBindingTime FlambdaTypingEnv FlambdaTypingEnvSpec
  FlambdaTypingEnvProofs FlambdaTypingEnvInvariantSpec
  FlambdaTypingEnvInvariantProofs.
From OxCamlFlambda2Types Require FlambdaSimplifyApplySpec.
From SimplifyPortAgainstModel Require Import FlambdaModelParamsDroppedSpec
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
