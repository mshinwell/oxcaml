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

(* THE ORIGIN OF THIS FILE. Its form is that of
   FlambdaModelLetContExtraInstance.v, a file of this folder: a
   term and its environments written out, the start counted, each
   premise of a rule proved, then the rule. The term is written after
   no term. The lemmas on the start, on the primitive, on how the
   body ends and on what the rule gives of the run
   ([reuses_start_counted], [reuses_made], [reuses_start_value],
   [reuses_body_ends], [reuses_let_x_starts], [reuses_let_ends]) are
   lemmas of that file with the names of this one; the others are
   written after none of its lemmas. No file of the compiler was read
   for this file. *)

(* AN INSTANCE of the rule of a [Let_cont] that is not
   recursive, second form
   (FlambdaModelLetContExtraMaskedSpec.let_cont_masked_rebuilt_statement),
   with its rule of an application and with the rule of a [Let] added
   (FlambdaModelLetAddedSpec.let_added_rebuilt_statement): a term, a
   rebuilt term and their environments written out, of which ALL THE
   PREMISES of the rule are proved together, so that its premises can
   hold together. It shows no more: not that the rule is false
   without one of them, and nothing of Simplify.

   THE SHAPE is the one that a count outside this tree found most often
   where Simplify puts a [Let] around a rebuilt handler (the count is
   told in the head of FlambdaModelLetContExtraMaskedSpec.v; neither the
   count nor a file of the compiler was read for this file): the
   variable of the [Let] is an original parameter of
   the handler, which the rewrite drops; its [Simple] is a variable
   that the term has already, which comes in as an extra parameter
   under that same variable, and which every application passes.

   THE TERM. The body binds [reuses_x] to a block and enters the
   handler with it; the handler has the one parameter [reuses_p] and
   leaves with it by a continuation that the term does not bind. THE
   REBUILT TERM. The handler has lost [reuses_p] and has the one
   parameter [reuses_x], THE VARIABLE OF THE BODY; around the handler
   a [Let] binds [reuses_p] to [reuses_x]; and the body is the body:
   its application passed [reuses_x] for the parameter, and passes it
   for the extra parameter. So the rebuilt term binds [reuses_x]
   twice, in the body and as the parameter of the handler: the rules
   ask nothing of that.

   HOW THE RULES ARE USED. The first mask drops the parameter. There
   are two extra parameters: [reuses_x], which stays, and [reuses_z],
   which the second mask drops and for which no [Let] is put
   ([reuses_lists_used]: the two masks and the places are not the
   ones that keep everything). What may be passed ([reuses_passes]):
   at an exit with the block, the block for the first and 7 for the
   second; it does not read the variables of the start. The handler
   of the term is judged with the parameter and the two extra
   parameters bound ([reuses_env]); no extra parameter is free in it,
   so it reads the same with them bound ([handler_reads_same_new], in
   [reuses_entries]). The rebuilt handler is the [Let] of the
   parameter to the extra parameter, around the handler as it is (the
   rule [let_added_rebuilt], in [reuses_handler_rebuilt]); that [Let]
   does not use its variable from outside, so the first mask fits it
   ([let_added_not_free], in [reuses_mask_fits]). At the application
   the [Simple] given for the extra parameter that stays is the
   argument of the application itself ([reuses_apply]).

   WHAT THE ENVIRONMENT OF THE HANDLER SAYS IS LITTLE, AND THE REST IS
   IN THE PROPERTY OF THE VALUATION, as in
   FlambdaModelLetContExtraInstance.v. The environment of the handler
   defines the three variables at the kind of values and says no
   more; that the parameter and the first extra parameter are bound
   to the block is the property [reuses_good] of the valuation, which
   the rule lets its user choose. So the instance does not show a
   [Let] that is right by what an ENVIRONMENT says of an alias.

   NOT IN THIS INSTANCE: a handler of the term that reads an extra
   parameter, and a [passes] that reads the variables of the start
   (of the three changes of the second form the second mask is used;
   the two others are used in their plain case only); a recursive
   group.

   Nothing here needs review but that the instance is of the rule
   ([reuses_rebuilt]) and that every lemma ends in Qed. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaPrimitive FlambdaContainerTypesSpec FlambdaValueSpec FlambdaHeapSpec
  FlambdaSemanticsSpec FlambdaExitWorldSpec FlambdaBindersSpec
  FlambdaRunUnderSpec FlambdaNominalSpec FlambdaUnusedParamsSpec
  FlambdaWellFormedSpec FlambdaRangeSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaBindingTime FlambdaTypingEnv FlambdaTypingEnvSpec
  FlambdaTypingEnvProofs.
From SimplifyAgainstModel Require Import FlambdaModelParamsDroppedSpec
  FlambdaModelTagsSpec FlambdaModelExitsSpec FlambdaModelExitsProofs
  FlambdaModelLetContExtraSpec FlambdaModelLetContExtraProofs
  FlambdaModelLetAddedSpec FlambdaModelLetAddedProofs
  FlambdaModelLetContExtraMaskedSpec FlambdaModelLetContExtraMaskedProofs.
Import ListNotations.

(* ======================================================================== *)
(* The term, and the rebuilt term                                           *)
(* ======================================================================== *)

Definition reuses_k : continuation := 1%positive.
Definition reuses_out : continuation := 3%positive.
Definition reuses_p : variable := 1%positive.
Definition reuses_x : variable := 2%positive.
Definition reuses_z : variable := 3%positive.

(* The constant 7, the block of tag 0 that has it as its one field,
   and the primitive that makes the block. *)
Definition reuses_seven : simple := Const (Tagged_immediate 7).
Definition reuses_seven_value : value := Value_const (Tagged_immediate 7).
Definition reuses_block : value := Value_block 0 [reuses_seven_value].
Definition reuses_make : named :=
  Prim (Variadic (Make_block (Block_kind_values 0))) [reuses_seven].

(* The handler has the one parameter [reuses_p] and leaves with it
   by [reuses_out], which the term does not bind. The body binds
   [reuses_x] to a block and enters the handler with it. *)
Definition reuses_metadata : handler_metadata :=
  make_handler_metadata [Value].
Definition reuses_leave : apply_cont :=
  Apply_cont_expr reuses_out [Var reuses_p] None.
Definition reuses_handler : expr := Apply_cont reuses_leave.
Definition reuses_enter : apply_cont :=
  Apply_cont_expr reuses_k [Var reuses_x] None.
Definition reuses_body : expr :=
  Let reuses_x Value reuses_make (Apply_cont reuses_enter).
Definition reuses_term : expr :=
  Let_cont_non_recursive reuses_k
    (Handler [reuses_p] reuses_metadata reuses_handler) reuses_body.

(* The rebuilt handler: its one parameter is the extra parameter
   [reuses_x], THE VARIABLE THAT THE BODY BINDS; a [Let] binds
   [reuses_p] to it, around the handler. The rebuilt body is the
   body. *)
Definition reuses_handler_let : expr :=
  Let reuses_p Value (Simple (Var reuses_x)) reuses_handler.
Definition reuses_term_let : expr :=
  Let_cont_non_recursive reuses_k
    (Handler [reuses_x] reuses_metadata reuses_handler_let) reuses_body.

(* WHAT THE RULE IS GIVEN for [reuses_k]. The first mask keeps no
   parameter. There are two extra parameters: [reuses_x], which
   stays, and [reuses_z], which the second mask drops. The one place
   is that of an extra parameter. What may be passed, at an exit with
   the block: the block for the first, and 7 for the second. *)
Definition reuses_mask : option (list bool) := Some [false].
Definition reuses_places : list bool := [false].
Definition reuses_extra : list variable := [reuses_x; reuses_z].
Definition reuses_extra_mask : option (list bool) := Some [true; false].
Definition reuses_passes (_ : env) (w : exit_world) (extras : list value)
    : Prop :=
  exit_values w = [reuses_block]
  ∧ extras = [reuses_block; reuses_seven_value].

(* THE TWO MASKS AND THE PLACES ARE USED: no parameter of the handler
   stays, one extra parameter of the two stays, and the rebuilt
   handler has it as its one parameter. *)
Lemma reuses_lists_used :
  keep_all_or reuses_mask [reuses_p] = []
  ∧ keep_all_or reuses_extra_mask reuses_extra = [reuses_x]
  ∧ at_places reuses_places (keep_all_or reuses_mask [reuses_p])
      (keep_all_or reuses_extra_mask reuses_extra)
    = [reuses_x].
Proof. split; [ | split ]; reflexivity. Qed.

(* The answers under which the body is rebuilt. *)
Definition reuses_answers : answers :=
  answers_masked_at reuses_k reuses_metadata reuses_mask reuses_places
    reuses_extra_mask reuses_passes answers_same.

(* The environment of the handler: the parameter and the two extra
   parameters, defined at the kind of values. What the handler is
   rebuilt from is the property of the valuation: the parameter and
   the first extra parameter are bound to the block. *)
Definition reuses_env_p : Typing_env.t :=
  Typing_env.add_variable_definition Typing_env.create reuses_p Value
    Name_mode.normal.
Definition reuses_env_x : Typing_env.t :=
  Typing_env.add_variable_definition reuses_env_p reuses_x Value
    Name_mode.normal.
Definition reuses_env : Typing_env.t :=
  Typing_env.add_variable_definition reuses_env_x reuses_z Value
    Name_mode.normal.
Definition reuses_good (_ : Typing_env.t) (_ : static_env) (valuation : env)
    : Prop :=
  lookup reuses_p valuation = Some reuses_block
  ∧ lookup reuses_x valuation = Some reuses_block.

(* The environment in the body, after its [Let]; with the property
   that says what its variable is bound to. *)
Definition reuses_env_b : Typing_env.t :=
  Typing_env.add_variable_definition Typing_env.create reuses_x Value
    Name_mode.normal.
Definition reuses_good_b (_ : Typing_env.t) (_ : static_env)
    (valuation : env) : Prop :=
  lookup reuses_x valuation = Some reuses_block.

(* ======================================================================== *)
(* A run of each                                                            *)
(* ======================================================================== *)

(* The start is one that the judgements count: under the environment
   that knows nothing, with closed static code, in range. *)
Lemma reuses_start_counted :
  (∃ valuation : env,
    starts good_always Typing_env.create empty_static_env [] valuation)
  ∧ static_code_closed empty_static_env
  ∧ start_in_range reuses_term [] empty_static_env empty_heap.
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

(* The term and the rebuilt term leave by [reuses_out] with the
   block. *)
Definition reuses_world : exit_world :=
  Exit_world reuses_out [reuses_block] empty_static_env empty_heap [].

Lemma reuses_leaves :
  exits_world (alone reuses_term [] empty_static_env empty_heap [])
    reuses_world.
Proof.
  exists 3%nat. eexists. split; [ reflexivity | ]. split; reflexivity.
Qed.

Lemma reuses_let_leaves :
  exits_world (alone reuses_term_let [] empty_static_env empty_heap [])
    reuses_world.
Proof.
  exists 4%nat. eexists. split; [ reflexivity | ]. split; reflexivity.
Qed.

(* ======================================================================== *)
(* The primitive, and what a start gives a variable                         *)
(* ======================================================================== *)

(* The primitive makes the block, whatever the variables, and leaves
   the heap and the record as they are. *)
Lemma reuses_made (statics : static_env) (hp : heap) (rd : read_record)
    (vars : env) :
  exec_named statics hp rd vars reuses_make = Some (reuses_block, hp, rd).
Proof. reflexivity. Qed.

(* At a start, a variable that may occur in terms has in the machine
   the value that the valuation gives it. *)
Lemma reuses_start_value (good : Typing_env.t -> static_env -> env -> Prop)
    (tenv : Typing_env.t) (statics : static_env) (vars valuation : env)
    (x : variable) (v : value) :
  starts good tenv statics vars valuation ->
  in_scope_in_terms tenv x ->
  lookup x valuation = Some v ->
  lookup x vars = Some v.
Proof.
  intros Hstart Hscope Hx.
  destruct (starts_value good tenv statics vars valuation x Hstart Hscope)
    as (v' & Hvars & Hvaluation).
  rewrite Hvars. rewrite Hvaluation in Hx. exact Hx.
Qed.

(* How the body ends, from any variables: by [reuses_k], with the
   block. *)
Lemma reuses_body_ends (vars : env) (statics : static_env) (hp : heap)
    (rd : read_record) (o : ending) :
  ends (alone reuses_body vars statics hp rd) o
  <-> o = Leaves (Exit_world reuses_k [reuses_block] statics hp rd).
Proof.
  unfold reuses_body. rewrite let_alone, reuses_made. simpl.
  rewrite apply_cont_alone. reflexivity.
Qed.

(* ======================================================================== *)
(* The entries                                                              *)
(* ======================================================================== *)

(* No extra parameter is a parameter of the handler of the term, and
   none is free in it: [reuses_x] is a variable of the body. *)
Lemma reuses_extra_new (z : variable) :
  z ∈ reuses_extra ->
  z ∉ [reuses_p] ∧ ~ var_free_in_expr z reuses_handler.
Proof.
  intros [<- | [<- | []]]; split.
  - intros [Heq | []]. discriminate Heq.
  - intros Hfree. apply Exists_exists in Hfree.
    destruct Hfree as (s & [<- | []] & Hs). discriminate Hs.
  - intros [Heq | []]. discriminate Heq.
  - intros Hfree. apply Exists_exists in Hfree.
    destruct Hfree as (s & [<- | []] & Hs). discriminate Hs.
Qed.

(* THE PREMISE ON THE ENVIRONMENT, whole: the one exit of the body by
   [reuses_k] is with the block; the block and 7 are the only values
   that may be passed; with the parameter and the first extra parameter bound
   to the block and the second to 7 a run starts under [reuses_env],
   with a valuation that is [reuses_good]; and the handler of the
   term reads there what it reads without the extra parameters. *)
Lemma reuses_entries :
  exits_admit_masked good_always reuses_good Typing_env.create reuses_body
    reuses_k [reuses_p] reuses_metadata reuses_handler reuses_extra
    reuses_passes reuses_env.
Proof.
  intros vars statics hp rd w handler_vars valuation Hstart _ _ Hexit _ _ _
    Hbind.
  apply (proj1 (reuses_body_ends vars statics hp rd (Leaves w))) in Hexit.
  injection Hexit as ->. injection Hbind as <-.
  split;
    [ exists [reuses_block; reuses_seven_value]; split; reflexivity | ].
  intros extras [_ ->]. split; [ reflexivity | ].
  exists
    ((reuses_z, reuses_seven_value) :: (reuses_x, reuses_block)
     :: (reuses_p, reuses_block) :: vars),
    ((reuses_z, reuses_seven_value) :: (reuses_x, reuses_block)
     :: (reuses_p, reuses_block) :: valuation).
  split; [ reflexivity | ]. split.
  - pose proof
      (starts_defined good_always good_always Typing_env.create statics vars
         valuation reuses_p Value reuses_block eq_refl eq_refl eq_refl Hstart
         I)
      as Hstart_p.
    pose proof
      (starts_defined good_always good_always reuses_env_p statics
         ((reuses_p, reuses_block) :: vars)
         ((reuses_p, reuses_block) :: valuation) reuses_x Value reuses_block
         eq_refl eq_refl eq_refl Hstart_p I)
      as Hstart_x.
    exact
      (starts_defined good_always reuses_good reuses_env_x statics
         ((reuses_x, reuses_block) :: (reuses_p, reuses_block) :: vars)
         ((reuses_x, reuses_block) :: (reuses_p, reuses_block) :: valuation)
         reuses_z Value reuses_seven_value eq_refl eq_refl eq_refl Hstart_x
         (conj eq_refl eq_refl)).
  - apply (handler_reads_same_new reuses_extra
             [reuses_block; reuses_seven_value]);
      [ | reflexivity ].
    intros z Hz. exact (proj2 (reuses_extra_new z Hz)).
Qed.

(* ======================================================================== *)
(* The handler                                                              *)
(* ======================================================================== *)

(* From every start under the environment of the handler the
   parameter is bound to a value of the kind of values, and the extra
   parameter has that value: by the property of the valuation. *)
Lemma reuses_p_bound :
  var_bound_of_kind reuses_good reuses_env reuses_p Value.
Proof.
  intros statics vars valuation Hstart.
  destruct (proj1 (starts_parts _ _ _ _ _) Hstart) as (_ & _ & _ & Hp & _).
  exists reuses_block. split; [ | reflexivity ].
  exact (reuses_start_value _ _ _ _ _ reuses_p reuses_block Hstart eq_refl Hp).
Qed.

Lemma reuses_x_as_p :
  simple_as reuses_good reuses_env (Var reuses_p) (Var reuses_x).
Proof.
  intros statics vars valuation Hstart.
  destruct (proj1 (starts_parts _ _ _ _ _) Hstart) as (_ & _ & _ & Hp & Hx).
  simpl.
  rewrite
    (reuses_start_value _ _ _ _ _ reuses_p reuses_block Hstart eq_refl Hp),
    (reuses_start_value _ _ _ _ _ reuses_x reuses_block Hstart eq_refl Hx).
  reflexivity.
Qed.

(* THE HANDLER, REBUILT under its environment: the handler as it is
   (the leaf [apply_cont_rebuilt_same]), and around it the [Let] of
   the parameter to the extra parameter (the rule
   [let_added_rebuilt]). *)
Lemma reuses_handler_rebuilt :
  rebuilt_under reuses_good reuses_env answers_same reuses_handler
    reuses_handler_let.
Proof.
  apply
    (let_added_rebuilt reuses_good reuses_env answers_same reuses_p Value
       (Var reuses_x) reuses_handler reuses_handler reuses_p_bound
       reuses_x_as_p).
  apply apply_cont_rebuilt_same. intros vars w o _. reflexivity.
Qed.

(* ======================================================================== *)
(* The body                                                                 *)
(* ======================================================================== *)

(* The environment follows the [Let] of the body: its variable is
   defined, and the valuation binds it to the block. *)
Lemma reuses_let_x_starts :
  let_starts good_always reuses_good_b Typing_env.create reuses_x Value
    reuses_make reuses_env_b.
Proof.
  intros statics hp hp' rd rd' vars valuation v Hstart _ Hexec _.
  rewrite reuses_made in Hexec. injection Hexec as <- <- <-.
  exists ((reuses_x, reuses_block) :: valuation).
  exact
    (starts_defined good_always reuses_good_b Typing_env.create statics vars
       valuation reuses_x Value reuses_block eq_refl eq_refl eq_refl Hstart
       eq_refl).
Qed.

(* What may be passed does not read the variables. *)
Lemma reuses_passes_stable (params : list variable) :
  passes_stable params reuses_passes.
Proof. intros vars handler_vars vs _ w extras. reflexivity. Qed.

Lemma reuses_answers_stable (params : list variable) :
  answers_stable params reuses_answers.
Proof.
  apply masked_at_stable;
    [ apply reuses_passes_stable | apply answers_same_stable ].
Qed.

(* THE APPLICATION (the leaf [apply_cont_masked_at]). The argument of
   the application of the term is the block, by the property of the
   valuation; one may pass the block and 7, of which the first stays
   and is the value of the [Simple] given, THE ARGUMENT ITSELF. The
   rebuilt application is the application. *)
Lemma reuses_apply :
  rebuilt_under reuses_good_b reuses_env_b reuses_answers
    (Apply_cont reuses_enter) (Apply_cont reuses_enter).
Proof.
  apply
    (apply_cont_masked_at reuses_good_b reuses_env_b answers_same
       reuses_metadata reuses_mask reuses_places reuses_extra_mask
       reuses_passes reuses_enter [Var reuses_x]).
  intros statics hp rd vars valuation vs Hstart _ _ Hargs _.
  destruct (proj1 (starts_parts _ _ _ _ _) Hstart) as (_ & _ & _ & Hx).
  pose proof
    (reuses_start_value _ _ _ _ _ reuses_x reuses_block Hstart eq_refl Hx)
    as Hx_vars.
  simpl in Hargs. rewrite Hx_vars in Hargs. injection Hargs as <-.
  exists [reuses_block; reuses_seven_value].
  split; [ split; reflexivity | ].
  simpl. rewrite Hx_vars. reflexivity.
Qed.

Lemma reuses_body_rebuilt :
  rebuilt_under good_always Typing_env.create reuses_answers reuses_body
    reuses_body.
Proof.
  exact
    (let_rebuilt good_always reuses_good_b Typing_env.create reuses_env_b
       reuses_answers reuses_x Value reuses_make reuses_make
       (Apply_cont reuses_enter) (Apply_cont reuses_enter)
       (named_as_same _ _ _ _) reuses_let_x_starts (reuses_answers_stable _)
       reuses_apply).
Qed.

(* ======================================================================== *)
(* The way up                                                               *)
(* ======================================================================== *)

(* The rebuilt handler does not use the parameter that goes: its
   [Let] binds it. *)
Lemma reuses_mask_fits : mask_fits reuses_mask [reuses_p] reuses_handler_let.
Proof.
  split; [ reflexivity | ]. intros z [<- | []].
  apply let_added_not_free. intros Heq. discriminate Heq.
Qed.

(* Nor the extra parameter that goes. *)
Lemma reuses_extra_mask_fits :
  mask_fits reuses_extra_mask reuses_extra reuses_handler_let.
Proof.
  split; [ reflexivity | ]. intros z [<- | []].
  intros [Hsimple | [_ Hleave]].
  - discriminate Hsimple.
  - apply Exists_exists in Hleave.
    destruct Hleave as (s & [<- | []] & Hs). discriminate Hs.
Qed.

(* The rebuilt handler accepts the value that it is passed. *)
Lemma reuses_accepted (vars : env) (w : exit_world) (extras : list value) :
  accepts reuses_metadata w ->
  reuses_passes vars w extras ->
  accepts reuses_metadata
    (world_at_places reuses_mask reuses_places
       (keep_all_or reuses_extra_mask extras) w).
Proof. intros _ [_ ->]. split; reflexivity. Qed.

(* THE WAY UP: the rule, with ALL ITS PREMISES. *)
Lemma reuses_rebuilt :
  rebuilt_under good_always Typing_env.create answers_same reuses_term
    reuses_term_let.
Proof.
  exact
    (let_cont_masked_rebuilt good_always reuses_good Typing_env.create
       reuses_env answers_same reuses_k [reuses_p] reuses_metadata
       reuses_metadata reuses_mask reuses_places reuses_extra
       reuses_extra_mask reuses_passes reuses_handler reuses_handler_let
       reuses_body reuses_body eq_refl eq_refl (answers_same_avoid _)
       (answers_same_stable _) reuses_mask_fits reuses_extra_mask_fits
       (conj eq_refl eq_refl)
       (fun z Hz => proj1 (reuses_extra_new z Hz)) reuses_accepted
       reuses_entries reuses_body_rebuilt reuses_handler_rebuilt).
Qed.

(* What the rule gives of the run above: the rebuilt term ends, and
   ends only by leaving as the term does. *)
Lemma reuses_let_ends :
  (∃ o : ending,
    ends (alone reuses_term_let [] empty_static_env empty_heap []) o)
  ∧ ∀ o : ending,
      ends (alone reuses_term_let [] empty_static_env empty_heap []) o ->
      o = Leaves reuses_world.
Proof.
  destruct reuses_start_counted as ([valuation Hstart] & Hstatics & Hrange).
  destruct
    (reuses_rebuilt [] empty_static_env empty_heap [] valuation Hstart
       Hstatics Hrange)
    as [Hends Honly].
  split.
  - apply (Hends reuses_world);
      [ exact reuses_leaves | eexists; reflexivity | ].
    intros Hfails. discriminate Hfails.
  - intros o Ho. destruct (Honly o Ho) as [Hwrong | (w & Hw & Hafter)].
    + pose proof
        (ends_unique _ (Leaves reuses_world) Fails reuses_leaves Hwrong)
        as Heq.
      discriminate Heq.
    + pose proof
        (ends_unique _ (Leaves reuses_world) (Leaves w) reuses_leaves Hw)
        as Heq.
      injection Heq as <-. exact Hafter.
Qed.
