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
   FlambdaModelLetContRecDroppingInstance.v and of the instances of
   FlambdaModelExitsInstances.v, files of the same writer: a term and
   its environments written out, the start counted, each premise of
   a rule proved, then the rule. The term and the lemmas on it are
   written after none of theirs. No file of the compiler was read for
   this file. *)

(* AN INSTANCE of the rule of a [Let_cont] that is not
   recursive and whose handler loses parameters and gains extra ones
   (FlambdaModelLetContExtraSpec.let_cont_extra_rebuilt_statement),
   with each of the two rules of an application that go with it: a
   term, two rebuilt terms and their environments written out, of
   which ALL THE PREMISES of the rule are proved together, so that
   its premises can hold together. It shows no more: not that the
   rule is false without one of them, and nothing of Simplify.

   THE TERM. The body makes a block of tag 0 with the one field 7 and
   enters the handler with it; the handler has the one parameter [p],
   loads the field 0 of [p] and leaves with it by a continuation that
   the term does not bind. THE REBUILT HANDLER has lost [p] and has
   the one extra parameter [f], and leaves with [f]: it is the shape
   of the unboxing of a parameter that is a block of which the
   handler reads the field only. THE TWO REBUILT BODIES, one for each
   rule of an application: in the first the application passes, for
   the extra parameter, a [Simple] that is in scope there, the
   constant 7 ([gains_rebuilt_simple]; the rule
   [apply_cont_extra_at]); in the second a [Let] of a new variable
   bound to the load of the field of the block is put before the
   application, which passes that variable ([gains_rebuilt_let]; the
   rules [let_new_rebuilt] and [apply_cont_extra_at]). ONE TERM, TWO
   REBUILT TERMS, and not one rebuilt term with the two applications:
   in the model an arm of a [Switch] is an application alone, so an
   application with a [Let] before it cannot be an arm, and a term
   with two applications of one continuation that is not recursive
   would need one.

   THE MASK AND THE PLACES ARE USED ([gains_lists_used]): the mask
   keeps no parameter, the one place is that of an extra parameter,
   and the rebuilt handler has the parameter [f] where the handler
   has [p].

   WHAT MAY BE PASSED ([gains_passes]): at an exit with the block,
   the value 7 and no other. It is the relation "the extra value is
   the field 0 of the value of the exit" at the one exit that the
   body has; it is written with the two values, and not with the
   model's load.

   WHAT THE ENVIRONMENT OF THE HANDLER SAYS IS LITTLE, AND THE REST IS
   IN THE PROPERTY OF THE VALUATION. The environment of the handler
   ([gains_env]) defines [p] and [f] at the kind of values and says
   no more: it has no type of a block for [p] and no alias of its
   field. That [p] is the block and [f] is 7 is the property
   [gains_good] of the valuation, which the rule lets its user
   choose, and it is from that property that the rebuilt handler is
   proved a rebuilding. So the instance does not show a handler that
   is rebuilt from what an ENVIRONMENT says of an unboxed parameter:
   it shows that the premises of the rule hold together where that
   knowledge is given.

   Nothing here needs review but that the two instances are of the
   rule ([gains_rule], [gains_rebuilt_simple], [gains_rebuilt_let])
   and that every lemma ends in Qed. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaPrimitiveModel FlambdaMapSpec FlambdaValueSpec FlambdaHeapSpec
  FlambdaSemanticsSpec FlambdaExitWorldSpec FlambdaBindersSpec
  FlambdaRunUnderSpec FlambdaNominalSpec FlambdaUnusedParamsSpec
  FlambdaWellFormedSpec FlambdaRangeSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaBindingTime FlambdaTypingEnv FlambdaTypingEnvSpec
  FlambdaTypingEnvProofs.
From SimplifyPortAgainstModel Require Import FlambdaModelParamsDroppedSpec
  FlambdaModelTagsSpec FlambdaModelExitsSpec FlambdaModelExitsProofs
  FlambdaModelLetContExtraSpec FlambdaModelLetContExtraProofs.
Import ListNotations.

(* ======================================================================== *)
(* The term, and the two rebuilt terms                                      *)
(* ======================================================================== *)

Definition gains_k : continuation := 1%positive.
Definition gains_out : continuation := 3%positive.
Definition gains_p : variable := 1%positive.
Definition gains_f : variable := 2%positive.
Definition gains_q : variable := 3%positive.
Definition gains_b : variable := 4%positive.
Definition gains_g : variable := 5%positive.

(* The constant 7, the block of tag 0 that has it as its one field,
   the primitive that makes the block, and the load of its field. *)
Definition gains_seven : simple := Const (Tagged_immediate 7).
Definition gains_seven_value : value := Value_const (Tagged_immediate 7).
Definition gains_block : value := Value_block 0 [gains_seven_value].
Definition gains_make : named :=
  Prim (Variadic (Make_block (Block_kind_values 0))) [gains_seven].
Definition gains_load (s : simple) : named :=
  Prim
    (Unary
       (Block_load (Block_access_values (Some 0%Z) (Some 1%Z) Any_value)
          Immutable 0))
    [s].

(* The handler has the one parameter [gains_p], of the kind of
   values: it loads the field of [gains_p] and leaves with it by
   [gains_out], which the term does not bind. The body makes the
   block and enters the handler with it. *)
Definition gains_metadata : handler_metadata :=
  make_handler_metadata [Value].
Definition gains_leave : apply_cont :=
  Apply_cont_expr gains_out [Var gains_q] None.
Definition gains_handler : expr :=
  Let gains_q Value (gains_load (Var gains_p)) (Apply_cont gains_leave).
Definition gains_enter : apply_cont :=
  Apply_cont_expr gains_k [Var gains_b] None.
Definition gains_body : expr :=
  Let gains_b Value gains_make (Apply_cont gains_enter).
Definition gains_term : expr :=
  Let_cont_non_recursive gains_k
    (Handler [gains_p] gains_metadata gains_handler) gains_body.

(* The rebuilt handler: the one parameter is the extra parameter
   [gains_f], with which it leaves. *)
Definition gains_leave_field : apply_cont :=
  Apply_cont_expr gains_out [Var gains_f] None.
Definition gains_handler_field : expr := Apply_cont gains_leave_field.

(* The first rebuilt body: the application passes the constant 7 for
   the extra parameter. *)
Definition gains_enter_simple : apply_cont :=
  Apply_cont_expr gains_k [gains_seven] None.
Definition gains_body_simple : expr :=
  Let gains_b Value gains_make (Apply_cont gains_enter_simple).
Definition gains_term_simple : expr :=
  Let_cont_non_recursive gains_k
    (Handler [gains_f] gains_metadata gains_handler_field) gains_body_simple.

(* The second rebuilt body: a [Let] of the new variable [gains_g],
   bound to the load of the field of the block, is put before the
   application, which passes [gains_g] for the extra parameter. *)
Definition gains_enter_let : apply_cont :=
  Apply_cont_expr gains_k [Var gains_g] None.
Definition gains_body_let : expr :=
  Let gains_b Value gains_make
    (Let gains_g Value (gains_load (Var gains_b))
       (Apply_cont gains_enter_let)).
Definition gains_term_let : expr :=
  Let_cont_non_recursive gains_k
    (Handler [gains_f] gains_metadata gains_handler_field) gains_body_let.

(* THE FOUR THINGS THAT THE RULE IS GIVEN for [gains_k]. The mask
   keeps no parameter; the one place is that of an extra parameter;
   the extra parameter is [gains_f]; and what may be passed, at an
   exit with the block, is the value 7. *)
Definition gains_mask : option (list bool) := Some [false].
Definition gains_places : list bool := [false].
Definition gains_extra : list variable := [gains_f].
Definition gains_passes (w : exit_world) (extras : list value) : Prop :=
  exit_values w = [gains_block] ∧ extras = [gains_seven_value].

(* THE MASK AND THE PLACES ARE USED: no parameter of the handler
   stays, and the rebuilt handler has the extra parameter. *)
Lemma gains_lists_used :
  keep_all_or gains_mask [gains_p] = []
  ∧ at_places gains_places (keep_all_or gains_mask [gains_p]) gains_extra
    = [gains_f].
Proof. split; reflexivity. Qed.

(* The answers under which the body is rebuilt. *)
Definition gains_answers : answers :=
  answers_extra_at gains_k gains_metadata gains_mask gains_places gains_passes
    answers_same.

(* The environment of the handler: [gains_p], then [gains_f], defined
   at the kind of values. What the handler is rebuilt from is the
   property of the valuation: [gains_p] is the block and [gains_f] is
   7. *)
Definition gains_env_p : Typing_env.t :=
  Typing_env.add_variable_definition Typing_env.create gains_p Value
    Name_mode.normal.
Definition gains_env : Typing_env.t :=
  Typing_env.add_variable_definition gains_env_p gains_f Value
    Name_mode.normal.
Definition gains_good (_ : Typing_env.t) (_ : static_env) (valuation : env)
    : Prop :=
  lookup gains_p valuation = Some gains_block
  ∧ lookup gains_f valuation = Some gains_seven_value.

(* The environments in the body: after the [Let] of the block, and
   after the [Let] of the new variable; with the properties that say
   what the two variables are bound to. *)
Definition gains_env_b : Typing_env.t :=
  Typing_env.add_variable_definition Typing_env.create gains_b Value
    Name_mode.normal.
Definition gains_env_g : Typing_env.t :=
  Typing_env.add_variable_definition gains_env_b gains_g Value
    Name_mode.normal.
Definition gains_good_b (_ : Typing_env.t) (_ : static_env) (valuation : env)
    : Prop :=
  lookup gains_b valuation = Some gains_block.
Definition gains_good_g (_ : Typing_env.t) (_ : static_env) (valuation : env)
    : Prop :=
  lookup gains_b valuation = Some gains_block
  ∧ lookup gains_g valuation = Some gains_seven_value.

(* ======================================================================== *)
(* A run of each                                                            *)
(* ======================================================================== *)

(* The start is one that the judgements count: under the environment
   that knows nothing, with closed static code, in range. *)
Lemma gains_start_counted :
  (∃ valuation : env,
    starts good_always Typing_env.create empty_static_env [] valuation)
  ∧ static_code_closed empty_static_env
  ∧ start_in_range gains_term [] empty_static_env empty_heap.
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

(* The term and the two rebuilt terms leave by [gains_out] with 7,
   and each rebuilt term enters its handler with [gains_f] bound to
   7. *)
Definition gains_world : exit_world :=
  Exit_world gains_out [gains_seven_value] empty_static_env empty_heap [].

Lemma gains_leaves :
  exits_world (alone gains_term [] empty_static_env empty_heap []) gains_world.
Proof.
  exists 4%nat. eexists. split; [ reflexivity | ]. split; reflexivity.
Qed.

Lemma gains_simple_leaves :
  exits_world (alone gains_term_simple [] empty_static_env empty_heap [])
    gains_world.
Proof.
  exists 3%nat. eexists. split; [ reflexivity | ]. split; reflexivity.
Qed.

Lemma gains_let_leaves :
  exits_world (alone gains_term_let [] empty_static_env empty_heap [])
    gains_world.
Proof.
  exists 4%nat. eexists. split; [ reflexivity | ]. split; reflexivity.
Qed.

(* ======================================================================== *)
(* The two primitives, and what a start gives a variable                    *)
(* ======================================================================== *)

(* The primitive makes the block, whatever the variables, and leaves
   the heap and the record as they are. *)
Lemma gains_made (statics : static_env) (hp : heap) (rd : read_record)
    (vars : env) :
  exec_named statics hp rd vars gains_make = Some (gains_block, hp, rd).
Proof. reflexivity. Qed.

(* The load of the field of a variable that is bound to the block is
   7. *)
Lemma gains_loaded (statics : static_env) (hp : heap) (rd : read_record)
    (vars : env) (x : variable) :
  lookup x vars = Some gains_block ->
  exec_named statics hp rd vars (gains_load (Var x))
  = Some (gains_seven_value, hp, rd).
Proof.
  intros Hx. unfold gains_load, exec_named. simpl eval_simples. rewrite Hx.
  reflexivity.
Qed.

(* At a start, a variable that may occur in terms has in the machine
   the value that the valuation gives it. *)
Lemma gains_start_value (good : Typing_env.t -> static_env -> env -> Prop)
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

(* How the body ends, from any variables: by [gains_k], with the
   block. *)
Lemma gains_body_ends (vars : env) (statics : static_env) (hp : heap)
    (rd : read_record) (o : ending) :
  ends (alone gains_body vars statics hp rd) o
  <-> o = Leaves (Exit_world gains_k [gains_block] statics hp rd).
Proof.
  unfold gains_body. rewrite let_alone, gains_made. simpl.
  rewrite apply_cont_alone. reflexivity.
Qed.

(* ======================================================================== *)
(* The entries                                                              *)
(* ======================================================================== *)

(* THE PREMISE ON THE ENVIRONMENT, whole: the one exit of the body by
   [gains_k] is with the block; the value 7 may be passed, and no
   other; and with [gains_p] bound to the block and [gains_f] to 7 a
   run starts under [gains_env], with a valuation that is
   [gains_good]. *)
Lemma gains_entries :
  exits_admit_extra good_always gains_good Typing_env.create gains_body
    gains_k [gains_p] gains_metadata gains_extra gains_passes gains_env.
Proof.
  intros vars statics hp rd w handler_vars valuation Hstart _ _ Hexit _ _ _
    Hbind.
  apply (proj1 (gains_body_ends vars statics hp rd (Leaves w))) in Hexit.
  injection Hexit as ->. injection Hbind as <-.
  split; [ exists [gains_seven_value]; split; reflexivity | ].
  intros extras [_ ->]. split; [ reflexivity | ].
  exists ((gains_f, gains_seven_value) :: (gains_p, gains_block) :: vars),
    ((gains_f, gains_seven_value) :: (gains_p, gains_block) :: valuation).
  split; [ reflexivity | ].
  pose proof
    (starts_defined good_always good_always Typing_env.create statics vars
       valuation gains_p Value gains_block eq_refl eq_refl eq_refl Hstart I)
    as Hstart_p.
  exact
    (starts_defined good_always gains_good gains_env_p statics
       ((gains_p, gains_block) :: vars) ((gains_p, gains_block) :: valuation)
       gains_f Value gains_seven_value eq_refl eq_refl eq_refl Hstart_p
       (conj eq_refl eq_refl)).
Qed.

(* ======================================================================== *)
(* The handler                                                              *)
(* ======================================================================== *)

(* THE HANDLER, REBUILT under its environment, from the property of
   the valuation: the handler loads the field of the block, which is
   7, and leaves with it; the rebuilt handler leaves with the extra
   parameter, which is 7. *)
Lemma gains_handler_rebuilt :
  rebuilt_under gains_good gains_env answers_same gains_handler
    gains_handler_field.
Proof.
  intros vars statics hp rd valuation Hstart _ _.
  destruct (proj1 (starts_parts _ _ _ _ _) Hstart) as (_ & _ & _ & Hp & Hf).
  pose proof
    (gains_start_value _ _ _ _ _ gains_p gains_block Hstart eq_refl Hp)
    as Hp_vars.
  pose proof
    (gains_start_value _ _ _ _ _ gains_f gains_seven_value Hstart eq_refl Hf)
    as Hf_vars.
  assert
    (Hsource :
      ∀ o : ending,
        ends (alone gains_handler vars statics hp rd) o
        <-> o
            = Leaves (Exit_world gains_out [gains_seven_value] statics hp rd)).
  { intros o. unfold gains_handler.
    rewrite let_alone, (gains_loaded statics hp rd vars gains_p Hp_vars).
    simpl. rewrite apply_cont_alone. reflexivity. }
  assert
    (Htarget :
      ∀ o : ending,
        ends (alone gains_handler_field vars statics hp rd) o
        <-> o
            = Leaves (Exit_world gains_out [gains_seven_value] statics hp rd)).
  { intros o. unfold gains_handler_field. rewrite apply_cont_alone.
    simpl. rewrite Hf_vars. reflexivity. }
  split.
  - intros w _ _ _. eexists. apply Htarget. reflexivity.
  - intros o Ho. right.
    exists (Exit_world gains_out [gains_seven_value] statics hp rd).
    split; [ exact (proj2 (Hsource (Leaves _)) eq_refl) | ].
    exact (proj1 (Htarget o) Ho).
Qed.

(* ======================================================================== *)
(* The body, in the two ways                                                *)
(* ======================================================================== *)

(* The environment follows the [Let] of the block: its variable is
   defined, and the valuation binds it to the block. *)
Lemma gains_let_b_starts :
  let_starts good_always gains_good_b Typing_env.create gains_b Value
    gains_make gains_env_b.
Proof.
  intros statics hp hp' rd rd' vars valuation v Hstart _ Hexec _.
  rewrite gains_made in Hexec. injection Hexec as <- <- <-.
  exists ((gains_b, gains_block) :: valuation).
  exact
    (starts_defined good_always gains_good_b Typing_env.create statics vars
       valuation gains_b Value gains_block eq_refl eq_refl eq_refl Hstart
       eq_refl).
Qed.

Lemma gains_answers_stable (params : list variable) :
  answers_stable params gains_answers.
Proof. apply extra_at_stable. apply answers_same_stable. Qed.

(* THE FIRST WAY: the application with a [Simple] in scope at the
   place of the extra parameter, the constant 7 (the leaf
   [apply_cont_extra_at]). The argument of the application of the
   term is the block, by the property of the valuation. *)
Lemma gains_apply_simple :
  rebuilt_under gains_good_b gains_env_b gains_answers (Apply_cont gains_enter)
    (Apply_cont gains_enter_simple).
Proof.
  apply
    (apply_cont_extra_at gains_good_b gains_env_b answers_same gains_metadata
       gains_mask gains_places gains_passes gains_enter [gains_seven]).
  intros statics hp rd vars valuation vs Hstart _ _ Hargs _.
  destruct (proj1 (starts_parts _ _ _ _ _) Hstart) as (_ & _ & _ & Hb).
  pose proof
    (gains_start_value _ _ _ _ _ gains_b gains_block Hstart eq_refl Hb)
    as Hb_vars.
  simpl in Hargs. rewrite Hb_vars in Hargs. injection Hargs as <-.
  exists [gains_seven_value]. split; [ reflexivity | split; reflexivity ].
Qed.

Lemma gains_body_simple_rebuilt :
  rebuilt_under good_always Typing_env.create gains_answers gains_body
    gains_body_simple.
Proof.
  exact
    (let_rebuilt good_always gains_good_b Typing_env.create gains_env_b
       gains_answers gains_b Value gains_make gains_make
       (Apply_cont gains_enter) (Apply_cont gains_enter_simple)
       (named_as_same _ _ _ _) gains_let_b_starts (gains_answers_stable _)
       gains_apply_simple).
Qed.

(* THE SECOND WAY: a [Let] of a new variable before the application
   (the rule [let_new_rebuilt]), then the application with that
   variable at the place of the extra parameter. The load has a value
   from every start after the [Let] of the block: the variable of the
   block is bound to the block. *)
Lemma gains_load_gives :
  named_gives_value gains_good_b gains_env_b Value (gains_load (Var gains_b)).
Proof.
  intros statics hp rd vars valuation Hstart _ _ _ _.
  destruct (proj1 (starts_parts _ _ _ _ _) Hstart) as (_ & _ & _ & Hb).
  exists gains_seven_value. split; [ | split; reflexivity ].
  apply gains_loaded.
  exact (gains_start_value _ _ _ _ _ gains_b gains_block Hstart eq_refl Hb).
Qed.

Lemma gains_let_g_starts :
  let_starts gains_good_b gains_good_g gains_env_b gains_g Value
    (gains_load (Var gains_b)) gains_env_g.
Proof.
  intros statics hp hp' rd rd' vars valuation v Hstart _ Hexec _.
  destruct (proj1 (starts_parts _ _ _ _ _) Hstart) as (_ & _ & _ & Hb).
  pose proof
    (gains_start_value _ _ _ _ _ gains_b gains_block Hstart eq_refl Hb)
    as Hb_vars.
  rewrite (gains_loaded statics hp rd vars gains_b Hb_vars) in Hexec.
  injection Hexec as <- <- <-.
  exists ((gains_g, gains_seven_value) :: valuation).
  exact
    (starts_defined gains_good_b gains_good_g gains_env_b statics vars
       valuation gains_g Value gains_seven_value eq_refl eq_refl eq_refl Hstart
       (conj Hb eq_refl)).
Qed.

Lemma gains_apply_let :
  rebuilt_under gains_good_g gains_env_g gains_answers (Apply_cont gains_enter)
    (Apply_cont gains_enter_let).
Proof.
  apply
    (apply_cont_extra_at gains_good_g gains_env_g answers_same gains_metadata
       gains_mask gains_places gains_passes gains_enter [Var gains_g]).
  intros statics hp rd vars valuation vs Hstart _ _ Hargs _.
  destruct (proj1 (starts_parts _ _ _ _ _) Hstart) as (_ & _ & _ & Hb & Hg).
  pose proof
    (gains_start_value _ _ _ _ _ gains_b gains_block Hstart eq_refl Hb)
    as Hb_vars.
  pose proof
    (gains_start_value _ _ _ _ _ gains_g gains_seven_value Hstart eq_refl Hg)
    as Hg_vars.
  simpl in Hargs. rewrite Hb_vars in Hargs. injection Hargs as <-.
  exists [gains_seven_value]. split; [ | split; reflexivity ].
  simpl. rewrite Hg_vars. reflexivity.
Qed.

(* The new variable is not free in the application of the term. *)
Lemma gains_g_new : ~ var_free_in_expr gains_g (Apply_cont gains_enter).
Proof.
  intros Hfree. apply Exists_exists in Hfree.
  destruct Hfree as (s & [<- | []] & Hs). discriminate Hs.
Qed.

Lemma gains_body_let_rebuilt :
  rebuilt_under good_always Typing_env.create gains_answers gains_body
    gains_body_let.
Proof.
  apply
    (let_rebuilt good_always gains_good_b Typing_env.create gains_env_b
       gains_answers gains_b Value gains_make gains_make
       (Apply_cont gains_enter)
       (Let gains_g Value (gains_load (Var gains_b))
          (Apply_cont gains_enter_let))
       (named_as_same _ _ _ _) gains_let_b_starts (gains_answers_stable _)).
  exact
    (let_new_rebuilt gains_good_b gains_good_g gains_env_b gains_env_g
       gains_answers gains_g Value (gains_load (Var gains_b))
       (Apply_cont gains_enter) (Apply_cont gains_enter_let) gains_g_new
       gains_load_gives gains_let_g_starts (gains_answers_stable _)
       gains_apply_let).
Qed.

(* ======================================================================== *)
(* The way up                                                               *)
(* ======================================================================== *)

(* The rebuilt handler does not use the parameter that goes. *)
Lemma gains_mask_fits : mask_fits gains_mask [gains_p] gains_handler_field.
Proof.
  split; [ reflexivity | ]. intros z [<- | []] Hfree.
  apply Exists_exists in Hfree.
  destruct Hfree as (s & [<- | []] & Hs). discriminate Hs.
Qed.

(* The extra parameter is no parameter of the handler of the term and
   is not free in it. *)
Lemma gains_extra_new (z : variable) :
  z ∈ gains_extra -> z ∉ [gains_p] ∧ ~ var_free_in_expr z gains_handler.
Proof.
  intros [<- | []]. split.
  - intros [Heq | []]. discriminate Heq.
  - intros [Hload | [_ Hleave]].
    + apply Exists_exists in Hload.
      destruct Hload as (s & [<- | []] & Hs). discriminate Hs.
    + apply Exists_exists in Hleave.
      destruct Hleave as (s & [<- | []] & Hs). discriminate Hs.
Qed.

(* The rebuilt handler accepts the value that it is passed. *)
Lemma gains_accepted (w : exit_world) (extras : list value) :
  accepts gains_metadata w ->
  gains_passes w extras ->
  accepts gains_metadata (world_at_places gains_mask gains_places extras w).
Proof. intros _ [_ ->]. split; reflexivity. Qed.

(* THE RULE, with ALL ITS PREMISES but the rebuilding of the body,
   which each of the two ways gives. *)
Lemma gains_rule (body' : expr) :
  code_closed body' = true ->
  rebuilt_under good_always Typing_env.create gains_answers gains_body body' ->
  rebuilt_under good_always Typing_env.create answers_same gains_term
    (Let_cont_non_recursive gains_k
       (Handler [gains_f] gains_metadata gains_handler_field) body').
Proof.
  intros Hclosed Hbody.
  exact
    (let_cont_extra_rebuilt good_always gains_good Typing_env.create gains_env
       answers_same gains_k [gains_p] gains_metadata gains_metadata gains_mask
       gains_places gains_extra gains_passes gains_handler gains_handler_field
       gains_body body' eq_refl Hclosed (answers_same_avoid _)
       (answers_same_stable _) gains_mask_fits (conj eq_refl eq_refl)
       gains_extra_new gains_accepted gains_entries Hbody
       gains_handler_rebuilt).
Qed.

(* THE WAY UP, in the two ways. *)
Lemma gains_rebuilt_simple :
  rebuilt_under good_always Typing_env.create answers_same gains_term
    gains_term_simple.
Proof.
  exact (gains_rule gains_body_simple eq_refl gains_body_simple_rebuilt).
Qed.

Lemma gains_rebuilt_let :
  rebuilt_under good_always Typing_env.create answers_same gains_term
    gains_term_let.
Proof. exact (gains_rule gains_body_let eq_refl gains_body_let_rebuilt). Qed.

(* What the rule gives of the run above: a rebuilding of the term
   ends, and ends only by leaving as the term does; so each of the
   two rebuilt terms. *)
Lemma gains_rebuilt_ends (e' : expr) :
  rebuilt_under good_always Typing_env.create answers_same gains_term e' ->
  (∃ o : ending, ends (alone e' [] empty_static_env empty_heap []) o)
  ∧ ∀ o : ending,
      ends (alone e' [] empty_static_env empty_heap []) o ->
      o = Leaves gains_world.
Proof.
  intros Hrebuilt.
  destruct gains_start_counted as ([valuation Hstart] & Hstatics & Hrange).
  destruct
    (Hrebuilt [] empty_static_env empty_heap [] valuation Hstart Hstatics
       Hrange)
    as [Hends Honly].
  split.
  - apply (Hends gains_world);
      [ exact gains_leaves | eexists; reflexivity | ].
    intros Hfails. discriminate Hfails.
  - intros o Ho. destruct (Honly o Ho) as [Hwrong | (w & Hw & Hafter)].
    + pose proof
        (ends_unique _ (Leaves gains_world) Fails gains_leaves Hwrong)
        as Heq.
      discriminate Heq.
    + pose proof
        (ends_unique _ (Leaves gains_world) (Leaves w) gains_leaves Hw)
        as Heq.
      injection Heq as <-. exact Hafter.
Qed.

Lemma gains_simple_ends :
  (∃ o : ending,
    ends (alone gains_term_simple [] empty_static_env empty_heap []) o)
  ∧ ∀ o : ending,
      ends (alone gains_term_simple [] empty_static_env empty_heap []) o ->
      o = Leaves gains_world.
Proof. exact (gains_rebuilt_ends gains_term_simple gains_rebuilt_simple). Qed.

Lemma gains_let_ends :
  (∃ o : ending,
    ends (alone gains_term_let [] empty_static_env empty_heap []) o)
  ∧ ∀ o : ending,
      ends (alone gains_term_let [] empty_static_env empty_heap []) o ->
      o = Leaves gains_world.
Proof. exact (gains_rebuilt_ends gains_term_let gains_rebuilt_let). Qed.
