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
   FlambdaModelLetContExtraMaskedInstance.v and of
   FlambdaModelLetContExtraInstance.v, files of the same writer: a
   term and its environments written out, the start counted, each
   premise of a rule proved, then the rule. The term is written after
   no term. The lemmas on the primitive, on what a start gives a
   variable and on what the rule gives of the run ([already_made],
   [already_start_value], [already_let_ends]) are lemmas of those
   files with the names of this one; the others are written after
   none of theirs. No file of the compiler was read for this file. *)

(* A SECOND INSTANCE of the rule of a [Let_cont] that is not
   recursive, second form
   (FlambdaModelLetContExtraMaskedSpec.let_cont_masked_rebuilt_statement):
   THE EXTRA PARAMETER IS UNDER A VARIABLE THAT IS IN SCOPE WHERE THE
   [Let_cont] STARTS. A term, a rebuilt term and their environments
   written out, of which ALL THE PREMISES of the rule are proved
   together, so that its premises can hold together. It shows no
   more: not that the rule is false without one of them, and nothing
   of Simplify.

   WHY. The writer of the theorems about Simplify's [Let_cont] read,
   in the text of the compiler, that the variable of an extra
   parameter for an alias can be one that is in scope where the
   [Let_cont] starts (the head of FlambdaModelLetContExtraAgainSpec.v
   tells it; the writer of this file read no line of the compiler).
   The first instance, FlambdaModelLetContExtraMaskedInstance.v, has
   the variable bound in the body; there two of the three changes of
   the second form are used in their plain case only. Here they are
   not.

   THE TERM has one free variable, [already_x]. The handler has the
   one parameter [already_p] and leaves with [already_p] AND
   [already_x]: THE HANDLER OF THE TERM READS THE VARIABLE. The body
   binds another variable to a block and enters the handler with
   [already_x]. THE REBUILT TERM. The handler has lost [already_p]
   and has the one parameter [already_x]; around the handler a [Let]
   binds [already_p] to [already_x]; and the body is the body.

   HOW THE RULES ARE USED.
   - What may be passed ([already_passes]) IS SAID WITH THE VARIABLES
     OF THE START: the value that [already_x] has there, where the
     exit is with that value. It reads that one variable
     ([already_passes_reads]); so the answers say the same over the
     [Let] of the body, which binds another variable
     ([passes_stable_reads], in [already_answers_stable]).
   - The environment of the handler ([already_env]) defines the
     parameter after the variable in scope: THE EXTRA PARAMETER IS NO
     NEW NAME OF IT. At an entry a run starts under it with the
     parameter bound; with the extra parameter bound too it is still
     a start, the variable being bound again to the value that it has
     ([starts_bound_again], in [already_entries]).
   - The handler of the term reads the extra parameter
     ([already_extra_read]); it reads the same with it bound, since
     it is bound to the value that it had
     ([handler_reads_same_again], in [already_entries]).
   - The rebuilt handler is the [Let] of the parameter to the
     variable around the handler as it is ([let_added_rebuilt], in
     [already_handler_rebuilt]); the first mask fits it
     ([let_added_not_free], in [already_mask_fits]). At the
     application the [Simple] given for the extra parameter is the
     argument itself ([already_apply]).

   WHAT THE ENVIRONMENT OF THE HANDLER SAYS IS LITTLE, AND THE REST IS
   IN THE PROPERTY OF THE VALUATION, as in the other instances: that
   the parameter and the variable are bound to one value, of the kind
   of values, is the property [already_good], which the rule lets its
   user choose.

   NOT IN THIS INSTANCE: an extra parameter that goes by the second mask (the
   first instance has one); a recursive group; a body that binds the variable
   again before the application (to the value that it has: that is safe, but
   the proof of stability here excludes it; to another: nothing may be passed).

   Nothing here needs review but that the instance is of the rule
   ([already_rebuilt]) and that every lemma ends in Qed. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaPrimitiveModel FlambdaMapSpec FlambdaMapProofs FlambdaValueSpec
  FlambdaHeapSpec FlambdaSemanticsSpec FlambdaExitWorldSpec
  FlambdaBindersSpec FlambdaRunUnderSpec FlambdaNominalSpec
  FlambdaUnusedParamsSpec FlambdaWellFormedSpec FlambdaRangeSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaBindingTime FlambdaTypingEnv FlambdaTypingEnvSpec
  FlambdaTypingEnvProofs.
From SimplifyPortAgainstModel Require Import FlambdaModelParamsDroppedSpec
  FlambdaModelTagsSpec FlambdaModelExitsSpec FlambdaModelExitsProofs
  FlambdaModelLetContExtraSpec FlambdaModelLetContExtraProofs
  FlambdaModelLetAddedSpec FlambdaModelLetAddedProofs
  FlambdaModelLetContExtraMaskedSpec FlambdaModelLetContExtraMaskedProofs
  FlambdaModelLetContExtraAgainSpec FlambdaModelLetContExtraAgainProofs.
Import ListNotations.

(* ======================================================================== *)
(* The term, and the rebuilt term                                           *)
(* ======================================================================== *)

Definition already_k : continuation := 1%positive.
Definition already_out : continuation := 3%positive.
Definition already_p : variable := 1%positive.
Definition already_x : variable := 2%positive.
Definition already_y : variable := 3%positive.

(* The block of tag 0 with the one field 7, and the primitive that
   makes it. *)
Definition already_seven : simple := Const (Tagged_immediate 7).
Definition already_seven_value : value := Value_const (Tagged_immediate 7).
Definition already_block : value := Value_block 0 [already_seven_value].
Definition already_make : named :=
  Prim (Variadic (Make_block (Block_kind_values 0))) [already_seven].

(* THE TERM HAS ONE FREE VARIABLE, [already_x]: it is in scope where
   the [Let_cont] starts. The handler has the one parameter
   [already_p] and leaves by [already_out], which the term does not
   bind, with [already_p] AND [already_x]: it reads the variable. The
   body binds another variable to a block, then enters the handler
   with [already_x]. *)
Definition already_metadata : handler_metadata :=
  make_handler_metadata [Value].
Definition already_leave : apply_cont :=
  Apply_cont_expr already_out [Var already_p; Var already_x] None.
Definition already_handler : expr := Apply_cont already_leave.
Definition already_enter : apply_cont :=
  Apply_cont_expr already_k [Var already_x] None.
Definition already_body : expr :=
  Let already_y Value already_make (Apply_cont already_enter).
Definition already_term : expr :=
  Let_cont_non_recursive already_k
    (Handler [already_p] already_metadata already_handler) already_body.

(* The rebuilt handler: its one parameter is the extra parameter
   [already_x], under the name of the variable in scope; a [Let]
   binds [already_p] to it, around the handler. The rebuilt body is
   the body. *)
Definition already_handler_let : expr :=
  Let already_p Value (Simple (Var already_x)) already_handler.
Definition already_term_let : expr :=
  Let_cont_non_recursive already_k
    (Handler [already_x] already_metadata already_handler_let) already_body.

(* WHAT THE RULE IS GIVEN for [already_k]. The first mask keeps no
   parameter; the one extra parameter is [already_x], which the
   second mask keeps; the one place is that of an extra parameter.
   WHAT MAY BE PASSED IS SAID WITH THE VARIABLES OF THE START: the
   value that [already_x] has there, where the exit is with that
   value. *)
Definition already_mask : option (list bool) := Some [false].
Definition already_places : list bool := [false].
Definition already_extra : list variable := [already_x].
Definition already_extra_mask : option (list bool) := None.
Definition already_passes (vars : env) (w : exit_world) (extras : list value)
    : Prop :=
  ∃ v : value,
    lookup already_x vars = Some v ∧ exit_values w = [v] ∧ extras = [v].

Lemma already_lists_used :
  keep_all_or already_mask [already_p] = []
  ∧ at_places already_places (keep_all_or already_mask [already_p])
      (keep_all_or already_extra_mask already_extra)
    = [already_x].
Proof. split; reflexivity. Qed.

(* The answers under which the body is rebuilt. *)
Definition already_answers : answers :=
  answers_masked_at already_k already_metadata already_mask already_places
    already_extra_mask already_passes answers_same.

(* The environment of the term: the variable in scope, defined at the
   kind of values; nothing is asked of the valuation. The environment
   of the handler: the parameter defined after it; THE EXTRA
   PARAMETER IS NO NEW NAME OF IT. What the handler is rebuilt from
   is the property of the valuation: the parameter and the variable
   are bound to one value, of the kind of values. *)
Definition already_env_x : Typing_env.t :=
  Typing_env.add_variable_definition Typing_env.create already_x Value
    Name_mode.normal.
Definition already_env : Typing_env.t :=
  Typing_env.add_variable_definition already_env_x already_p Value
    Name_mode.normal.
Definition already_good (_ : Typing_env.t) (_ : static_env) (valuation : env)
    : Prop :=
  ∃ v : value,
    lookup already_p valuation = Some v
    ∧ lookup already_x valuation = Some v
    ∧ kind_of_value v = Value.

(* The environment in the body, after its [Let]. *)
Definition already_env_y : Typing_env.t :=
  Typing_env.add_variable_definition already_env_x already_y Value
    Name_mode.normal.

(* ======================================================================== *)
(* A run of each                                                            *)
(* ======================================================================== *)

(* A start that the judgements count: under the environment of the
   term, the variable bound to a block, with closed static code, in
   range. *)
Definition already_vars : env := [(already_x, already_block)].

Lemma already_start_counted :
  (∃ valuation : env,
    starts good_always already_env_x empty_static_env already_vars valuation)
  ∧ static_code_closed empty_static_env
  ∧ start_in_range already_term already_vars empty_static_env empty_heap.
Proof.
  split; [ | split ].
  - destruct
      (proj2 (starts_always Typing_env.create empty_static_env [])
         (create_satisfied _ _))
      as [valuation Hstart].
    exists ((already_x, already_block) :: valuation).
    exact
      (starts_defined good_always good_always Typing_env.create
         empty_static_env [] valuation already_x Value already_block eq_refl
         eq_refl eq_refl Hstart I).
  - unfold static_code_closed. simpl. constructor.
  - split; [ reflexivity | ].
    split; [ intros x v [Heq | []]; injection Heq as <- <-; reflexivity | ].
    split; [ | intros l c [] ].
    split; [ intros id c [] | intros s allocated [] ].
Qed.

(* The term and the rebuilt term leave by [already_out] with the
   block, twice. *)
Definition already_world : exit_world :=
  Exit_world already_out [already_block; already_block] empty_static_env
    empty_heap [].

Lemma already_leaves :
  exits_world (alone already_term already_vars empty_static_env empty_heap [])
    already_world.
Proof.
  exists 3%nat. eexists. split; [ reflexivity | ]. split; reflexivity.
Qed.

Lemma already_let_leaves :
  exits_world
    (alone already_term_let already_vars empty_static_env empty_heap [])
    already_world.
Proof.
  exists 4%nat. eexists. split; [ reflexivity | ]. split; reflexivity.
Qed.

(* ======================================================================== *)
(* The primitive, and what a start gives a variable                         *)
(* ======================================================================== *)

Lemma already_made (statics : static_env) (hp : heap) (rd : read_record)
    (vars : env) :
  exec_named statics hp rd vars already_make = Some (already_block, hp, rd).
Proof. reflexivity. Qed.

(* At a start, a variable that may occur in terms has in the machine
   the value that the valuation gives it. *)
Lemma already_start_value (good : Typing_env.t -> static_env -> env -> Prop)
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

(* How the body ends, from variables that bind [already_x]: by
   [already_k], with the value of [already_x]. *)
Lemma already_body_ends (vars : env) (statics : static_env) (hp : heap)
    (rd : read_record) (v : value) (o : ending) :
  lookup already_x vars = Some v ->
  ends (alone already_body vars statics hp rd) o
  <-> o = Leaves (Exit_world already_k [v] statics hp rd).
Proof.
  intros Hx. unfold already_body. rewrite let_alone, already_made. simpl.
  rewrite apply_cont_alone. simpl. rewrite Hx. reflexivity.
Qed.

(* ======================================================================== *)
(* The entries                                                              *)
(* ======================================================================== *)

(* THE PREMISE ON THE ENVIRONMENT, whole. The one exit of the body by
   [already_k] is with the value that [already_x] has at the start:
   that value may be passed, and no other. With the parameter bound
   to it, a run starts under [already_env]; WITH THE EXTRA PARAMETER
   BOUND TOO it is still a start, the variable being bound again to
   the value that it has ([starts_bound_again]); and the handler of
   the term, WHICH READS THE EXTRA PARAMETER, reads the same
   ([handler_reads_same_again]). *)
Lemma already_entries :
  exits_admit_masked good_always already_good already_env_x already_body
    already_k [already_p] already_metadata already_handler already_extra
    already_passes already_env.
Proof.
  intros vars statics hp rd w handler_vars valuation Hstart _ Hrange Hexit _
    Hkinds _ Hbind.
  destruct (starts_value _ _ _ _ _ already_x Hstart eq_refl)
    as (v & Hx & Hx_valuation).
  apply (proj1 (already_body_ends vars statics hp rd v (Leaves w) Hx))
    in Hexit.
  injection Hexit as ->. injection Hbind as <-.
  injection Hkinds as Hkind.
  split; [ exists [v], v; split; [ exact Hx | split; reflexivity ] | ].
  intros extras (v' & Hx' & _ & ->).
  rewrite Hx in Hx'. injection Hx' as <-.
  split.
  - simpl. rewrite Bool.andb_true_r.
    destruct Hrange as (_ & Hvars & _).
    exact (Hvars already_x v (lookup_in already_x v vars Hx)).
  - exists ((already_x, v) :: (already_p, v) :: vars),
      ((already_p, v) :: valuation).
    split; [ reflexivity | ]. split.
    + apply starts_bound_again; [ exact Hx | ].
      apply
        (starts_defined good_always already_good already_env_x statics vars
           valuation already_p Value v eq_refl eq_refl Hkind Hstart).
      exists v. split; [ reflexivity | split; [ exact Hx_valuation | ] ].
      exact Hkind.
    + apply (handler_reads_same_again already_extra [v]); [ reflexivity | ].
      intros z [<- | []] _. simpl. exact (eq_sym Hx).
Qed.

(* ======================================================================== *)
(* The handler                                                              *)
(* ======================================================================== *)

(* From every start under the environment of the handler the
   parameter is bound to a value of the kind of values, and the
   variable has that value: by the property of the valuation. *)
Lemma already_p_bound :
  var_bound_of_kind already_good already_env already_p Value.
Proof.
  intros statics vars valuation Hstart.
  destruct (proj1 (starts_parts _ _ _ _ _) Hstart)
    as (_ & _ & _ & v & Hp & _ & Hkind).
  exists v. split; [ | exact Hkind ].
  exact (already_start_value _ _ _ _ _ already_p v Hstart eq_refl Hp).
Qed.

Lemma already_x_as_p :
  simple_as already_good already_env (Var already_p) (Var already_x).
Proof.
  intros statics vars valuation Hstart.
  destruct (proj1 (starts_parts _ _ _ _ _) Hstart)
    as (_ & _ & _ & v & Hp & Hx & _).
  simpl.
  rewrite (already_start_value _ _ _ _ _ already_p v Hstart eq_refl Hp),
    (already_start_value _ _ _ _ _ already_x v Hstart eq_refl Hx).
  reflexivity.
Qed.

(* THE HANDLER, REBUILT under its environment: the handler as it is
   (the leaf [apply_cont_rebuilt_same]), and around it the [Let] of
   the parameter to the variable (the rule [let_added_rebuilt]). *)
Lemma already_handler_rebuilt :
  rebuilt_under already_good already_env answers_same already_handler
    already_handler_let.
Proof.
  apply
    (let_added_rebuilt already_good already_env answers_same already_p Value
       (Var already_x) already_handler already_handler already_p_bound
       already_x_as_p).
  apply apply_cont_rebuilt_same. intros vars w o _. reflexivity.
Qed.

(* ======================================================================== *)
(* The body                                                                 *)
(* ======================================================================== *)

(* The environment follows the [Let] of the body. *)
Lemma already_let_y_starts :
  let_starts good_always good_always already_env_x already_y Value
    already_make already_env_y.
Proof.
  intros statics hp hp' rd rd' vars valuation v Hstart _ Hexec _.
  rewrite already_made in Hexec. injection Hexec as <- <- <-.
  exists ((already_y, already_block) :: valuation).
  exact
    (starts_defined good_always good_always already_env_x statics vars
       valuation already_y Value already_block eq_refl eq_refl eq_refl Hstart
       I).
Qed.

(* WHAT MAY BE PASSED READS ONE VARIABLE, [already_x]; so it says the
   same with any other variable bound ([passes_stable_reads]): the
   [Let] of the body, between the [Let_cont] and the application,
   does not bind [already_x] again. *)
Lemma already_passes_reads :
  passes_reads (fun z : variable => z = already_x) already_passes.
Proof.
  intros vars vars' Hsame w extras (v & Hx & Hrest).
  exists v. split; [ | exact Hrest ].
  rewrite <- (Hsame already_x eq_refl). exact Hx.
Qed.

Lemma already_answers_stable : answers_stable [already_y] already_answers.
Proof.
  apply masked_at_stable; [ | apply answers_same_stable ].
  apply (passes_stable_reads (fun z : variable => z = already_x));
    [ exact already_passes_reads | ].
  intros z -> [Heq | []]. discriminate Heq.
Qed.

(* THE APPLICATION (the leaf [apply_cont_masked_at]): the value that
   may be passed is the value of the argument, and the [Simple] given
   for the extra parameter is the argument itself. *)
Lemma already_apply :
  rebuilt_under good_always already_env_y already_answers
    (Apply_cont already_enter) (Apply_cont already_enter).
Proof.
  apply
    (apply_cont_masked_at good_always already_env_y answers_same
       already_metadata already_mask already_places already_extra_mask
       already_passes already_enter [Var already_x]).
  intros statics hp rd vars valuation vs _ _ _ Hargs _.
  simpl in Hargs.
  destruct (lookup already_x vars) as [v | ] eqn:Hx; [ | discriminate Hargs ].
  injection Hargs as <-.
  exists [v]. split.
  - exists v. split; [ exact Hx | split; reflexivity ].
  - simpl. rewrite Hx. reflexivity.
Qed.

Lemma already_body_rebuilt :
  rebuilt_under good_always already_env_x already_answers already_body
    already_body.
Proof.
  exact
    (let_rebuilt good_always good_always already_env_x already_env_y
       already_answers already_y Value already_make already_make
       (Apply_cont already_enter) (Apply_cont already_enter)
       (named_as_same _ _ _ _) already_let_y_starts already_answers_stable
       already_apply).
Qed.

(* ======================================================================== *)
(* The way up                                                               *)
(* ======================================================================== *)

(* The rebuilt handler does not use the parameter that goes: its
   [Let] binds it. *)
Lemma already_mask_fits :
  mask_fits already_mask [already_p] already_handler_let.
Proof.
  split; [ reflexivity | ]. intros z [<- | []].
  apply let_added_not_free. intros Heq. discriminate Heq.
Qed.

(* The extra parameter is no parameter of the handler of the term. IT
   IS FREE IN THAT HANDLER. *)
Lemma already_extra_apart (z : variable) :
  z ∈ already_extra -> z ∉ [already_p].
Proof. intros [<- | []] [Heq | []]. discriminate Heq. Qed.

Lemma already_extra_read : var_free_in_expr already_x already_handler.
Proof.
  apply Exists_exists. exists (Var already_x).
  split; [ right; left; reflexivity | reflexivity ].
Qed.

(* The rebuilt handler accepts the value that it is passed. *)
Lemma already_accepted (vars : env) (w : exit_world) (extras : list value) :
  accepts already_metadata w ->
  already_passes vars w extras ->
  accepts already_metadata
    (world_at_places already_mask already_places
       (keep_all_or already_extra_mask extras) w).
Proof.
  intros Haccepts (v & _ & Hvalues & ->).
  destruct w as [k vs statics hp rd]. simpl in Hvalues. subst vs.
  exact Haccepts.
Qed.

(* THE WAY UP: the rule, with ALL ITS PREMISES. *)
Lemma already_rebuilt :
  rebuilt_under good_always already_env_x answers_same already_term
    already_term_let.
Proof.
  exact
    (let_cont_masked_rebuilt good_always already_good already_env_x
       already_env answers_same already_k [already_p] already_metadata
       already_metadata already_mask already_places already_extra
       already_extra_mask already_passes already_handler already_handler_let
       already_body already_body eq_refl eq_refl (answers_same_avoid _)
       (answers_same_stable _) already_mask_fits I (conj eq_refl eq_refl)
       already_extra_apart already_accepted already_entries
       already_body_rebuilt already_handler_rebuilt).
Qed.

(* What the rule gives of the run above: the rebuilt term ends, and
   ends only by leaving as the term does. *)
Lemma already_let_ends :
  (∃ o : ending,
    ends (alone already_term_let already_vars empty_static_env empty_heap [])
      o)
  ∧ ∀ o : ending,
      ends (alone already_term_let already_vars empty_static_env empty_heap [])
        o ->
      o = Leaves already_world.
Proof.
  destruct already_start_counted as ([valuation Hstart] & Hstatics & Hrange).
  destruct
    (already_rebuilt already_vars empty_static_env empty_heap [] valuation
       Hstart Hstatics Hrange)
    as [Hends Honly].
  split.
  - apply (Hends already_world);
      [ exact already_leaves | eexists; reflexivity | ].
    intros Hfails. discriminate Hfails.
  - intros o Ho. destruct (Honly o Ho) as [Hwrong | (w & Hw & Hafter)].
    + pose proof
        (ends_unique _ (Leaves already_world) Fails already_leaves Hwrong)
        as Heq.
      discriminate Heq.
    + pose proof
        (ends_unique _ (Leaves already_world) (Leaves w) already_leaves Hw)
        as Heq.
      injection Heq as <-. exact Hafter.
Qed.
