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

(* THE ORIGIN OF THIS FILE. Its two terms and their rebuilt terms,
   with the masks, are those of
   FlambdaModelLetContExtraMaskedInstance.v and of
   FlambdaModelLetContExtraAgainInstance.v, files of this folder,
   under the names of this file. In the second instance what may be
   passed, and the lemmas on the runs, on the primitive, on how the
   body ends, on the body and on the masks, are those of the second
   of those files with these names. In the first instance the lemmas
   on the runs, on the primitive, on how the body ends and on the
   masks are those of the first of those files; what may be passed is
   said anew, and so are the lemmas on the body. The environments of
   the handlers and the lemmas on them, on the entries and on the
   handlers are written after none. No file of the compiler was read
   for this file. *)

(* TWO INSTANCES of the rule of a [Let_cont] that is not
   recursive, second form
   (FlambdaModelLetContExtraMaskedSpec.let_cont_masked_rebuilt_statement),
   IN WHICH THE ENVIRONMENT OF THE HANDLER SAYS THE ALIAS. In each, a
   term, a rebuilt term and their environments are written out, and
   ALL THE PREMISES of the rule are proved together, so that its
   premises can hold together. They show no more: not that the rule
   is false without one of them, and nothing of Simplify.

   WHAT IS NEW. The two terms and their rebuilt terms are those of
   the two instances before: the handler loses its parameter, gains an
   extra parameter, and a [Let] of the parameter to the extra
   parameter is put around it. There the environment of the handler
   said little, and that the two have one value was the property of
   the valuation, which the user of the rule chose. HERE THE PROPERTY
   OF THE VALUATION IS THE ONE THAT EVERY VALUATION HAS, everywhere,
   and the environment of the handler says that the two are aliases:
   it is what the model's [Typing_env.add_alias] answers. So:
   - the two premises of the added [Let] are paid by the environment:
     the parameter is in scope in terms with a type of the kind of
     values ([var_bound_of_kind_typed]), and the environment answers
     one of the two as the canonical element of the other
     ([simple_as_canonical]);
   - every entry into the handler starts a run under that environment,
     because the application gives the two one value
     ([starts_aliased], in the two lemmas on the entries);
   - THE HANDLER IS REBUILT UNDER THE ENVIRONMENT THAT DOES NOT KNOW
     THE ALIAS (the parameter defined, and no more; by a reading of
     Simplify's text that this file does not check, Simplify has
     simplified the handler under an environment that does not know
     it), AND CARRIED TO THE ENVIRONMENT THAT SAYS IT
     ([rebuilt_under_defined] and [rebuilt_under_alias] of
     FlambdaModelLetContExtraAliasProofs.v); the [Let] is added
     there.

   THE FIRST INSTANCE (names with [tells_]): the extra parameter is
   under a variable that the body binds. What may be passed for it is
   the value of the exit, whatever it is, so nothing is asked of the
   valuation in the body either. The environment of the handler
   defines the parameter, then the two extra parameters, and then
   makes the parameter and the first extra parameter aliases. The
   parameter is defined first: IT is the canonical element, and the
   premise of the [Let] is [simple_as_canonical] turned round
   ([simple_as_turned]).

   THE SECOND INSTANCE (names with [elder_]): the extra parameter is
   under a variable that is in scope where the [Let_cont] starts,
   and the handler of the term reads it. The environment of the
   handler defines the parameter after that variable and makes the
   two aliases. The variable is defined first: it is the canonical
   element of the parameter.

   NOT IN THESE INSTANCES: an alias said by a type
   ([Typing_env.replace_equation] with the type of an alias); a
   parameter that is not canonical before the alias is made (one to
   which a type that is an alias was given); a parameter and a
   variable that have one canonical element already; a handler in
   which the parameter has been replaced by the extra parameter (the
   handler under the [Let] is the handler of the term); the way down;
   a recursive group.

   Nothing here needs review but that the instances are of the rule
   ([tells_rebuilt], [elder_rebuilt]) and that every lemma ends in
   Qed. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaPrimitive FlambdaContainerTypesSpec FlambdaContainerTypesProofs FlambdaValueSpec
  FlambdaHeapSpec FlambdaSemanticsSpec FlambdaExitWorldSpec
  FlambdaBindersSpec FlambdaRunUnderSpec FlambdaNominalSpec
  FlambdaUnusedParamsSpec FlambdaWellFormedSpec FlambdaRangeSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaBindingTime FlambdaEnvAliasesSpec FlambdaTypingEnv
  FlambdaTypingEnvSpec FlambdaTypingEnvProofs FlambdaTypingEnvInvariantSpec
  FlambdaTypingEnvRefinementSpec.
From SimplifyAgainstModel Require Import FlambdaModelParamsDroppedSpec
  FlambdaModelTagsSpec FlambdaModelExitsSpec FlambdaModelExitsProofs
  FlambdaModelLetContExtraSpec FlambdaModelLetContExtraProofs
  FlambdaModelLetAddedSpec FlambdaModelLetAddedProofs
  FlambdaModelLetContExtraMaskedSpec FlambdaModelLetContExtraMaskedProofs
  FlambdaModelLetContExtraAgainSpec FlambdaModelLetContExtraAgainProofs
  FlambdaModelLetContExtraAliasSpec FlambdaModelLetContExtraAliasProofs.
Import ListNotations.

(* ======================================================================== *)
(* THE FIRST INSTANCE: the extra parameter is a variable of the body        *)
(* ======================================================================== *)

Definition tells_k : continuation := 1%positive.
Definition tells_out : continuation := 3%positive.
Definition tells_p : variable := 1%positive.
Definition tells_x : variable := 2%positive.
Definition tells_z : variable := 3%positive.

(* The constant 7, the block of tag 0 that has it as its one field,
   and the primitive that makes the block. *)
Definition tells_seven : simple := Const (Tagged_immediate 7).
Definition tells_seven_value : value := Value_const (Tagged_immediate 7).
Definition tells_block : value := Value_block 0 [tells_seven_value].
Definition tells_make : named :=
  Prim (Variadic (Make_block (Block_kind_values 0))) [tells_seven].

(* The handler has the one parameter [tells_p] and leaves with it by
   [tells_out], which the term does not bind. The body binds
   [tells_x] to a block and enters the handler with it. *)
Definition tells_metadata : handler_metadata := make_handler_metadata [Value].
Definition tells_leave : apply_cont :=
  Apply_cont_expr tells_out [Var tells_p] None.
Definition tells_handler : expr := Apply_cont tells_leave.
Definition tells_enter : apply_cont :=
  Apply_cont_expr tells_k [Var tells_x] None.
Definition tells_body : expr :=
  Let tells_x Value tells_make (Apply_cont tells_enter).
Definition tells_term : expr :=
  Let_cont_non_recursive tells_k
    (Handler [tells_p] tells_metadata tells_handler) tells_body.

(* The rebuilt handler: its one parameter is the extra parameter
   [tells_x], the variable that the body binds; a [Let] binds
   [tells_p] to it, around the handler. The rebuilt body is the
   body. *)
Definition tells_handler_let : expr :=
  Let tells_p Value (Simple (Var tells_x)) tells_handler.
Definition tells_term_let : expr :=
  Let_cont_non_recursive tells_k
    (Handler [tells_x] tells_metadata tells_handler_let) tells_body.

(* WHAT THE RULE IS GIVEN for [tells_k]. The first mask keeps no
   parameter. There are two extra parameters: [tells_x], which
   stays, and [tells_z], which the second mask drops. The one place
   is that of an extra parameter. What may be passed, at an exit with
   one value: THAT VALUE for the first, and 7 for the second. *)
Definition tells_mask : option (list bool) := Some [false].
Definition tells_places : list bool := [false].
Definition tells_extra : list variable := [tells_x; tells_z].
Definition tells_extra_mask : option (list bool) := Some [true; false].
Definition tells_passes (_ : env) (w : exit_world) (extras : list value)
    : Prop :=
  ∃ v : value, exit_values w = [v] ∧ extras = [v; tells_seven_value].

Lemma tells_lists_used :
  keep_all_or tells_mask [tells_p] = []
  ∧ keep_all_or tells_extra_mask tells_extra = [tells_x]
  ∧ at_places tells_places (keep_all_or tells_mask [tells_p])
      (keep_all_or tells_extra_mask tells_extra)
    = [tells_x].
Proof. split; [ | split ]; reflexivity. Qed.

(* The answers under which the body is rebuilt. *)
Definition tells_answers : answers :=
  answers_masked_at tells_k tells_metadata tells_mask tells_places
    tells_extra_mask tells_passes answers_same.

(* THE ENVIRONMENTS OF THE HANDLER. [tells_down]: the parameter
   defined at the kind of values, and no more; it does not know the
   extra parameters. Then the two extra parameters defined; then the
   parameter and the first extra parameter made aliases
   ([Typing_env.add_alias], which answers an environment:
   [tells_alias_made]): [tells_env], THE ENVIRONMENT THAT SAYS THE
   ALIAS. *)
Definition tells_down : Typing_env.t :=
  Typing_env.add_variable_definition Typing_env.create tells_p Value
    Name_mode.normal.
Definition tells_down_x : Typing_env.t :=
  Typing_env.add_variable_definition tells_down tells_x Value
    Name_mode.normal.
Definition tells_down_z : Typing_env.t :=
  Typing_env.add_variable_definition tells_down_x tells_z Value
    Name_mode.normal.
Definition tells_result : Typing_env.add_alias_result :=
  match Typing_env.add_alias tells_down_z (Var tells_p) (Var tells_x) with
  | Some (Ok result) => result
  | _ =>
    {| Typing_env.canonical_element := Var tells_p;
       Typing_env.demoted_name := Name_var tells_x;
       Typing_env.add_alias_result_t := tells_down_z |}
  end.
Definition tells_env : Typing_env.t :=
  Typing_env.add_alias_result_t tells_result.

Lemma tells_alias_made :
  Typing_env.add_alias tells_down_z (Var tells_p) (Var tells_x)
  = Some (Ok tells_result).
Proof. reflexivity. Qed.

(* The three environments before the alias are well formed; each
   variable is defined where it was not bound; and the two that are
   made aliases are canonical before, and in scope in terms. *)
Lemma tells_well_formed :
  typing_env_well_formed tells_down = true
  ∧ typing_env_well_formed tells_down_x = true
  ∧ typing_env_well_formed tells_down_z = true.
Proof. split; [ | split ]; reflexivity. Qed.

Lemma tells_not_bound :
  Typing_env.mem None tells_down (Name_var tells_x) = false
  ∧ Typing_env.mem None tells_down_x (Name_var tells_z) = false.
Proof. split; reflexivity. Qed.

Lemma tells_canonical :
  is_canonical (Typing_env.aliases tells_down_z) (Var tells_p)
  ∧ is_canonical (Typing_env.aliases tells_down_z) (Var tells_x).
Proof. split; reflexivity. Qed.

Lemma tells_alias_scope (x : variable) :
  Var tells_p = Var x ∨ Var tells_x = Var x ->
  in_scope_in_terms tells_down_z x.
Proof. intros [Heq | Heq]; injection Heq as <-; reflexivity. Qed.

(* The environment in the body, after its [Let]. *)
Definition tells_env_b : Typing_env.t :=
  Typing_env.add_variable_definition Typing_env.create tells_x Value
    Name_mode.normal.

(* ------------------------------------------------------------------------ *)
(* A run of each                                                            *)
(* ------------------------------------------------------------------------ *)

(* The start is one that the judgements count: under the environment
   that knows nothing, with closed static code, in range. *)
Lemma tells_start_counted :
  (∃ valuation : env,
    starts good_always Typing_env.create empty_static_env [] valuation)
  ∧ static_code_closed empty_static_env
  ∧ start_in_range tells_term [] empty_static_env empty_heap.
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

(* The term and the rebuilt term leave by [tells_out] with the
   block. *)
Definition tells_world : exit_world :=
  Exit_world tells_out [tells_block] empty_static_env empty_heap [].

Lemma tells_leaves :
  exits_world (alone tells_term [] empty_static_env empty_heap []) tells_world.
Proof.
  exists 3%nat. eexists. split; [ reflexivity | ]. split; reflexivity.
Qed.

Lemma tells_let_leaves :
  exits_world (alone tells_term_let [] empty_static_env empty_heap [])
    tells_world.
Proof.
  exists 4%nat. eexists. split; [ reflexivity | ]. split; reflexivity.
Qed.

(* The primitive makes the block, whatever the variables, and leaves
   the heap and the record as they are. *)
Lemma tells_made (statics : static_env) (hp : heap) (rd : read_record)
    (vars : env) :
  exec_named statics hp rd vars tells_make = Some (tells_block, hp, rd).
Proof. reflexivity. Qed.

(* How the body ends, from any variables: by [tells_k], with the
   block. *)
Lemma tells_body_ends (vars : env) (statics : static_env) (hp : heap)
    (rd : read_record) (o : ending) :
  ends (alone tells_body vars statics hp rd) o
  <-> o = Leaves (Exit_world tells_k [tells_block] statics hp rd).
Proof.
  unfold tells_body. rewrite let_alone, tells_made. simpl.
  rewrite apply_cont_alone. reflexivity.
Qed.

(* ------------------------------------------------------------------------ *)
(* The entries                                                              *)
(* ------------------------------------------------------------------------ *)

(* No extra parameter is a parameter of the handler of the term, and
   none is free in it. *)
Lemma tells_extra_new (z : variable) :
  z ∈ tells_extra -> z ∉ [tells_p] ∧ ~ var_free_in_expr z tells_handler.
Proof.
  intros [<- | [<- | []]]; split.
  - intros [Heq | []]. discriminate Heq.
  - intros Hfree. apply Exists_exists in Hfree.
    destruct Hfree as (s & [<- | []] & Hs). discriminate Hs.
  - intros [Heq | []]. discriminate Heq.
  - intros Hfree. apply Exists_exists in Hfree.
    destruct Hfree as (s & [<- | []] & Hs). discriminate Hs.
Qed.

(* THE PREMISE ON THE ENVIRONMENT, whole, AT THE ENVIRONMENT THAT
   SAYS THE ALIAS. The one exit of the body by [tells_k] is with the
   block; the block and 7 are the only values that may be passed. With the
   parameter bound to the block a run starts under [tells_down]; with
   the two extra parameters bound, under the environment that defines
   them; and, THE PARAMETER AND THE FIRST EXTRA PARAMETER BEING BOUND
   TO ONE VALUE, under [tells_env] ([starts_aliased]). Nothing is
   asked of the valuation. *)
Lemma tells_entries :
  exits_admit_masked good_always good_always Typing_env.create tells_body
    tells_k [tells_p] tells_metadata tells_handler tells_extra tells_passes
    tells_env.
Proof.
  intros vars statics hp rd w handler_vars valuation Hstart _ _ Hexit _ _ _
    Hbind.
  apply (proj1 (tells_body_ends vars statics hp rd (Leaves w))) in Hexit.
  injection Hexit as ->. injection Hbind as <-.
  split;
    [ exists [tells_block; tells_seven_value], tells_block; split;
      reflexivity
    | ].
  intros extras (v & Hv & ->). injection Hv as <-.
  split; [ reflexivity | ].
  exists
    ((tells_z, tells_seven_value) :: (tells_x, tells_block)
     :: (tells_p, tells_block) :: vars),
    ((tells_z, tells_seven_value) :: (tells_x, tells_block)
     :: (tells_p, tells_block) :: valuation).
  split; [ reflexivity | ]. split.
  - pose proof
      (starts_defined good_always good_always Typing_env.create statics vars
         valuation tells_p Value tells_block eq_refl eq_refl eq_refl Hstart
         I)
      as Hstart_p.
    pose proof
      (starts_defined good_always good_always tells_down statics
         ((tells_p, tells_block) :: vars)
         ((tells_p, tells_block) :: valuation) tells_x Value tells_block
         eq_refl eq_refl eq_refl Hstart_p I)
      as Hstart_x.
    pose proof
      (starts_defined good_always good_always tells_down_x statics
         ((tells_x, tells_block) :: (tells_p, tells_block) :: vars)
         ((tells_x, tells_block) :: (tells_p, tells_block) :: valuation)
         tells_z Value tells_seven_value eq_refl eq_refl eq_refl Hstart_x I)
      as Hstart_z.
    exact
      (starts_aliased good_always good_always tells_down_z statics
         ((tells_z, tells_seven_value) :: (tells_x, tells_block)
          :: (tells_p, tells_block) :: vars)
         ((tells_z, tells_seven_value) :: (tells_x, tells_block)
          :: (tells_p, tells_block) :: valuation)
         (Var tells_p) (Var tells_x) tells_result tells_alias_scope
         tells_alias_made eq_refl Hstart_z I).
  - apply (handler_reads_same_new tells_extra
             [tells_block; tells_seven_value]);
      [ | reflexivity ].
    intros z Hz. exact (proj2 (tells_extra_new z Hz)).
Qed.

(* ------------------------------------------------------------------------ *)
(* The handler                                                              *)
(* ------------------------------------------------------------------------ *)

(* THE HANDLER IS REBUILT UNDER THE ENVIRONMENT THAT DOES NOT KNOW
   THE ALIAS: the handler as it is (the leaf
   [apply_cont_rebuilt_same]), under [tells_down]. *)
Lemma tells_handler_down :
  rebuilt_under good_always tells_down answers_same tells_handler
    tells_handler.
Proof. apply apply_cont_rebuilt_same. intros vars w o _. reflexivity. Qed.

(* So it is rebuilt under the environment that says the alias: with
   the two extra parameters defined ([rebuilt_under_defined], twice),
   and with the alias made ([rebuilt_under_alias]). *)
Lemma tells_handler_up :
  rebuilt_under good_always tells_env answers_same tells_handler
    tells_handler.
Proof.
  destruct tells_well_formed as (Hwf & Hwf_x & Hwf_z).
  destruct tells_not_bound as [Hfresh_x Hfresh_z].
  destruct tells_canonical as [Hp Hx].
  apply
    (rebuilt_under_alias good_always good_always tells_down_z answers_same
       (Var tells_p) (Var tells_x) tells_result tells_handler tells_handler
       Hwf_z Hp Hx tells_alias_made (fun _ _ _ => I)).
  apply
    (rebuilt_under_defined good_always good_always tells_down_x answers_same
       tells_z Value tells_handler tells_handler Hwf_x Hfresh_z
       (fun _ _ _ => I)).
  apply
    (rebuilt_under_defined good_always good_always tells_down answers_same
       tells_x Value tells_handler tells_handler Hwf Hfresh_x
       (fun _ _ _ => I)).
  exact tells_handler_down.
Qed.

(* THE TWO PREMISES OF THE ADDED [Let], PAID BY THE ENVIRONMENT. The
   parameter is in scope in terms, with a type of the kind of
   values. *)
Lemma tells_p_bound :
  var_bound_of_kind good_always tells_env tells_p Value.
Proof.
  exact
    (var_bound_of_kind_typed good_always tells_env tells_p
       (Type_value Unknown) eq_refl eq_refl).
Qed.

(* The environment answers the parameter as the canonical element of
   the extra parameter: the parameter is defined first. *)
Lemma tells_p_canonical :
  canonical_in_terms tells_env (Var tells_x) (Var tells_p).
Proof. split; [ reflexivity | eexists; reflexivity ]. Qed.

Lemma tells_x_as_p :
  simple_as good_always tells_env (Var tells_p) (Var tells_x).
Proof.
  apply simple_as_turned.
  exact
    (simple_as_canonical good_always tells_env (Var tells_x) (Var tells_p)
       tells_p_canonical).
Qed.

(* THE HANDLER, REBUILT under the environment that says the alias:
   around the handler as it is, the [Let] of the parameter to the
   extra parameter (the rule [let_added_rebuilt]). *)
Lemma tells_handler_rebuilt :
  rebuilt_under good_always tells_env answers_same tells_handler
    tells_handler_let.
Proof.
  exact
    (let_added_rebuilt good_always tells_env answers_same tells_p Value
       (Var tells_x) tells_handler tells_handler tells_p_bound tells_x_as_p
       tells_handler_up).
Qed.

(* ------------------------------------------------------------------------ *)
(* The body                                                                 *)
(* ------------------------------------------------------------------------ *)

(* The environment follows the [Let] of the body: its variable is
   defined. *)
Lemma tells_let_x_starts :
  let_starts good_always good_always Typing_env.create tells_x Value
    tells_make tells_env_b.
Proof.
  intros statics hp hp' rd rd' vars valuation v Hstart _ Hexec _.
  rewrite tells_made in Hexec. injection Hexec as <- <- <-.
  exists ((tells_x, tells_block) :: valuation).
  exact
    (starts_defined good_always good_always Typing_env.create statics vars
       valuation tells_x Value tells_block eq_refl eq_refl eq_refl Hstart I).
Qed.

(* What may be passed does not read the variables. *)
Lemma tells_passes_stable (params : list variable) :
  passes_stable params tells_passes.
Proof. intros vars handler_vars vs _ w extras. reflexivity. Qed.

Lemma tells_answers_stable (params : list variable) :
  answers_stable params tells_answers.
Proof.
  apply masked_at_stable;
    [ apply tells_passes_stable | apply answers_same_stable ].
Qed.

(* THE APPLICATION (the leaf [apply_cont_masked_at]). Whatever value
   the argument has, one may pass that value and 7, of which the
   first stays and is the value of the [Simple] given, the argument
   itself. The rebuilt application is the application. *)
Lemma tells_apply :
  rebuilt_under good_always tells_env_b tells_answers (Apply_cont tells_enter)
    (Apply_cont tells_enter).
Proof.
  apply
    (apply_cont_masked_at good_always tells_env_b answers_same tells_metadata
       tells_mask tells_places tells_extra_mask tells_passes tells_enter
       [Var tells_x]).
  intros statics hp rd vars valuation vs _ _ _ Hargs _.
  simpl in Hargs.
  destruct (lookup tells_x vars) as [v | ] eqn:Hx; [ | discriminate Hargs ].
  injection Hargs as <-.
  exists [v; tells_seven_value].
  split; [ exists v; split; reflexivity | ].
  simpl. rewrite Hx. reflexivity.
Qed.

Lemma tells_body_rebuilt :
  rebuilt_under good_always Typing_env.create tells_answers tells_body
    tells_body.
Proof.
  exact
    (let_rebuilt good_always good_always Typing_env.create tells_env_b
       tells_answers tells_x Value tells_make tells_make
       (Apply_cont tells_enter) (Apply_cont tells_enter)
       (named_as_same _ _ _ _) tells_let_x_starts (tells_answers_stable _)
       tells_apply).
Qed.

(* ------------------------------------------------------------------------ *)
(* The way up                                                               *)
(* ------------------------------------------------------------------------ *)

(* The rebuilt handler does not use the parameter that goes: its
   [Let] binds it. *)
Lemma tells_mask_fits : mask_fits tells_mask [tells_p] tells_handler_let.
Proof.
  split; [ reflexivity | ]. intros z [<- | []].
  apply let_added_not_free. intros Heq. discriminate Heq.
Qed.

(* Nor the extra parameter that goes. *)
Lemma tells_extra_mask_fits :
  mask_fits tells_extra_mask tells_extra tells_handler_let.
Proof.
  split; [ reflexivity | ]. intros z [<- | []].
  intros [Hsimple | [_ Hleave]].
  - discriminate Hsimple.
  - apply Exists_exists in Hleave.
    destruct Hleave as (s & [<- | []] & Hs). discriminate Hs.
Qed.

(* The rebuilt handler accepts the value that it is passed. *)
Lemma tells_accepted (vars : env) (w : exit_world) (extras : list value) :
  accepts tells_metadata w ->
  tells_passes vars w extras ->
  accepts tells_metadata
    (world_at_places tells_mask tells_places
       (keep_all_or tells_extra_mask extras) w).
Proof.
  intros Haccepts (v & Hvalues & ->).
  destruct w as [k vs statics hp rd]. simpl in Hvalues. subst vs.
  exact Haccepts.
Qed.

(* THE WAY UP: the rule, with ALL ITS PREMISES, the property of the
   valuations being the one that every valuation has, in the body and
   in the handler. *)
Lemma tells_rebuilt :
  rebuilt_under good_always Typing_env.create answers_same tells_term
    tells_term_let.
Proof.
  exact
    (let_cont_masked_rebuilt good_always good_always Typing_env.create
       tells_env answers_same tells_k [tells_p] tells_metadata tells_metadata
       tells_mask tells_places tells_extra tells_extra_mask tells_passes
       tells_handler tells_handler_let tells_body tells_body eq_refl eq_refl
       (answers_same_avoid _) (answers_same_stable _) tells_mask_fits
       tells_extra_mask_fits (conj eq_refl eq_refl)
       (fun z Hz => proj1 (tells_extra_new z Hz)) tells_accepted
       tells_entries tells_body_rebuilt tells_handler_rebuilt).
Qed.

(* What the rule gives of the run above: the rebuilt term ends, and
   ends only by leaving as the term does. *)
Lemma tells_let_ends :
  (∃ o : ending,
    ends (alone tells_term_let [] empty_static_env empty_heap []) o)
  ∧ ∀ o : ending,
      ends (alone tells_term_let [] empty_static_env empty_heap []) o ->
      o = Leaves tells_world.
Proof.
  destruct tells_start_counted as ([valuation Hstart] & Hstatics & Hrange).
  destruct
    (tells_rebuilt [] empty_static_env empty_heap [] valuation Hstart
       Hstatics Hrange)
    as [Hends Honly].
  split.
  - apply (Hends tells_world);
      [ exact tells_leaves | eexists; reflexivity | ].
    intros Hfails. discriminate Hfails.
  - intros o Ho. destruct (Honly o Ho) as [Hwrong | (w & Hw & Hafter)].
    + pose proof
        (ends_unique _ (Leaves tells_world) Fails tells_leaves Hwrong)
        as Heq.
      discriminate Heq.
    + pose proof
        (ends_unique _ (Leaves tells_world) (Leaves w) tells_leaves Hw)
        as Heq.
      injection Heq as <-. exact Hafter.
Qed.

(* ======================================================================== *)
(* THE SECOND INSTANCE: the extra parameter is a variable in scope          *)
(* ======================================================================== *)

Definition elder_k : continuation := 1%positive.
Definition elder_out : continuation := 3%positive.
Definition elder_p : variable := 1%positive.
Definition elder_x : variable := 2%positive.
Definition elder_y : variable := 3%positive.

(* The block of tag 0 with the one field 7, and the primitive that
   makes it. *)
Definition elder_seven : simple := Const (Tagged_immediate 7).
Definition elder_seven_value : value := Value_const (Tagged_immediate 7).
Definition elder_block : value := Value_block 0 [elder_seven_value].
Definition elder_make : named :=
  Prim (Variadic (Make_block (Block_kind_values 0))) [elder_seven].

(* THE TERM HAS ONE FREE VARIABLE, [elder_x]: it is in scope where
   the [Let_cont] starts. The handler has the one parameter [elder_p]
   and leaves by [elder_out], which the term does not bind, with
   [elder_p] AND [elder_x]: it reads the variable. The body binds
   another variable to a block, then enters the handler with
   [elder_x]. *)
Definition elder_metadata : handler_metadata := make_handler_metadata [Value].
Definition elder_leave : apply_cont :=
  Apply_cont_expr elder_out [Var elder_p; Var elder_x] None.
Definition elder_handler : expr := Apply_cont elder_leave.
Definition elder_enter : apply_cont :=
  Apply_cont_expr elder_k [Var elder_x] None.
Definition elder_body : expr :=
  Let elder_y Value elder_make (Apply_cont elder_enter).
Definition elder_term : expr :=
  Let_cont_non_recursive elder_k
    (Handler [elder_p] elder_metadata elder_handler) elder_body.

(* The rebuilt handler: its one parameter is the extra parameter
   [elder_x], under the name of the variable in scope; a [Let] binds
   [elder_p] to it, around the handler. The rebuilt body is the
   body. *)
Definition elder_handler_let : expr :=
  Let elder_p Value (Simple (Var elder_x)) elder_handler.
Definition elder_term_let : expr :=
  Let_cont_non_recursive elder_k
    (Handler [elder_x] elder_metadata elder_handler_let) elder_body.

(* WHAT THE RULE IS GIVEN for [elder_k]. The first mask keeps no
   parameter; the one extra parameter is [elder_x], which the second
   mask keeps; the one place is that of an extra parameter. What may
   be passed is said with the variables of the start: the value that
   [elder_x] has there, where the exit is with that value. *)
Definition elder_mask : option (list bool) := Some [false].
Definition elder_places : list bool := [false].
Definition elder_extra : list variable := [elder_x].
Definition elder_extra_mask : option (list bool) := None.
Definition elder_passes (vars : env) (w : exit_world) (extras : list value)
    : Prop :=
  ∃ v : value,
    lookup elder_x vars = Some v ∧ exit_values w = [v] ∧ extras = [v].

Lemma elder_lists_used :
  keep_all_or elder_mask [elder_p] = []
  ∧ at_places elder_places (keep_all_or elder_mask [elder_p])
      (keep_all_or elder_extra_mask elder_extra)
    = [elder_x].
Proof. split; reflexivity. Qed.

(* The answers under which the body is rebuilt. *)
Definition elder_answers : answers :=
  answers_masked_at elder_k elder_metadata elder_mask elder_places
    elder_extra_mask elder_passes answers_same.

(* THE ENVIRONMENTS. That of the term: the variable in scope, defined
   at the kind of values. [elder_down]: the parameter defined after
   it, and no more. THE EXTRA PARAMETER IS NO NEW NAME OF IT, so no
   variable is defined for it. Then the parameter and the variable
   made aliases ([Typing_env.add_alias], which answers an
   environment: [elder_alias_made]): [elder_env], THE ENVIRONMENT
   THAT SAYS THE ALIAS. *)
Definition elder_env_x : Typing_env.t :=
  Typing_env.add_variable_definition Typing_env.create elder_x Value
    Name_mode.normal.
Definition elder_down : Typing_env.t :=
  Typing_env.add_variable_definition elder_env_x elder_p Value
    Name_mode.normal.
Definition elder_result : Typing_env.add_alias_result :=
  match Typing_env.add_alias elder_down (Var elder_p) (Var elder_x) with
  | Some (Ok result) => result
  | _ =>
    {| Typing_env.canonical_element := Var elder_x;
       Typing_env.demoted_name := Name_var elder_p;
       Typing_env.add_alias_result_t := elder_down |}
  end.
Definition elder_env : Typing_env.t :=
  Typing_env.add_alias_result_t elder_result.

Lemma elder_alias_made :
  Typing_env.add_alias elder_down (Var elder_p) (Var elder_x)
  = Some (Ok elder_result).
Proof. reflexivity. Qed.

(* The environment before the alias is well formed, and the two that
   are made aliases are canonical in it, and in scope in terms. *)
Lemma elder_well_formed : typing_env_well_formed elder_down = true.
Proof. reflexivity. Qed.

Lemma elder_canonical :
  is_canonical (Typing_env.aliases elder_down) (Var elder_p)
  ∧ is_canonical (Typing_env.aliases elder_down) (Var elder_x).
Proof. split; reflexivity. Qed.

Lemma elder_alias_scope (x : variable) :
  Var elder_p = Var x ∨ Var elder_x = Var x ->
  in_scope_in_terms elder_down x.
Proof. intros [Heq | Heq]; injection Heq as <-; reflexivity. Qed.

(* The environment in the body, after its [Let]. *)
Definition elder_env_y : Typing_env.t :=
  Typing_env.add_variable_definition elder_env_x elder_y Value
    Name_mode.normal.

(* ------------------------------------------------------------------------ *)
(* A run of each                                                            *)
(* ------------------------------------------------------------------------ *)

(* A start that the judgements count: under the environment of the
   term, the variable bound to a block, with closed static code, in
   range. *)
Definition elder_vars : env := [(elder_x, elder_block)].

Lemma elder_start_counted :
  (∃ valuation : env,
    starts good_always elder_env_x empty_static_env elder_vars valuation)
  ∧ static_code_closed empty_static_env
  ∧ start_in_range elder_term elder_vars empty_static_env empty_heap.
Proof.
  split; [ | split ].
  - destruct
      (proj2 (starts_always Typing_env.create empty_static_env [])
         (create_satisfied _ _))
      as [valuation Hstart].
    exists ((elder_x, elder_block) :: valuation).
    exact
      (starts_defined good_always good_always Typing_env.create
         empty_static_env [] valuation elder_x Value elder_block eq_refl
         eq_refl eq_refl Hstart I).
  - unfold static_code_closed. simpl. constructor.
  - split; [ reflexivity | ].
    split; [ intros x v [Heq | []]; injection Heq as <- <-; reflexivity | ].
    split; [ | intros l c [] ].
    split; [ intros id c [] | intros s allocated [] ].
Qed.

(* The term and the rebuilt term leave by [elder_out] with the
   block, twice. *)
Definition elder_world : exit_world :=
  Exit_world elder_out [elder_block; elder_block] empty_static_env empty_heap
    [].

Lemma elder_leaves :
  exits_world (alone elder_term elder_vars empty_static_env empty_heap [])
    elder_world.
Proof.
  exists 3%nat. eexists. split; [ reflexivity | ]. split; reflexivity.
Qed.

Lemma elder_let_leaves :
  exits_world (alone elder_term_let elder_vars empty_static_env empty_heap [])
    elder_world.
Proof.
  exists 4%nat. eexists. split; [ reflexivity | ]. split; reflexivity.
Qed.

Lemma elder_made (statics : static_env) (hp : heap) (rd : read_record)
    (vars : env) :
  exec_named statics hp rd vars elder_make = Some (elder_block, hp, rd).
Proof. reflexivity. Qed.

(* How the body ends, from variables that bind [elder_x]: by
   [elder_k], with the value of [elder_x]. *)
Lemma elder_body_ends (vars : env) (statics : static_env) (hp : heap)
    (rd : read_record) (v : value) (o : ending) :
  lookup elder_x vars = Some v ->
  ends (alone elder_body vars statics hp rd) o
  <-> o = Leaves (Exit_world elder_k [v] statics hp rd).
Proof.
  intros Hx. unfold elder_body. rewrite let_alone, elder_made. simpl.
  rewrite apply_cont_alone. simpl. rewrite Hx. reflexivity.
Qed.

(* ------------------------------------------------------------------------ *)
(* The entries                                                              *)
(* ------------------------------------------------------------------------ *)

(* THE PREMISE ON THE ENVIRONMENT, whole, AT THE ENVIRONMENT THAT
   SAYS THE ALIAS. The one exit of the body by [elder_k] is with the
   value that [elder_x] has at the start: that value may be passed,
   and no other. With the parameter bound to it a run starts under
   [elder_down]; THE PARAMETER AND THE VARIABLE BEING BOUND TO ONE
   VALUE, under [elder_env] ([starts_aliased]); with the extra
   parameter bound too it is still a start, the variable being bound
   again to the value that it has ([starts_bound_again]); and the
   handler of the term, which reads the extra parameter, reads the
   same ([handler_reads_same_again]). Nothing is asked of the
   valuation. *)
Lemma elder_entries :
  exits_admit_masked good_always good_always elder_env_x elder_body elder_k
    [elder_p] elder_metadata elder_handler elder_extra elder_passes
    elder_env.
Proof.
  intros vars statics hp rd w handler_vars valuation Hstart _ Hrange Hexit _
    Hkinds _ Hbind.
  destruct (starts_value _ _ _ _ _ elder_x Hstart eq_refl)
    as (v & Hx & Hx_valuation).
  apply (proj1 (elder_body_ends vars statics hp rd v (Leaves w) Hx)) in Hexit.
  injection Hexit as ->. injection Hbind as <-.
  injection Hkinds as Hkind.
  split; [ exists [v], v; split; [ exact Hx | split; reflexivity ] | ].
  intros extras (v' & Hx' & _ & ->).
  rewrite Hx in Hx'. injection Hx' as <-.
  split.
  - simpl. rewrite Bool.andb_true_r.
    destruct Hrange as (_ & Hvars & _).
    exact (Hvars elder_x v (lookup_in elder_x v vars Hx)).
  - exists ((elder_x, v) :: (elder_p, v) :: vars), ((elder_p, v) :: valuation).
    split; [ reflexivity | ]. split.
    + apply starts_bound_again; [ exact Hx | ].
      apply
        (starts_aliased good_always good_always elder_down statics
           ((elder_p, v) :: vars) ((elder_p, v) :: valuation) (Var elder_p)
           (Var elder_x) elder_result elder_alias_scope elder_alias_made);
        [ simpl; rewrite Hx; reflexivity | | exact I ].
      exact
        (starts_defined good_always good_always elder_env_x statics vars
           valuation elder_p Value v eq_refl eq_refl Hkind Hstart I).
    + apply (handler_reads_same_again elder_extra [v]); [ reflexivity | ].
      intros z [<- | []] _. simpl. exact (eq_sym Hx).
Qed.

(* ------------------------------------------------------------------------ *)
(* The handler                                                              *)
(* ------------------------------------------------------------------------ *)

(* THE HANDLER IS REBUILT UNDER THE ENVIRONMENT THAT DOES NOT KNOW
   THE ALIAS: the handler as it is, under [elder_down]. *)
Lemma elder_handler_down :
  rebuilt_under good_always elder_down answers_same elder_handler
    elder_handler.
Proof. apply apply_cont_rebuilt_same. intros vars w o _. reflexivity. Qed.

(* So it is rebuilt under the environment that says the alias
   ([rebuilt_under_alias]); no variable is defined between the
   two. *)
Lemma elder_handler_up :
  rebuilt_under good_always elder_env answers_same elder_handler
    elder_handler.
Proof.
  destruct elder_canonical as [Hp Hx].
  exact
    (rebuilt_under_alias good_always good_always elder_down answers_same
       (Var elder_p) (Var elder_x) elder_result elder_handler elder_handler
       elder_well_formed Hp Hx elder_alias_made (fun _ _ _ => I)
       elder_handler_down).
Qed.

(* THE TWO PREMISES OF THE ADDED [Let], PAID BY THE ENVIRONMENT. The
   parameter is in scope in terms, with a type of the kind of
   values. *)
Lemma elder_p_bound :
  var_bound_of_kind good_always elder_env elder_p Value.
Proof.
  exact
    (var_bound_of_kind_typed good_always elder_env elder_p
       (Type_value Unknown) eq_refl eq_refl).
Qed.

(* The environment answers the variable as the canonical element of
   the parameter: THE VARIABLE IS DEFINED FIRST. *)
Lemma elder_x_canonical :
  canonical_in_terms elder_env (Var elder_p) (Var elder_x).
Proof. split; [ reflexivity | eexists; reflexivity ]. Qed.

Lemma elder_x_as_p :
  simple_as good_always elder_env (Var elder_p) (Var elder_x).
Proof.
  exact
    (simple_as_canonical good_always elder_env (Var elder_p) (Var elder_x)
       elder_x_canonical).
Qed.

(* THE HANDLER, REBUILT under the environment that says the alias:
   around the handler as it is, the [Let] of the parameter to the
   variable (the rule [let_added_rebuilt]). *)
Lemma elder_handler_rebuilt :
  rebuilt_under good_always elder_env answers_same elder_handler
    elder_handler_let.
Proof.
  exact
    (let_added_rebuilt good_always elder_env answers_same elder_p Value
       (Var elder_x) elder_handler elder_handler elder_p_bound elder_x_as_p
       elder_handler_up).
Qed.

(* ------------------------------------------------------------------------ *)
(* The body                                                                 *)
(* ------------------------------------------------------------------------ *)

(* The environment follows the [Let] of the body. *)
Lemma elder_let_y_starts :
  let_starts good_always good_always elder_env_x elder_y Value elder_make
    elder_env_y.
Proof.
  intros statics hp hp' rd rd' vars valuation v Hstart _ Hexec _.
  rewrite elder_made in Hexec. injection Hexec as <- <- <-.
  exists ((elder_y, elder_block) :: valuation).
  exact
    (starts_defined good_always good_always elder_env_x statics vars
       valuation elder_y Value elder_block eq_refl eq_refl eq_refl Hstart I).
Qed.

(* What may be passed reads one variable, [elder_x]; so it says the
   same with any other variable bound ([passes_stable_reads]). *)
Lemma elder_passes_reads :
  passes_reads (fun z : variable => z = elder_x) elder_passes.
Proof.
  intros vars vars' Hsame w extras (v & Hx & Hrest).
  exists v. split; [ | exact Hrest ].
  rewrite <- (Hsame elder_x eq_refl). exact Hx.
Qed.

Lemma elder_answers_stable : answers_stable [elder_y] elder_answers.
Proof.
  apply masked_at_stable; [ | apply answers_same_stable ].
  apply (passes_stable_reads (fun z : variable => z = elder_x));
    [ exact elder_passes_reads | ].
  intros z -> [Heq | []]. discriminate Heq.
Qed.

(* THE APPLICATION (the leaf [apply_cont_masked_at]): the value that
   may be passed is the value of the argument, and the [Simple] given
   for the extra parameter is the argument itself. *)
Lemma elder_apply :
  rebuilt_under good_always elder_env_y elder_answers (Apply_cont elder_enter)
    (Apply_cont elder_enter).
Proof.
  apply
    (apply_cont_masked_at good_always elder_env_y answers_same elder_metadata
       elder_mask elder_places elder_extra_mask elder_passes elder_enter
       [Var elder_x]).
  intros statics hp rd vars valuation vs _ _ _ Hargs _.
  simpl in Hargs.
  destruct (lookup elder_x vars) as [v | ] eqn:Hx; [ | discriminate Hargs ].
  injection Hargs as <-.
  exists [v]. split.
  - exists v. split; [ exact Hx | split; reflexivity ].
  - simpl. rewrite Hx. reflexivity.
Qed.

Lemma elder_body_rebuilt :
  rebuilt_under good_always elder_env_x elder_answers elder_body elder_body.
Proof.
  exact
    (let_rebuilt good_always good_always elder_env_x elder_env_y elder_answers
       elder_y Value elder_make elder_make (Apply_cont elder_enter)
       (Apply_cont elder_enter) (named_as_same _ _ _ _) elder_let_y_starts
       elder_answers_stable elder_apply).
Qed.

(* ------------------------------------------------------------------------ *)
(* The way up                                                               *)
(* ------------------------------------------------------------------------ *)

(* The rebuilt handler does not use the parameter that goes: its
   [Let] binds it. *)
Lemma elder_mask_fits : mask_fits elder_mask [elder_p] elder_handler_let.
Proof.
  split; [ reflexivity | ]. intros z [<- | []].
  apply let_added_not_free. intros Heq. discriminate Heq.
Qed.

(* The extra parameter is no parameter of the handler of the term. It
   is free in that handler. *)
Lemma elder_extra_apart (z : variable) : z ∈ elder_extra -> z ∉ [elder_p].
Proof. intros [<- | []] [Heq | []]. discriminate Heq. Qed.

Lemma elder_extra_read : var_free_in_expr elder_x elder_handler.
Proof.
  apply Exists_exists. exists (Var elder_x).
  split; [ right; left; reflexivity | reflexivity ].
Qed.

(* The rebuilt handler accepts the value that it is passed. *)
Lemma elder_accepted (vars : env) (w : exit_world) (extras : list value) :
  accepts elder_metadata w ->
  elder_passes vars w extras ->
  accepts elder_metadata
    (world_at_places elder_mask elder_places
       (keep_all_or elder_extra_mask extras) w).
Proof.
  intros Haccepts (v & _ & Hvalues & ->).
  destruct w as [k vs statics hp rd]. simpl in Hvalues. subst vs.
  exact Haccepts.
Qed.

(* THE WAY UP: the rule, with ALL ITS PREMISES, the property of the
   valuations being the one that every valuation has, in the body and
   in the handler. *)
Lemma elder_rebuilt :
  rebuilt_under good_always elder_env_x answers_same elder_term
    elder_term_let.
Proof.
  exact
    (let_cont_masked_rebuilt good_always good_always elder_env_x elder_env
       answers_same elder_k [elder_p] elder_metadata elder_metadata elder_mask
       elder_places elder_extra elder_extra_mask elder_passes elder_handler
       elder_handler_let elder_body elder_body eq_refl eq_refl
       (answers_same_avoid _) (answers_same_stable _) elder_mask_fits I
       (conj eq_refl eq_refl) elder_extra_apart elder_accepted elder_entries
       elder_body_rebuilt elder_handler_rebuilt).
Qed.

(* What the rule gives of the run above: the rebuilt term ends, and
   ends only by leaving as the term does. *)
Lemma elder_let_ends :
  (∃ o : ending,
    ends (alone elder_term_let elder_vars empty_static_env empty_heap []) o)
  ∧ ∀ o : ending,
      ends (alone elder_term_let elder_vars empty_static_env empty_heap []) o
      ->
      o = Leaves elder_world.
Proof.
  destruct elder_start_counted as ([valuation Hstart] & Hstatics & Hrange).
  destruct
    (elder_rebuilt elder_vars empty_static_env empty_heap [] valuation Hstart
       Hstatics Hrange)
    as [Hends Honly].
  split.
  - apply (Hends elder_world);
      [ exact elder_leaves | eexists; reflexivity | ].
    intros Hfails. discriminate Hfails.
  - intros o Ho. destruct (Honly o Ho) as [Hwrong | (w & Hw & Hafter)].
    + pose proof
        (ends_unique _ (Leaves elder_world) Fails elder_leaves Hwrong)
        as Heq.
      discriminate Heq.
    + pose proof
        (ends_unique _ (Leaves elder_world) (Leaves w) elder_leaves Hw)
        as Heq.
      injection Heq as <-. exact Hafter.
Qed.
